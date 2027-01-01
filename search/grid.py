"""Check a binary cover in batches. Each completed batch has passed gridCheck.

Witness bytes travel over local pipes. The journal records exact endpoints,
counts and SHA-256 for reproducible replay without retaining gigabytes of data.
Use --witness-dir to retain the checked bytes for native_grid.py.
Run from the project root after building gridCheck and .work/grid.
"""
from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile
import time

ROOT = Path(__file__).resolve().parents[1]
EXE = ".exe" if os.name == "nt" else ""
GENERATOR = ROOT / ".work" / ("grid" + EXE)
CHECKER = ROOT / ".lake" / "build" / "bin" / ("gridCheck" + EXE)
DEN = 1 << 128
HALF = DEN // 2


def require(test, msg):
    if not test:
        raise ValueError(msg)


def add(out, n, d):
    out.append(n)
    while d >= 128:
        out.append(128 | (d & 127))
        d >>= 7
    out.append(d)


def bridge(E, hi, steps=None):
    """Arbitrary precision sweep for rare gaps smaller than the dyadic mesh."""
    a, b = hi, DEN
    limit = max(0, hi - (1 << 14))
    data = bytearray()
    count = 0
    while count < steps if steps is not None else a*DEN > limit*b:
        # An exact rational step. Limit the scale, never the integer precision.
        ceiling = 1 << 245
        n, t = 0, 1
        chosen = None
        while t <= ceiling:
            j, rem = divmod(a*t, b)
            if n and (rem <= a or b-rem < a):
                c = j + int(rem > a)
                chosen = n, 0, c, t+1
                ceiling = t
            g, d, f, h, l, r = 0, 1, 1, 0, b, rem
            while E*t*d*d <= ceiling:
                c = j*d+h
                w = 2 if n == 0 and c % 2 and d % 2 else 1
                num, den = E*c*d, E*t*d*d
                if (num-w)*b < a*den <= (num+w)*b:
                    chosen = n, d, max(0, num-w), den
                    ceiling = den
                    break
                if r == 0:
                    break
                q, rr = divmod(l, r)
                l, r = r, rr
                g, d = d, g+q*d
                f, h = h, f+q*h
            t *= 2
            n += 1
        require(chosen and count < 100000, f"bridge incomplete {a}/{b}")
        n, d, a, b = chosen
        add(data, n, d)
        count += 1
    return bytes(data), (a*DEN+b-1)//b, count


def generate(E, hi, maximum, target=0):
    run = subprocess.run([GENERATOR, str(E), str(maximum), "128", str(target), str(hi), "-"],
                         capture_output=True)
    require(run.returncode in (0, 1, 2), run.stderr.decode(errors="replace")[-1024:])
    fields = dict(x.split("=") for x in run.stderr.decode().split())
    lo, count = int(fields["bottom"]), int(fields["steps"])
    require(int(fields["E"]) == E and int(fields["end"]) == hi and
            int(fields["start"]) == target and int(fields["bits"]) == 128 and
            0 <= lo <= hi and 0 <= count <= maximum, "bad generator output")
    if count == 0:
        require(run.returncode == 2 and lo == hi, "zero progress")
        data, lo, count = bridge(E, hi)
        return "bridge", data, lo, count
    return "grid", run.stdout, lo, count


def witness_path(directory, row):
    """Bind the blob to all journal fields without putting paths in the journal."""
    key = sha256(json.dumps(row, separators=(',', ':'), sort_keys=True).encode('ascii')).hexdigest()
    return directory / (key + '.bin')


def save_witness(directory, row, data):
    # Publish only complete files, before compute() appends their journal rows.
    directory.mkdir(parents=True, exist_ok=True)
    dest = witness_path(directory, row)
    f = NamedTemporaryFile(dir=directory, suffix='.tmp', delete=False)
    temp = Path(f.name)
    try:
        with f:
            f.write(data)
        temp.replace(dest)
    finally:
        temp.unlink(missing_ok=True)


def check_batch(E, hi, maximum, target=0, mode="grid", witness_dir=None):
    if mode == "bridge":
        data, lo, count = bridge(E, hi, maximum)
    else:
        mode, data, lo, count = generate(E, hi, maximum, target)
    require(0 <= lo < hi <= HALF and count > 0, "nondecreasing step")
    cmd = [CHECKER, str(E), str(lo), str(hi), str(DEN), "-"]
    check = subprocess.run(cmd, input=data, capture_output=True)
    expected = f"PASS {E} {lo} {hi} {DEN} {count}"
    if check.returncode or check.stdout.decode().strip() != expected:
        raise RuntimeError(f"Lean verification failed at {hi}, {count} steps, "
                           + (check.stdout + check.stderr).decode(errors="replace")[-500:])
    row = dict(E=E, hi=hi, lo=lo, steps=count, kind=mode, bytes=len(data),
               sha256=sha256(data).hexdigest())
    if witness_dir is not None:
        save_witness(witness_dir, row, data)
    return row


def reproduce(row, witness_dir=None):
    actual = check_batch(row["E"], row["hi"], row["steps"], mode=row["kind"],
                         witness_dir=witness_dir)
    require(row == actual, f"replay mismatch {row} {actual}")
    return actual


def gaps(rows):
    end = 0
    for r in sorted(rows, key=lambda item: item["lo"]):
        if r["lo"] > end:
            yield end, r["lo"]
        end = max(end, r["hi"])
    if end < HALF:
        yield end, HALF


def summary(rows):
    missing = list(gaps(rows))
    print(f"{len(rows)} batches, {sum(x['steps'] for x in rows):,} steps, "
          f"{sum(x['bytes'] for x in rows):,} witness bytes, "
          f"{sum(x['kind']=='bridge' for x in rows)} bridges, "
          f"{len(missing)} uncovered ranges", flush=True)
    if missing:
        print("First missing ranges", missing[:3])
    return not missing


def partition(lo, hi, bits):
    # Narrow intervals near the hard part. The actual endpoints are exact.
    cuts = [lo]
    for j in range(1 << (bits-5), (1 << (bits-3)) + 1):
        x = j << (128-bits)
        if lo < x < hi:
            cuts.append(x)
    cuts.append(hi)
    yield from zip(cuts, cuts[1:])


def compute(args, rows):
    tasks = deque(interval for a, b in gaps(rows) for interval in partition(a, b, args.bits))
    n = 0
    now = time.monotonic()
    pending = {}
    with args.journal.open("a", encoding="ascii", newline="\n") as out, \
            ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while pending or tasks:
            while tasks and len(pending) < args.jobs:
                lo, hi = tasks.popleft()
                job = pool.submit(check_batch, args.E, hi, args.batch, lo,
                                  witness_dir=args.witness_dir)
                pending[job] = (lo, hi)
            ready, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in ready:
                target, hi = pending.pop(job)
                row = job.result()
                out.write(json.dumps(row, separators=(",", ":"))+"\n")
                out.flush()
                rows.append(row)
                n += row["steps"]
                lo = row["lo"]
                if lo > target:
                    # Split the last expensive pieces to keep the load balanced.
                    if len(tasks) < args.jobs and lo-target > 2:
                        mid = (target+lo)//2
                        tasks.append((target, mid))
                        tasks.append((mid, lo))
                    else:
                        tasks.append((target, lo))
                if len(rows) % 20 == 0 or row["kind"] == "bridge":
                    print(f"batches={len(rows)} this_run={n:,} "
                          f"rate={n/max(.01,time.monotonic()-now):,.0f}/s "
                          f"open={len(tasks)+len(pending)}", flush=True)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("E", type=int, help="even integer from 6 through 100")
    parser.add_argument("journal", type=Path, help="JSON lines. Resume by giving the same path")
    parser.add_argument("--jobs", type=int, default=2)
    parser.add_argument("--bits", type=int, default=12, help="initial partition")
    parser.add_argument("--batch", type=int, default=2000000)
    parser.add_argument("--witness-dir", type=Path, help="save raw verified rows for native_grid.py")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--audit", action="store_true", help="check ONLY the interval union in the log")
    mode.add_argument("--replay", action="store_true", help="regenerate and verify every logged batch")
    mode.add_argument("--sample", type=int, help="regenerate a batch by zero-based line index")
    args = parser.parse_args()
    require(6 <= args.E <= 100 and args.E % 2 == 0 and 5 <= args.bits <= 18 and
            1 <= args.jobs <= 32 and args.batch > 0, "invalid parameters")
    rows = []
    if args.journal.exists():
        for line in args.journal.read_text(encoding="ascii").splitlines():
            r = json.loads(line)
            require(r["E"] == args.E and 0 <= r["lo"] < r["hi"] <= HALF and
                    r["steps"] > 0 and r["kind"] in ("grid", "bridge"), r)
            rows.append(r)
    if args.sample is not None:
        print("PASS", reproduce(rows[args.sample], args.witness_dir))
        return
    if args.audit:
        print("Checking logged endpoints only")
    elif args.replay:
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            for i, _ in enumerate(pool.map(lambda row: reproduce(row, args.witness_dir), rows), 1):
                if i % 20 == 0:
                    print(f"Reproduced {i}/{len(rows)}", flush=True)
    else:
        compute(args, rows)
    if not summary(rows):
        raise SystemExit("INCOMPLETE")
    print(f"Complete union [0,1/2] at E={args.E}")


if __name__ == "__main__":
    main()

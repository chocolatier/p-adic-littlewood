"""Independent integer replay for three-predecessor interval streams.

The ordinary and four-class interval rules are checked at rational frontiers.
--row N selects one journal row (zero based). Omitting it proves coverage
only if ALL rows replay successfully and their union is gap-free.
"""
import argparse
from hashlib import sha256
from itertools import product
import json
from math import gcd
from pathlib import Path
import random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
MESH = 1 << 128


def require(ok, message):
    if not ok:
        raise ValueError(message)


def records(blob):
    it = iter(blob)
    for exponent in it:
        part = 0
        for k, byte in enumerate(it):
            require(k < 40, "overlong integer")
            part += (byte % 128) << (7 * k)
            if byte < 128:
                require(k == 0 or byte, "redundant final byte")
                yield exponent, part
                break
        else:
            raise ValueError("unterminated integer")


def nearest(a, b):
    q, r = divmod(a, b)
    return q + int(2 * r >= b)


def split_at(e, a, b, packed):
    bits = packed % 64
    require(0 < bits <= 63, "invalid width")
    quotient = packed >> 6
    left, den, largest = 0, 1, 0
    for r in (1, 3, 5, 7):
        quotient, d = divmod(quotient, 1 << bits)
        require(d > 0, "zero class denominator")
        largest = max(largest, d)
        c = nearest(d * a, b)
        weight = gcd(8, c - r * d)
        require(e * d * abs(d * a - c * b) <= weight * b, "class misses frontier")
        # The left boundary of an intersection is the largest left boundary.
        s, t = max(0, e * c * d - weight), e * d * d
        if s * den > left * t:
            left, den = s, t
    require(quotient == 0 and largest.bit_length() == bits, "invalid packed length")
    return left, den


def replay(e, lo, hi, mesh, blob, steps):
    require(e > 0 and 0 <= lo < hi and hi * 2 <= mesh, "invalid segment")
    a, b, count, forks = hi, mesh, 0, 0
    for n, d in records(blob):
        count += 1
        if n == 255:
            a, b = split_at(e, a, b, d)
            forks += 1
        elif d == 0:
            t = 1 << n
            c = nearest(t * a, b)
            require(n and abs(t * a - c * b) <= a, "descent misses frontier")
            a, b = c, t + 1
        else:
            q = d << n
            c = nearest(q * a, b)
            w = 2 if n == 0 and (c & d & 1) else 1
            require(e * d * abs(q * a - c * b) <= w * b, "approximation misses frontier")
            a, b = max(0, e * c * d - w), e * q * d
    require(count == steps and a * mesh <= b * lo, "incomplete segment")
    return forks


def bytes_for(row):
    if row["kind"] == "bridge":
        # The producer is used only to regenerate candidate bytes.
        from grid import bridge
        data, _, _ = bridge(row["E"], row["hi"], row["steps"])
    else:
        require(row["kind"] == "grid", "unknown generator")
        exe = ROOT / ".work" / ("grid3.exe" if sys.platform == "win32" else "grid3")
        result = subprocess.run([str(exe), "--residues", str(row["E"]), str(row["steps"]),
                                 "128", "0", str(row["hi"]), "-"], capture_output=True)
        require(result.returncode in (0, 1, 2), "generator failure")
        data = result.stdout
    require(len(data) == row["bytes"] and sha256(data).hexdigest() == row["sha256"],
            "replay fingerprint mismatch")
    return data


def pack(ds):
    width = max(ds).bit_length()
    n = width + sum(d << (6 + width * i) for i, d in enumerate(ds))
    result = bytearray([255])
    while n >= 128:
        result.append(128 + n % 128)
        n >>= 7
    result.append(n)
    return bytes(result)


def self_test():
    blob = pack([5, 73, 5, 73])
    require(blob == bytes([255, 199, 194, 228, 194, 36]), "packing")
    require(replay(27, 29561, 29565, 143883, blob, 1) == 1, "valid example")
    for e, lo, wrong in [(30, 29561, blob), (27, 29560, blob), (27, 29561, blob[:-1]),
                         (27, 29561, blob + b"\x02"), (27, 29561, pack([0, 73, 5, 73])),
                         (27, 29561, blob[:-1] + b"\xa4\x00")]:
        try:
            replay(e, lo, 29565, 143883, wrong, 1)
        except ValueError:
            continue
        raise AssertionError("bad certificate accepted")
    # All four choices can be tested independently against a direct scan
    # of the congruences, without referring to the bit layout or gcd.
    rng = random.Random(20261231)
    for _ in range(5000):
        a, b = rng.randrange(1 << 127), 1 << 128
        d = rng.randrange(1, 1 << rng.randint(1, 63))
        c = (2 * d * a + b) // (2 * b)
        for r in (1, 3, 5, 7):
            w = max(h for h in (1, 2, 4, 8) if c % h == d * r % h)
            require(w == gcd(8, c - d * r), "depth")
    for ds in product((1, 127, 128, 2**32 + 3, 2**63 - 1), repeat=4):
        [(n, v)] = records(pack(ds))
        require(n == 255 and v % 64 == max(ds).bit_length(), "width")
        k = 1 << (v % 64)
        require(tuple((v // 64 // k**i) % k for i in range(4)) == ds, "digit")
    print("PASS examples, failures, 20,000 congruences and 625 boundary packs")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("journal", type=Path, nargs="?")
    p.add_argument("--row", type=int, action="append")
    args = p.parse_args()
    self_test()
    if not args.journal:
        return
    rows = [json.loads(s) for s in args.journal.read_text(encoding="ascii").splitlines()]
    require(rows and all(r["E"] == rows[0]["E"] for r in rows), "mixed or empty journal")
    chosen = args.row or list(range(len(rows)))
    total = forks = 0
    for i in chosen:
        require(0 <= i < len(rows), "row out of range")
        r = rows[i]
        num = replay(r["E"], r["lo"], r["hi"], MESH, bytes_for(r), r["steps"])
        total += r["steps"]
        forks += num
        print(f"row {i} PASS {r['steps']:,} steps, {num:,} four-class", flush=True)
    if args.row:
        print("Selected rows only. No claim of complete coverage.")
    else:
        frontier = 0
        for r in sorted(rows, key=lambda item: item["lo"]):
            require(r["lo"] <= frontier, f"gap after {frontier}")
            frontier = max(frontier, r["hi"])
        require(frontier == MESH // 2, "missing upper endpoint")
        print(f"PASS E={rows[0]['E']} complete cover, {total:,} steps, {forks:,} four-class")


if __name__ == "__main__":
    main()

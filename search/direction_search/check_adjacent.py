"""Compare the two adjacent-branch implementations and check sweep coverage.

The log check validates coverage and reported counts, not the graphs.
Rerun the generated C++ solver to reproduce the numerical exclusion.
"""

import argparse
import csv
import hashlib
from collections import Counter, defaultdict
from pathlib import Path
import subprocess


def rev(x, n):
    return int(format(x, f"0{n}b")[::-1], 2)


def rows(path):
    with path.open(encoding="utf-8-sig") as src:
        for row in csv.DictReader(src):
            yield {k: int(v) for k, v in row.items() if k != "seconds"}


def coverage(path):
    log = list(rows(path))
    nodes = {(r["depth"], r["ratio"], r["part"]): r for r in log}
    assert len(nodes) == len(log)
    counts = defaultdict(Counter)
    signature = hashlib.sha256()
    todo = [(2, 3, 2)]
    while todo:
        n, t, p = todo.pop()
        q = 1 << n
        if rev(t, n) > rev(pow(t, -1, q), n):
            continue
        if p == 1 and t % 8 == 3:
            continue
        r = nodes.pop((n, t, p))
        assert r["cap"] == 17 and t < q and t % 4 == 3
        assert 0 <= r["projected_v"] <= r["raw_v"] <= r["v"]
        assert 0 <= r["projected_e"] <= r["raw_e"]
        assert (r["projected_e"] == 0) == (r["projected_v"] == 0)
        assert (r["cycles"] < 0) == (r["branches"] < 0)
        if r["cycles"] >= 0:
            assert r["cycles"] >= r["branches"] >= 0
            assert (r["cycles"] == 0) == (r["projected_e"] == 0)
        counts[n].update(runs=1, kept=int(r["projected_e"] > 0),
                         skipped=int(r["branches"] < 0),
                         cycles=max(0, r["cycles"]), branches=max(0, r["branches"]))
        if r["projected_e"]:
            for k in ([0, 1] if p == 2 else [p]):
                todo.extend(((n+1, t, k), (n+1, t+q, k)))
    assert not nodes
    for r in log:
        signature.update((",".join(str(v) for k, v in r.items() if k != "bytes") + "\n").encode())
    for n in sorted(counts):
        print(n, dict(counts[n]))
    print("total", len(log), "peak estimate", max(r["bytes"] for r in log))
    print("peak refined vertices", max(r["v"] for r in log),
          "edges", max(r["e"] for r in log))
    print("counts SHA-256", signature.hexdigest())


def compare(rust, cpp):
    for cap in range(8, 13):
        for branch in [False, True]:
            args = [str(cap), "12"]
            a = subprocess.run([rust, *args, "split", *(["branch"] if branch else [])],
                               check=True, capture_output=True, text=True)
            b = subprocess.run([cpp, *args, "--audit", "--full", "--peel", "0",
                                *([] if branch else ["--cycles"])],
                               check=True, capture_output=True, text=True)
            left = {}
            for row in a.stdout.splitlines()[1:]:
                depth, _, _, _, _, _, cycles, branches, _ = map(int, row.split())
                if depth >= 2:
                    left[depth] = (cycles, branches)
            right = {}
            for row in csv.DictReader(b.stdout.splitlines()):
                depth = int(row["depth"])
                c, d = right.get(depth, (0, 0))
                right[depth] = (c + int(row["cycles"]), d + int(row["branches"]))
            assert left == right, (cap, branch, left, right)
            print("cap", cap, "branch" if branch else "cycles", left)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--cover", type=Path)
    ap.add_argument("--compare", nargs=2, metavar=("RUST", "CPP"))
    args = ap.parse_args()
    if not args.cover and not args.compare:
        ap.error("use --cover or --compare")
    if args.cover:
        coverage(args.cover)
    if args.compare:
        compare(*args.compare)

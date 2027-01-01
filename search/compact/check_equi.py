"""Compare the projected row/digit pairs with the independent Python solver."""

import argparse
import csv
from collections import defaultdict
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "direction_search"))
from thresholds import level


def reference(cap, branch):
    old = {((), a) for a in range(1, cap // 2 + 1)}
    expected = {}
    for k in range(1, 13):
        old, summary = level(old, 2, 1 << k, cap, 3, branch, 300000)
        if k >= 2:
            expected[k] = old, summary
        if not old:
            return expected
    raise ValueError(f"unexpected depth at cap {cap}")


def projected(path, directory, cap, branch, extra):
    flags = [] if branch else ["--cycles"]
    label_file = directory / "labels.txt"
    run = subprocess.run(
        [path, str(cap), "12", "3000000", "--audit", "--labels", label_file, *flags, *extra],
        check=True,
        text=True,
        capture_output=True,
    )
    logs = {int(r["level"]): r for r in csv.DictReader(run.stdout.splitlines())}
    got = defaultdict(set)
    for line in label_file.read_text().splitlines():
        k, x, y, z, a = map(int, line.split())
        got[k].add((((1, x), (1, y), (z, 1)), a))
    for k, log in logs.items():
        assert len(got[k]) == int(log["projected_edges"])
    return logs, got


def compare(path, directory, cap, branch):
    expected = reference(cap, branch)
    logs, got = projected(path, directory, cap, branch, [])
    parts = [
        projected(path, directory, cap, branch, ["--tight", "2", "--part", part])
        for part in ("0", "1")
    ]
    assert set(logs) == (set(expected) or {2})
    assert set(logs) == set(parts[0][0]) | set(parts[1][0])
    for k, log in logs.items():
        truth, summary = expected.get(k, (set(), [0] * 6))
        assert truth == got[k], (cap, branch, k, next(iter(truth ^ got[k])))
        assert list(map(int, (log["cycles"], log["branches"]))) == list(summary[2:4])
        if k >= 3:
            left, right = (part[1][k] for part in parts)
            assert not (left & right)
            assert (left | right) == truth
            for name in ("cycles", "branches"):
                assert int(log[name]) == sum(int(a[k][name]) for a, _ in parts if k in a)
        print(cap, int(branch), k, len(truth), *summary[2:4], sep=",", flush=True)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("executable", type=Path)
    args = cli.parse_args()
    exe = args.executable.resolve(strict=True)
    print("C,branch,level,labels,cycles,branches")
    with tempfile.TemporaryDirectory(dir=exe.parent) as tmp:
        for cap in range(4, 12):
            for branch in (False, True):
                compare(exe, Path(tmp), cap, branch)


if __name__ == "__main__":
    main()

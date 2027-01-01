"""Compare the retained labels of the three overlap graph constructions."""

from argparse import ArgumentParser
from subprocess import run

import arms
import lift_intervals
import thresholds


def check(p, cap, k, depth, branch):
    largest = cap // p if k == p + 1 else cap
    full = [((), a, (), ()) for a in range(1, largest + 1)]
    compact = {((), a) for a in range(1, largest + 1)}
    lifted = lift_intervals.initial(p, cap, k)
    total = edges = 0
    for n in range(1, depth + 1):
        args = p, p**n, cap, k, branch, 110000
        full, a = arms.level(full, *args)
        compact, b = thresholds.level(compact, *args)
        vertices, arcs, c = lift_intervals.level(lifted, *args)
        lifted = vertices, arcs
        filtered = {(vertices[i][0], digit) for i, j, digit in arcs}
        for i, j, digit in arcs:
            assert arms.advance(vertices[i][0], digit, p, p**n) == vertices[j][0]
        expected = {(rows, digit) for _, digit, _, rows in full}
        assert expected == compact, (p, cap, k, n, branch, expected ^ compact)
        assert expected == filtered, (p, cap, k, n, branch, expected ^ filtered)
        assert a[2:4] == b[2:4] == c[2:4], (p, cap, k, n, branch, a, b, c)
        total += len(compact)
        edges += len(full)
        if not full:
            break
    return n, total, edges


if __name__ == "__main__":
    cases = [(2, b, 3, 6, False) for b in range(1, 10)]
    cases += [(3, b, 3, 3, False) for b in range(1, 7)]
    cases += [(2, b, 1, 5, True) for b in range(2, 6)]
    cases += [(3, b, 1, 2, True) for b in range(2, 4)]
    cases += [(2, b, 2, 3, False) for b in range(2, 6)]
    cases += [(3, b, 4, 3, False) for b in range(2, 8)]
    cases += [(5, b, 3, 1, False) for b in range(1, 4)]
    counts = [check(*case) for case in cases]
    depths, labels, edges = map(sum, zip(*counts))
    print(f"matched {len(cases)} cases at {depths} levels")
    print(f"{labels} retained row/digit labels from {edges} full retained edges")
    parser = ArgumentParser()
    parser.add_argument("--rust", help="path to the compiled triple program")
    args = parser.parse_args()
    if args.rust:
        count = 0
        for cap in range(1, 13):
            result = run([args.rust, str(cap), "10", "split"],
                         capture_output=True, text=True, check=True)
            rows = [list(map(int, line.split())) for line in result.stdout.splitlines()[1:]]
            # The Rust graph also allocates isolated Cartesian-product vertices.
            python = list(lift_intervals.run(2, cap, 10))
            assert len(rows) == len(python)
            for row, (depth, report) in zip(rows, python):
                assert row[0] == depth and row[2:] == list(report[1:]), (cap, row, report)
                count += 1
        print(f"matched Python and Rust edge/component counts at {count} levels for caps 1-12")

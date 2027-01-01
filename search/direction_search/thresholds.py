"""Exact overlap graph obtained from rational floor thresholds.

Run with Python 3.10+ standard library, e.g.
    python -B search/direction_search/thresholds.py 2 9 8
    python -B search/direction_search/thresholds.py 2 6 8 --arms 1 --branch

The graph vertices are a row tuple and two open intervals for its real
tails. Only thresholds needed by a local test or pulled back under a digit
are stored. A limit on graph size gives no mathematical conclusion.
"""

import argparse
from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache
from math import isqrt

from arms import advance, columns, components, lifts


def side_value(side, x):
    """Exact numerator and positive denominator, before taking a floor."""
    q, s, t, c = side
    n, d = x.numerator, x.denominator
    if t == 0:
        return q * n, d
    z = s * d + t * n
    return q * (d - c * z), t * z


def evaluate(side, x):
    n, d = side_value(side, x)
    return n // d


def integer_range(side, lo, hi):
    """Smallest and largest floors on the open interval."""
    if side[2]:
        lo, hi = hi, lo
    n, d = side_value(side, hi)
    return evaluate(side, lo), (n - 1) // d


def thresholds(side, bounds, other, limit):
    """Only jumps which could change the comparison of the sum."""
    q, s, t, c = side
    start = max(bounds[0] + 1, limit + 1 - other[1])
    end = min(bounds[1], limit + 1 - other[0])
    for j in range(start, end + 1):
        if t == 0:
            yield Fraction(j, q)
        else:
            d = j * t + q * c
            assert d > 0 and (q - s * d) % t == 0
            yield Fraction((q - s * d) // t, d)


def tests(row, a, p, q, cap):
    """A row uses all its depths, with each column at maximal depth."""
    sub = p
    while sub <= q:
        x, y = row[0] % sub, row[1] % sub
        if not x and (sub == q or row[0] % (p * sub)):
            side = (sub, 0, 0, 0)
            yield cap - a * sub, side, side
        for s, t, u, c in columns((x, y), a, cap, sub):
            if sub < q and (row[0] * s + row[1] * t) % (p * sub) == 0:
                continue
            yield cap, (sub, s, t, -c), (sub, u, t, c)
        sub *= p


def filter_tests(row, a, p, q, cap, lo, hi):
    cases = []
    left, right = set(), set()
    for limit, s, t in tests(row, a, p, q, cap):
        u, v = integer_range(s, lo, hi), integer_range(t, lo, hi)
        if u[0] + v[0] > limit:
            return None
        if u[1] + v[1] > limit:
            left.update(thresholds(s, u, v, limit))
            right.update(thresholds(t, v, u, limit))
            cases.append((limit, s, t))
    return cases, left, right


def propagate(parts, neighbors, lo, hi, budget):
    """Pull back each comparison through a digit, on one side."""
    stack = [(i, x) for i, values in enumerate(parts) for x in values]
    total = len(stack)
    while stack:
        i, x = stack.pop()
        a, r = divmod(x.denominator, x.numerator)
        j = neighbors[i].get(a)
        if j is None or not r:
            continue
        nxt = Fraction(r, x.numerator)
        if lo < nxt < hi and nxt not in parts[j]:
            parts[j].add(nxt)
            stack.append((j, nxt))
            total += 1
            if total > budget:
                raise RuntimeError(f"threshold budget {budget} reached, no conclusion")


def partition(values, lo, hi):
    cuts = sorted(values)
    if not cuts:
        return (), (Fraction(1, 2),)
    points = [lo] + cuts + [hi]
    samples = tuple(Fraction(a.numerator + b.numerator, a.denominator + b.denominator)
                    for a, b in zip(points, points[1:]))
    return cuts, samples


def translated_index(x, a, cuts):
    if not cuts:
        return 0
    y = Fraction(x.denominator, a * x.denominator + x.numerator)
    j = bisect_left(cuts, y)
    assert j == len(cuts) or cuts[j] != y
    return j


def build_masks(cases, left, right):
    """Compatibility of each left interval with each right interval."""
    if not cases:
        return None
    mask = [(1 << len(right)) - 1] * len(left)
    for limit, s, t in cases:
        values = [evaluate(t, x) for x in right]
        for i, x in enumerate(left):
            target = limit - evaluate(s, x)
            mask[i] &= sum(1 << j for j, y in enumerate(values) if y <= target)
    return mask


def component_labels(count, arcs, labels, branch):
    group = components(count, arcs)
    cycles, branching, seen = set(), set(), set()
    for i, j in arcs:
        if group[i] == group[j]:
            cycles.add(group[i])
            if i in seen:
                branching.add(group[i])
            seen.add(i)
    good = branching if branch else cycles
    keep = set()
    retained = 0
    for label, (i, j) in zip(labels, arcs):
        if group[i] in good and group[i] == group[j]:
            keep.add(label)
            retained += 1
    return keep, (count, len(arcs), len(cycles), len(branching), retained, len(keep))


def level(old, p, q, cap, arms, branch, budget):
    maximum = cap // p if arms == p + 1 else cap
    lo, hi = Fraction(1, maximum + 1), Fraction(maximum + 1, maximum + 2)

    @lru_cache(maxsize=16384)
    def by_row(row, a):
        return filter_tests(row, a, p, q, cap, lo, hi)

    row_ids, candidates = {}, []
    for old_rows, a in old:
        for rows in lifts(old_rows, p, q, arms):
            facts = tuple(by_row(row, a) for row in rows)
            if None in facts:
                continue
            i = row_ids.setdefault(rows, len(row_ids))
            target = advance(rows, a, p, q)
            j = row_ids.setdefault(target, len(row_ids))
            candidates.append((i, j, a, rows))
            if len(candidates) > budget:
                raise RuntimeError(f"row arc budget {budget} reached, no conclusion")
    count = len(row_ids)
    row_ids.clear()
    group = components(count, [(i, j) for i, j, _, _ in candidates])
    left, right = [set() for _ in range(count)], [set() for _ in range(count)]
    incoming, outgoing = [{} for _ in range(count)], [{} for _ in range(count)]
    edges = []
    for i, j, a, rows in candidates:
        if group[i] != group[j]:
            continue
        incoming[j][a] = i
        outgoing[i][a] = j
        cases = []
        for row in rows:
            tests_here, x, y = by_row(row, a)
            left[i].update(x)
            right[j].update(y)
            cases.extend(tests_here)
        edges.append((i, j, a, rows, cases))
    candidates.clear()
    by_row.cache_clear()
    propagate(left, incoming, lo, hi, budget)
    propagate(right, outgoing, lo, hi, budget)
    incoming.clear()
    outgoing.clear()
    for i in range(count):
        left[i] = partition(left[i], lo, hi)
        right[i] = partition(right[i], lo, hi)
    vertices, arcs, labels = {}, [], []
    for i, j, a, rows, cases in edges:
        xs, ys = left[i][1], right[j][1]
        dest = [translated_index(x, a, left[j][0]) for x in xs]
        src = [translated_index(y, a, right[i][0]) for y in ys]
        mask = build_masks(cases, xs, ys)
        label = (rows, a)
        for l, dl in enumerate(dest):
            for r, sr in enumerate(src):
                if mask is not None and not (mask[l] >> r) & 1:
                    continue
                u = vertices.setdefault((i, l, sr), len(vertices))
                v = vertices.setdefault((j, dl, r), len(vertices))
                arcs.append((u, v))
                labels.append(label)
                if len(arcs) > budget:
                    raise RuntimeError(f"edge budget {budget} reached, no conclusion")
    count = len(vertices)
    vertices.clear()
    edges.clear()
    left.clear()
    right.clear()
    return component_labels(count, arcs, labels, branch)


def run(p, cap, max_depth, arms=3, branch=False, budget=150000):
    assert p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    assert cap >= 1 and max_depth >= 1 and 1 <= arms <= p + 1
    largest = cap // p if arms == p + 1 else cap
    states = {((), a) for a in range(1, largest + 1)}
    for depth in range(1, max_depth + 1):
        states, summary = level(states, p, p**depth, cap, arms, branch, budget)
        yield depth, summary
        if not states:
            break


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("cap", type=int)
    parser.add_argument("max_depth", type=int)
    parser.add_argument("--arms", type=int, default=3)
    parser.add_argument("--branch", action="store_true")
    parser.add_argument("--budget", type=int, default=150000)
    args = parser.parse_args()
    print("depth vertices edges cyclic_components branching_components retained_edges labels")
    try:
        for depth, summary in run(**vars(args)):
            print(depth, *summary, flush=True)
    except RuntimeError as exc:
        raise SystemExit(str(exc)) from exc

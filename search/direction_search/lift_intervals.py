"""Lift only the accepted interval components of the preceding graph.

Example:
    python -B search/direction_search/lift_intervals.py 2 11 12

The graph stores old tail intervals and splits them only at new jumps.
"""

import argparse
from array import array
from fractions import Fraction
from functools import lru_cache
from math import comb, isqrt

from arms import advance, columns, components, lifts
from thresholds import build_masks, integer_range, thresholds, translated_index


def restrict(left, right, tests):
    cases, x, y = [], set(), set()
    for limit, s, t in tests:
        u, v = integer_range(s, *left), integer_range(t, *right)
        if u[0] + v[0] > limit:
            return None
        if u[1] + v[1] > limit:
            x.update(thresholds(s, u, v, limit))
            y.update(thresholds(t, v, u, limit))
            cases.append((limit, s, t))
    return cases, x, y


def code(rows, p, q, first):
    if q == p:
        return first[rows]
    n = 0
    for x, y in rows:
        n = n * p + (y if x == 1 else x) // (q // p)
    return n


def preliminary_components(count, source, target):
    """Kosaraju with compact linked adjacency for the temporary lift."""
    def links(ends):
        head = array('i', [-1]) * count
        tail = array('i')
        for k, i in enumerate(ends):
            tail.append(head[i])
            head[i] = k
        return head, tail

    head, tail = links(source)
    seen = bytearray(count)
    finished = array('i')
    stack = array('i')
    for i in range(count):
        if seen[i]:
            continue
        stack.append(i)
        while stack:
            v = stack.pop()
            if v < 0:
                finished.append(~v)
            elif not seen[v]:
                seen[v] = 1
                stack.append(~v)
                k = head[v]
                while k >= 0:
                    if not seen[target[k]]:
                        stack.append(target[k])
                    k = tail[k]
    head, tail = links(target)
    groups = array('i', [-1]) * count
    for i in reversed(finished):
        if groups[i] >= 0:
            continue
        stack.append(i)
        groups[i] = i
        while stack:
            k = head[stack.pop()]
            while k >= 0:
                v = source[k]
                if groups[v] < 0:
                    stack.append(v)
                    groups[v] = i
                k = tail[k]
    return groups


def intervals(edges, base, reverse, budget):
    """Partition the old left or right interval by new comparisons."""
    parts, links = {}, {}
    for i, j, a, (cases, x, y) in edges:
        if reverse:
            i, j, x = j, i, y
        if x:
            parts.setdefault(i, set()).update(x)
        links.setdefault(j, []).append((a, i))
    stack = [(i, x) for i, values in parts.items() for x in values]
    total = len(stack)
    while stack:
        i, x = stack.pop()
        a, r = divmod(x.denominator, x.numerator)
        if not r:
            continue
        nxt = Fraction(r, x.numerator)
        for b, j in links.get(i, ()):
            if a != b:
                continue
            lo, hi = base(j, reverse)
            if lo < nxt < hi and nxt not in parts.get(j, ()):
                parts.setdefault(j, set()).add(nxt)
                stack.append((j, nxt))
                total += 1
                if total > budget:
                    raise RuntimeError(f"threshold budget {budget} reached, no conclusion")
    return {i: tuple(sorted(s)) for i, s in parts.items()}


def trim(vertices, arcs, labels, branch):
    group = components(len(vertices), arcs)
    cycles, branching, seen = set(), set(), set()
    for i, j in arcs:
        if group[i] == group[j]:
            cycles.add(group[i])
            if i in seen:
                branching.add(group[i])
            seen.add(i)
    good = branching if branch else cycles
    ids, result = {}, []
    for (i, j), a in zip(arcs, labels):
        if group[i] in good and group[i] == group[j]:
            u = ids.setdefault(i, len(ids))
            v = ids.setdefault(j, len(ids))
            result.append((u, v, a))
    number = len(vertices), len(arcs), len(cycles), len(branching), len(result)
    return [vertices[i] for i in ids], result, number


def level(old, p, q, cap, arms, branch, budget):
    vertices, graph = old
    factor = comb(p + 1, arms) if q == p else p**arms
    first = {}
    if q == p:
        first = {rows: j for j, rows in enumerate(lifts((), p, q, arms))}

    @lru_cache(maxsize=8192)
    def choices(rows):
        return tuple(lifts(rows, p, q, arms))

    @lru_cache(maxsize=8192)
    def local(row, a):
        result = []
        if not row[0]:
            side = q, 0, 0, 0
            result.append((cap - a * q, side, side))
        for s, t, u, c in columns(row, a, cap, q):
            result.append((cap, (q, s, t, -c), (q, u, t, c)))
        return tuple(result)

    @lru_cache(maxsize=8192)
    def lifted(rows, a):
        result = []
        for current in choices(rows):
            following = advance(current, a, p, q)
            facts = tuple(f for row in current for f in local(row, a))
            result.append((code(following, p, q, first), facts))
        return result

    @lru_cache(maxsize=8192)
    def active(left, right, facts):
        return restrict(left, right, facts)

    def base(i, reverse):
        return vertices[i // factor][1 + int(reverse)]

    def rows(i):
        return choices(vertices[i // factor][0])[i % factor]

    src_ids, dst_ids, symbols = array('i'), array('i'), array('i')
    if len(vertices) * factor > 12 * budget:
        raise RuntimeError(f"vertex budget {12 * budget} reached, no conclusion")
    for i, j, a in graph:
        source, left, _ = vertices[i]
        right = vertices[j][2]
        for c, (d, facts) in enumerate(lifted(source, a)):
            constraints = active(left, right, facts)
            if constraints is None:
                continue
            src_ids.append(i * factor + c)
            dst_ids.append(j * factor + d)
            symbols.append(a)
            if len(src_ids) > 12 * budget:
                raise RuntimeError(f"arc budget {12 * budget} reached, no conclusion")
    group = preliminary_components(len(vertices) * factor, src_ids, dst_ids)
    edges = []
    for i, j, a in zip(src_ids, dst_ids, symbols):
        if group[i] != group[j]:
            continue
        facts = tuple(f for row in rows(i) for f in local(row, a))
        constraints = active(base(i, False), base(j, True), facts)
        assert constraints is not None
        edges.append((i, j, a, constraints))
        if len(edges) > budget:
            raise RuntimeError(f"cyclic arc budget {budget} reached, no conclusion")
    del src_ids, dst_ids, symbols, group
    active.cache_clear()
    lifted.cache_clear()
    local.cache_clear()
    choices.cache_clear()
    left_cuts = intervals(edges, base, False, budget)
    right_cuts = intervals(edges, base, True, budget)

    @lru_cache(maxsize=8192)
    def divide(interval, cuts):
        points = (interval[0],) + cuts + (interval[1],)
        regions = tuple(zip(points, points[1:]))
        values = tuple(Fraction(a.numerator + b.numerator, a.denominator + b.denominator)
                       for a, b in regions)
        return regions, values

    ids, nodes, arcs, labels = {}, [], [], []

    def vertex(i, l, r):
        key = i, l, r
        if key not in ids:
            ids[key] = len(nodes)
            nodes.append((rows(i), divide(base(i, False), left_cuts.get(i, ()))[0][l],
                          divide(base(i, True), right_cuts.get(i, ()))[0][r]))
        return ids[key]

    for i, j, a, (cases, _, _) in edges:
        xs = divide(base(i, False), left_cuts.get(i, ()))[1]
        ys = divide(base(j, True), right_cuts.get(j, ()))[1]
        dest = [translated_index(x, a, left_cuts.get(j, ())) for x in xs]
        src = [translated_index(y, a, right_cuts.get(i, ())) for y in ys]
        mask = build_masks(cases, xs, ys)
        for l, dl in enumerate(dest):
            for r, sr in enumerate(src):
                if mask is not None and not (mask[l] >> r) & 1:
                    continue
                arcs.append((vertex(i, l, sr), vertex(j, dl, r)))
                labels.append(a)
                if len(arcs) > budget:
                    raise RuntimeError(f"edge budget {budget} reached, no conclusion")
    ids.clear()
    edges.clear()
    left_cuts.clear()
    right_cuts.clear()
    choices.cache_clear()
    divide.cache_clear()
    return trim(nodes, arcs, labels, branch)


def initial(p, cap, arms):
    maximum = cap // p if arms == p + 1 else cap
    interval = Fraction(1, maximum + 1), Fraction(maximum + 1, maximum + 2)
    return [((), interval, interval)], [(0, 0, a) for a in range(1, maximum + 1)]


def run(p, cap, max_depth, arms=3, branch=False, budget=180000):
    assert p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    assert cap >= 1 and max_depth >= 1 and 1 <= arms <= p + 1
    graph = initial(p, cap, arms)
    for depth in range(1, max_depth + 1):
        vertices, edges, summary = level(graph, p, p**depth, cap, arms, branch, budget)
        graph = vertices, edges
        yield depth, summary
        if not edges:
            break


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p", type=int)
    parser.add_argument("cap", type=int)
    parser.add_argument("max_depth", type=int)
    parser.add_argument("--arms", type=int, default=3)
    parser.add_argument("--branch", action="store_true")
    parser.add_argument("--budget", type=int, default=180000)
    args = parser.parse_args()
    print("depth vertices edges cyclic_components branching_components retained_edges")
    try:
        for depth, summary in run(**vars(args)):
            print(depth, *summary, flush=True)
    except RuntimeError as exc:
        raise SystemExit(str(exc)) from exc

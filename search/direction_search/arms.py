"""Exact small graphs for the three-arm and single-arm cap tests.

Python 3.10+ standard library. Example:
    python -B search/direction_search/arms.py 2 5 8
    python -B search/direction_search/arms.py 2 5 8 --arms 1 --branch

One state is an edge of the digit overlap graph. Only edges in cyclic
components (branching components with --branch) are lifted. Exceeding the
edge budget is reported separately and never counts as an exclusion.
"""

import argparse
from collections import defaultdict
from functools import lru_cache
from itertools import combinations, product
from math import gcd, isqrt


def stop_word(word, q):
    """Stop at the first convergent denominator >= q."""
    if q <= 1:
        return ()
    v, old = 1, 0
    for j, a in enumerate(word, 1):
        v, old = a * v + old, v
        if v >= q:
            return word[:j]
    return None


def refinements(vertex, q, neighbors, side):
    """Read enough old edges to expose the next stopped prefix."""
    stack = [(vertex, ())]
    results = set()
    while stack:
        node, prefix = stack.pop()
        word = stop_word(prefix + node[side], q)
        if word is not None:
            results.add(word)
        else:
            for a, v in neighbors[node]:
                stack.append((v, prefix + (a,)))
    return results


def sample(word):
    """A rational strictly inside the open cylinder [0;word,...]."""
    v, u = 1, 2
    for a in reversed(word):
        v, u = u, a * u + v
    return v, u


def order(row, p):
    x, y = row
    return y % p if x == 1 else p


def advance(rows, a, p, q):
    result = []
    for x, y in rows:
        u, v = (a * x + y) % q, x
        if u % p:
            result.append((1, v * pow(u, -1, q) % q))
        else:
            result.append((u * pow(v, -1, q) % q, 1))
    return tuple(sorted(result, key=lambda row: order(row, p)))


def lifts(rows, p, q, arms):
    if q == p:
        population = [(1, i) for i in range(p)] + [(0, 1)]
        yield from combinations(population, arms)
        return
    choices = []
    for x, y in rows:
        step = q // p
        if x == 1:
            choices.append([(1, y + i * step) for i in range(p)])
        else:
            choices.append([(x + i * step, 1) for i in range(p)])
    yield from product(*choices)


def reduced_basis(row, q):
    """Lagrange reduction of the index-q lattice of row."""
    x, y = row
    if x == 1:
        v, w = (q, 0), (-y, 1)
    else:
        v, w = (0, q), (1, -x)

    def square(b):
        return b[0] ** 2 + b[1] ** 2

    while True:
        if square(w) < square(v):
            v, w = w, v
        norm = square(v)
        dot = v[0] * w[0] + v[1] * w[1]
        if abs(2 * dot) <= norm:
            return v, w
        coefficient = (2 * dot + norm) // (2 * norm)
        w = w[0] - coefficient * v[0], w[1] - coefficient * v[1]


def columns(row, a, cap, q):
    """All relevant nonconvergent columns before a sign crossing."""
    bound = isqrt(((cap + 2) * q - 1) // (cap + 1))
    t_bound = min(bound, q // (cap + 1) + 1)
    v, w = reduced_basis(row, q)
    # Cramer's rule for 1 <= t <= t_bound, 1 <= s < a*t.
    i_max = t_bound * (a * abs(w[1]) + abs(w[0])) // q
    j_max = t_bound * (a * abs(v[1]) + abs(v[0])) // q
    for i in range(-i_max, i_max + 1):
        for j in range(-j_max, j_max + 1):
            s, t = i * v[0] + j * w[0], i * v[1] + j * w[1]
            if not 1 <= t <= t_bound or not 1 <= s < a * t:
                continue
            u = a * t - s
            height = max(t, min(s, u))
            if height > bound or height * (cap + 1) >= 2 * q:
                continue
            if s * u * (cap + 1) >= a * q or gcd(s, t) != 1:
                continue
            assert (row[0] * s + row[1] * t) % q == 0
            yield s, t, u, -pow(s, -1, t)


def accepts(a, left, right, q, cap, e1, tests):
    l, d = left
    h, k = right
    if e1 and q * a + q * h // k + q * l // d > cap:
        return False
    for s, t, u, c in tests:
        first = (q * k // (u * k + t * h) - q * c) // t
        second = (q * d // (s * d + t * l) + q * c) // t
        if first + second > cap:
            return False
    return True


def components(count, arcs):
    """Kosaraju, returning one component number per vertex."""
    out = [[] for _ in range(count)]
    back = [[] for _ in range(count)]
    for i, j in arcs:
        out[i].append(j)
        back[j].append(i)
    seen = bytearray(count)
    finished = []
    for i in range(count):
        if seen[i]:
            continue
        queue = [i]
        while queue:
            v = queue.pop()
            if v < 0:
                finished.append(~v)
            elif not seen[v]:
                seen[v] = 1
                queue.append(~v)
                queue.extend(out[v])
    group = [-1] * count
    for i in reversed(finished):
        if group[i] >= 0:
            continue
        queue = [i]
        group[i] = i
        while queue:
            for v in back[queue.pop()]:
                if group[v] < 0:
                    group[v] = i
                    queue.append(v)
    return group


def level(old, p, q, cap, arms, branch, edge_budget):
    previous = q // p
    incoming, outgoing = defaultdict(list), defaultdict(list)
    def endpoints(left, a, right, rows):
        source = (left, stop_word((a,) + right, previous), rows)
        target = (stop_word((a,) + left, previous), right, advance(rows, a, p, previous))
        return source, target

    for state in old:
        source, target = endpoints(*state)
        incoming[target].append((state[1], source))
        outgoing[source].append((state[1], target))

    @lru_cache(maxsize=4096)
    def extend(vertex, a, side):
        return tuple((w, stop_word((a,) + w, q), sample(w))
                     for w in refinements(vertex, q, (incoming, outgoing)[side], side))

    @lru_cache(maxsize=8192)
    def label_tests(rows, a):
        return (advance(rows, a, p, q),
                any(u == 0 for u, _ in rows),
                tuple(test for row in rows for test in columns(row, a, cap, q)))

    vertices, arcs, states = {}, [], []
    for old_left, a, old_right, old_rows in old:
        source, target = endpoints(old_left, a, old_right, old_rows)
        left_list, right_list = extend(source, a, 0), extend(target, a, 1)
        for rows in lifts(old_rows, p, q, arms):
            next_rows, e1, tests = label_tests(rows, a)
            if e1 and q * a > cap:
                continue
            for left, following, left_x in left_list:
                for right, preceding, right_x in right_list:
                    if not accepts(a, left_x, right_x, q, cap, e1, tests):
                        continue
                    if len(arcs) >= edge_budget:
                        raise RuntimeError(f"budget {edge_budget} reached, no conclusion")
                    x = vertices.setdefault((left, preceding, rows), len(vertices))
                    y = vertices.setdefault((following, right, next_rows), len(vertices))
                    arcs.append((x, y))
                    states.append((left, a, right, rows))
    count = len(vertices)
    incoming.clear()
    outgoing.clear()
    extend.cache_clear()
    label_tests.cache_clear()
    vertices.clear()
    group = components(count, arcs)
    cycles = set()
    branches = set()
    seen = set()
    internal = []
    for k, (i, j) in enumerate(arcs):
        if group[i] == group[j]:
            internal.append(k)
            cycles.add(group[i])
            if i in seen:
                branches.add(group[i])
            seen.add(i)
    target = branches if branch else cycles
    keep = [states[k] for k in internal if group[arcs[k][0]] in target]
    return keep, (count, len(arcs), len(cycles), len(branches), len(keep))


def run(p, cap, max_depth, arms=3, branch=False, edge_budget=100000):
    assert p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))
    assert cap >= 1 and max_depth >= 1 and 1 <= arms <= p + 1
    largest = cap // p if arms == p + 1 else cap
    alphabet = tuple(range(1, largest + 1))
    states = [((), a, (), ()) for a in alphabet]
    for depth in range(1, max_depth + 1):
        states, summary = level(states, p, p**depth, cap, arms, branch, edge_budget)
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
    parser.add_argument("--edge-budget", type=int, default=100000)
    args = parser.parse_args()
    print("depth vertices edges cyclic_components branching_components retained_edges")
    try:
        for depth, summary in run(**vars(args)):
            print(depth, *summary, flush=True)
    except RuntimeError as exc:
        raise SystemExit(str(exc)) from exc

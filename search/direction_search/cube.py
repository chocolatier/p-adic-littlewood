"""Enumerate the two-generator residue graphs in DIRECTION-SEARCH §28.

Only a finite necessary test is applied here. A graph surviving it need
not support an infinite trajectory with the required Diophantine bounds.
"""

from collections import Counter
from itertools import product


PERMS = ((0, 1, 2), (1, 2, 0), (2, 0, 1), (0, 2, 1), (2, 1, 0), (1, 0, 2))
PAIRS = ((0, 1), (1, 1), (1, 2), (3, 4), (1, 3))


def compose(g, h):
    return PERMS.index(tuple(PERMS[g][j] for j in PERMS[h]))


def reach(v, edges):
    vertices = {v}
    queue = [v]
    while queue:
        x = queue.pop()
        for y in edges(x):
            if y not in vertices:
                vertices.add(y)
                queue.append(y)
    return vertices


def phase_data(pair):
    edges = [tuple(compose(i, j) for j in pair) for i in range(6)]
    return edges, reach(0, lambda v: edges[v])


def actions(mask):
    """All partially defined signed permutations on the chosen box."""
    points = [tuple(((i >> k) & 1) * (1 if mask >> k & 1 else 2)
                    for k in range(3)) for i in range(8)]
    index = {x: i for i, x in enumerate(points)}
    options = []
    for g, perm in enumerate(PERMS):
        sign = 1 if g < 3 else -1
        maps = []
        for c in product(range(4), repeat=3):
            f = []
            for x in points:
                y = tuple((sign*x[perm[k]] + c[k]) % 4 for k in range(3))
                f.append(index.get(y, -1))
            maps.append(f)
        options.append(maps)
    return options


def models():
    for mask in range(1, 8):
        opts = actions(mask)
        for g, h in PAIRS:
            phase, group = phase_data((g, h))
            for a, b in product(opts[g], opts[h]):
                # Some vertex must have both exits in the component.
                branches = [i for i in range(8) if a[i] >= 0 and b[i] >= 0]
                if not branches:
                    continue
                graph = list(zip(a, b))
                done = set()
                for v in branches:
                    if v in done:
                        continue
                    forward = reach(v, lambda i: (j for j in graph[i] if j >= 0))
                    backward = reach(v, lambda i: (j for j in forward if i in graph[j]))
                    done.update(backward)
                    varying = 0
                    for i in backward:
                        varying |= i ^ v
                    if varying & mask != mask:
                        continue
                    edges = {i: [(letter, j) for letter, j in enumerate(graph[i])
                                 if j in backward] for i in backward}
                    split = [i for i, row in edges.items() if len(row) == 2]
                    if not split:
                        continue
                    def neighbors(z):
                        i, k = z
                        return ((j, phase[k][letter]) for letter, j in edges[i])
                    lifted = reach((v, 0), neighbors)
                    if len(lifted) != len(group) * len(backward):
                        continue
                    yield mask, g, h, edges, split, phase


def returns(edges, v, phase):
    words = []
    for letter, j in edges[v]:
        w = str(letter)
        k = phase[0][letter]
        while j != v:
            ((letter, j),) = edges[j]
            w += str(letter)
            k = phase[k][letter]
        words.append((w, k))
    return tuple(words)


def partial_models():
    """Occupied edges in the three possible mixed components."""
    phase, group = phase_data((1, 3))
    for b in (-1, 0, 1):
        for mask in range(64):
            if mask & 2:
                continue
            edges = {i: [(a, (i + (1 if a == 0 else b)) % 3) for a in range(2)
                         if mask >> (2*i+a) & 1] for i in range(3)}
            def neighbors(z):
                i, k = z
                return ((j, phase[k][letter]) for letter, j in edges[i])
            used = [i for i in edges if edges[i]]
            if not used:
                continue
            if not all(len(reach((i, 0), neighbors)) == len(group)*len(used)
                       for i in used):
                continue
            if any(j not in used for i in used for _, j in edges[i]):
                continue
            if mask == 61:
                continue
            v, = [i for i in used if len(edges[i]) == 2]
            yield b, mask, returns(edges, v, phase)


def main():
    counts = Counter()
    rules = Counter()
    residual = Counter()
    for mask, g, h, edges, split, phase in models():
        counts[mask, g, h, len(edges), len(split)] += 1
        assert mask == 7
        if len(split) == 1:
            rules[g, h, returns(edges, split[0], phase)] += 1
            continue
        assert (g, h) == (1, 3) and len(edges) == 3 and len(split) == 2
        first = next(i for i in edges if i not in split)
        states = [first]
        for _ in range(2):
            states.append(dict(edges[states[-1]])[0])
        assert len(set(states)) == 3 and dict(edges[states[-1]])[0] == first
        extra = tuple(states.index(dict(edges[v])[1]) for v in states[1:])
        residual[extra] += 1
    for k, n in sorted(counts.items()):
        print("component", k, n)
    for k, n in sorted(rules.items()):
        print("return", k, n)
    for k, n in sorted(residual.items()):
        print("remaining", k, n)
    for b, mask, words in partial_models():
        print("proper", b, mask, words)


if __name__ == "__main__":
    main()

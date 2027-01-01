"""Check the exact rational-space support bounds in MasksAudit.md.

Run python -B lifting/masks_audit_dp.py from the project root.
No saved state, floating-point linear algebra or external package is used.
"""
from collections import Counter
from fractions import Fraction
from math import log
from masks_audit_space import (
    equal_up_to_sign, fallback, initial, labels, layers, name, primitive,
    project_back, star,
)


def directions(ell):
    """Possible singleton lines at the finest endpoint in child coordinates."""
    if not ell:
        return {(2, z) for z in range(-3, 5)}
    # G_j/G_0 respectively 1, 641/386 and 641/292.
    h = 386 * 292
    g = (h, 641 * 292, 641 * 386)
    coeff = ((50, 125, -8, -20), (24, 67, -14, -23), (-5, -37, -11, -23))

    def f(j, t):
        return coeff[j][(t-1) % 4] * (-1 if (t-1) % 8 >= 4 else 1)

    def z(q):
        return sum(4**s * g[j] * f(j, t // 2**s)
                   for t in range(q+1, q+5) for s in range(ell)
                   if t % 2**s == 0 for j in (max(0, 3-ell+s),))

    return {primitive((8*z(q), -641*h)) for q in range(2**(ell+2))}


LINES = [directions(ell) for ell in range(4)]


def plane_charge(rows, lines):
    """How many active entries must fail the finite one-term test?"""
    assert len(rows) == 2
    counts = Counter()
    needed = 0
    for i in range(8):
        x, y = rows[0][2*i:2*i+2]
        a, b = rows[1][2*i:2*i+2]
        if not (x or y or a or b):
            continue
        # A nonzero form determines one projective parameter. Count it once
        # per leaf even if two admissible directions give the same form.
        possible = {primitive((x*v - y*u, a*v - b*u)) for u, v in lines}
        if (0, 0) in possible:
            continue
        needed += 1
        counts.update(possible)
    return needed - max(counts.values(), default=0)


def cone_charge(bits, rows):
    """Universal real and 2-adic estimates, including any coarser endpoint."""
    if not any(bits):
        return 0
    sums = project_back(rows)
    single = [i for i in range(4) if bits[i] + bits[i+4] == 1]
    double = [i for i in range(4) if bits[i] + bits[i+4] == 2
              and any(x[2*i] or x[2*i+1] for x in sums)]
    if not single:
        return 0 if double else 2
    return int(all(any(equal_up_to_sign(sums, i, j, s)
                       for j in single for s in (-1, 1)) for i in double))


def charges(bits, rows):
    universal = cone_charge(bits, rows)
    if len(rows) != 2:
        return universal, universal
    fine = min(plane_charge(rows, lines) for lines in LINES)
    return universal, max(fine, universal)


def moves(space):
    return sorted({(*children, charges(bits, rows)) for bits, rows, children in layers(space)})


class Graph:
    def __init__(self):
        self.ids = {}
        self.spaces = []
        self.moves = []
        self.base = {name(a): self.index(a) for a in initial()}
        self.root = self.base['0AA']
        self.active = [i for label, i in self.base.items() if label[0] == '1']
        # Close the initial set under the fallback description.
        self.extend()
        self.special = len(self.spaces)
        cd = self.base['1CD']
        self.spaces.append(self.spaces[cd])
        # An abstract 1CD* has the ordinary transitions except two.
        self.moves.append([(a, b, p) for a, b, p in self.moves[cd]
                           if sorted((name(a), name(b))) not in
                           (['1AC', '1CC'], ['1AC', '1CD'])])
        self.resolve()

    def index(self, a):
        if a not in self.ids:
            self.ids[a] = len(self.spaces)
            self.spaces.append(a)
        return self.ids[a]

    def extend(self):
        while len(self.moves) < len(self.spaces):
            space = self.spaces[len(self.moves)]
            row = moves(space)
            assert row
            self.moves.append(row)
            for a, b, _ in row:
                self.index(fallback(a))
                self.index(fallback(b))

    def child(self, a):
        if a in self.ids:
            return self.ids[a]
        if star(a):
            return self.special
        return self.ids[fallback(a)]

    def resolve(self):
        self.extend()
        self.rows = [sorted({(*sorted((self.child(a), self.child(b))), p)
                             for a, b, p in row}) for row in self.moves]
        self.first = [(i, j, p) for i, j, p in self.rows[self.root]
                      if i != self.root or j != self.root]
        self.parents = [self.ids[fallback(a)] for a in self.spaces]
        assert all(self.parents[p] == p for p in self.parents)
        assert all(i != self.root and j != self.root for i, j, _ in self.first)
        print(f'{len(self.spaces):4d} states, {sum(map(len, self.rows)):5d} moves', flush=True)

    def table(self, depth, mode=0):
        """0 counts occupied leaves, 1 uses cones, 2 uses finest-level lines."""
        table = {2: [sum(labels(a)[3:]) for a in self.spaces]}
        for d in range(3, depth+1):
            t = table[d-1]
            if mode and d == 3:
                raw = [min(t[i] + t[j] + p[mode-1] for i, j, p in row)
                       for row in self.rows]
            else:
                raw = [min(t[i] + t[j] for i, j, _ in row) for row in self.rows]
            table[d] = [max(x, raw[k]) for x, k in zip(raw, self.parents)]
        return table

    def bounds(self, table, mode):
        first, early = [], []
        for q in range(13):
            t = table[q+2]
            first.append(min(t[i] + t[j] + (p[mode-1] if mode and q == 0 else 0)
                             for i, j, p in self.first))
            early.append(min(table[q+7][i] for i in self.active))
        return first, early

    def add(self, extra):
        new = [self.index(a) for a in sorted(extra)]
        self.resolve()
        return new

    def expand(self, states):
        return self.add({a for i in states for u, v, _ in self.moves[i]
                         for a in (u, v) if a not in self.ids})

    def refine(self):
        """State selection only. All omitted children still use valid relaxations."""
        table = self.table(64)
        t, w = table[63], table[64]
        low = min(t[i] + t[j] for i, j, _ in self.first)
        queue = [k for i, j, _ in self.first if t[i] + t[j] == low for k in (i, j)]
        early = min(t[i] for i in self.active)
        queue.extend(i for i in self.active if t[i] == early)
        seen, extra = set(), set()
        while queue:
            i = queue.pop()
            if i in seen:
                continue
            seen.add(i)
            if min(t[j] + t[k] for j, k, _ in self.rows[i]) < w[i]:
                queue.append(self.parents[i])
                continue
            for a, b, _ in self.moves[i]:
                j, k = self.child(a), self.child(b)
                if t[j] + t[k] == w[i]:
                    queue.extend((j, k))
                    extra.update(u for u in (a, b) if u not in self.ids)
        self.add(extra)


def verify():
    assert [len(x) for x in LINES] == [8, 8, 16, 32]
    g = Graph()
    for _ in range(7):
        g.refine()
    top = g.expand([g.root])
    top = g.expand(top + [g.base['0AB'], g.base['0BB']])
    g.expand(top)
    assert len(g.spaces) == 1145 and sum(map(len, g.rows)) == 8512
    t = g.table(64)
    v, w = t[63], t[64]
    assert v[g.root] == 0
    assert all(a > 0 for i, a in enumerate(v) if i != g.root)
    assert all(5000*b >= 8109*a for a, b in zip(v, w))
    ratio = min(Fraction(b, a) for a, b in zip(v, w) if a)
    alpha = log(2) / log(8109/5000)
    print(f'minimum F64/F63 = {ratio} >= 8109/5000')
    print(f'alpha ~ {alpha:.11f}, beta ~ {1/(1 + alpha):.11f}')
    print('q = 0 through 12')
    for mode, title in enumerate(('occupied', 'cone', 'finest')):
        table = g.table(19, mode)
        first, early = g.bounds(table, mode)
        print(title, 'first', first)
        print(title, 'early', early)
        assert all(u <= v for u, v in zip(first, early))
        if mode:
            stars = [i for i, a in enumerate(g.spaces)
                     if name(a) in ('0DD', '1DD') and len(a) == 2
                     and all(any(equal_up_to_sign(a, j, 0, s) for s in (-1, 1))
                             for j in (1, 2, 3))]
            assert {name(g.spaces[i]) for i in stars} == {'0DD', '1DD'}
            print(title, 'DD* lower bounds', [min(table[d][i] for i in stars) for d in (3, 4)])
            assert all(table[3][i] >= 7 and table[4][i] >= (10 if mode == 2 else 9) for i in stars)
            assert all(x <= y for x, y in zip(table[3], table[4]))
            assert first[0] <= first[1]
        if mode == 2:
            assert first == [10, 11, 18, 26, 39, 64, 108, 177, 282, 462, 744, 1194, 1933]
            assert early == [15, 24, 40, 68, 109, 176, 288, 456, 738, 1200, 1964, 3200, 5176]


if __name__ == '__main__':
    verify()

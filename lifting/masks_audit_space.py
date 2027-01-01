"""Rational subspaces for the dyadic mask recurrence in MasksAudit.md.

Each tuple of basis rows spans a possible image over the rationals.
Columns 2i and 2i+1 encode a residue vector in its current coordinates.
Only integer operations are used, including the rank and inclusion tests.
"""
from functools import lru_cache
from itertools import product
from math import gcd


def primitive(row):
    """Canonical representative of a linear form up to nonzero scale."""
    g = gcd(*row)
    if not g:
        return row
    if next(v for v in row if v) < 0:
        g = -g
    return tuple(v // g for v in row) if g != 1 else row


def eliminate(x, p, y):
    if not x[p]:
        return x
    return primitive(tuple(y[p] * u - x[p] * v for u, v in zip(x, y)))


def reduce_rows(rows):
    """Full Gaussian elimination with primitive pivot rows."""
    basis = []
    for row in rows:
        for j, v in basis:
            row = eliminate(row, j, v)
        if not any(row):
            continue
        p = next(i for i, t in enumerate(row) if t)
        row = primitive(row)
        basis = [(j, eliminate(v, p, row)) for j, v in basis] + [(p, row)]
    return tuple(v for j, v in sorted(basis))


def zeros(space, indices):
    """Intersect an image with the kernels of the indicated coordinates."""
    for j in indices:
        y = next((x for x in space if x[j]), None)
        if y is not None:
            space = tuple(eliminate(x, j, y) for x in space if x is not y)
    return space


def restrict(space, vector):
    """Impose a two-coordinate linear equation on four pairs."""
    enlarged = tuple(x + vector(x) for x in space)
    return tuple(x[:8] for x in zeros(enlarged, (8, 9)))


def total(x):
    return sum(x[0::2]), sum(x[1::2])


def pair_sum(x, j):
    return x[2*j] + x[2*j+4], x[2*j+1] + x[2*j+5]


@lru_cache(None)
def labels(space):
    grand = tuple(int(any(x[2*i] or x[2*i+1] for x in space)) for i in range(4))
    child = tuple(int(any(any(pair_sum(x, j)) for x in space)) for j in range(2))
    root = int(any(any(total(x)) for x in space))
    return (root,) + child + grand


def name(space):
    r, c0, c1, *g = labels(space)
    sides = [('ACD' if c else 'A?B')[sum(g[j::2])] for j, c in enumerate((c0, c1))]
    assert '?' not in sides
    return str(r) + ''.join(sorted(sides))


def rotate(space, k):
    return tuple(x[2*k:] + x[:2*k] for x in space)


@lru_cache(None)
def canonical(space):
    return min(reduce_rows(rotate(space, k)) for k in range(4))


@lru_cache(None)
def coarse(bits):
    """The largest rational space preserving the seven prescribed zeros."""
    root, c0, c1, *g = bits
    space = tuple(tuple(int(i == j) for i in range(8)) for j in range(8))
    for i, active in enumerate(g):
        if not active:
            space = zeros(space, (2*i, 2*i+1))
    for j, active in enumerate((c0, c1)):
        if not active:
            space = restrict(space, lambda x: pair_sum(x, j))
    if not root:
        space = restrict(space, total)
    return reduce_rows(space)


def initial():
    spaces = {canonical(coarse(bits)) for bits in product(range(2), repeat=7)
              if labels(coarse(bits)) == bits}
    assert len(spaces) == len({name(s) for s in spaces}) == 13
    return sorted(spaces)


def equal_up_to_sign(space, i, j, sign):
    return all(x[2*i+k] == sign*x[2*j+k] for x in space for k in (0, 1))


@lru_cache(None)
def fallback(space):
    """Forget all extra information except equalities up to sign."""
    larger = coarse(labels(space))
    if len(space) != len(larger):
        for i in range(4):
            for j in range(i):
                for s in (1, -1):
                    if equal_up_to_sign(space, i, j, s):
                        larger = restrict(larger, lambda x:
                            (x[2*i] - s*x[2*j], x[2*i+1] - s*x[2*j+1]))
    assert labels(larger) == labels(space)
    assert len(reduce_rows(larger + space)) == len(larger)
    return canonical(larger)


def extend(space):
    """All third levels in child coordinates, multiplied by two throughout."""
    rows = []
    for x in space:
        v = tuple((1 + i % 2) * t for i, t in enumerate(x))
        rows.append(v + v)
    for i in range(4):
        t = [int(j == i) for j in range(4)]
        t += [-z for z in t]
        v = tuple(w for j in range(4) for w in (t[j], 2*t[j+1] - 5*t[j+2]))
        rows.append(v + tuple(-z for z in v))
    return tuple(rows)


def project_back(rows):
    """Recover the four pair sums at the preceding scale up to a factor."""
    return tuple(tuple((x[i] + x[i+8]) * (2 - i % 2) for i in range(8)) for x in rows)


def section(rows, parity):
    return tuple(tuple(x[2*i+j] for i in range(parity, 8, 2) for j in (0, 1))
                 for x in rows)


def layers(space):
    """Enumerate every possible occupancy mask and its rational image."""
    g = labels(space)[3:]
    full = extend(space)
    options = [((1, 0), (0, 1), (1, 1)) if b else ((0, 0), (1, 1)) for b in g]
    for pattern in product(*options):
        bits = tuple(p[j] for j in range(2) for p in pattern)
        restricted = zeros(full, (2*i+j for i, b in enumerate(bits) if not b
                                  for j in (0, 1)))
        if labels(project_back(restricted)) != labels(space):
            continue
        if any(b and not any(x[2*i] or x[2*i+1] for x in restricted)
               for i, b in enumerate(bits)):
            continue
        children = []
        for p in range(2):
            child = section(restricted, p)
            assert labels(child)[3:] == bits[p::2]
            children.append(canonical(child))
        yield bits, restricted, tuple(sorted(children))


@lru_cache(None)
def star(space):
    """Check the two forbidden C-side transitions of VectorMasks §2."""
    if len(space) != 2 or name(space) != '1CD':
        return False
    rows = rotate(space, labels(space)[3:].index(0))
    for i in (1, 3):
        for s in (-1, 1):
            forms = []
            for row in rows:
                m, n = row[4:6]
                u, v = row[2*i:2*i+2]
                if i == 1:
                    forms.append((2*u - 5*s*m, 2*v - s*(2*m - 5*n)))
                else:
                    forms.append((u - s*n, 4*v - s*25*m))
            (a, b), (c, d) = forms
            if a*d == b*c:
                return False
    return True

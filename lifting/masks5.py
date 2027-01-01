"""Exact occupancy calculations for SparseMasks.md.

Run python -B lifting/masks5.py from the project root.
All certificates use integer and rational arithmetic. The logarithms in
the last display are explanatory approximations, unused in the checks.
"""
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import log

# (parent active, number of active children). We forget orientations.
TYPES = {'A': (0, 0), 'B': (0, 2), 'C': (1, 1), 'D': (1, 2)}
NAME = {v: k for k, v in TYPES.items()}


def states():
    for active in (0, 1):
        for u, v in combinations_with_replacement(TYPES, 2):
            if (active, TYPES[u][0]+TYPES[v][0]) in NAME:
                yield str(active)+u+v


def kind(s):
    return NAME[int(s[0]), TYPES[s[1]][0]+TYPES[s[2]][0]]


def local(s, t):
    # Four pairs of great-grandchildren. If fewer than three pairs are
    # occupied, the only permitted pair types are A and D.
    pairs = s[1:]+t[1:]
    return pairs.count('A') <= 1 or set(pairs) <= {'A', 'D'}


STATES = tuple(states())
MOVES = {s: [(u, v) for u, v in product(STATES, repeat=2)
             if kind(u) == s[1] and kind(v) == s[2] and local(u, v)]
         for s in STATES}


def minimum(previous):
    return {s: min(previous[u]+previous[v] for u, v in choices)
            for s, choices in MOVES.items()}


def costs(limit):
    table = {2: {s: TYPES[s[1]][1]+TYPES[s[2]][1] for s in STATES}}
    for depth in range(3, limit+1):
        table[depth] = minimum(table[depth-1])
    return table


def active(row):
    return min(row[s] for s in STATES if s[0] == '1')


def first(row):
    # Root and first two levels inactive. At least 3 of the 4 pairs
    # at the next level are active, each with inactive parent.
    return row['0BB']+min(row['0AB'], row['0BB'])


def independent_check(table):
    # Separately enumerate ordered, uncompressed binary masks. A tuple
    # gives the active bits at one node, its two children and four
    # grandchildren. For every mask try all 256 bottom layers.
    def adds(parent, l, r):
        return (l+r == 2) or (parent == l+r)

    masks = {s for s in product((0, 1), repeat=7)
             if all(adds(s[i], s[2*i+1], s[2*i+2]) for i in range(3))}
    moves = {s: [] for s in masks}
    empty = (0,)*7
    for s in masks:
        for layer in product((0, 1), repeat=8):
            left = (s[1], s[3], s[4])+layer[:4]
            right = (s[2], s[5], s[6])+layer[4:]
            if left not in masks or right not in masks:
                continue
            pairs = [layer[2*j]+layer[2*j+1] for j in range(4)]
            if sum(d > 0 for d in pairs) < 3:
                if any(d and (d != 2 or not s[3+j]) for j, d in enumerate(pairs)):
                    continue
            moves[s].append((left, right))

    def label(s):
        u = NAME[s[1], s[3]+s[4]]
        v = NAME[s[2], s[5]+s[6]]
        return str(s[0])+''.join(sorted((u, v)))

    assert {label(s) for s in masks} == set(STATES)
    row = {s: sum(s[3:]) for s in masks}
    for d in range(2, max(table)+1):
        assert all(row[s] == table[d][label(s)] for s in masks)
        forced = min(row[l]+row[r] for l, r in moves[empty]
                     if l != empty or r != empty)
        assert forced == first(table[d])
        row = {s: min(row[l]+row[r] for l, r in moves[s]) for s in masks}
    print(f'Independent ordered check: {len(masks)} states, all 256 bottom layers,'
          f' depths 2 through {max(table)}.')


# Values in Z[lambda], coefficients in ascending order.
# lambda^3 = 2 lambda^2 - 2 lambda + 2.
ZERO = (0, 0, 0)
X = (1, 0, 0)
Y = (0, 1, 0)
Z = (1, -1, 1)   # lambda^3/2
W = (0, 0, 1)
WEIGHT = {
    '0AA': ZERO,
    '1AC': X,
    '0AB': Y, '1AD': Y,
    '0CC': Z, '0CD': Z, '1BC': Z, '1CC': Z, '1CD': Z,
    '0BB': W, '0DD': W, '1BD': W, '1DD': W,
}


def add(u, v):
    return tuple(a+b for a, b in zip(u, v))


def minus(u, v):
    return tuple(a-b for a, b in zip(u, v))


def times_lambda(v):
    a, b, c = v
    return 2*c, a-2*c, b+2*c


def check_eigenvector(base):
    lo, hi = Fraction(3, 2), Fraction(31, 20)

    def cubic(t):
        return t**3-2*t**2+2*t-2

    assert cubic(lo) < 0 < cubic(hi)
    for _ in range(56):
        mid = (lo+hi)/2
        if cubic(mid) < 0:
            lo = mid
        else:
            hi = mid

    def ge0(v):
        if v == ZERO:
            return True
        return sum(a*(lo if a >= 0 else hi)**j for j, a in enumerate(v)) > 0

    equalities = 0
    for s in STATES:
        w = WEIGHT[s]
        initial = (base[s], 0, 0)
        assert ge0(minus(initial, w))
        assert ge0(minus(add(w, w), initial))
        residuals = [minus(add(WEIGHT[u], WEIGHT[v]), times_lambda(w))
                     for u, v in MOVES[s]]
        assert all(map(ge0, residuals)) and ZERO in residuals
        equalities += residuals.count(ZERO)

    power5 = X
    for _ in range(5):
        power5 = times_lambda(power5)
    diff = minus(power5, add(add(Y, W), add(Y, W)))
    assert diff == (4, -2, 0) and ge0(diff)
    print(f'Exact eigenvector: {sum(map(len, MOVES.values()))} transition'
          f' comparisons, {equalities} equalities, all 13 minima attained.')
    return float((lo+hi)/2)


def main():
    assert len(STATES) == 13
    table = costs(40)
    independent_check(table)
    lam = check_eigenvector(table[2])
    print('Depth   '+' '.join(f'{s:>4}' for s in STATES))
    for d in range(2, 11):
        print(f'{d:5}   '+' '.join(f'{table[d][s]:4}' for s in STATES))
    print('q     first H_q   active A_(q+7)    J   max terms   exponent divisor')
    expected = [6, 8, 10, 16, 26, 40, 60, 92, 144]
    for q in range(9):
        threshold = first(table[q+2])
        earlier = active(table[q+7])
        j = 32*2**q
        assert threshold == expected[q] <= earlier
        assert j <= 8192
        print(f'{q} {threshold:13} {earlier:16} {j:5} {threshold-1:11} {2*j+1:18}')
    assert active(table[15]) == 320 and active(table[16]) == 496
    for h in range(9):
        assert first(table[4*h+2]) >= 6*4**h
        assert active(table[4*h+7]) >= 2*4**(h+1)
    print('At q=8: 144 first-activation leaves, 320 early leaves at'
          ' B=512*256, 496 at B=1024*256.')
    alpha = log(2)/log(lam)
    print(f'Approximate exponents: lambda={lam:.12f}, alpha={alpha:.12f},'
          f' beta={1/(1+alpha):.12f}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()

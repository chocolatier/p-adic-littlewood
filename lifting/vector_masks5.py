"""Exact checks for VectorMasks.md.

Run python -B lifting/vector_masks5.py from the project root.
The finite computations use only integers and rationals. Float values in
the final line are explanatory approximations, unused in all tests.
"""
from fractions import Fraction as F
from itertools import product
from math import log

import masks5 as base


SIGNS = (-1, 1)


def determinant_checks():
    a = F(5, 2)

    def maps(P, e, f, i, s, t, j):
        m, n = P
        x2 = (f*m-e*n)/a
        x3 = (x2-f*n)/a
        D = ((x2, x3+a*e*m), (x3, -e*m+a*f*m))[i]
        Q = tuple((x+s*y)/2 for x, y in zip(P, D))
        M = ((a*m, m/2-a*n), (2*n, a*a*m/2))[j]
        return Q, tuple(x-t*y for x, y in zip(Q, M))

    dets = []
    for args in product(SIGNS, SIGNS, (0, 1), SIGNS, SIGNS, (0, 1)):
        (q11, q21), (a11, a21) = maps((F(1), F(0)), *args)
        (q12, q22), (a12, a22) = maps((F(0), F(1)), *args)
        assert abs(q11) <= 1 and abs(q22) <= 1
        assert abs(q12) <= F(1, 3) and abs(q21) <= 2
        dets.append(a11*a22-a12*a21)
    assert max(dets) < 0
    print(f'All {len(dets)} determinants negative. Range [{min(dets)}, {max(dets)}].')

    def cancellation(P, i, e, f, j, t):
        # U_1^2 = U_3^2 = a^2 I. Estimate the two possible D entries
        # relative to the C vector P on the same side.
        def U(i, v):
            m, n = v
            return (a*m, m-a*n) if i == 0 else (n, a*a*m)
        first = U(i, P)
        second = U(1-i, first)
        Q = tuple((x+(e*y+f*z)/(a*a))/2 for x, y, z in zip(P, first, second))
        m, n = P
        M = ((a*m, m/2-a*n), (2*n, a*a*m/2))[j]
        return Q, tuple(x-t*y for x, y in zip(Q, M))

    dets = []
    for args in product((0, 1), SIGNS, SIGNS, (0, 1), SIGNS):
        (q11, q21), (a11, a21) = cancellation((F(1), F(0)), *args)
        (q12, q22), (a12, a22) = cancellation((F(0), F(1)), *args)
        assert abs(q11) <= 1 and abs(q22) <= 1
        assert abs(q12) <= F(1, 3) and abs(q21) <= 2
        dets.append(a11*a22-a12*a21)
    assert max(dets) < 0
    print(f'All {len(dets)} cancellation determinants negative.'
          f' Range [{min(dets)}, {max(dets)}].')


def independent_local_checks():
    # Assemble the original linear equations, omitting the determinant
    # formulas above. Full column rank modulo 37 implies full rational rank.
    p = 37
    half = pow(2, -1, p)

    def unit(i):
        return tuple(int(i == j) for j in range(10))

    def plus(x, a, y):
        return tuple((u+a*v) % p for u, v in zip(x, y))

    def times(a, x):
        return tuple(a*u % p for u in x)

    def shift(x):
        # Antiperiodic extension and y_j = x_(j+1) - (5/2) x_(j+2).
        t = x+[times(-1, z) for z in x]
        return [plus(t[j+1], -5*half, t[j+2]) for j in range(4)]

    def rank(rows, columns):
        pivots = {}
        for r in rows:
            for k in range(columns):
                if r[k] == 0:
                    continue
                if k not in pivots:
                    pivots[k] = times(pow(r[k], -1, p), r)
                    break
                r = plus(r, -r[k], pivots[k])
        return len(pivots)

    m, n = unit(0), unit(1)
    x = [unit(i+2) for i in range(4)]
    u = [unit(i+6) for i in range(4)]
    y, v = shift(x), shift(u)
    single = double = 0
    # A nonzero sign indicates a C pair, zero indicates a D pair.
    for pattern in product((-1, 0, 1), repeat=4):
        c = [j for j in range(4) if pattern[j]]
        equations = []
        for j in c:
            equations.extend([plus(x[j], -pattern[j], m),
                              plus(y[j], -pattern[j], n)])
        if len(c) >= 3:
            assert rank(equations, 6) == 6
            single += 1
            continue
        if len(c) != 2 or (c[0]-c[1]) % 2 == 0:
            continue
        for j in c:
            # Under this child, the C pair contributes one A and one C.
            # The opposite D pair supplies at least one more C. Order all
            # four grandchildren cyclically in the child's own list.
            d = (j+2) % 4
            for empty in (j//2, j//2+2):
                other = (empty+2) % 4
                for k in (d//2, d//2+2):
                    for e, f, g in product(SIGNS, repeat=3):
                        extra = [
                            u[empty], v[empty],
                            plus(u[other], -e, m), plus(v[other], -2*e, n),
                            plus(u[k], -f*half, plus(m, g, x[d])),
                            plus(v[k], -f, plus(n, g, y[d])),
                        ]
                        assert rank(equations+extra, 10) == 10
                        double += 1
    assert (single, double) == (48, 1024)
    print(f'Original signed shift mod 37: {single} one-level and {double}'
          ' two-level systems have full column rank.')

    # Repeat for an inactive root. Positions j and j+2 carry C and A.
    # The other pair of positions k and k+2 carries C and B/C/D.
    cancellation = continued = 0
    for j in range(4):
        for k in ((j+1) % 4, (j+3) % 4):
            h = (k+2) % 4
            for e, f in product(SIGNS, repeat=2):
                equations = [
                    x[(j+2) % 4], y[(j+2) % 4],
                    plus(x[j], -e, m), plus(y[j], -e, n),
                ]
                qx, qy = times(f, x[k]), times(f, y[k])
                rx, ry = times(-1, plus(m, 1, qx)), times(-1, plus(n, 1, qy))
                # If the other parent is B, its sum is zero. If C, its
                # sum equals its difference up to sign.
                for g in (0, -1, 1):
                    extra = [plus(rx, -g, x[h]), plus(ry, -g, y[h])]
                    assert rank(equations+extra, 6) == 6
                    cancellation += 1
                # Otherwise D, and the next child transition uses one
                # A, one C from the C pair, and a C from the D pair.
                for empty in (k//2, k//2+2):
                    other = (empty+2) % 4
                    for pos in (h//2, h//2+2):
                        for g, l, r in product(SIGNS, repeat=3):
                            extra = [
                                u[empty], v[empty],
                                plus(u[other], -g, qx), plus(v[other], -2*g, qy),
                                plus(u[pos], -l*half, plus(rx, r, x[h])),
                                plus(v[pos], -l, plus(ry, r, y[h])),
                            ]
                            assert rank(equations+extra, 10) == 10
                            continued += 1
    assert (cancellation, continued) == (96, 1024)
    print(f'Inactive roots mod 37: {cancellation} one-level and {continued}'
          ' two-level systems have full column rank.')


def refine(s, a, b):
    # In the three exceptional cases record equality up to sign.
    if s == '1AC' and (a, b) == ('0AA', '1AD'):
        return a, '1AD*'
    if s == '1AD*' and (a, b) == ('0AA', '1DD'):
        return a, '1DD*'
    if s == '0AB' and (a, b) == ('0AA', '0DD'):
        return a, '0DD*'
    if s in ('1DD*', '0DD*') and '1DD' not in (a, b):
        if '1CC' in (a, b):
            return None
        assert a == b == '1CD'
        return '1CD*', '1CD*'
    if s == '1CD*' and a == '1AC' and b in ('1CC', '1CD'):
        return None
    return a, b


STATES = base.STATES+('1AD*', '0DD*', '1DD*', '1CD*')
MOVES = {s: [pair for a, b in base.MOVES[s[:3]]
             if (pair := refine(s, a, b)) is not None] for s in STATES}


def costs(limit):
    initial = base.costs(2)[2]
    table = {2: {s: initial[s[:3]] for s in STATES}}
    for d in range(3, limit+1):
        row = table[d-1]
        table[d] = {s: min(row[a]+row[b] for a, b in choices)
                    for s, choices in MOVES.items()}
    return table


# Coefficient tuples in ascending powers of lambda. Reduce via
# lambda^5 = lambda^4 + lambda + 2. Scale all weights by lambda^3(lambda-1).
ZERO = (0, 0, 0, 0, 0)
X = (0, 0, 0, -1, 1)
Z = (0, 0, 0, 1, 0)
W = (0, 0, 2, 0, 0)
U = (0, 2, 0, 0, 0)
T = (2, 0, 1, 0, 0)


def times_lambda(w):
    a, b, c, d, e = w
    return 2*e, a+e, b, c, d+e


def plus(v, u, scale=1):
    return tuple(a+scale*b for a, b in zip(v, u))


Y = times_lambda(X)
E = times_lambda(Y)
WEIGHT = {
    '0AA': ZERO, '1AC': X, '1AD': U,
    '0AB': Y, '1AD*': Y,
    '0CC': Z, '0CD': Z, '1BC': Z, '1CC': Z, '1CD': Z,
    '0BB': W, '0DD': W, '1BD': W, '1DD': W,
    '0DD*': E, '1DD*': E, '1CD*': T,
}


def eigenvector(initial):
    lo, hi = F(157, 100), F(158, 100)

    def poly(x):
        return x**5-x**4-x-2

    assert poly(lo) < 0 < poly(hi)
    for _ in range(56):
        mid = (lo+hi)/2
        if poly(mid) < 0:
            lo = mid
        else:
            hi = mid

    def positive(v):
        return sum(a*(lo if a >= 0 else hi)**j for j, a in enumerate(v)) > 0

    def ge0(v):
        return v == ZERO or positive(v)

    equalities = 0
    for s in STATES:
        w = WEIGHT[s]
        assert ge0(w)
        if s[0] == '1':
            assert ge0(plus(w, X, -1))
        b = plus(ZERO, X, initial[s])
        assert ge0(plus(b, w, -1)) and ge0(plus(plus(w, w), b, -1))
        differences = [plus(plus(WEIGHT[a], WEIGHT[b]), times_lambda(w), -1)
                       for a, b in MOVES[s]]
        assert all(map(ge0, differences)) and ZERO in differences
        equalities += differences.count(ZERO)

    power5 = X
    for _ in range(5):
        power5 = times_lambda(power5)
    assert positive(plus(power5, plus(Y, W), -2)) and positive(plus(W, Y, -1))
    print(f'Exact eigenvector: {sum(map(len, MOVES.values()))} transition'
          f' comparisons, {equalities} equalities, all 17 minima attained.')
    return float((lo+hi)/2)


def cancellation_moves(s):
    """Apply the additional inactive-root rules to the original transitions."""
    for a, b in MOVES[s]:
        if s == '0CC' and {a, b} == {'1AC', '1BC'}:
            continue
        if s == '0CD' and a == '1AC':
            if b == '1CC':
                continue
            if b == '1CD':
                yield a, '1CD*'
                continue
        yield a, b


def endpoint_table(plain):
    # In the last group of eight residues, all occupied pairs of
    # type C require at least one extra original summand in that group.
    def charge(a, b):
        types = set(a[1:3]+b[1:3])
        return int('C' in types and types <= {'A', 'C'})

    assert (F(5, 2)-1)*4 > 4
    table = {2: plain[2]}
    for d in range(3, 16):
        row = table[d-1]
        table[d] = {
            s: min(row[a]+row[b]+(charge(a, b) if d == 3 else 0)
                   for a, b in cancellation_moves(s)) for s in STATES
        }
        assert all(table[d][s] >= plain[d][s] for s in STATES)
    print('With cancellation and endpoint charges')
    print('q   0BB  0AB  terms H_q   early terms    J   max r   exponent divisor')
    expected = [6, 9, 14, 20, 34, 54, 84, 136, 214]
    for q in range(9):
        row = table[q+2]
        threshold = base.first(row)
        earlier = base.active(table[q+7])
        j = 32*2**q
        assert threshold == expected[q] <= earlier and j <= 8192
        print(f'{q} {row["0BB"]:5} {row["0AB"]:4} {threshold:10} {earlier:13}'
              f' {j:5} {threshold-1:7} {2*j+1:18}')
    return table


def ordered_audit(plain, charged):
    # Reconstruct legal transitions directly on ordered 15-node trees.
    # The final four pairs belong to grandchildren in tree order, i.e.
    # the two with the same parity are placed consecutively.
    def adds(i, l, r):
        return l+r == 2 or l+r == i

    def label(mask):
        z, mark = mask
        kids = []
        for j in (1, 2):
            count = z[2*j+1]+z[2*j+2]
            kids.append(('ACD' if z[j] else 'A?B')[count])
        return str(z[0])+''.join(sorted(kids))+('*' if mark else '')

    shapes = {z for z in product((0, 1), repeat=7)
              if all(adds(z[i], z[2*i+1], z[2*i+2]) for i in range(3))}
    masks = [(z, 0) for z in shapes]
    masks += [(z, 1) for z in shapes if label((z, 0)) in
              ('1AD', '0DD', '1DD', '1CD')]
    assert {label(m) for m in masks} == set(STATES)

    for stronger, table in ((False, plain), (True, charged)):
        moves = {m: [] for m in masks}
        for mask in masks:
            z, mark = mask
            children = sum(z[1:3])
            n = sum(z[3:])
            for layer in product((0, 1), repeat=8):
                left = (z[1], z[3], z[4])+layer[:4]
                right = (z[2], z[5], z[6])+layer[4:]
                if left not in shapes or right not in shapes:
                    continue
                pairs = [layer[2*j]+layer[2*j+1] for j in range(4)]
                occ = sum(x > 0 for x in pairs)
                if occ <= 2 and any(x and (x != 2 or not z[3+j])
                                     for j, x in enumerate(pairs)):
                    continue
                singles = [pairs[:2].count(1), pairs[2:].count(1)]
                a = b = 0
                if n == 1 and occ == 1:
                    a, b = z[1:3]
                if n == 2 and occ == 2 and (mark or (not children and
                        z[3] == z[4] and z[5] == z[6])):
                    a, b = z[3], z[5]
                if mark and n == 4:
                    if sum(singles) >= 3:
                        continue
                    if singles == [1, 1]:
                        a = b = 1
                if stronger and not z[0] and n == children == 2:
                    if occ == 3 and singles == [1, 1]:
                        continue
                if n == 3 and occ == 3 and (mark or (stronger and not z[0])):
                    i = int(z[3]+z[4] == 2)  # side with one active grandchild
                    if singles[i] == 1 and singles[1-i]:
                        if mark or singles[1-i] == 2:
                            continue
                        a, b = i, 1-i
                extra = int(stronger and occ and max(pairs) == 1)
                moves[mask].append(((left, a), (right, b), extra))

        row = {m: sum(m[0][3:]) for m in masks}
        empty = ((0,)*7, 0)
        for depth in range(2, max(table)+1):
            assert all(row[m] == table[depth][label(m)] for m in masks)
            assert min(row[a]+row[b] for a, b, _ in moves[empty]
                       if a != empty or b != empty) == base.first(table[depth])
            row = {m: min(row[a]+row[b]+(e if depth == 2 else 0)
                          for a, b, e in choices)
                   for m, choices in moves.items()}
        print(f'Ordered audit: {len(masks)} masks, all 256 bottom layers,'
              f' depths 2 through {max(table)}, endpoint terms={stronger}.')


def main():
    determinant_checks()
    independent_local_checks()
    table = costs(40)
    lam = eigenvector(table[2])
    plain = base.costs(40)
    assert all(row[s] >= plain[d][s[:3]] for d, row in table.items() for s in STATES)
    print('Depth   '+' '.join(f'{s:>4}' for s in STATES))
    for d in range(2, 11):
        print(f'{d:5}   '+' '.join(f'{table[d][s]:4}' for s in STATES))
    print('q     first H_q   active A_(q+7)    J   max terms   exponent divisor')
    expected = [6, 8, 12, 17, 27, 42, 66, 103, 164]
    for q in range(9):
        threshold = base.first(table[q+2])
        earlier = base.active(table[q+7])
        j = 32*2**q
        assert threshold == expected[q] <= earlier and j <= 8192
        print(f'{q} {threshold:13} {earlier:16} {j:5} {threshold-1:11} {2*j+1:18}')
    charged = endpoint_table(table)
    ordered_audit(table, charged)
    alpha = log(2)/log(lam)
    print(f'Approximate exponents: lambda={lam:.12f}, alpha={alpha:.12f},'
          f' beta={1/(1+alpha):.12f}.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()

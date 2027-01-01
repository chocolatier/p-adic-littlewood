"""Exact reduced lattices of the actual 5-adic past immediately before a hole.

Run from the project root with python -B lifting/frames5.py.
No floating point participates in basis reduction, the bounds, or the tests.
"""
import argparse
from collections import Counter
from math import gcd
from five import digit


I = (1, 0, 0, 1)


def mul(X, Y):
    a, b, c, d = X
    e, f, g, h = Y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def trans(X):
    a, b, c, d = X
    return a, c, b, d


def det(X):
    a, b, c, d = X
    return a*d-b*c


def step(G, a, b):
    """Return index-5 change of basis V, and its new Gram matrix."""
    if b:
        r = (2-a*pow(b, -1, 5)) % 5 - 2
        V = 1, 0, r, 5
    else:
        assert a
        V = 5, 0, 0, 1
    gram = mul(mul(trans(V), G), V)
    x, y, _, z = gram
    while True:
        if x > z:
            V = mul(V, (0, -1, 1, 0))
            x, y, z = z, -y, x
        if 2*abs(y) <= x:
            assert det(V) == 5 and 0 < x <= z
            return V, (x, y, y, z)
        t = (2*y+x)//(2*x)
        V = mul(V, (1, -t, 0, 1))
        x, y, z = x, y-x*t, z+(x*t-2*y)*t


def past(n):
    P = 0
    for j in range(n, 0, -1):
        P = 5*P+digit(-j, False)
    return P


def y_interval(precision, A=0):
    B = 5**(precision+1)
    t = A
    for j in range(1, precision+1):
        t = 5*t+digit(j, False)
    return t, B


def validate(n, P, U, G):
    N = 5**n
    d, e, c, f = U
    assert det(U) == N and mul(trans(U), U) == G
    assert (P*d+c) % N == (P*e+f) % N == 0
    x, y, _, z = G
    assert 0 < x <= z and 2*abs(y) <= x
    assert gcd(d, e) == 1


def records(nmax, check=False):
    # Store the primitive row to all nmax remaining digits.
    P = past(nmax)
    a, b, U, G = P, 1, I, I
    N = 1
    for n in range(1, nmax+1):
        V, G = step(G, a % 5, b % 5)
        U = mul(U, V)
        a, b = (a*V[0]+b*V[2])//5, (a*V[1]+b*V[3])//5
        N *= 5
        if check or n & (n-1) == 0 or n == nmax:
            validate(n, P, U, G)
            assert (P*U[0]+U[2], P*U[1]+U[3]) == (a*N, b*N)
        yield n, N, V, G, U


def block_powers(seq, max_period):
    # Exact runs, a search restricted to periods <= max_period.
    import itertools
    best = (1, 0, 0)
    for k in range(1, min(max_period, len(seq)//2)+1):
        r = 0
        for j, (a, b) in enumerate(zip(seq, itertools.islice(seq, k, None))):
            r = r+1 if a == b else 0
            if r == k*best[0]:
                best = best[0]+1, j+1-r, k
    m, i, k = best
    assert seq[i:i+m*k] == seq[i:i+k]*m
    if k:
        B = I
        for A in seq[i:i+k]:
            B = mul(B, A)
        assert det(B) == 5**k
        C = I
        for _ in range(m):
            C = mul(C, B)
            assert any(v % 5 for v in C)
    return best


def score(d, c, n, A, precision):
    # Interval containing |d| |dy_A-c| / 5^n. y_A=(A+x)/5.
    num, B = y_interval(precision, A)
    r = d*num-c*B
    u, v = sorted([r, r+d])
    err = max(abs(u), abs(v))
    return abs(d)*err, B*5**n


def investigate(nmax, max_period, check):
    print('Past a(-1), a(-2), ... before the hole. Exact Gauss reduction.')
    print('nmax', nmax, 'max period', max_period, 'check every step', check)
    seq, Avals = [], (0, 2, 3)
    best_norm, best_rat = (0, 0), (0, 0, -1)
    # Dyadic intervals of width < 2^-83 suffice for the quick scores.
    t, B = y_interval(48)
    for n, N, V, G, U in records(nmax, check):
        seq.append(V)
        if N // G[0] > best_norm[0]:
            best_norm = N // G[0], n
        # Try the shorter basis column at all three real endpoints.
        d, _, c, _ = U
        if not d:
            continue
        for A in Avals:
            e = d*(t+A*(B//5))-c*B
            r = abs(d)*max(abs(e), abs(e+d))
            value = (N*B-1)//r
            if value > best_rat[0]:
                best_rat = value, n, A
                win = d, c
        if n & (n-1) == 0 or n == nmax:
            print(f'n={n:6d} norm-inverse floor {best_norm[0]:8d} '
                  f'at {best_norm[1]:6d}   product-inverse lower '
                  f'{best_rat[0]:10d} at {best_rat[1]:6d}, A={best_rat[2]}')
    if best_rat[0]:
        d, c = win
        m, n, A = best_rat
        e, b = score(d, c, n, A, 192)
        assert (past(n)*d+c) % 5**n == 0 and m*e < b
        print(f'Certified inverse > {m} at n={n}, A={A}, '
              f'd bits={abs(d).bit_length()}, c bits={abs(c).bit_length()}')
    print('distinct transitions', len(set(seq)),
          'five most common', Counter(seq).most_common(5))
    print('maximal tested power (exponent, starting depth, period)',
          block_powers(seq, max_period))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--levels', type=int, default=8192)
    p.add_argument('--period', type=int, default=128)
    p.add_argument('--check', action='store_true')
    args = p.parse_args()
    assert args.levels >= 1 and args.period >= 1
    investigate(args.levels, args.period, args.check)

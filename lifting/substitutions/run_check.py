"""Finite necessary trace test for unequal runs, RUNS.md and RUN-CURVE.md.

A failed congruence excludes a tracking line subject to those drafts.
A passed test gives only a necessary residue condition. No numerical floats.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
from math import isqrt

I = (1, 0, 0, 1)


def mul(X, Y, mod):
    a, b, c, d = X
    e, f, g, h = Y
    return ((a*e+b*g) % mod, (a*f+b*h) % mod,
            (c*e+d*g) % mod, (c*f+d*h) % mod)


def power(X, n, mod):
    A = I
    while n:
        if n & 1:
            A = mul(A, X, mod)
        X = mul(X, X, mod)
        n >>= 1
    return A


def word(W, mod):
    X = I
    for a in W:
        X = mul(X, (a, 1, 1, 0), mod)
    return X


def pair(X, Y, mod):
    # Common determinant +/-1. Traces of the unsquared matrices agree.
    a, b, c, d = X
    sign = (a*d-b*c) % mod
    assert sign in (1, mod-1)
    assert sign == (Y[0]*Y[3]-Y[1]*Y[2]) % mod
    assert (a+d-Y[0]-Y[3]) % mod == 0
    R = mul(X, Y, mod)
    z = (sign*(R[0]+R[3])-2) % mod
    return z, (sign*(a+d)**2-z-4) % mod


def square_table(T, length, mod):
    # G_n(T) = F_n(sqrt(T))**2. The second difference uses trace T-2.
    g = [0, 1]
    for n in range(2, length+1):
        g.append(((T-2)*g[n-1]-g[n-2]+2) % mod)
    return g


def step(state, u, v, mod):
    z, j = state
    g = square_table((4+z+j) % mod, u+v, mod)
    return ((g[u+v]*z+g[abs(u-v)]*j) % mod,
            (-g[u]*g[v]*z*j) % mod)


def check_params(p, u, v, depth):
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError('p must be prime')
    if min(u, v, depth) < 1 or u == v or (u+v) % p == 0:
        raise ValueError('use unequal positive u,v, p not dividing u+v, depth >= 1')


def test(state, u, v, p, depth):
    """Return (first failing precision, level, residue pair), or None."""
    mod = p**depth
    seen = set()
    n = 1
    while True:
        z, j = state
        key = z % p, j % p
        if key == (0, 0):
            break
        if key in seen:
            return 1, n, key
        seen.add(key)
        state = step(state, u, v, mod)
        n += 1
    k = 1
    while k < depth:
        state = step(state, u, v, mod)
        n += 1
        new_k = min(2*k, depth)
        a, b = state
        if a % p**new_k or b % p**new_k:
            while a % p**(k+1) == 0 and b % p**(k+1) == 0:
                k += 1
            m = p**(k+1)
            return k+1, n, (a % m, b % m)
        k = new_k
    return None


def apply(U, V, u, v, p, depth):
    check_params(p, u, v, depth)
    if not U or not V or min(U+V) < 1 or U+V == V+U:
        raise ValueError('use nonempty noncommuting positive digit blocks')
    mod = p**depth
    A = power(word(U, mod), u, mod)
    B = power(word(V, mod), v, mod)
    state = pair(mul(A, B, mod), mul(B, A, mod), mod)
    return test(state, u, v, p, depth)


def verify():
    # Independent literal powers and direct matrix test at every level.
    count = 0
    for u, v in combinations(range(1, 8), 2):
        for U, V in [((1,), (2,)), ((10, 1), (4, 3, 1)), ((3, 2), (3, 4)),
                     ((1, 2, 1), (1,)), ((7, 1, 3), (2, 2, 2))]:
            for p in (2, 3, 5, 7, 11):
                if (u+v) % p == 0:
                    continue
                k = 12
                mod = p**k
                X, Y = word(U, mod), word(V, mod)
                states = []
                seen = set()
                reached = None
                for n in range(1, p*p+7):
                    A, B = I, I
                    for _ in range(u):
                        A = mul(A, X, mod)
                    for _ in range(v):
                        B = mul(B, Y, mod)
                    X, Y = mul(A, B, mod), mul(B, A, mod)
                    state = pair(X, Y, mod)
                    if states:
                        assert step(states[-1], u, v, mod) == state
                    states.append(state)
                    count += 1
                    key = tuple(t % p for t in state)
                    if key == (0, 0) and reached is None:
                        reached = n
                    if key in seen and reached is None:
                        break
                    if reached is not None and n >= reached+5:
                        break
                    seen.add(key)
                cert = apply(U, V, u, v, p, k)
                direct = 1 if reached is None else next(
                    (i for i in range(2, k+1)
                     if any(t % p**i for t in states[reached-1+(i-1).bit_length()])), None)
                assert (None if cert is None else cert[0]) == direct
    print('matrix levels checked', count)


def scan(p, u_max, N, depth):
    mod = p**depth
    assert N >= 2 and u_max >= 2 and depth >= 1
    powered = {u: [power((x, 1, 1, 0), u, mod) for x in range(1, N+1)]
               for u in range(1, u_max+1)}
    result = Counter()
    example = {}
    runs = 0
    for u, v in combinations(range(1, u_max+1), 2):
        if (u+v) % p == 0:
            continue
        check_params(p, u, v, depth)
        runs += 1
        for x, A in enumerate(powered[u], 1):
            for y, B in enumerate(powered[v], 1):
                if x == y:
                    continue
                state = pair(mul(A, B, mod), mul(B, A, mod), mod)
                cert = test(state, u, v, p, depth)
                key = depth+1 if cert is None else cert[0]
                result[key] += 1
                example.setdefault(key, (u, v, x, y, cert))
    assert sum(result.values()) == runs*N*(N-1)
    print('prime', p, 'run pairs', runs, 'tested', sum(result.values()),
          'inconclusive', result[depth+1])
    print('first failing depth counts', sorted((k, n) for k, n in result.items() if k <= depth))
    if result:
        print('last case (u,v,x,y,certificate)', example[max(result)])


if __name__ == '__main__':
    arg = ArgumentParser(description=__doc__)
    arg.add_argument('--p', type=int, default=5)
    arg.add_argument('--u', type=int, default=1)
    arg.add_argument('--v', type=int, default=2)
    arg.add_argument('--U', type=int, nargs='+', default=[1])
    arg.add_argument('--V', type=int, nargs='+', default=[2])
    arg.add_argument('--depth', type=int, default=32)
    arg.add_argument('--scan', action='store_true')
    arg.add_argument('--max-run', type=int, default=10)
    arg.add_argument('--max-digit', type=int, default=64)
    args = arg.parse_args()
    if args.scan:
        verify()
        print('unequal runs 1 <= u < v <=', args.max_run,
              'ordered distinct digits <=', args.max_digit, 'depth limit', args.depth)
        for p in (2, 3, 5, 7, 11, 13):
            scan(p, args.max_run, args.max_digit, args.depth)
    else:
        c = apply(args.U, args.V, args.u, args.v, args.p, args.depth)
        print('inconclusive' if c is None else
              'excluded (depth, level, residue): ' + str(c))

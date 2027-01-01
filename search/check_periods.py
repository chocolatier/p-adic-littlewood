"""Exact tests for the period counts. No transition or graph logic.
Use --brute 6 to compare with exhaustive enumeration by primitive necklaces.
"""
import argparse
import csv
from math import isqrt, gcd
from pathlib import Path

from loops import I, M, mul, det, insist


def product(w):
    h = I
    for v in w:
        h = mul(h, (v,1,1,0))
    return h


def disc(h):
    a, b, c, d = h
    g = gcd(c, d-a, b)
    return ((a+d)**2-4*det(h)) // (g*g)


def norm_test(h):
    """Arithmetic test for the whole GL2(Z) class, independent of transducers."""
    a, b, c, d = h
    if not (a % 2 and d % 2 and b % 2 == c % 2 == 0):
        return False
    delta = disc(h)
    if delta % 8 != 1:
        return False
    bound = 2*(a+d+4)+8
    for u in range(1, isqrt(bound//delta)+1, 2):
        for z in (-8, 8):
            t2 = delta*u*u + z
            if t2 > 0 and isqrt(t2)**2 == t2:
                return True
    return False


def necklaces(n, cap):
    """Primitive words minimal among cyclic shifts, using prefix recursion."""
    a = [0]*(n+1)

    def extend(i, q):
        if i > n:
            if q == n:
                yield tuple(d+1 for d in a[1:])
            return
        previous = a[i-q]
        a[i] = previous
        yield from extend(i+1, q)
        for j in range(previous+1, cap):
            a[i] = j
            yield from extend(i+1, i)
    yield from extend(1, 1)


def verify(file, brute):
    result = {}
    with file.open(encoding='ascii') as f:
        for row in csv.DictReader(f):
            n, r = int(row['length']), int(row['rotation'])
            m = M[row['state']]
            w = tuple(map(int, row['word'].split()))
            insist(0 <= r < n == len(w) and min(w) >= 1)
            insist(max(w) < 1 << ((n+1)//2+1))
            rotations = {w[i:]+w[:i] for i in range(n)}
            insist(len(rotations) == n)
            key = min(rotations)
            bucket = result.setdefault(n,set())
            insist(key not in bucket)
            bucket.add(key)
            # Check the claimed commuting matrix and recover the Pell pair.
            t = mul(product(w[:r]), m)
            p = product(w)
            insist(mul(t,p)==mul(p,t))
            insist(abs(det(t)) == 2 and (t[0]+t[3])%2)
            trace, delta = t[0]+t[3], disc(p)
            u2, rem = divmod(trace*trace-4*det(t), delta)
            insist(not rem and u2 % 2 and isqrt(u2)**2 == u2)
            if n<=10:
                insist(norm_test(p))
    print('PASS integer matrix and discriminant checks for',sum(map(len, result.values())),'classes')
    for n in range(1,brute+1):
        cap = (1 << ((n+1)//2+1))-1
        hits = {w for w in necklaces(n,cap) if norm_test(product(w))}
        insist(hits == result.get(n,set()))
        print(f'PASS full period {n}, digit bound {cap}, {len(hits)} classes',flush=True)
    return result


if __name__ == '__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--file', type=Path, default=Path(__file__).resolve().parents[1]/'results/periods.csv')
    cli.add_argument('--brute', type=int, default=0)
    args=cli.parse_args()
    verify(args.file, args.brute)

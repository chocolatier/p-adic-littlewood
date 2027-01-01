"""Build the finite continued-fraction witness from POWERS.md exactly.

The input is the prefix of digits AFTER the integer part, the repeated
block, a prime p, and k. The stated number of copies must actually occur.
Use --full to print the (potentially very large) numerator and denominator.
No knowledge of the remaining positive digits is needed.
"""
from argparse import ArgumentParser
from math import gcd, isqrt
import sys

IDENTITY = (1, 0, 0, 1)


def matmul(a, b, mod=0):
    u, v, w, t = a
    i, j, k, l = b
    c = (u*i+v*k, u*j+v*l, w*i+t*k, w*j+t*l)
    return tuple(x % mod for x in c) if mod else c


def power(a, j, mod=0):
    b = IDENTITY
    while j:
        if j & 1:
            b = matmul(a, b, mod)
        j //= 2
        if j:
            a = matmul(a, a, mod)
    return b


def transfer(word):
    m = IDENTITY
    for x in word:
        assert x >= 1
        m = matmul(m, (x, 1, 1, 0))
    return m


def valuation(x, p):
    assert x
    j = 0
    while x % p == 0:
        j += 1
        x //= p
    return j


def dot(x, y):
    return x[0]*y[0]+x[1]*y[1]


def add(b, c, t):
    return b[0]+t*c[0], b[1]+t*c[1]


def short_vector(u, modulus):
    # Basis of u z = 0 mod modulus.
    x, y = u
    if gcd(x, modulus) != 1:
        return short_vector((y, x), modulus)[::-1]
    b = modulus, 0
    c = -y*pow(x, -1, modulus) % modulus, 1
    while True:
        if dot(c, c) < dot(b, b):
            b, c = c, b
        length = dot(b, b)
        if 2*abs(dot(b, c)) <= length:
            break
        c = add(c, b, -((2*dot(b, c)+length)//(2*length)))
    assert abs(b[0]*c[1]-b[1]*c[0]) == modulus
    # If b fails the box bound, sqrt(N) < |b| <= sqrt(2N/sqrt(3)).
    # For a vector z=ib+jc in the target box, determinant against b
    # gives |j|<2, then projection onto b gives |i|<=sqrt(2)+1/2<2.
    for z in (b, c, add(b, c, -1), add(b, c, 1)):
        if max(map(abs, z))**2 <= modulus:
            assert dot(u, z) % modulus == 0
            return z
    raise AssertionError('pigeonhole box missed')


def build(prefix, word, p, k):
    assert word and k >= 1 and p >= 2
    assert all(p % d for d in range(2, isqrt(p)+1))
    # Exact projective order of this word modulo p (modulo 4 at 2).
    t = transfer(word)
    modulus = 4 if p == 2 else p
    bound = 6 if p == 2 else p+int(p % 4 == 3 and len(word) % 2 == 1)
    prod = IDENTITY
    for e in range(1, bound+1):
        prod = matmul(prod, t, modulus)
        if prod[0] == prod[3] and prod[1] == prod[2] == 0:
            break
    else:
        raise AssertionError('projective order exceeded its bound')
    A = power(t, e)
    assert A[0] >= modulus and A[0] == max(A)
    g = transfer(prefix)
    u = g[:2]
    u1 = matmul(g, A)[:2]
    d = valuation(u[0]*u1[1]-u[1]*u1[0], p)
    assert d >= (2 if p == 2 else 1)
    h = k//2
    z = short_vector(u, p**(d+h))
    a = valuation(abs(z[0]) if not z[1] else abs(z[1]), p)
    if z[0] and z[1]:
        a = min(a, valuation(z[0], p))
    z0 = z[0]//p**a, z[1]//p**a
    N = p**k
    residue = 0
    if a <= h:
        for i in range(1, k+1):
            mod = p**(d+i)
            for m in range(p):
                j = residue+m*p**(i-1)
                row = matmul(g, power(A, j, mod), mod)[:2]
                if dot(row, z0) % mod == 0:
                    residue = j
                    break
            else:
                raise AssertionError('missing lift')
    start = 1
    while A[0]**(2*start-1) <= 2*p**h:
        start += 1
    assert start <= 1+(h+1)//2
    j = start+(residue-start) % N if a <= h else start
    end = matmul(g, power(A, j))
    s, t = z0
    Q, R = dot(end[:2], z0), dot(end[2:], z0)
    if Q < 0:
        Q, R = -Q, -R
    assert Q > 0
    b = valuation(Q, p)
    assert max(abs(s), abs(t))**2 * p**((k+1)//2) <= p**b
    # Direct exact bound at the endpoints theta=1,infinity. The
    # intermediate ratio is linear-fractional with positive denominator.
    for numerator, denominator in ((abs(s-t), end[0]+end[1]), (abs(t), end[0])):
        assert Q*numerator*p**((k+1)//2) <= 2*p**b*denominator
    return dict(p=p, k=k, copies=e*(start+N-1), used=e*j, e=e, d=d, a=a, j=j, vector=z0,
                valuation=b, Q=Q, R=R)


def parse_word(s):
    return tuple(map(int, s.split(','))) if s else ()


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--prefix', type=parse_word, default=(1, 3))
    parser.add_argument('--word', type=parse_word, default=(2, 1))
    parser.add_argument('--prime', type=int, default=5)
    parser.add_argument('--k', type=int, default=2)
    parser.add_argument('--full', action='store_true')
    args = parser.parse_args()
    out = build(args.prefix, args.word, args.prime, args.k)
    if not args.full:
        for name in ('Q', 'R'):
            out[name+'_bits'] = out.pop(name).bit_length()
    elif hasattr(sys, 'set_int_max_str_digits'):
        sys.set_int_max_str_digits(0)
    print(out)

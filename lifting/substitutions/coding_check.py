"""Test specified positive-digit codings in the remaining A4 case.

See CYCLIC.md and DENSITY.md. A PASS proves the conclusion (1) in
LIMITS.md subject to those arguments. Inconclusive means just that.
Applies when p=3,5 or p is 2,3 modulo 5, also p=2.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations, product
from math import isqrt

from cycles import (I, O, allowed, complement, jet_step, neg, plus,
                    primitive_half_length, times)
from power_witness import IDENTITY, matmul, parse_word, valuation


def check_prime(p):
    if p < 2 or any(p % d == 0 for d in range(2, isqrt(p)+1)):
        raise ValueError('The prime argument must be prime.')
    if p not in (2, 3, 5) and p % 5 not in (2, 3):
        raise ValueError('The order-60 case is not covered here.')


def singular_cycle(word, p):
    """Return (target, v_p(nonzero eigenvalue)) or None."""
    check_prime(p)
    ell = primitive_half_length(word)
    # The order-three quotient uses the full substitution length. The
    # dyadic Jacobian test uses HALF THE PRIMITIVE ROOT, even for powers.
    if p == 2 or len(word) % 3 == 0 or ell % 4 != 0:
        return None
    # The full map is even in t. Of the only two possible A4 pairs
    # (+/-1, 1), at most one can be periodic, necessarily a fixed point.
    for t in (1, -1):
        state = ((t, 0), I)
        u, v = jet_step(word, state)
        det = plus(times(u.t, v.v), neg(times(u.v, v.t)))
        if (u.x, v.x) == state and det == O:
            tr, z = plus(u.t, v.v)
            assert tr % 2 and z == 0
            return (t, 1), valuation(tr, p)
    return None


def trace_step(word, pair, mod):
    """Evaluate the trace polynomials directly over Z/mod."""
    t, v = pair
    a, b, c, d = 1, 0, 0, 0
    q = (v-t*t) % mod
    for i in word:
        if i == 'a':
            a, b, c, d = ((-b+c*q-d*t) % mod, (a+(b+c)*t+d*v) % mod,
                          (c*t+d) % mod, -c)
        else:
            a, b, c, d = -c, -d, (a+c*t) % mod, (b+d*t) % mod
    return ((a+a+(b+c)*t+d*v) % mod,
            (2+(v-2)*(b+c+d*t)**2) % mod)


def matrix_pair(word, u, v, mod, n=2):
    def digit_block(block):
        z = IDENTITY
        for digit in block:
            assert digit >= 1
            z = matmul(z, (digit, 1, 1, 0), mod)
        return z

    def substitution(x, y):
        z = IDENTITY
        for i in word:
            z = matmul(z, x if i == 'a' else y, mod)
        return z

    x, y = digit_block(u), digit_block(v)
    for _ in range(n):
        x, y = substitution(x, y), substitution(y, x)
    for a in (x, y):
        assert (a[0]*a[3]-a[1]*a[2]) % mod == 1
    assert (x[0]+x[3]-y[0]-y[3]) % mod == 0
    z = matmul(x, y, mod)
    return (x[0]+x[3]) % mod, (z[0]+z[3]) % mod


def exclude(word, u, v, p, k, data):
    """Return a sufficient modulus depth, or None if inconclusive."""
    if not (u and v and all(x > 0 for x in u+v) and u+v != v+u):
        raise ValueError('Use two noncommuting nonempty blocks of positive digits.')
    if k < 1:
        raise ValueError('The modulus depth must be positive.')
    if data is None:
        return 0
    state, e = data
    mod = p**k

    def depth(x):
        r = k
        for a, b in zip(x, state):
            d = (a-b) % mod
            if d:
                r = min(r, valuation(d, p))
        return r

    x = matrix_pair(word, u, v, mod)
    seen = set()
    while depth(x) == 0:
        low = tuple(t % p for t in x)
        if low in seen:
            return 1
        seen.add(low)
        x = trace_step(word, x, mod)

    # A4 only. The trace update is polynomial over Z_p, both coordinates
    # of the fixed point are integral, and e is the exact finite valuation
    # of the nonzero eigenvalue. Finite m,n must be known below depth k.
    for _ in range(2*k+1):
        y = trace_step(word, x, mod)
        m, n = depth(x), depth(y)
        assert n >= m
        if m >= k or n >= k:
            return None
        if 2*e < n < 2*m-e:
            return n+1
        x = y
    return None


def outcome(w, u, v, p, k):
    depth = exclude(w, u, v, p, k, singular_cycle(w, p))
    if depth is None:
        return 'Inconclusive'
    if depth == 0:
        return 'PASS by the coding-independent test'
    return f'PASS using residues modulo {p}^{depth}'


def scan(halves, digits, p, k, reverse=False):
    words = singular = 0
    count = Counter()
    for m in range(1, halves+1):
        for suffix in product('ab', repeat=m-1):
            u = 'a'+''.join(suffix)
            h = complement(u)
            word = u+(h[::-1] if reverse else h)
            words += 1
            data = singular_cycle(word, p)
            if data is None:
                continue
            singular += 1
            for a, b in combinations(range(1, digits+1), 2):
                r = exclude(word, (a,), (b,), p, k, data)
                count[r] += 1
    print(f'p={p}, half lengths 1..{halves}, one-digit codings from 1..{digits}')
    print(f'{words} words, {words-singular} pass independently of coding')
    print(f'{singular} remaining words, {sum(count.values())} unordered tests')
    for h in sorted(r for r in count if r is not None):
        print(f'  PASS using residues modulo {p}^{h}: {count[h]}')
    print('Inconclusive:', count[None])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--prime', type=int, default=5)
    parser.add_argument('--depth', type=int, default=12)
    parser.add_argument('--halves', type=int, default=0)
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('--digits', type=int, default=4)
    parser.add_argument('--u', type=parse_word, default=(1,))
    parser.add_argument('--v', type=parse_word, default=(2,))
    parser.add_argument('word', nargs='?', default='')
    args = parser.parse_args()
    try:
        check_prime(args.prime)
        if args.word and not allowed(args.word):
            raise ValueError('The complement must rotate the word or its reversal.')
        if args.halves < 0 or args.digits < 2 or args.depth < 1:
            raise ValueError('Use nonnegative halves, at least two digits and positive depth.')
        if args.halves:
            scan(args.halves, args.digits, args.prime, args.depth, args.reverse)
        if args.word:
            print(outcome(args.word, args.u, args.v, args.prime, args.depth))
    except ValueError as exc:
        parser.error(str(exc))
    if not args.word and not args.halves:
        parser.print_help()

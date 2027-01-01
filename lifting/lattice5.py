"""Exact congruence checks for the original Lai–Sprang word in base 5.

Only the triples (N,cut,index) are search hints. The checks reconstruct
the convergents using integer arithmetic and verify the error twice.
Run python lifting/lattice5.py. No compiled search tool is needed.
"""
import math
from fractions import Fraction as F

from dilate5 import prefix
from witness5 import witness

# N, backward displacement of the cut from 2N, convergent index,
# actual shift, exact floor of the inverse score.
TESTS = (
    (64, 0, 263, 121, 21696637),
    (2048, 693, 3993, 3394, 45036095),
    (2048, 1485, 4230, 2604, 61536689),
    (4096, 1837, 7303, 6349, 76039002),
    (8192, 1837, 28161, 14538, 132253763),
    (16384, 3795, 73146, 28968, 491695192),
    (16384, 8371, 1347, 24395, 2933279097),
    (32768, 17292, 49219, 48237, 3400686747),
)


def depth(v, limit):
    """The largest t <= limit with 5^t dividing v, including v=0."""
    l, r = 0, limit+1
    while l+1 < r:
        h = (l+r)//2
        if v % 5**h:
            r = h
        else:
            l = h
    return l


def cut(num, den, index):
    r, t, old, d = den, num, 0, 1
    for _ in range(index):
        u, e = divmod(r, t)
        r, t, old, d = t, e, d, old+d*u
    c = (d*num+den//2)//den
    assert abs(c*den-d*num) == t
    return c, d, r//t


def ndigits(n):
    k = max(1, int(math.log(n, 5)))
    while 5**k <= n:
        k += 1
    while 5**(k-1) > n:
        k -= 1
    return k


def verify(n, t, index, expected_shift, target):
    assert n >= 4 and (n & (n-1)) == 0 and 0 <= t <= n
    z = 5**n
    D, A = z**4-1, prefix(2*n, 4*n)
    assert math.gcd(A,D) == 3*n
    w = prefix(2*n-t, t) if t else 0
    c, d, q = cut(A+D*w, D*5**t, index)
    assert d % 5 and math.gcd(d, c) == 1
    center = c*5**t-d*w
    r = A*d-D*center
    assert r % (3*n) == 0
    h = depth(r+2*d, n)
    assert h >= t
    s = 2*n-h
    assert s == expected_shift
    b = 5**h
    p = prefix(s, h) if h else 0
    assert (center+d*p) % b == 0
    c0 = (center+d*p)//b
    B = b*D*z**3
    assert target*d*(abs(r)*z**3+2*d) < B
    assert B < (target+1)*d*(abs(r)*z**3-2*d)
    if n == 64:
        assert (d, c0) == witness()
    # Independent, shift-local prefix bound for infinitely many returns.
    l = ndigits(d)
    width = 2*l+40
    par = 5**width
    y = prefix(s, width)
    residual = abs(d*y-c0*par)
    assert target*d*(residual+d) < par
    assert (target+1)*d*(residual-d) > par
    period = max(8*(i & -i) for i in range(s+1, s+width+1))
    assert all(period % (8*(i & -i)) == 0 for i in range(s+1, s+width+1))
    print(f'{n:6} {t:6} {index:6} {q:10} {h-t:2} {s:6} {l:6} {width:6} '
          f'{period:8} {target:11}', flush=True)


# Inverse polynomials of the three residues mod Y^4+1, low coefficient first.
INV = ((641, (-20,-8,125,50)), (386, (-23,-14,67,24)),
       (146, (-23,-11,-37,-5)))


def polynomial(coeffs, y):
    v = 0
    for u in reversed(coeffs):
        v = y*v+u
    return v


def crt(k):
    n = 1 << k
    z = 5**n
    D, A = z**4-1, prefix(2*n, 4*n)
    g = math.gcd(D, A)
    assert g == 3*n
    L = D//g
    I = pow(A//g, -1, L)
    assert (2*A-66*n) % 39 == 0 and (2*A-10*n) % (4*n) == 0
    assert (A+D*prefix(n, n)+2) % z == 0
    new = prefix(4*n, 8*n)
    term = -2+3*z*z-z**3
    assert (new-(z**4+1)*z*z*A-term) % (z**8-1) == 0
    total = F()
    C = 641*193*73
    U, prod = C*I, 1
    assert math.gcd(C, L) == (641 if k >= 4 else 1)
    for i in range(k):
        y = 5**(1 << i)
        E = y**4+1
        f = E//2
        assert math.gcd(prod, f) == math.gcd(A, f) == 1
        assert math.gcd(C, f) == (641 if i == 3 else 1)
        prod *= f
        m = n >> (i+1)
        j = 0 if k-i >= 3 else 3-(k-i)
        P = (2*y**3-5*y*y, 2*y**3-5*y*y-1, -2+3*y*y-y**3)[j]
        a = m//2 if j == 0 else 1
        assert (A-a*P) % E == 0
        Q, coeffs = INV[j]
        v = polynomial(coeffs, y)
        assert (P*v-Q) % E == 0
        if i == 3 and j == 0:
            assert k >= 6 and Q == 641
            assert y % Q == 256 and f % Q == 0 and P % Q == 517
            assert v % Q == 0
        b = 36 if j != 2 else 18
        assert 2*m*a*b*4**i == g*g and (D//E+2*m) % E == 0
        H, rem = divmod(C*b*4**i, Q)
        assert rem == 0 and L % E == 0
        term_i = H*v*(L//E)
        assert (C*I+term_i) % f == 0
        assert (g*g*C+H*v*A*(D//E)) % f == 0
        U += term_i
        total -= F(b*4**i*v, Q*E)
    # The pairwise coprime moduli are f=E/2. C need not be a unit.
    assert 208*prod == L and U % prod == 0
    assert (F(I, L)-total)*L*C == U
    assert ((F(I, L)-total)*208*C).denominator == 1


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for k in range(2, 13):
        crt(k)
    print('GCD, doubling, cleared CRT and inverse checks passed for k=2..12')
    print('Shared factor 641 for k>=4, cancellation in V_0(5^8) for k>=6 checked')
    print('     N    cut  index       next  +  shift digits width    return  floor(1/S)')
    for test in TESTS:
        verify(*test)

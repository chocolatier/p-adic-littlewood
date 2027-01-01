"""Exact inverse-phase calculations for the ordinary Lai-Sprang word at 5.

Run python -B lifting/inverse5.py. The large k in the last table is the
exponent in N = 2**k. Never build N or 5**N for those rows.
"""
from fractions import Fraction as F
from math import gcd

from lattice5 import INV, polynomial, prefix

C = 208*641*193*73
G = (36*C//641, 36*C//386, 18*C//146)
V = -20*G[0]//3-23*G[1]-92*G[2]
H = V+72*C
LOW = 2634425397
PER = 288


def layer(i, j):
    y = 5**(2**i)
    return F(4**i * G[j] * polynomial(INV[j][1], y), y**4+1)


def rational(k):
    return sum(layer(i, max(0, i+3-k)) for i in range(k))


def direct(k):
    n = 2**k
    D, A = 5**(4*n)-1, prefix(2*n, 4*n)
    g = 3*n
    assert gcd(D, A) == g
    L = D//g
    I = pow(A//g, -1, L)
    B = rational(k)
    M = B+F(C*I, L)
    assert M.denominator == 1
    return M.numerator, L, I


def mod_layer(i, j, p):
    # Only needed modulo 641, 193, 73. The i=3 pole at 641 is removable.
    m = p*p if p == 641 and i == 3 else p
    y = pow(5, 2**i, m)
    a = (G[j] * pow(4, i, m) * polynomial(INV[j][1], y)) % m
    b = (pow(y, 4, m)+1) % m
    if m != p:
        assert b % p == a % p == 0
        a, b = a//p, b//p
    return a * pow(b, -1, p) % p


def phase(k):
    """The actual integer M_k, not just its residue class."""
    assert k >= 8
    k = 8+(k-8) % PER
    # Modulo 16 use u_k = (5^(2^k)-1)/2^(k+2), stable from k=3.
    uk = (5**8-1)//32
    a3 = prefix(16, 32)//24
    ak = (a3+(k-3)*2*uk) % 16
    s16 = C//16 * 3 * pow(ak * uk, -1, 16)
    s13 = C//13 * pow(11*16, -1, 13)
    y3 = 5**8
    l641 = (5**64-1)//641 * pow(48, -1, 641)
    a641 = y3**2*(2*y3-5) * pow(96, -1, 641)
    s641 = C//641 * pow(l641*a641, -1, 641)
    s641 += sum(mod_layer(i, 0, 641) for i in range(k-2))
    s193 = mod_layer(k-2, 1, 193)
    s73 = mod_layer(k-1, 2, 73)
    m = sum(s*(C//q)*pow(C//q, -1, q)
            for s, q in ((s16, 16), (s13, 13), (s641, 641), (s193, 193), (s73, 73)))
    return LOW+1+(m-LOW-1) % C


def padic_constant(h):
    m = 5**h
    x = 20*G[0]//3
    i = 0
    while 2**i < h:
        y = pow(5, 2**i, m)
        E = pow(y, 4, m)+1
        x = (x+G[0]*4**i*(polynomial(INV[0][1], y)*pow(E, -1, m)+20)) % m
        i += 1
    return x % m


def power_lift(unit, ratio, h):
    """Return e in [0, 5^(h-1)) with unit^e = ratio mod 5^h."""
    assert h >= 1 and unit % 5 == ratio % 5 == 1 and unit % 25 != 1
    e, step = 0, 1
    for _ in range(h-1):
        mod = 25*step
        e = next(e+j*step for j in range(5) if pow(unit, e+j*step, mod) == ratio % mod)
        step *= 5
    assert pow(unit, e, 5**h) == ratio % 5**h
    return e


def inverse_hit(h):
    m = 5**h
    x = padic_constant(h)
    base = 10
    M = phase(base)
    unit = 4**PER
    ratio = (M-C-x)*pow(H*4**(base-2), -1, m) % m
    # pow(..., -1, 5) yields a ratio equal to 1 even for depth one.
    e = power_lift(unit, ratio, h)
    k = base+PER*e
    while k <= h+2:
        k += PER*5**(h-1)
    assert (x+C-M+H*pow(4, k-2, m)) % m == 0
    assert phase(k) == M
    return k


F8 = (20, 50, 125, -8, -20, -50, -125, 8)


def b(n):
    assert n != 0
    return G[0]*sum(4**i*F8[(n >> i) % 8] for i in range((n & -n).bit_length()))


def dense_hit(h, target=F(0)):
    """An even m making (5) approximate target, modulo 1, to O(5^-h)."""
    assert h >= 2
    fixed = sum(5**j*b(-j) for j in range(1, h))
    # Choose b_(2^m) mod 5^h on the grid b_4+25Z.
    closest = b(4)+25*round((target*5**h-(LOW+F(114, 1000))-fixed-b(4))/25)
    ratio = (3*closest+20*G[0])//5 * pow(772*G[0], -1, 5**(h-1))
    e = power_lift(16, ratio, h-1)
    m = 2+2*e
    while m < h+10:
        m += 2*5**(h-2)
    value = (G[0]*(3860*pow(4, m-2, 5**h)-20)*pow(3, -1, 5**h)) % 5**h
    assert (value-closest) % 5**h == 0
    assert abs(closest+fixed+LOW+F(114, 1000)-target*5**h) <= F(25, 2)
    return m

def main():
    assert H == 109209880416 and H % 5 == 1
    assert all(G[j]*sum(map(abs, INV[j][1])) <= 10**11 for j in range(3))
    b5 = sum(layer(i, 0) for i in range(5))
    tail = F(2*10**11*4**5, 5**32)
    assert tail < F(1, 10**8)
    assert LOW+F(113, 1000) < b5-tail < b5+tail < LOW+F(115, 1000)
    assert pow(4, 32, 641) == 1 and pow(4, 16, 641) != 1
    assert pow(4, 48, 193) == pow(4, 9, 73) == 1
    assert pow(4, PER, 25) != 1
    numbers = [phase(k) for k in range(8, 8+PER)]
    assert len(set(numbers)) == PER and phase(10) == 3557224443
    print('real limits', len(set(numbers)), 'M range', min(numbers), max(numbers))
    print('M mod 73', [x % 73 for x in numbers[:18]])
    for k in range(8, 15):
        M, L, I = direct(k)
        assert M == phase(k)
        n = 2**k
        h = min(128, n//4)
        m = 5**h
        B = rational(k)
        assert (B.numerator*pow(B.denominator, -1, m)-padic_constant(h)
                -V*pow(4, k-2, m)) % m == 0
        for d, sign in [(I, 1), (L-I, -1)]:
            r = sign*3*n
            assert (prefix(2*n, 4*n)*d-r) % (3*n*L) == 0
            lhs = (r+2*d)*C*pow(2*L, -1, m)
            rhs = -sign*(padic_constant(h)-M+H*pow(4, k-2, m))
            if sign == -1:
                rhs += C
            assert (lhs-rhs) % m == 0
        print('direct inverse k', k, 'M', M, '5-adic precision', h)
    for j in range(3, 14):
        n = 2**j
        assert 3*b(n) == G[0]*(3860*4**(j-2)-20)
        assert all(b(n+i) == b(i) for i in range(1-n//4, n//4) if i != 0)
    print('weighted coefficient identity and local stabilization through m=13')
    for h in (2, 3, 4, 5, 8, 12, 16, 32, 64):
        for t in (F(1, 10), F(1, 3), F(7, 8)):
            dense_hit(h, t)
        print('precision', h, 'dense m', dense_hit(h), 'inverse k', inverse_hit(h))
    print('All checks passed.')


if __name__ == '__main__':
    main()

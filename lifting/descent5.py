"""Integral changes of coordinates for the original base-5 lift.

Run python -B lifting/descent5.py. All checks use exact integers.
"""
from functools import lru_cache
from math import gcd
from random import Random
from lattice5 import TESTS, cut, depth, ndigits, prefix


@lru_cache(None)
def smaller(b):
    assert b > 0 and b & (b-1) == 0
    y = 5**b
    F, E = y**4-1, y**4+1
    a = prefix(2*b, 4*b)
    K, P = -y**3+3*y**2-2, 9*y*y+2*y+6
    V = -5*y**3-37*y*y-11*y-23
    return y, F, E, a, K, P, V


@lru_cache(None)
def layer(b):
    y, F, E, a, K, P, V = smaller(b)
    A = prefix(4*b, 8*b)
    assert A == E*(y*y*a-F*prefix(2*b, 2*b))+K
    u = (1, 0, 1, 25-9*y, 100-22*y-5*y*y, K)
    v = (0, 1, -y-3, P, -V, E)
    w = (E, -K, 9*y*y-2*y-5, 37-5*y, 146, 0)
    dets = (1, -1, 81, -25, 146)
    assert all(E*x-K*z == h for x, z, h in zip(u, v, w))
    assert all(u[i]*v[i+1]-v[i]*u[i+1] == dets[i] for i in range(5))
    return y, F, E, A, a, K, P, V, u, v, w, dets


def coordinates(b, t, d, r):
    y, F, E, A, a, K, P, V, u, v, w, dets = layer(b)
    assert 0 <= t <= 2*b
    H, rem = divmod(r-K*d, E)
    assert rem == 0 and (H-y*y*a*d) % F == 0 and H % 5**t == 0
    assert depth(H, 2*b) == depth(r+2*d, 2*b)
    assert (H//(5**t)-5**(2*b-t)*a*d) % F == 0
    X = [x*d+z*H for x, z in zip(u, v)]
    assert X[0] == d and X[1] == H and X[-1] == r
    assert all(E*x == w0*d+v0*r for x, w0, v0 in zip(X, w, v))
    for i, det in enumerate(dets):
        assert det*d == v[i+1]*X[i]-v[i]*X[i+1]
        assert det*H == u[i]*X[i+1]-u[i+1]*X[i]
        assert det*r == w[i]*X[i+1]-w[i+1]*X[i]
    _, _, U, R, T, _ = X
    assert R == (25-9*y)*U+81*H
    assert 81*T == 25*U+(45*y+323)*R
    assert 25*r == (5*y-37)*T+146*R
    assert 25*d == P*T+V*R
    if min(b, t) >= 3 and d % 5:
        assert all(x % 5 for x in (d, U, r))
        assert R % 25 == T % 25 == 0 and all(x % 125 for x in (R, T))
        z = T//25
        assert depth(z+(2-11*(y//25))*r, 2*b-2)+2 == depth(H, 2*b)
        assert depth(R//25-(1-9*(y//25))*U, 2*b-2)+2 == depth(H, 2*b)
        assert 146*d*r == E*25*r*z+V*r*r
        assert (25*E*z+V*r) % 146 == 0
        assert ((100-22*y-5*y*y)*r-25*K*z-y*y*a*(25*E*z+V*r)) % (146*F) == 0
    return X


def crt_pair(x, m, y, n):
    assert gcd(m, n) == 1
    return (x+m*((y-x)*pow(m, -1, n) % n)) % (m*n)


def inverse(b, t, invert=None):
    """J/M with z = J (r/g) mod M, using only the smaller block."""
    assert b >= 4 and 2 <= t <= 2*b
    y, F, E, a, K, _, V = smaller(b)
    g = 6*b
    m = 2*F//g
    assert m*g == 2*F and gcd(m, 73) == gcd(E, 73) == 1
    # All the following products with a may be reduced before evaluation.
    A0 = (K+y*y*a*E) % (2*F)
    assert gcd(A0, 2*F) == g
    if invert is None:
        a_inv = pow(25*(A0//g), -1, m)
    else:
        a_inv = invert(25*(A0//g), m)
    j0 = (100-22*y-5*y*y-y*y*a*V)*a_inv % m
    j1 = -V*g*pow(25*E, -1, 73) % 73
    j2 = (11*(y//25)-2)*g
    j = crt_pair(j0, m, j1, 73)
    M = 73*m*5**(t-2)
    return crt_pair(j, 73*m, j2, 5**(t-2)), M


def lift(b, t, r, z):
    y, F, E, a, K, _, V = smaller(b)
    A = E*y*y*a+K
    d, rem = divmod(25*E*z+V*r, 146)
    assert rem == 0 and (r-A*d) % (F*E) == 0 and (r+2*d) % 5**t == 0
    return d


def hits(b, t, d, r, z):
    J, M = inverse(b, t)
    g = 6*b
    assert r % g == 0 and (z-J*(r//g)) % M == 0
    assert lift(b, t, r, z) == d
    for R, a in ((1,0), (-2, 7), (0,1)):
        lift(b, t, g*R, J*R-M*a)
    if 2*abs(r*z) >= g*M:
        return
    k, q = 0, abs(r//g)
    p = (J*q-(z if r>0 else -z))//M
    x, y = M, J
    f, l = 0, 1
    denominator = q//gcd(q,p)
    while l < denominator:
        quotient, rem = divmod(x, y)
        x, y = y, rem
        f, l = l, quotient*l+f
        k += 1
    assert l == denominator
    c, d0, nxt = cut(J, M, k)
    assert d0 == l and p*d0 == c*q
    print('reduced convergent B,t,index,next,gcd,floor', b, t, k, nxt,
          gcd(q,p), g*M//abs(r*z))
    if b == 32:
        print('J, M, p, q', J, M, p, q)


def witnesses():
    print('     B     t    lengths of d, H, U, R, T, r      raw corrected gcd')
    for n, t0, idx, s, bound in TESTS:
        b = n//2
        y, F, E, A, a, K, P, V, *_ = layer(b)
        D = F*E
        w = prefix(2*n-t0, t0) if t0 else 0
        c, d, _ = cut(A+w*D, D*5**t0, idx)
        c0 = 5**t0*c-d*w
        r = d*A-D*c0
        t = 2*n-s
        assert depth(r+2*d, 2*b) == t < 2*b
        X = coordinates(b, t, d, r)
        _, H, U, R, T, _ = X
        assert R == d*((P*A-(5*y-37))//E)-F*P*c0
        z = T//25
        raw = depth(z+2*r, 2*b)
        exact = depth(z+(2-11*(y//25))*r, 2*b)
        assert exact == t-2 and raw == min(t, b)-2
        assert 5**t*D//abs(d*r) == bound
        print(f'{b:6} {t:5}', ' '.join(f'{ndigits(abs(v)):5}' for v in X),
              f'{raw:5} {exact:5} {gcd(r,z):4}')
        hits(b, t, d, r, z)
        if n == 64:
            assert abs(r) == 1913621199093403739010076593135247929556416
            assert z == 3229349338358377251476294153798760816194328457
            assert 146*5**(t-2)*F//abs(r*z) == bound
            print('original reduced inverse floor', bound,
                  'unshifted', 146*F//abs(r*z))


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    rng = Random(146)
    tests = 0
    for k in range(8):
        b = 1 << k
        y, F, E, A, a, K, *_ = layer(b)
        for t in range(2*b+1):
            for _ in range(3):
                d = rng.randrange(-F, F)
                h = 5**(2*b-t)*a*d % F + F*rng.randrange(-3, 4)
                r = K*d+E*5**t*h
                assert (r-A*d) % (E*F) == 0 and (r+2*d) % (5**t) == 0
                X = coordinates(b, t, d, r)
                assert X[1] == 5**t*h
                if b >= 4 and t >= 2:
                    J, M = inverse(b, t)
                    assert X[4] % 25 == 0 and r % (6*b) == 0
                    assert (X[4]//25-J*(r//(6*b))) % M == 0
                    assert lift(b, t, r, X[4]//25) == d
                    lift(b, t, 6*b, J)
                    lift(b, t, 0, M)
                tests += 1
    print('integer layer tests', tests)
    witnesses()
    print('All checks passed.')


if __name__ == '__main__':
    main()

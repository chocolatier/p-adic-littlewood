"""Integer identities behind DUAL-SPARSE5, FINITE5 and the endpoint counts.

Run python -B lifting/dual_sparse5.py. Pure standard-library checks.
"""
from collections import defaultdict
from random import Random

from five import digit
from inverse5 import C, G, INV
from lattice5 import prefix
import vector_masks5 as masks


def v2(n):
    return (n & -n).bit_length()-1 if n else 10000


def coeffs(k):
    # Direct construction by cyclically repeating the signed upper layers.
    n = 1 << k
    full = [0]*(4*n)
    layers = []
    for i in range(k):
        e = 1 << i
        j = max(0, i+3-k)
        mask = list(reversed(INV[j][1]))
        mask += [-a for a in mask]
        layer = [0]*(4*n)
        for t in range(1, 4*n//e+1):
            a = G[j]*4**i*mask[(t-1) % 8]
            layer[t*e-1] = a
            full[t*e-1] += a
        layers.append(layer)
    return full, layers


def signed_shift(x):
    return x[1:]+[-x[0]]


def poly(v, f):
    a = [0]*4
    for c in f:
        a = [x+c*y for x, y in zip(a, v)]
        v = signed_shift(v)
    return a


def fourier(k, full, layers, ell, B, inputs):
    n = 1 << k
    delta = n//(B << ell)
    R = 4*B
    mu = defaultdict(int)
    nu = defaultdict(int)
    raw = [0]*R
    for v, w in inputs:
        mu[v % B] += w
        hi = 0
        for j in range(1, R+1):
            index = (delta*(v+j)-1) % (4*n)
            raw[j-1] += w*full[index]
            if (v+j) % B == 0:
                hi += sum(layer[index] for layer in layers[k-ell:])
        assert v2(hi) >= v2(G[0]*(B*delta)**2)-2
        nu[v % B] += hi*w
    count = 0
    b = B
    while b >= 8:
        actual = [0]*b
        for j, value in enumerate(raw, 1):
            actual[-j % b] += value
        for u in range(b//8):
            def diff(data):
                return [data[i]-data[i+b//2] for i in range(u, b//2, b//8)]
            x, y = diff(mu), diff(nu)
            fx = poly(x, [20, 50, 125, -8])
            assert poly(fx, [0, 2, -5]) == [641*t for t in x]
            c = R*G[0]*delta**2*b//32
            p = diff(actual)
            assert p == [v+c*t for v, t in zip(y, fx)]
            # Multiply the inhomogeneous equation by 2S-5S^2.
            assert poly([x1-y1 for x1, y1 in zip(p, y)], [0, 2, -5]) == [641*c*t for t in x]
            count += 1
        b //= 2
        for data in (mu, nu):
            for i in range(b):
                data[i] += data[i+b]
    return count


def conv(x, y):
    z = [0]*len(x)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[(i+j) % len(x)] += a*b
    return z


def evalpoly(P, T):
    z = 0
    for a in reversed(P):
        z = z*T+a
    return z


def inverse_poly(J):
    V = [0]*(4*J)
    for i in range(v2(J)):
        j = max(0, i+3-v2(J))
        e = 1 << i
        for q in range(J//e):
            for a, x in enumerate(INV[j][1]):
                V[e*(4*q+a)] += (-1)**q * G[j] * 4**i * x
    return V


def polynomial_check(J, rnd):
    # Multiples of X^4-1 remove the lower layers identically. Reconstruct
    # the multiple 9 C J^2 of the multiplier without modular division.
    u = [digit(6*J-i, False) for i in range(4*J)]
    V = inverse_poly(J)
    ncheck = 0
    for m in (0, 1, 3, J-1, 2*J-5):
        Q = [0]*(4*J)
        for i in range(m+1):
            c = rnd.randrange(-7, 8) if i != m else 1
            Q[i] -= c
            Q[i+4] += c
        P = conv(u, Q)
        assert all(sum(P[a::4]) == 0 for a in range(4))
        assert conv(V, P) == [9*C*J*J*x for x in Q]
        for n in (1, 4, 16):
            T = 5**n
            D = T**(4*J)-1
            A = prefix(2*n*J, 4*n*J)
            assert (A*evalpoly(Q, T)-evalpoly(P, T)) % D == 0
            ncheck += 1
    return ncheck


def finite_check(N, t):
    # At every degree below 4N+t, test (4) over F5 by reducing the
    # equations for Q=(X^4-1)P. Independent of the Fourier calculation.
    s = 2*N-t
    def letter(j):
        return digit(j if j <= 2*N else 2*N+1+(j-2*N-1) % (4*N), False)
    diff = [(letter(j+4)-letter(j)) % 5 for j in range(s+1, s+2*(4*N+t)+5)]
    checked = 0
    for d in range(4, 4*N+t):
        A = [diff[i:i+d-3] for i in range(d)]
        for i in range(d-3):
            pivot = next(j for j in range(i, d) if A[j][i])
            A[i], A[pivot] = A[pivot], A[i]
            row = A[i]
            inv = pow(row[i], -1, 5)
            for j in range(i+1, d):
                c = A[j][i]*inv % 5
                if c:
                    A[j] = [(x-c*y) % 5 for x, y in zip(A[j], row)]
        checked += 1
    return checked


def endpoints():
    table = masks.costs(17)
    charged = {2: table[2]}
    def charge(a, b):
        types = set(a[1:3]+b[1:3])
        return int('C' in types and types <= {'A', 'C'})
    for d in range(3, 18):
        old = charged[d-1]
        charged[d] = {
            s: min(old[a]+old[b]+(charge(a, b) if d == 3 else 0)
                   for a, b in masks.cancellation_moves(s)) for s in masks.STATES}
    masks.ordered_audit(table, charged)
    for ell, q, pair in [(3, 6, (84, 216)), (2, 8, (214, 542)), (1, 10, (520, 1338))]:
        h = masks.base.first(charged[q+2])
        a = masks.base.active(charged[q+7])
        m = ell*2**(ell+2+q)
        assert (h, a) == pair and h <= a and m <= 8192
        print('ell', ell, 'q', q, 'first/early', h, a, 'max degree', m, 'terms <=', h-1)


def main():
    rnd = Random(641)
    total = 0
    for k in range(6, 13):
        full, layers = coeffs(k)
        for ell in (1, 2, 3):
            for l in range(3, min(k-ell, 7)+1):
                B = 2**l
                rows = [(rnd.randrange(4*B*2**ell), rnd.randrange(-50, 51)) for _ in range(12)]
                total += fourier(k, full, layers, ell, B, rows)
                for v in (0, 1, B-1, B, 4*B*2**ell-1):
                    total += fourier(k, full, layers, ell, B, [(v, 1)])
    print('Fourier lists checked', total)
    print('coarse polynomial evaluations checked',
          sum(polynomial_check(j, rnd) for j in (8, 16, 32, 64, 128)))
    print('finite F5 rank checks', sum(finite_check(n, t)
          for n in (1, 2, 4, 8) for t in range(n+1)))
    endpoints()
    print('All checks passed.')


if __name__ == '__main__':
    main()

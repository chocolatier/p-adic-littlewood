"""Finite sanity checks for FILLINGS.md, using exact integers."""
from itertools import combinations, product


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def adj(x):
    a, b, c, d = x
    return d, -b, -c, a


def tr(x):
    return x[0]+x[3]


def det(x):
    a, b, c, d = x
    return a*d-b*c


def inv(x):
    assert abs(det(x)) == 1
    return tuple(det(x)*z for z in adj(x))


def mat(w):
    x = (1, 0, 0, 1)
    for d in w:
        x = mul(x, (d, 1, 1, 0))
    return x


def run():
    words = [w for i in range(1, 6) for w in product((1, 2, 3), repeat=i)]
    count = torsion = 0
    for x, y in combinations(words, 2):
        if x[0] == y[0] or x[-1] == y[-1]:
            continue
        X, Y = mat(x), mat(y)
        trace = tr(mul(X, adj(Y)))
        count += 1
        if len(x) == len(y) == 2:
            assert trace == 2+(x[0]-y[0])*(x[-1]-y[-1])
        if len(x) >= 3:
            M, N = mat(x[1:-1]), mat(y[1:-1])
            m, r, s, _ = M
            n, u, v, _ = N
            left = m*n*(x[0]-y[0])+n*s-m*v
            right = m*n*(x[-1]-y[-1])+n*r-m*u
            assert m*n*trace == left*right+det(M)*n*n+det(N)*m*m
            if (1,) not in (x[1:-1], y[1:-1]):
                assert abs(trace) >= 2
            if len(x) == len(y) == 3 and x[1] == 1:
                e, f = x[0]-y[0]+1, x[2]-y[2]+1
                assert trace == (e*f-1)*y[1]-e-f
        if trace == 0:
            torsion += 1
            for i in range(5):
                A = mul(Y, inv(X))
                X1, Y1 = mul(Y, X), mul(X, X)
                assert mul(Y1, inv(X1)) == inv(A)
                assert tr(X1) == tr(X)*tr(mul(A, X))
                X, Y = X1, Y1
    print(f"{count} pairs, {torsion} involution pairs checked through five levels")


if __name__ == "__main__":
    run()

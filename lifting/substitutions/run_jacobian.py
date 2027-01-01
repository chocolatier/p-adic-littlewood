"""Check the finite-order table of RUN-JACOBIAN.md in exact quadratic rings.

Run python -B run_jacobian.py. No external packages are used.
"""
from fractions import Fraction
from itertools import product


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def scale(k, x):
    return k*x[0], k*x[1]


def signs(values):
    return tuple(scale(k, v) for v in values for k in (1, -1))


ZERO, ONE, X = (0, 0), (1, 0), (0, 1)


def check(q, ring):
    # X^2 = A X + B. In the order-three case, test both possible fields.
    A, B = {4: (0, 2), 5: (1, 1)}[ring]

    def mul(x, y):
        a, b = x
        c, d = y
        return a*c+B*b*d, a*d+b*c+A*b*d

    def powers(t):
        f, g = ZERO, ONE
        a, b = (2, 0), t
        out = []
        for _ in range(4*q):
            out.append((f, a))
            f, g = g, add(mul(t, g), scale(-1, f))
            a, b = b, add(mul(t, b), scale(-1, a))
        assert out[:2*q] == out[2*q:]
        assert all((out[j][0] == ZERO) == (j % q == 0) for j in range(2*q))
        return out

    inputs = {3: (ONE,), 4: (X,), 5: (X, (-1, 1))}
    traces = (ZERO,) + signs(inputs[3]+inputs[ring])
    exponents = [j for j in range(2*q) if j % q]
    cases = excluded = incompatible = 0
    for t in signs(inputs[q]):
        table = powers(t)
        for i, j, r in product(exponents, exponents, traces):
            f, a = table[i]
            g, b = table[j]
            # Both powered generators are projective involutions.
            if a == b == ZERO:
                assert q == 4 and i % 4 == j % 4 == 2
                excluded += 1
                continue
            left = mul(f, add(scale(2, a), scale(-1, mul(b, r))))
            right = mul(g, add(scale(2, b), scale(-1, mul(a, r))))
            cases += 1
            assert left != ZERO or right != ZERO
            if left == ZERO or right == ZERO:
                continue
            # Vanishing would require u/v = -right/left, a positive rational.
            if left[0]*right[1] != left[1]*right[0]:
                continue
            k = int(left[0] == 0)
            ratio = Fraction(-right[k], left[k])
            if ratio > 0:
                assert ratio == 1 and i % q != j % q
                incompatible += 1
    print(f'q={q}, ring={ring}: {cases} cases, {excluded} double involutions'
          f' excluded, {incompatible} positive ratios all force u=v'
          ' with incompatible residues.')


def main():
    for q, ring in ((3, 4), (3, 5), (4, 4), (5, 5)):
        check(q, ring)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()

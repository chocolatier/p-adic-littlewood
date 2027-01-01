"""Exact integer checks of the common divisor in INVERSE5, §§5–6."""
from math import prod
from random import Random

from lattice5 import INV


def series(n, real):
    # Coefficients at infinity in ascending strictly negative index.
    f = (INV[0][1] if real else (20, 50, 125, -8))[::-1]
    h = [0]*(n+1)
    a = 1
    while a <= n:
        for i in range(a, n+1, a):
            j = i//a-1
            h[i] += (1 if j % 8 < 4 else -1)*a*a*f[j % 4]
        a *= 2
    return h


def det(mat):
    # Exact Bareiss determinant with pivoting.
    a = [row[:] for row in mat]
    p = s = 1
    for i in range(len(a)-1):
        j = next((j for j in range(i, len(a)) if a[j][i]), None)
        if j is None:
            return 0
        if j != i:
            a[i], a[j] = a[j], a[i]
            s *= -1
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                a[j][k], r = divmod(a[j][k]*a[i][i]-a[j][i]*a[i][k], p)
                assert r == 0
        p = a[i][i]
    return s*a[-1][-1]


def trial(rng, h, l, w, complete):
    m = l.bit_length()-3
    rows = list(range(1, l+1))
    rng.shuffle(rows)
    if not complete:
        rows = rows[:rng.randrange(1, l+1)]
    assert sum(abs(z) for z in h[1:w+2*l+1]) <= 250*(w+2*l)**2
    orig = [h[w+i:w+i+l+1] for i in rows]
    new = []
    power = 0
    for a, i in enumerate(rows):
        v, j = max([((abs(i-u) & -abs(i-u)).bit_length()-3, b)
                    for b, u in enumerate(rows[:a])] + [(0, 0)])
        assert 0 <= v <= m
        row = orig[a]
        if v:
            row = [x-y for x, y in zip(row, orig[j])]
        scale = 4**v
        assert all(x % scale == 0 for x in row)
        new.append([x//scale for x in row])
        power += v
    assert m*len(rows)-power <= 2*l
    assert prod(sum(map(abs, row)) for row in new)*l**(2*len(rows)) <= (
        (2048000**l)*(l+w)**(2*len(rows)))
    tests = 0
    for _ in range(2):
        cols = rng.sample(range(l+1), len(rows))
        x, y = (det([[row[j] for j in cols] for row in mat])
                for mat in (orig, new))
        assert x == 4**power * y
        tests += 1
    return tests, power


def main():
    if not __debug__:
        raise RuntimeError("Keep assertions enabled.")
    rng = Random(641)
    for real in (False, True):
        count = pmax = 0
        for l in (4, 5, 8, 13, 16, 24, 31, 32, 48, 63, 64):
            for w in (0, 1, 3*l, 32*l, 2**14-l):
                h = series(w+2*l, real)
                for full in (False, True):
                    t, p = trial(rng, h, l, w, full)
                    count += t
                    pmax = max(pmax, p)
        print('real' if real else '5-adic', 'minor identities', count,
              'largest tested common divisor 4^'+str(pmax))
    print('All integer row and minor checks passed.')


if __name__ == '__main__':
    main()

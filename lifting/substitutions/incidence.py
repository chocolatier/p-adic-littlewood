"""Arithmetic checks for NONSINGULAR.md. Use python -B incidence.py --check.

For a substitution, supply its images in alphabetical order, on the initial
lowercase letters a,b,... . The test does not check a coding for periodicity.
"""
import argparse
from fractions import Fraction
from itertools import product
from math import isqrt
from string import ascii_lowercase


def prime_factors(n):
    if n < 1:
        raise ValueError("positive integer required")
    q = 2
    while q*q <= n:
        if n % q == 0:
            yield q
            while n % q == 0:
                n //= q
        q += 1
    if n > 1:
        yield n


def determinant(matrix):
    a = [list(map(Fraction, row)) for row in matrix]
    d = Fraction(1)
    for j in range(len(a)):
        i = next((k for k in range(j, len(a)) if a[k][j]), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d = -d
        pivot = a[j][j]
        d *= pivot
        for k in range(j+1, len(a)):
            t = a[k][j]/pivot
            a[k] = [u-t*v for u, v in zip(a[k], a[j])]
    assert d.denominator == 1
    return int(d)


def rank_mod(matrix, p):
    a = [[x % p for x in row] for row in matrix]
    k = 0
    for j in range(len(matrix)):
        i = next((h for h in range(k, len(a)) if a[h][j]), None)
        if i is None:
            continue
        a[i], a[k] = a[k], a[i]
        inv = pow(a[k][j], -1, p)
        for h in range(k+1, len(a)):
            t = (a[h][j]*inv) % p
            a[h] = [(u-t*v) % p for u, v in zip(a[h], a[k])]
        k += 1
    return k


def multiply(a, b, reduce):
    cols = list(zip(*b))
    return tuple(tuple(reduce(sum(x*y for x, y in zip(row, col)))
                       for col in cols) for row in a)


def primitive(a):
    # Boolean supports repeat if no positive power ever occurs.
    b = tuple(tuple(int(bool(x)) for x in row) for row in a)
    power = b
    seen = set()
    while power not in seen:
        if all(all(row) for row in power):
            return True
        seen.add(power)
        power = multiply(power, b, bool)
    return False


def stable_rank(a, p):
    power = a
    for _ in range(len(a)-1):
        power = multiply(power, a, lambda x: x % p)
    return rank_mod(power, p)


def test_matrix(matrix, p):
    if p < 2 or list(prime_factors(p)) != [p]:
        raise ValueError("p must be prime")
    bad = [q for q in prime_factors(6*(p*p-1)) if stable_rank(matrix, q)]
    det = determinant(matrix)
    ok = not bad and det != 0 and p % 5 not in (1, 4)
    return ok, det, bad


def pair_components(images):
    # The legal pairs are internal pairs and their iterated boundary images.
    n = len(images)
    pairs = {(i, j) for row in images for i, j in zip(row, row[1:])}
    while True:
        after = pairs | {(images[i][-1], images[j][0]) for i, j in pairs}
        if after == pairs:
            break
        pairs = after
    classes = list(range(2*n))
    for i, j in pairs:
        a, b = classes[i], classes[n+j]
        classes = [a if v == b else v for v in classes]
    return len(set(classes))


def inspect(words, p):
    n = len(words)
    alphabet = ascii_lowercase[:n]
    if not (2 <= n <= 26) or any(not w or not set(w) <= set(alphabet) for w in words):
        raise ValueError("use nonempty words on the first n lowercase letters")
    images = [[alphabet.index(c) for c in word] for word in words]
    matrix = tuple(tuple(row.count(j) for j in range(n)) for row in images)
    prim = primitive(matrix)
    ok, det, bad = test_matrix(matrix, p)
    components = pair_components(images)
    fixed = [alphabet[i] for i in range(n) if images[i][0] == i]
    print(f'p={p}, M={matrix}, det={det}, rank(M^r mod p)={stable_rank(matrix, p)}')
    print(f'  primitive={prim}, fixed starts={fixed}, pair components={components},'
          f' failed nilpotence primes={bad}, prime allowed={p % 5 not in (1, 4)}')
    if prim and ok:
        assert components == 1
    if prim and ok and fixed:
        print('  PASS subject to a nonerasing, non-eventually-periodic coding.')
    else:
        print('  Inconclusive for this presentation.')
    return prim and ok and bool(fixed)


def check():
    for p in (2, 3, 5, 7, 17):
        assert list(prime_factors(6*(p*p-1))) == [2, 3]
    print('The required nilpotence primes for 2, 3, 5, 7, 17 are 2 and 3.')
    for k in (1, 5):
        words = ('a'*6+'b'*6, 'b'*(6*(k+1))+'a'*6)
        assert inspect(words, 5)
    words = ('a'*12+'b'*6+'c'*6, 'b'*12+'c'*6+'a'*6, 'c'*54+'a'*6+'b'*6)
    assert inspect(words, 5)
    ternary = ((12, 6, 6), (6, 12, 6), (6, 6, 54))
    assert determinant(ternary) == 5400 and stable_rank(ternary, 5) == 2
    assert not test_matrix(ternary, 11)[0]
    assert not test_matrix(((6, 6), (12, 12)), 5)[0]
    assert not test_matrix(((1, 1), (1, 0)), 5)[0]
    passed = [0, 0, 0]
    irrational = 0
    for a, b, c, d in product(range(1, 13), repeat=4):
        m = ((a, b), (c, d))
        ok, det, _ = test_matrix(m, 5)
        assert det == a*d-b*c
        assert ok == (det != 0 and det % 6 == (a+d) % 6 == 0)
        if ok:
            passed[stable_rank(m, 5)] += 1
            disc = (a-d)**2+4*b*c
            irrational += isqrt(disc)**2 != disc
            images = [[0]*a+[1]*b, [1]*d+[0]*c]
            assert pair_components(images) == 1
    print('Positive 2-by-2 matrices with entries 1..12 at p=5:')
    print(f'  {sum(passed)} pass, counts by stable rank 0,1,2 = {passed}.')
    print(f'  {irrational} passing matrices have irrational Perron root.')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prime', type=int, default=5)
    parser.add_argument('--check', action='store_true')
    parser.add_argument('images', nargs='*')
    args = parser.parse_args()
    if args.check:
        check()
    if args.images:
        inspect(args.images, args.prime)
    elif not args.check:
        parser.error("supply substitution images or --check")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use assertions enabled.')
    main()

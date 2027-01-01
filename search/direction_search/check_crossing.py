"""Finite exact-arithmetic audit of DIRECTION-SEARCH.md's crossing filter.

Compare two first-failure searches on all residue orbits for each sample
period. The independent search uses primitive first columns in a lattice
basis, including columns nonprimitive in the ambient integer lattice.
"""

from fractions import Fraction
from math import gcd, isqrt
from random import Random


def cf_tail(word, start, step, length):
    x = Fraction(1, 2)
    for i in range(length - 1, -1, -1):
        x = 1 / (word[(start + step * i) % len(word)] + x)
    return x


def canonical(row, p, modulus):
    x, y = row
    if x % p:
        return 1, y * pow(x, -1, modulus) % modulus
    return x * pow(y, -1, modulus) % modulus, 1


def orbits(word, p, modulus):
    unseen = {(0, (1, z)) for z in range(modulus)}
    unseen.update((0, (z, 1)) for z in range(0, modulus, p))
    while unseen:
        start = min(unseen)
        point = start
        cycle = []
        while True:
            unseen.discard(point)
            cycle.append(point)
            i, (x, y) = point
            point = ((i + 1) % len(word), canonical((word[i] * x + y, x), p, modulus))
            if point == start:
                break
        yield cycle


def direct(row, p, q, cap, a, right, left):
    """Enumerate bounded first columns in the actual index-q lattice."""
    x, y = row
    height = 2 * isqrt(q) + 3
    theta, eta = a + right, -left
    # V sends coordinates (m,n) to (q*m + k*n,n), up to swapping rows.
    swap = x % p == 0
    if swap:
        x, y = y, x
    k = -y * pow(x, -1, q) % q
    for n in range(-height, height + 1):
        for big in range((k * n + height) % q - height, height + 1, q):
            m = (big - k * n) // q
            if gcd(m, n) != 1:
                continue
            # Pick (r,v) with m*v - n*r = 1 and form V*(r,v).
            if n:
                v = pow(m, -1, abs(n))
                r = (m * v - 1) // n
            else:
                r, v = 0, m
            s, t = big, n
            b, c = q * r + k * v, v
            if swap:
                s, t, b, c = t, s, c, b
            assert abs(s * c - t * b) == q
            assert (row[0] * s + row[1] * t) % q == 0
            assert (row[0] * b + row[1] * c) % q == 0
            u = (c * theta - b) / (s - t * theta)
            w = (c * eta - b) / (s - t * eta)
            if u < w:
                u, w = -u, -w
            assert u.denominator > 1 and w.denominator > 1
            if u // 1 + (-w) // 1 > cap:
                return True
    return False


def crossing(row, q, cap, a, right, left):
    x, y = row
    if x % q == 0 and q * (a + right) // 1 + q * left // 1 > cap:
        return True
    for t in range(1, q // (cap + 1) + 2):
        if t * t * (cap + 1) >= q * (cap + 2):
            break
        for s in range(1, a * t):
            u = a * t - s
            if s * u * (cap + 1) >= a * q:
                continue
            if gcd(s, t) != 1 or (x * s + y * t) % q:
                continue
            c = -pow(s, -1, t)
            first = q * (1 / (u + t * right) - c) // t
            second = q * (1 / (s + t * left) + c) // t
            if first + second > cap:
                return True
    return False


def main():
    rng = Random(914)
    total = passed = levels = cuts = 0
    for p, depth in ((2, 4), (3, 3), (5, 2), (7, 2)):
        final = p**depth
        length, lo, hi = 0, 0, 1
        while hi <= final:
            length, lo, hi = length + 1, hi, lo + hi
        for cap in (2, 3, 5, 8, 12, 16, 24, 40, 60):
            periods = [[1], [1, 2], [1, cap, 1, 2]]
            periods.extend([rng.randint(1, cap) for _ in range(n)] for n in (2, 3, 5))
            for word in periods:
                tails = {
                    m: [(a, cf_tail(word, i + 1, 1, m), cf_tail(word, i - 1, -1, m))
                        for i, a in enumerate(word)]
                    for m in (length, 60)
                }
                for cycle in orbits(word, p, final):
                    total += 1
                    for j in range(1, depth + 1):
                        levels += 1
                        cuts += len(cycle)
                        q = p**j
                        brute = any(direct(row, p, q, cap, *tails[60][i])
                                    for i, row in cycle)
                        filtered = []
                        for i, row in cycle:
                            value = crossing(row, q, cap, *tails[60][i])
                            assert value == crossing(row, q, cap, *tails[length][i])
                            filtered.append(value)
                        assert brute == any(filtered), (p, depth, cap, word, cycle[0], j)
                        if brute:
                            break
                    else:
                        passed += 1
    print(f"checked {total} cycles, {levels} cycle depths, {cuts} cut tests")
    print(f"{passed} cycles passed all requested depths")


if __name__ == "__main__":
    main()

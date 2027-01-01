"""All shifts at the original size, and the limiting optimal phase.

For denominators below 5^193, classify the reduced fractions with score
below 1/100000. The extra digits ensure a uniform strict comparison.
"""
from math import gcd, isqrt

from witness5 import a, block, digits, value, witness


def windows(width):
    b = 1 << (width-1).bit_length()
    w = [a(i) for i in range(1, 4*b+width)]
    for s in range(4*b):
        h = s//b+1
        pos = h*b-1-s
        x = w[s:s+width]
        if pos >= width:
            yield s, value(x)
        else:
            # The possible letters on the grid were classified in seeds.py.
            seen = {}
            for k in range(5):
                seen.setdefault(a(h+4*k), k)
            for v, k in seen.items():
                x[pos] = v
                yield s+4*b*k, value(x)


def scan(n=193, threshold=100000, extra=22):
    width = 2*n+extra
    bound = 5**n
    B = 5**width
    assert threshold**2 * bound**2 < B
    found = []
    count = visited = 0
    for s, v in windows(width):
        count += 1
        r, t, old, d = B, v, 0, 1
        while d < bound:
            assert t
            j, rem = divmod(r, t)
            visited += 1
            if j >= threshold-2 and d % 5:
                # Legendre reduces the exact prefix search to convergents.
                # If B/(dt)>threshold-1, floor(r/t)>=threshold-2.
                if threshold*d*(t-d) <= B:
                    assert threshold*d*(t+d) < B
                    c = (d*v+B//2)//B
                    assert gcd(c, d) == 1 and abs(d*v-c*B) == t
                    lo = (B-1)//(d*(t+d))
                    hi = B//(d*(t-d))
                    assert lo == hi
                    multiples = [k for k in range(1, isqrt(lo//threshold)+1)
                                 if k*k*threshold <= lo and k*d < bound and k % 5]
                    found.append((s, d, c, lo, multiples))
            r, t, old, d = t, rem, d, old+j*d
    return found, count, visited


def phase(n):
    """The optimal 2-adic phase for shifts congruent to 121 mod 4096."""
    z = 4096-7*n
    return (2 if z//(z & -z) % 8 == 1 else
            3 if z//(z & -z) % 8 == 5 else 0)


def check():
    d, c = witness()
    found, count, visited = scan()
    print('Prefix classes', count, 'convergents', visited)
    assert count == 4088 and visited == 1073640
    assert [(s, len(digits(q)), lo, ks) for s, q, _, lo, ks in found] == [
        (121, 193, 21696637, [1, 2, 3, 4]),
        (122, 193, 4339327, [1, 2, 3, 4]),
        (123, 193, 867865, [1, 2]),
        (124, 193, 173573, [1]),
        (2271, 161, 142962, [1])]
    for s, q, center, lo, ks in found:
        print(f's={s} length={len(digits(q))} floor(1/score)={lo} multiples={ks}')
        if s <= 124:
            assert q == d and center == 5**(s-121)*c-block(121, s-121)*d
    assert all(a(512+2048*j) == (2 if not j % 2 else 3) for j in range(100))
    # First mismatch between consecutive improving shifts.
    for m in range(7):
        k = (8**m-1)//7
        shift = 4096*k
        next_shift = shift+4096*8**m
        first = 1024*(3*8**m+4)//7
        assert a(first+shift) == 2 and phase(first) == a(first+next_shift) == 3
        # Off the 1024-grid all choices coincide. Larger tests use samples.
        for n in range(1024, min(first, 1024*5000), 1024):
            assert a(n+shift) == phase(n)
        print(f'm={m} shift={121+shift} first different absolute digit={first}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    check()

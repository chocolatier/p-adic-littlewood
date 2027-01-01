"""Finite comparisons for both extrema of all base-5 shift classes.

Run with Python 3.10+ from anywhere. Only the optional --scan cross-check
imports the project's existing scan of all denominators below 5**193.
"""
from pathlib import Path
import sys


def a(n):
    # The assigned value at zero belongs to the singular *minimum* only.
    if n == 0:
        return 0
    return {1: 2, 5: 3}.get((n // (n & -n)) % 8, 0)


def prefix(h, k, n):
    return tuple(a(i+4*k) for i in range(h, h+n))


def certify():
    for h in range(1, 5):
        candidates = [(prefix(h, k, 13-h), k % 8) for k in range(320)]
        for v in sorted({word[0] for word, _ in candidates}):
            result = []
            for choose in (min, max):
                best = choose(w for w, _ in candidates if w[0] == v)
                forced = {r for w, r in candidates if w == best}
                assert len(forced) == 1
                r = forced.pop()
                conditional = (h+4*r) % 8 == 0
                assert conditional == (h == 4 and choose == min)
                if conditional:
                    assert r == 7
                result.append(r)
            print("fixed digit", h, v, *result)
    # length, forced residue, successor state for h = 1, 2, 3, 4
    rules = {min: [(4, 0, 1), (7, 7, 4), (6, 7, 4), (5, 7, 4)],
             max: [(6, 1, 1), (11, 2, 2), (3, 4, 3), (2, 4, 3)]}
    for choose, rows in rules.items():
        for h, (n, r, next_h) in enumerate(rows, 1):
            # Write k=u+64m. Only multiples of 64 can vary in this
            # comparison. The proof in EXTREMA5.md covers all m >= 0.
            assert h+n-1 <= 12
            candidates = [(prefix(h, u+64*m, n), u % 8)
                          for u in range(64) for m in range(5)]
            best = choose(word for word, _ in candidates)
            assert {s for word, s in candidates if word == best} == {r}
            assert (h+4*r+7)//8 == next_h
            print(h, choose.__name__, ''.join(map(str, best)), r, next_h)
    # Every prefix of an extremum beats all actual sampled prefixes.
    for h in range(1, 5):
        low = prefix(h, 0 if h == 1 else -1, 96)
        r = rules[max][h-1][1]
        high = tuple(a(4*r-7*i) for i in range(h, h+96))
        assert all(low <= prefix(h, k, 96) <= high for k in range(512))
    for m in range(1, 4):
        scale = 1024*8**m
        # A finite regression check, independent of the proof for all m.
        assert all(a(t+12*scale) == a(t) for t in range(-1824, scale))
        assert a(13*scale) == 3 and a(scale) == 2
    print("All state comparisons and singular phase checks passed.")


def check_scan():
    sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'lifting'))
    from envelope5 import scan
    rows, _, _ = scan()
    assert [row[0] for row in rows] == [121, 122, 123, 124, 2271]
    s, d, c, inverse, _ = rows[-1]
    v = 0
    for j in range(1, 409):
        v = 5*v + a(s+j)
        assert a(s+j) == a(j-1825)
    b = 5**408
    lo = d*(d*v-c*b)
    hi = lo+d*d
    assert 0 < lo < hi and 2*hi < b
    assert inverse == 142962 and inverse*hi < b < (inverse+1)*lo
    print("s=2271: positive residual, floor of inverse score 142962")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    certify()
    if '--scan' in sys.argv:
        check_scan()

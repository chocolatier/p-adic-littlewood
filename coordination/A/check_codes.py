"""Replay all lower certificates via direct cumulative conjugation.

Python 3, standard library only. The script checks finite matrix data.
See SHARPNESS.md for the infinite-word and window arguments.
"""
from pathlib import Path
import json

DATA = Path(__file__).resolve().parents[2] / "results"
I = (1, 0, 0, 1)
DOUBLE = dict(D=(2,0,0,1), A=(2,1,0,1), W=(1,1,1,-1),
              F=(1,0,0,2), S=(1,0,-1,2))
EXPECTED = {2: {2:1, 3:3, 4:5, 6:8, 7:15, 8:21, 9:29, 10:30,
                11:31, 12:41, 15:43}, 3:{12:25}, 5:{11:15}, 7:{9:11},
            11:{8:9}, 13:{8:9}, 17:{7:8}, 19:{7:8}, 23:{6:8},
            29:{5:7}, 31:{5:6}}


def check(ok):
    if not ok:
        raise ValueError("invalid certificate")


def times(m, n):
    a,b,c,d = m
    e,f,g,h = n
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def product(word):
    r = I
    for digit in word:
        r = times(r, (digit,1,1,0))
    return r


def det(m):
    a,b,c,d = m
    return a*d-b*c


def decode(pj, original, cap):
    a,b,c,d = pj
    r = times(times(pj, original), (d,-b,-c,a))
    check(all(v % det(pj) == 0 for v in r))
    r = tuple(v // det(pj) for v in r)
    digits = []
    while r != I:
        a,b,c,d = r
        check(min(r) >= 0 and 2*c+d > 0)
        # The cylinder with completion z = 2 determines its first digit.
        k = (2*a+b) // (2*c+d)
        check(1 <= k <= cap)
        digits.append(k)
        r = (c,d,a-k*c,b-k*d)
    check(digits and times(product(digits), pj) == times(pj, original))
    return digits


def check_alignment(x, y):
    length = len(x)
    pairs = (x+x, x+y, y+x, y+y)
    for h in range(1, length):
        edges = {i for i,w in enumerate(pairs) if w[h:h+length] in (x,y)}
        check(edges <= {0,3} or edges <= {1,3})
    for d in range(1, length//2+1):
        check(all(w[:-d] != w[d:] for w in (x,y)))
    for w in pairs:
        for d in range(1,len(w)//10+1):
            for r in range(len(w)-10*d+1):
                check(w[r:r+9*d] != w[r+d:r+10*d])


def check_source():
    # Regression for the sparse edits. Flipping at 4**k itself creates 0000.
    length = 4**9
    word = bytearray(48 + i.bit_count() % 2 for i in range(length))
    expected = []
    for k in range(3, 9):
        m = 4**k
        check(word[m+6:m+11] == b'10011')
        word[m+9] = 48
        expected.append(m+7)
    check(b'111' not in word and b'0000' not in word)
    check([j for j in range(length) if word.startswith(b'000', j)] == expected)
    print("Sparse source markers PASS")


def main():
    check_source()
    seen = set()
    for filename in ["loops.json", "odd-loops.json"]:
        for row in json.loads((DATA / filename).read_text(encoding="ascii")):
            p, c, n = row.get("p", 2), row["C"], row["N"]
            check(EXPECTED[p][c] == n and (p,c) not in seen)
            seen.add((p,c))
            states = ([DOUBLE[z] for z in row["states"]] if p == 2
                      else row["matrices"])
            check(len(states) == n - 1)
            words = [[int(z, 16) for z in row[k]] for k in ("a", "b")]
            check(all(1 <= z <= c for w in words for z in w))
            pj = I
            lengths = []
            for j,m in enumerate([I] + states):
                check(abs(det(m)) == (p if j else 1))
                pj = times(m, pj)
                check(abs(det(pj)) == p**j and any(v % p for v in pj))
                u,v = (decode(pj, product(w), c) for w in words)
                check(u+v != v+u)
                check_alignment(bytes(u+v), bytes(v+u))
                lengths.append(len(u+v))
            print(f"p={p:2} C={c:2} N={n:2} L0={lengths[0]:3} "
                  f"maxL={max(lengths):3} PASS")
    check(seen == {(p,c) for p in EXPECTED for c in EXPECTED[p]})


if __name__ == "__main__":
    main()

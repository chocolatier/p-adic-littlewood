"""Exact reconstruction of the 0,2,3 Lai–Sprang witness and its carry walls.

Run from the repository root with python lifting/witness5.py.
Use --data to rebuild the accompanying CSV and JSON files. No dependencies.
"""
import argparse
import csv
import itertools
import json
import math
from pathlib import Path

from five import digit, get_candidate
from seeds import lower_bounds

S, L, M = 121, 192, 202
BASE = Path(__file__).parent


def a(n):
    assert n > 0
    return digit(n, False)


def word(s, n):
    return [a(i) for i in range(s+1, s+n+1)]


def value(seq):
    v = 0
    for x in seq:
        v = 5*v+x
    return v


def block(s, n):
    return value(word(s, n))


def digits(d, balanced=False):
    assert d > 0
    out = []
    while d:
        e = d % 5
        if balanced and e > 2:
            e -= 5
        d = (d-e)//5
        out.append(e)
    return out


def witness():
    v, b = block(S, 600), 5**600
    d = get_candidate(v, b)
    c = (d*v+b//2)//b
    assert d % 5 == 3 and c % 5 == 2 and math.gcd(c, d) == 1
    assert 5**L < d < 5**(L+1)
    err = c*b-d*v
    assert b > 21696637*d*(err+d) and b < 21696638*d*(err-d)
    assert 5**M*(err+d) < b < 5**(M+1)*(err-d)
    return d, c


def carries(w, q, c):
    """w has m+len(q)-1 letters, q starts at its units coefficient."""
    p = partial = 0
    for z, x in zip(q, w):
        p += z*partial
        partial = 5*partial+x
    C = [c-p]
    U = []
    for j in range(len(w)-len(q)+1):
        u = sum(x*y for x, y in zip(q, w[j:]))
        U.append(u)
        C.append(5*C[-1]-u)
    return U, C


def rref(mat, n, mod=5):
    """Use only the first n columns as pivots. mod is a power of 5."""
    mat = [[v % mod for v in row] for row in mat]
    det = 1
    for k in range(n):
        i = next(i for i in range(k, len(mat)) if mat[i][k] % 5)
        if i != k:
            mat[k], mat[i] = mat[i], mat[k]
            det = -det
        row = mat[k]
        det = det*row[k] % mod
        inv = pow(row[k], -1, mod)
        row[k:] = [inv*v % mod for v in row[k:]]
        for j, r in enumerate(mat):
            if j != k and (v := r[k]):
                r[k:] = [(x-v*y) % mod for x, y in zip(r[k:], row[k:])]
    return det % mod, mat


def hankel(seq, p=5):
    """All det(seq[i+j], 0<=i,j<k) mod p, starting at the empty minor.

    At a discrepancy which increases recurrence length by l, the new
    Schur block is anti-triangular with this discrepancy on its antidiagonal.
    Intervening determinants vanish. The control below checks elimination.
    """
    D = [1]+[0]*((len(seq)+1)//2)
    c, old = [1], [1]
    k, shift, inv = 0, 1, 1
    for t in range(len(seq)):
        e = sum(x*y for x, y in zip(c, seq[t-k:t+1][::-1])) % p
        if e:
            scale = e*inv % p
            grow = 2*k <= t
            if grow:
                l = t+1-2*k
                if k+l >= len(D):
                    break
                D[k+l] = D[k]*pow(e, l, p)*(-1 if l % 4 >= 2 else 1) % p
                before = c[:]
                c.extend([0]*l)
            for i, x in enumerate(old):
                c[i+shift] = (c[i+shift]-x*scale) % p
            if grow:
                old, inv, k, shift = before, pow(e, -1, p), k+l, 0
        shift += 1
    return D


def wall(seq):
    """Row k-1, entry i is the size k Hankel minor starting at i."""
    rows = [[] for _ in range((len(seq)+1)//2)]
    for i in range(len(seq)):
        for row, v in zip(rows, hankel(seq[i:])[1:]):
            row.append(v)
    return rows


def control(seq):
    for i in (0, 1, 6, 12, 27, 65):
        H = hankel(seq[i:])
        for k in (1, 2, 3, 5, 8, 13, 21, 36, 61):
            if k >= len(H):
                continue
            try:
                direct, _ = rref([seq[i+j:i+j+k] for j in range(k)], k)
            except StopIteration:
                direct = 0
            assert H[k] == direct, (i, k)


def mask(n=32):
    q = [0]*(6*n+1)
    for i, v in enumerate((3, 1, 2, 0, -3, -1, -2)):
        q[i*n] = v
    return q


def one_pulse(w, q, c):
    # Q' = Q + (T-5)R. Force the prescribed residue in every coefficient.
    h = mask()
    r = [(y-x+2) % 5-2 for x, y in zip(q[1:], h[1:])]
    v = [x+y-5*z for x, y, z in zip(q, [0]+r, r+[0])]
    assert all((x-y) % 5 == 0 for x, y in zip(v, h))
    assert value(v[::-1]) == value(q[::-1])
    raw, C = carries(w, v, c)
    assert [(i+1, y % 5) for i, y in enumerate(raw) if y % 5] == [(135, 1)]
    assert [(i, y % 5) for i, y in enumerate(C) if y % 5] == [(0, 3), (135, 4)]
    return v, raw, C


def check_unique(w, q, C):
    # The first 193 carry residues recover q. Classify *all* supports
    # of cardinality one for a nonzero output, ignoring scaling by a unit.
    H = [w[j:j+L+1]+[int(j == k) for k in range(M)] for j in range(M)]
    det, T = rref(H, L+1)
    assert det == 1 and hankel(w)[L+1] == det
    inv = [row[L+1:] for row in T]
    sol = [-sum(x*y for x, y in zip(row, C[1:])) % 5 for row in inv]
    assert sol == q+[0]*(M-L-1)
    hits = [j for j in range(M) if all(row[j] == 0 for row in inv[L+1:])]
    assert hits == [134]
    assert [row[134] for row in inv[:L+1]] == [x % 5 for x in mask()]


def difference(v):
    return [x-y for x, y in zip(v, v[4:])]


def coarse(w):
    g = difference(w)
    return [g[j:j+L+1] for j in range(M-4)]


def cert25(w):
    """One certificate for the literal witness and its dyadic dilations."""
    G = coarse(w)
    hh = mask()
    raw = [sum(x*y for x, y in zip(hh, w[j:])) for j in range(M)]
    assert [(i+1, v) for i, v in enumerate(raw) if v] == [
        (7, -5), (71, -5), (135, 11), (199, 5)]
    target = [((11 if j == 134 else 0)-x)//5 for j, x in enumerate(raw)]
    n = len(G)
    _, R = rref([row+[int(i == j) for i in range(n)]
                 for j, row in enumerate(G)], L+1)
    rhs = difference(target)
    e = difference([int(i == 135) for i in range(M)])
    for row in R[L+1:]:
        h = row[L+1:]
        if sum(x*y for x, y in zip(h, rhs)) % 5 and not sum(
                x*y for x, y in zip(h, e)) % 5:
            break
    else:
        raise AssertionError('missing obstruction')
    assert all(sum(x*y for x, y in zip(h, col)) % 5 == 0 for col in zip(*G))
    # A pulse of *arbitrary* height also drops out.
    pulse = difference([int(i == 134) for i in range(M)])
    assert sum(x*y for x, y in zip(h, pulse)) % 5 == 0
    assert sum(x*y for x, y in zip(h, rhs)) % 5 == 3
    assert (3+3*h[0]) % 5 == 4  # first carry contributes at column one
    g = difference(w)
    assert hankel(g)[L+2] != 0
    return h


def bridge(d, c):
    z = 5**64
    D = z**4-1
    A = block(128, 256)
    c0 = 5**7*c-block(121, 7)*d
    assert block(121, 7) == 47252
    r = d*A-c0*D
    assert r == -1913621199093403739010076593135247929556416
    assert math.gcd(A, D) == 192 and math.gcd(d, r) == 1
    assert (r+2*d) % 5**7 == 0 and (r+2*d) % 5**8 != 0
    assert (A+D*block(64, 64)+2) % z == 0
    # Score < d(|r|+2d/z^3)/(5^7 D) by a geometric bound.
    upper_num, den = d*(abs(r)*z**3+2*d), 5**7*D*z**3
    assert 21696637*upper_num < den
    assert 21696638*d*abs(r) > 5**7*D
    print(f'Block remainder {r}, gcd 192, predecessor depth 7')
    print('Inverse score from the rational block at 128 and 121',
          D/(d*abs(r)), 5**7*D/(d*abs(r)))


def report(save):
    d, c = witness()
    w, q = word(S, M+L), digits(d)
    U, C = carries(w, q, c)
    qp, Up, Cp = one_pulse(w, q, c)
    assert sum(x % 5 != 0 for x in U) == 154
    assert (min(C), max(C)) == (98, 128)
    assert max(abs(x-y) for x, y in zip(C, C[128:])) == 4
    check_unique(w, q, C)
    h = cert25(w)
    print('Shift 121, degree 192, 202 columns, carry range', min(C), max(C))
    print('Determinants at size 193',
          [hankel(w[j:])[193] for j in range(M-L)])
    print('Only one-column output is at 135. No lift modulo 25.')
    print('Dilation test, size 194 determinant', hankel(difference(w))[194])
    bridge(d, c)
    arrays = dict(input=w, multiplier=q, raw=U, carry=C, pulse_multiplier=qp,
                  pulse_raw=Up, pulse_carry=Cp)
    walls = {}
    for key, seq in arrays.items():
        control(seq)
        print(f'{key:20} n={len(seq):3}, recurrence length '
              f'{list(lower_bounds(seq, 5))[-1]:3}, range {min(seq)} to {max(seq)}')
        if save:
            walls[key] = [''.join(map(str, row)) for row in wall(seq)]
    if save:
        with (BASE/'witness5.csv').open('w', encoding='utf-8', newline='') as f:
            out = csv.writer(f, lineterminator='\n')
            out.writerow(['j', 'a(121+j)', 'q_j', 'U_j', 'C_j',
                          "q'_j", "U'_j", "C'_j"])
            for j, row in enumerate(itertools.zip_longest(
                    ['']+w, q, ['']+U, C, qp, ['']+Up, Cp, fillvalue='')):
                out.writerow([j, *row])
        data = dict(shift=S, d=str(d), c=str(c), sequences=arrays,
                    walls=walls, obstruction25=h)
        (BASE/'walls5.json').write_text(
            json.dumps(data, separators=(',', ':'))+'\n', encoding='utf-8')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--data', action='store_true')
    report(parser.parse_args().data)

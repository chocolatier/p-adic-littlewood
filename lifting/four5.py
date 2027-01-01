"""Window at shift 24395. Four raw columns through every power of 5.

For the exhaustive lower bound, build and run from the repository root
  rustc -O lifting/four5.rs -o .work/four5.exe
  python -B lifting/four5.py --solver .work/four5.exe
Requires NumPy. All computations are integral, including the parity checks.
"""
from argparse import ArgumentParser
from math import gcd
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

import numpy as np

from five import get_candidate
from witness5 import carries, digits, value, word

S, L, M, B = 24395, 956, 969, 128
MOD = 5**7
CASES = [
    ([2, -2, 1, -4], [(53, 5), (309, 6), (565, -13), (693, 5)], 277, 3),
    ([-1, 6, 2, 7], [(309, -13), (437, -5), (565, 19), (821, 5)], 308, 1),
]


def checks(w):
    """One elimination for raw, carry, and both projected tests.

    Append three linear functionals to [H | identity] and eliminate
    simultaneously. The remaining 12 null rows kill the whole H.
    """
    H = np.lib.stride_tricks.sliding_window_view(np.array(w, dtype=np.int64), L+1)
    assert H.shape == (M, L+1)
    A = np.zeros((M+3, L+1+M), dtype=np.int64)
    A[:M, :L+1] = H
    A[:M, L+1:] = np.eye(M, dtype=np.int64)
    A[M, 0] = A[M+1, L] = 1
    A[M+2, :L+1] = [pow(5, i, MOD) for i in range(L+1)]
    targets = A[M:, :L+1].copy()
    # At every pivot, choose only from the leading Hankel square.
    # Pivot columns below their pivots vanish exactly modulo MOD.
    for i in range(L+1):
        j = i+int(np.flatnonzero(A[i:L+1, i] % 5)[0])
        if i != j:
            A[[i, j]] = A[[j, i]]
        A[i, i:] = A[i, i:] * pow(int(A[i, i]), -1, MOD) % MOD
        tail = A[i+1:, i:]
        tail -= tail[:, :1]*A[i, i:]
        tail %= MOD
    W = A[L+1:M, L+1:].copy()
    T = -A[M:, L+1:] % MOD
    assert not np.any(A[L+1:, :L+1])
    assert np.array_equal(W[:, L+1:], np.eye(M-L-1, dtype=np.int64))
    assert not np.any(W @ H % MOD)
    assert np.array_equal(T @ H % MOD, targets)
    raw, carry, off = [np.vstack([W, T[i]]) for i in (2, 0, 1)]
    assert not np.any((raw-carry) % 5)
    assert not np.any(raw @ (H[:, 1:]-5*H[:, :-1]) % MOD)
    assert not np.any(carry @ H[:, 1:] % MOD)
    assert not np.any(off @ H[:, :-1] % MOD)
    return raw, carry, W, off


def project(V, on_grid):
    """Allow an arbitrary four-periodic error. Test projective columns."""
    A = V.copy() % 25
    D = (np.arange(M)[:, None] % 4 == np.arange(4))
    A = np.hstack([A @ D % 25, A])
    for i in range(4):
        j = i+int(np.flatnonzero(A[i:, i] % 5)[0])
        A[[i, j]] = A[[j, i]]
        A[i] = A[i]*pow(int(A[i, i]), -1, 25) % 25
        for k in range(i+1, len(A)):
            A[k] = (A[k]-A[k, i]*A[i]) % 25
    assert not np.any(A[4:, :4])
    P = A[4:, 4:]
    assert not np.any(P @ D % 25)
    assert P.shape == (8 if on_grid else 9, M)

    def line(x, mod):
        t = next(int(v) for v in x if v % 5)
        return tuple(int(v) for v in x*pow(t, -1, mod) % mod)

    special, regular25, regular5, scaled = [], [], set(), set()
    for j, z in enumerate(P.T, 1):
        if np.any(z % 5):
            regular25.append(line(z, 25))
            regular5.add(line(z, 5))
        else:
            special.append(j)
            scaled.add(line(z//5, 5))
    assert special == ([85, 261, 517] if on_grid else [])
    assert len(set(regular25)) == len(regular25)
    assert len(special) == len(scaled) and scaled.isdisjoint(regular5)
    print('on-grid' if on_grid else 'off-grid', 'projected rows', len(P),
          'zero columns mod 5', special, 'no primitive relations of weight <=2 mod 25')


def valuation(v):
    assert v
    t = 0
    while v % 5 == 0:
        v //= 5
        t += 1
    return t


def template(w, d, c, case, raw):
    p, support, maxval, unit = case
    D = [0]*(L+1)
    for i, a in enumerate(p):
        D[B*i], D[B*(4+i)] = -a, a
    E = value(D[::-1])
    assert E % 5 == unit and gcd(E, d) == 4
    U, C = carries(w, [x*d for x in D], c*E)
    assert [(j, a) for j, a in enumerate(U, 1) if a] == [
        (j, d*b) for j, b in support]
    assert C[0] % 5
    pulses = dict(support)
    runs = [0]
    for j in range(1, M+1):
        if j in pulses:
            t = valuation(pulses[j])
            assert t < 1+runs[-1]
            runs.append(t)
        else:
            runs.append(1+runs[-1])
    assert runs == list(map(valuation, C)) and max(runs) == maxval
    print('template', p, 'raw', support, 'gcd(d,D(5))=4',
          'max v5(C)', max(runs))
    # The four syndrome columns are linearly independent mod 5.
    H = raw[:, [j-1 for j, b in support]]
    tests = np.indices((5, 5, 5, 5)).reshape((4, -1))
    assert np.count_nonzero(~np.any(H @ tests % 5, axis=0)) == 1
    inv = d*pow(E, -1, MOD) % MOD
    return [(j, b*inv % MOD) for j, b in support]


def run(solver):
    v, b = value(word(S, 2048)), 5**2048
    d = get_candidate(v, b)
    c = (v*d+b//2)//b
    q = digits(d)
    assert len(q) == L+1 and d % 5 == 2
    assert d*(abs(d*v-c*b)+d)*2933279097 < b
    w = word(S, M+L)
    U, C = carries(w, q, c)
    assert len(U) == M and len(C) == M+1
    raw, carry, W, off = checks(w)
    print('shift', S, 'degree', L, 'rows', M, 'full rank', L+1,
          'common checks', len(W))
    project(W, True)
    project(off, False)
    expected = [template(w, d, c, case, raw) for case in CASES]
    rows = [(raw, raw @ U % MOD), (carry, carry @ C[1:] % MOD)]
    assert not np.any((rows[0][1]+rows[1][1]) % 5)
    assert np.array_equal(rows[0][1], np.array([0]*12+[d % MOD]))
    y = np.zeros(M, dtype=np.int64)
    for j, a in [(1, 20), (29, 11), (86, 5), (705, 2), (839, 9)]:
        y[j-1] = a
    assert not np.any((carry @ y-rows[1][1]) % 25)
    print('carry support 5 mod 25 verified',
          [(i+1, int(a)) for i, a in enumerate(y) if a])
    if not solver:
        print('Use --solver for the exhaustive support and uniqueness checks.')
        return
    with TemporaryDirectory() as tmp:
        file = Path(tmp)/'parity.txt'
        with file.open('w', encoding='ascii') as f:
            print(M, MOD, file=f)
            for H, syndrome in rows:
                print(*syndrome, file=f)
                for z in H.T:
                    print(*z, file=f)
        result = subprocess.run([str(Path(solver).resolve()), str(file)],
                                capture_output=True, text=True, check=True)
    out = result.stdout
    print(out, end='')
    assert 'raw mod 125: [0, 0, 0, 0, 734]' in out
    last = out.split('raw mod 78125: ')[1].split('carry mod 5:')[0]
    assert last.startswith('[0, 0, 0, 0, 2]')
    assert all(str(ans) in last for ans in expected)
    assert 'carry mod 25: [0, 0, 0, 0, 0]' in out
    print('Final supports and ranks agree with both exact templates.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--solver', type=Path)
    run(parser.parse_args().solver)

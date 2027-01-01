"""Round signed multiplier digits along the binary residue tree.

Run python -B lifting/balance5.py [--data]. Only the standard library is used.
All three windows, including 36,090 multiplier digits, are recomputed exactly.
"""
import argparse
import csv
import itertools
from math import gcd

from dilate5 import prefix
from five import digit
from lattice5 import TESTS, cut, ndigits
from witness5 import BASE, carries, digits, word


def residue_order(size):
    """Ordinary indices sorted with the lowest bit first. No padding entries."""
    bits = (size-1).bit_length()
    order = [0]
    for i in reversed(range(bits)):
        order += [j+(1 << i) for j in order]
    return [i for i in order if i < size]


def polynomial_value(q, modulus):
    y = 0
    for x in reversed(q):
        y = (5*y+x) % modulus
    return y


def balance(q, target, m):
    """Keep the exact evaluation of q and the specified coefficients mod m."""
    L = len(q)-1
    assert L >= 1 and len(target) == L+1 and m > 0
    r = [0]*L
    t = 0
    for i in range(L, 0, -1):
        t = (target[i]-q[i]+5*t) % m
        r[i-1] = t
    assert (q[0]-5*r[0]-target[0]) % m == 0
    order = residue_order(L)
    # D times frac(d/5^(i+1)), rounded down. Certify the exact rounding
    # of every running sum by using both ends of its interval.
    precision = min(32, L)
    while True:
        D = 5**precision
        vals = []
        a = 0
        for x in q[:-1]:
            a = (a+D*x)//5
            vals.append(a)
        t, lifts = 0, [0]*L
        for j, i in enumerate(order, start=1):
            t += D*r[i]-vals[i]
            b = (2*t+D*m)//(2*D*m)
            t -= D*m*b
            lifts[i] = r[i]-m*b
            if precision < L and 2*(t-j) <= -D*m:
                break
        else:
            break
        precision = min(2*precision, L)
    u = [0]+lifts+[0]
    out = [q[i]+u[i]-5*u[i+1] for i in range(L+1)]
    assert max(map(abs, out)) <= 6*m
    assert all((a-b) % m == 0 for a, b in zip(out, target))
    return out


def fast_carries(w, q, c):
    """Exact convolution by packing nonnegative coefficients into an integer."""
    L = len(q)-1
    M = len(w)-L
    off = max(0, -min(q))
    v = [x+off for x in reversed(q)]
    slot = max(1, ((max(w)*sum(v)).bit_length()+7) // 8)

    def pack(row):
        return int.from_bytes(b''.join(x.to_bytes(slot, 'little') for x in row),
                              'little')

    mul = (pack(v)*pack(w)).to_bytes(slot*(len(w)+L), 'little')
    partial = [0]+list(itertools.accumulate(w))
    raw = [int.from_bytes(mul[slot*(L+j):slot*(L+j+1)], 'little')
           -off*(partial[L+j+1]-partial[j]) for j in range(M)]
    # Split long words before evaluating q(5) and the prefix correction
    # sum_i q_i W(s,i). The first prefix contributes W(s,mid)*q_right(5)
    # to the correction on the right.
    def evaluate(lo, hi):
        if hi-lo <= 96:
            u = value = correction = 0
            for i in range(lo, hi):
                correction += q[i]*u
                u = 5*u+w[i]
                value = value*5+q[hi-1-(i-lo)]
            return u, value, correction
        mid = (lo+hi)//2
        ul, vl, al = evaluate(lo, mid)
        ur, vr, ar = evaluate(mid, hi)
        b = 5**(mid-lo)
        return ul*(b if hi-mid == mid-lo else 5*b)+ur, vl+b*vr, al+ul*vr+ar

    _, value, A = evaluate(0, L+1)
    C = [c-A]
    for y in raw:
        C.append(5*C[-1]-y)
    if L <= 1000:
        raw0, C0 = carries(w, q, c)
        assert (raw, C) == (raw0, C0)
    return value, raw, C


def window(test):
    n, t, idx, s, floor = test
    D = 5**(4*n)-1
    A = prefix(2*n, 4*n)
    P = prefix(2*n-t, t) if t else 0
    c, d, _ = cut(A+D*P, D*5**t, idx)
    h = 2*n-t-s
    assert h >= 0
    c, r = divmod(c+d*prefix(s, h), 5**h)
    assert not r and gcd(c, d) == 1 and d % 5
    L = ndigits(d)-1
    width = 2*L+42
    y = prefix(s, width)
    b = 5**width
    err = abs(d*y-c*b)
    assert floor*d*(err+d) < b < (floor+1)*d*(err-d)
    M = width-ndigits(err+d)
    assert M >= L and 5**M*(err+d) < b < 5**(M+1)*(err-d)
    # Same vector, transferred to the pure past via (3) of FRAMES5.
    step = max(8*(j & -j) for j in range(s+1, s+width+1))
    depth = step-s-1
    assert depth >= width
    assert all(digit(j, False) == digit(j-step, False)
               for j in range(s+1, s+width+1))
    assert floor*d*(err+2*d) < b
    print(f's={s} L={L} M={M} center and width verified, '
          f'past index {depth}, inverse > {floor}')
    return d, c, digits(d), word(s, L+M)


def template(L, B, P):
    assert B*(len(P)+3) <= L
    arr = [0]*(L+1)
    for i, a in enumerate(P):
        arr[B*i] -= a
        arr[B*(4+i)] += a
    return arr


def report(w, d, c, q, title, h, output):
    m = 5**h
    val, U, C = fast_carries(w, q, c)
    assert val == d
    weights = [sum(bool(x % m) for x in z) for z in (q, U, C[1:])]
    qmax = max(map(abs, q))
    print(f'  {title:<12} m={m:6d} max|q|={qmax:7d} '
          f'C={min(C):9d}..{max(C):9d}', 'weights', *weights)
    if output:
        for i in range(len(C)):
            output.writerow([title, m, i, q[i] if i < len(q) else '',
                             U[i-1] if i else '', C[i], C[i] % m])
    if title == 'ordinary':
        assert 625*(min(C)+1) >= 2*sum(q)
    else:
        L = len(q)-1
        assert max(map(abs, C)) <= 5+m*(5*(L-1).bit_length()+3)
        assert weights[2] <= (weights[1]+1)*h
        if h:
            j = next(i for i, a in enumerate(U, 1) if a % 5)
            assert j <= L and (j+h-1) < len(C)
            assert C[j+h-1] % (m//5) == 0 and C[j+h-1] % m
    return U, C


def run(data):
    polynomials = {
        121: [(32, [6, 2, 9])],
        24395: [(128, [2, -2, 1, -4]), (128, [-1, 6, 2, 7])],
        48237: [(8192, [1])],
    }
    for test in (TESTS[0], TESTS[-2], TESTS[-1]):
        s = test[3]
        d, c, q, w = window(test)
        L = len(q)-1
        tab = []
        if data:
            from io import StringIO
            f = StringIO()
            tab = csv.writer(f, lineterminator='\n')
            tab.writerow(['representation', 'modulus', 'i', 'q_i', 'U_i', 'C_i', 'C_i_mod'])
        report(w, d, c, q, 'ordinary', 1, tab)
        q1 = balance(q, [0]*(L+1), 1)
        report(w, d, c, q1, 'signed', 0, tab)
        for j, (B, P) in enumerate(polynomials[s]):
            D = template(L, B, P)
            for k in (1, 2, 3, 7):
                m = 5**k
                scalar = d*pow(polynomial_value(D, m), -1, m) % m
                target = [x*scalar % m for x in D]
                q1 = balance(q, target, m)
                U, C = report(w, d, c, q1, 'template'+str(1+j), k, tab)
                support = [(i, x) for i, x in enumerate(U, 1) if x % m]
                assert len(support) <= 4
                if s == 48237:
                    expected = [(915, 3), (17299, -2), (25491, 1), (33683, -3)]
                    assert [(i, x % m) for i, x in support] == [
                        (i, a*scalar % m) for i, a in expected]
        if data:
            (BASE/f'balanced-{s}.csv').write_bytes(f.getvalue().encode('ascii'))


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data', action='store_true', help='also write the three integer CSV files')
    run(p.parse_args().data)

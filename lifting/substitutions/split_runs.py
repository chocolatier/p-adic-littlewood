"""Exact adjoint determinant checks for SPLIT-RUNS.md. Run python -B split_runs.py."""
from collections import Counter
from fractions import Fraction
from itertools import product

# Integral pairs denote a + b phi, phi^2 = 1 + phi.
Z, O, P = (0, 0), (1, 0), (0, 1)


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def mul(x, y):
    return x[0]*y[0]+x[1]*y[1], x[0]*y[1]+x[1]*y[0]+x[1]*y[1]


def times(n, x):
    return n*x[0], n*x[1]


def signs(values):
    return tuple(times(k, v) for v in values for k in (1, -1))


I = ((O,Z,Z), (Z,O,Z), (Z,Z,O))


def scale(n, m):
    return tuple(tuple(times(n, x) for x in row) for row in m)


def plus(a, b):
    return tuple(tuple(add(x, y) for x, y in zip(row, col))
                 for row, col in zip(a, b))


def multiply(a, b):
    def dot(r, c):
        return add(add(mul(r[0], c[0]), mul(r[1], c[1])), mul(r[2], c[2]))
    return tuple(tuple(dot(row, col) for col in zip(*b)) for row in a)


def determinant(m):
    (a,b,c), (d,e,f), (g,h,i) = m
    return add(sub(mul(a, sub(mul(e,i), mul(f,h))),
                   mul(b, sub(mul(d,i), mul(f,g)))),
               mul(c, sub(mul(d,h), mul(e,g))))


THREE = signs((O,))
FIVE = signs((P, sub(P,O)))
TRACES = (Z,) + THREE + FIVE


def order(t):
    assert t in TRACES
    return 2 if t == Z else (3 if t in THREE else 5)


def adjoints(t, a, r):
    # t=tr Y, a=tr U, r=tr(YU). Use E=2Y-t, F=2U-a, H=EF-gamma.
    alpha = sub(mul(t,t), (4,0))
    beta = sub(mul(a,a), (4,0))
    gamma = sub(times(2,r), mul(t,a))
    assert mul(gamma,gamma) != mul(alpha,beta)
    ac = sub(mul(t,t), (2,0))
    bc = sub(mul(a,a), (2,0))
    # Twice the adjoints A=Ad(Y^-1), B=Ad(U), with images in columns.
    aa = (((2,0),times(-1,gamma),mul(t,gamma)),
          (Z,ac,times(-1,mul(t,alpha))),
          (Z,times(-1,t),ac))
    bb = ((bc,Z,times(-1,mul(a,beta))),
          (times(-1,gamma),(2,0),mul(a,gamma)),
          (times(-1,a),Z,bc))
    for matrix, q in ((aa,order(t)), (bb,order(a))):
        power = I
        for _ in range(q):
            power = multiply(matrix,power)
        assert power == scale(2**q,I) and determinant(matrix) == (8,0)
    return aa, bb


def table(t, a, r):
    q = order(t)
    aa, bb = adjoints(t,a,r)
    # S[n] = 2^(q-1) sum_{0 <= j < n} A^j.
    power = I
    partial = [scale(0,I)]
    for j in range(q):
        partial.append(plus(partial[-1],scale(2**(q-1-j),power)))
        power = multiply(aa,power)
    s = [plus(partial[j%q],scale(j//q,partial[q])) for j in range(2*q)]
    left, right = [scale(2,m) for m in s], [multiply(bb,m) for m in s]
    return [[determinant(plus(l,scale(-1,h))) for l in left] for h in right]


def triple(x, y, r):
    # tr(XY), tr(Y^3 X), tr(X^2 Y^4)
    b = sub(mul(y,r),x)
    c = sub(mul(y,b),r)
    d = sub(mul(y,c),b)
    y2 = sub(mul(y,y),(2,0))
    y4 = sub(mul(y2,y2),(2,0))
    return r,c,sub(mul(x,d),y4)


def exceptional():
    def normalize(t):
        x,y,r = t
        return min((times(i,x),times(j,y),times(i*j,r))
                   for i,j in product((-1,1),repeat=2))

    possible = {normalize((x,O,r)) for x,r in product(TRACES,repeat=2)
                if sub(add(mul(x,x),mul(r,r)),mul(x,r)) == (2,0)}
    seen = set()
    for t in (P,sub(O,P)):
        s = sub(O,t)
        cases = [
            ((O,O,t), (t,(-1,0),s), (s,t,Z), (Z,O,O)),
            ((t,O,O), (O,times(-1,t),s), (s,times(-1,s),times(-1,s)), (times(-1,s),Z,Z)),
            ((t,O,times(-1,s)), (times(-1,s),times(-1,t),Z), (Z,O,O), (O,Z,O))
        ]
        for row in cases:
            assert all(triple(*a) == b for a,b in zip(row,row[1:]))
            seen.add(normalize(row[0]))
    assert possible == seen and len(seen) == 6
    start = cur = (Z,O,O)
    for _ in range(4):
        assert normalize(cur) not in possible
        cur = triple(*cur)
    assert cur == start
    print("For u=v=1 mod 30 and w=3v all six exceptional trace classes are nonperiodic.")


def check():
    counts = Counter()
    for t, a, r in product(TRACES,TRACES,TRACES):
        k = sub(sub(add(add(mul(t,t),mul(a,a)),mul(r,r)),mul(t,mul(a,r))),(2,0))
        if k not in TRACES or (t == Z)+(a == Z)+(r == Z) >= 2:
            continue
        q = order(t)
        traces = [a,r]  # tr(UY^j), up to sign for j reduced modulo q.
        for j in range(2,q):
            traces.append(sub(mul(t,traces[-1]),traces[-2]))
        poly = table(t,a,r)
        for v,w in product(range(q),repeat=2):
            if v == w == 0:
                continue
            if traces[-v%q] not in TRACES or traces[(w-v)%q] not in TRACES:
                continue
            if (w+v) % q == 0 and traces[-v%q] == Z:
                continue
            # For fixed residues the determinant is linear homogeneous in v,w.
            # These differences give q times the two coefficients.
            f = poly[v][w]
            c, d = sub(poly[v+q][w],f), sub(poly[v][w+q],f)
            assert times(q,f) == add(times(v,c),times(w,d))
            assert poly[v+q][w+q] == add(f,add(c,d))
            assert (c,d) != (Z,Z)
            counts[q,'total'] += 1
            if c == Z or d == Z or c[0]*d[1] != c[1]*d[0]:
                continue
            j = int(c[0] == 0)
            ratio = Fraction(-d[j], c[j])  # v / w for a zero determinant
            if ratio <= 0 or (ratio.denominator*v-ratio.numerator*w)%q:
                continue
            if ratio == 1:
                assert v == w
                counts[q,'equal'] += 1
            else:
                assert q in (2,3) and k == O
                assert (ratio == q and not v and w) or (ratio == Fraction(1,q) and v and not w)
                counts[q,'exception'] += 1
    for q in (2,3,5):
        print(f"order {q}: {counts[q,'total']} trace/residue tests,"
              f" {counts[q,'equal']} equal-length cases,"
              f" {counts[q,'exception']} possible unequal cancellations.")
    print("All possible unequal cancellations have order(Y) = q in {2,3}, commutator trace 1,")
    print("one run q times the other, and smaller run prime to q.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    check()
    exceptional()

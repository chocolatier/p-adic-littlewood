"""Exact arithmetic cross-checks for QUADRATIC-REVIEW.md.

Run principal.rs and cycles.rs first. No dependencies on search/loops.py or
search/check_periods.py. All period and norm tests use integers only.
"""

import argparse
import csv
from fractions import Fraction
from itertools import product
from math import comb, gcd, isqrt
from pathlib import Path


ROOT = Path(__file__).resolve().parents[2]
I = (1, 0, 0, 1)
STATES = {
    "D": (2, 0, 0, 1), "A": (2, 1, 0, 1), "F": (1, 0, 0, 2),
    "S": (1, 0, -1, 2), "V": (2, 0, 1, 1), "W": (1, 1, 1, -1)
}


def check(cond, *details):
    if not cond:
        raise ValueError(details)


def read_csv(path):
    with path.open(encoding="utf-8-sig", newline="") as f:
        return list(csv.DictReader(f))


def mat(w):
    a, b, c, d = I
    for digit in w:
        a, b, c, d = a*digit+b, a, c*digit+d, c
    return a, b, c, d


def times(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def det(x):
    a, b, c, d = x
    return a*d-b*c


def form(p):
    a, b, c, d = p
    g = gcd(a-d, b, c)
    A, B, C = c//g, (a-d)//g, b//g
    return A, B, C, B*B+4*A*C


def rotate(w, i):
    return w[i:]+w[:i]


def canonical(w):
    return min(rotate(w, i) for i in range(len(w)))


def principal(disc):
    """Return the digits and leading coefficients of the principal cycle."""
    d = isqrt(disc)
    check(d*d != disc and disc % 8 == 1, disc)
    m = d - (1 - d % 2)
    a, b = 1, m
    digits, cuts = [], []
    while True:
        cuts.append(a)
        x = (d+b)//(2*a)
        digits.append(x)
        b = 2*a*x-b
        a, rem = divmod(disc-b*b, 4*a)
        check(a > 0 and rem == 0, disc)
        if a == 1:
            check(b == m, disc)
            return tuple(digits), cuts


def witness(p, t, disc):
    check(times(p, t) == times(t, p) and abs(det(t)) == 2, p, t)
    # Reduce trace by multiplying by the period or its inverse. This is
    # optional for the certificate itself, but checks the finite cutoff.
    a, b, c, d = p
    inv = (det(p)*d, -det(p)*b, -det(p)*c, det(p)*a)
    while True:
        tr = t[0]+t[3]
        u2, rem = divmod(tr*tr-4*det(t), disc)
        check(tr % 2 and not rem and u2 > 0 and isqrt(u2)**2 == u2 and u2 % 2, p, t)
        if u2*disc <= 2*(a+d)+16:
            return
        t = min((times(t, p), times(t, inv)), key=lambda h: abs(h[0]+h[3]))
        check(abs(t[0]+t[3]) < abs(tr), p, t)


def extremum(n):
    if n < 3:
        return 0
    if n == 7:
        return 11
    if n % 2:
        return (1 << (n//2))+1
    if n % 4 == 0:
        return (1 << (n//2-1))+3
    return 3*(1 << (n//2-2))+1


def shape_counts(top):
    """Burnside's lemma and the algebraic generating function in the review."""
    # b is the coefficient sequence of (1 - 2x - x^2)^(-1/2).
    b = [Fraction(1), Fraction(1)]
    for n in range(2, top+1):
        b.append(((2*n-1)*b[-1]+(n-1)*b[-2])/n)

    def f(n):
        return sum(Fraction(comb(2*j,j),4**j)*b[n-4*j] for j in range(n//4+1))

    a = [2*f(n)-f(n-1)+f(n-3) for n in range(top+1)]
    return [0] + [sum(a[gcd(n,j)] for j in range(n))/n for n in range(1,top+1)]


def even_maxima():
    for m in range(4, 400, 2):
        if m % 34 not in (12,20):
            continue
        disc = (3*m+3)**2-8
        d = isqrt(disc)
        a, b = first = 3, 3*m+1
        word = []
        while True:
            digit = (d+b)//(2*a)
            word.append(digit)
            check(a >= 3 and ((a == 3) == (digit == m)), m, a, digit)
            b = 2*a*digit-b
            a, rem = divmod(disc-b*b,4*a)
            check(rem == 0 and a > 0)
            if (a,b) == first:
                break
        check(max(word) == m and (m != 12 or len(word) == 24))


def check_word(w):
    n = len(w)
    check(0 < min(w) and max(w) < 1 << ((n+1)//2+1))
    check(len({rotate(w, i) for i in range(n)}) == n, w)
    forms = [form(mat(rotate(w, i))) for i in range(n)]
    disc = forms[0][-1]
    check(all(f[-1] == disc for f in forms), w)
    d = isqrt(disc)
    for i, (a, b, c, _) in enumerate(forms):
        check(c == forms[i-1][0] and (d+b)//(2*a) == w[i], w)
        check(2*a*w[i]-b == forms[(i+1) % n][1])
    p = mat(w)
    check(tuple(x % 2 for x in p) == I, w, p)
    # Look for a commuting witness on the canonical rotation independently
    # of the supplied state or shift.
    for j in range(n):
        for m in STATES.values():
            t = times(mat(w[:j]), m)
            if (t[0]+t[3]) % 2 and times(t, p) == times(p, t):
                witness(p, t, disc)
                break
        else:
            continue
        break
    else:
        raise ValueError(("missing commuting witness", w))
    alpha, cuts = principal(disc)
    check(2 in cuts, disc, w)
    amin = min(f[0] for f in forms)
    check(amin % 2, w)
    check((canonical(alpha) == canonical(w)) == (amin == 1), w)
    if amin > 1:
        check(disc < (amin << (1 + (n+2)//4))**2, w, amin)
        return None
    return n, disc, max(w)


def pell(w):
    h = mat(w)
    if tuple(x % 2 for x in h) != I:
        return False
    disc = form(h)[-1]
    if disc % 8 != 1:
        return False
    for u in range(1, isqrt((2*(h[0]+h[3])+16)//disc)+1, 2):
        if any(isqrt(z)**2 == z for z in (disc*u*u-8, disc*u*u+8)):
            return True
    return False


def brute(n, words):
    """All positive words satisfying (4), with a minimal first digit."""
    cap = (1 << ((n+1)//2+1)) - 1
    found = set()
    for x in range(1, cap+1):
        for tail in product(range(x, cap+1), repeat=n-1):
            w = (x,)+tail
            if pell(w) and all(w < rotate(w, i) for i in range(1, n)):
                found.add(w)
    check(found == words.get(n, set()), n, found)


def pair_mul(z, w, m, q):
    # z[0] + z[1] * alpha, alpha**2 = m*alpha + q
    a, b = z
    c, d = w
    return a*c+q*b*d, a*d+b*c+m*b*d


def multiplier(r, g, t, m, q):
    a = pow(r, -1, g) if g > 1 else 1
    b = (a*r-1)//g
    z = 1, 0
    for _ in range(a):
        z = pair_mul(z, (0, 1), m, q)
    for _ in range(b):
        z = pair_mul(z, (1, t), m, q)
    denom = 1 << (b*g)
    check(all(x % denom == 0 for x in z), r, g, t)
    x, y = (v//denom for v in z)
    check(abs(x*x+m*x*y-q*y*y) == 2 and (2*x+m*y) % 2, r, g, t)


def predicted_word(r, g, other):
    q, c = 1 << r, 1 << g
    t, u = (c-1, 1) if other else (1, c-1)
    m = t*q+u
    out = [m]
    k = r
    while k:
        d = 1 << k
        if k >= g:
            out.extend((t*q//d, t*d//c))
            k -= g
            continue
        i = g-k
        if other:
            out.extend((t*q//d, d-1, 1, c//d-1))
            while i > r:
                out.extend((2**(g-i+r)-1, 1, 2**(i-r)-1))
                i -= r
            out.append(t*2**(r-i))
        else:
            out.extend((q//d+c//d-1, 1))
            while i > r:
                out.extend((2**(g-i)-1, 2**(i-r)-1, 1))
                i -= r
            out.append(2**(g-i)-1+2**(r-i))
        k = r-i
    return tuple(out)


def check_families(grid, all_words, top):
    seen = set()
    covered = [0]*(top+1)
    for r in range(1, grid+1):
        for g in range(1, grid+1):
            if gcd(r,g) != 1:
                continue
            q, c = 1 << r, 1 << g
            for other in range(1 + int(g > 1)):
                t, u = (c-1, 1) if other else (1, c-1)
                m = t*q+u
                disc = m*m+4*q
                check(disc not in seen, r, g, t, disc)
                seen.add(disc)
                w, cuts = principal(disc)
                n = 2*r+3*g-2 if other else max(2*r+g, 3*g-2)
                check(w == predicted_word(r, g, other), r, g, other, w)
                check(len(w) == n and max(w) == m and w.count(m) == 1 and 2 in cuts, r, g, t)
                multiplier(r, g, t, m, q)
                if n <= top:
                    check(canonical(w) in all_words[n], n, r, g, t)
                    covered[n] += 1
    for n in range(3, min(top, grid)+1):
        lower = sum(gcd(n,r) == 1 for r in range((n+1)//3, (n-1)//2+1))
        lower += sum(gcd(n+2,h) == 1 for h in range((n+5)//3, n//2+1))
        if n % 3 == 1:
            g = (n+2)//3
            lower += sum(gcd(r,g) == 1 for r in range(1, g-1))
        check(covered[n] == lower, n, lower, covered[n])
    print(f"PASS {len(seen)} distinct family discriminants, {sum(covered)} through length {top}")


def even_cf(a, b):
    digits = []
    while b:
        v, a, b = a//b, b, a % b
        digits.append(v)
    if len(digits) % 2:
        digits[-1] -= 1
        digits.append(1)
    check(min(digits) > 0)
    return digits


def factor_word(r, g, t, u):
    q, c = 1 << r, 1 << g
    w = [t*q+u]
    k, offset = r, 2-g+2*(t.bit_length()-1)
    while k:
        d = 1 << k
        if k >= g:
            w.extend([t*q//d, t*d//c])
            k -= g
            continue
        v = even_cf(d,u % d)
        check(v[::-1] == even_cf(d,t % d), g, k, t, u)
        check(len(v) <= 2*k)
        offset += len(v)
        w.append(t*q//d+u//d)
        w.extend(v)
        if t >= d:
            w.extend([t//d,t*q*d//c])
        else:
            w[-1] += t*q*d//c
        k += r-g
    check(len(w) == 2*r+offset and g <= offset <= g*g and (g-offset) % 2 == 0)
    return tuple(w), offset


def check_factorizations():
    trials = 0
    scales = 0
    adapted = 0
    for g in range(1, 33):
        m = (1 << g)-1
        for t in range(1,isqrt(m)+1,2):
            u, rem = divmod(m,t)
            if rem:
                continue
            for r in sorted({g+1, 2*g+1, 3*g+1}):
                offsets = []
                for d,e in ((t,u),(u,t)):
                    w, offset = factor_word(r,g,d,e)
                    disc = w[0]**2+4*(1 << r)
                    check(principal(disc)[0] == w and max(w) == w[0] and w.count(w[0]) == 1)
                    multiplier(r,g,d,w[0],1 << r)
                    offsets.append(offset)
                    trials += 1
                check(offsets[0]-offsets[1] == 2*(t.bit_length()-u.bit_length()))
                if g % 2 == 0:
                    check((offsets[0]-offsets[1]) % 4 == 2)
            for d, e in ((t,u),(u,t)):
                base = factor_word(g+1,g,d,e)[1]
                for scale in (2,3,4,5):
                    G = scale*g
                    partner, rem = divmod((1 << G)-1, d)
                    check(rem == 0)
                    _, offset = factor_word(G+1,G,d,partner)
                    check(offset == scale*base)
                    scales += 1
                if g % 2 == 0 and g > 1:
                    continue
                for length in [4095,4096,4097,4098]:
                    if gcd(g,length) != 1:
                        continue
                    mult = next(v for v in range(1,1000)
                                if (v*base-length+2) % 4 == 0 and
                                gcd((length-v*base)//2, v*g) == 1)
                    r, G = (length-mult*base)//2, mult*g
                    if r < G:
                        continue
                    partner, rem = divmod((1 << G)-1, d)
                    check(rem == 0)
                    w, _ = factor_word(r,G,d,partner)
                    check(len(w) == length and w[0]//(1 << r) == d)
                    adapted += 1
    print(f"PASS {trials} ordered factorization and parameter tests")
    print(f"PASS {scales} offset scaling and {adapted} target-length tests")


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--dir", type=Path, default=ROOT/".work"/"quad_review")
    cli.add_argument("--top", type=int, default=24)
    cli.add_argument("--suffix", default="")
    cli.add_argument("--grid", type=int, default=48)
    cli.add_argument("--brute", type=int, default=0)
    args = cli.parse_args()
    periods = read_csv(ROOT/"results"/"periods.csv")
    counts = read_csv(ROOT/"results"/"period-counts.csv")
    expected = {}
    for row in periods:
        n, shift = int(row["length"]), int(row["rotation"])
        w = tuple(map(int,row["word"].split()))
        check(0 <= shift < n == len(w))
        p = mat(w)
        witness(p, times(mat(w[:shift]), STATES[row["state"]]), form(p)[-1])
        key = canonical(w)
        bucket = expected.setdefault(n,set())
        check(key not in bucket)
        bucket.add(key)
    all_words = {}
    primary = set()
    for row in read_csv(args.dir/f"cycles{args.suffix}.csv"):
        n = int(row["length"])
        w = tuple(map(int,row["word"].split()))
        check(n == len(w) and w == canonical(w))
        bucket = all_words.setdefault(n,set())
        check(w not in bucket)
        bucket.add(w)
        principal_class = check_word(w)
        if principal_class:
            check(principal_class not in primary)
            primary.add(principal_class)
    derived = read_csv(args.dir/f"cycles{args.suffix}-count.csv")
    check(len(derived) == args.top)
    shape_numbers = shape_counts(args.top)
    for n, row in enumerate(derived,1):
        words = all_words.get(n,set())
        check(int(row["length"]) == n and int(row["classes"]) == len(words))
        check(int(row["shapes"]) == shape_numbers[n], n, row["shapes"], shape_numbers[n])
        maxima = [max(w) for w in words]
        check(max(maxima,default=0) == extremum(n))
        if n >= 3:
            check(maxima.count(extremum(n)) == 1)
        if n <= len(counts):
            check(words == expected.get(n,set()), n, words)
            check(all(row[c] == counts[n-1][c] for c in ("length","shapes","classes")))
            check(int(counts[n-1]["max_digit"]) == extremum(n))
        else:
            print(n, len(words), sum(r[0] == n for r in primary), extremum(n))
    scan = read_csv(args.dir/f"principal{args.suffix}.csv")
    checked = {tuple(int(r[k]) for k in ("length","delta","max_digit")) for r in scan}
    check(len(scan) == len(checked) and checked == primary, checked^primary)
    print(f"PASS {sum(map(len,all_words.values()))} classes, {len(primary)} principal")
    even_maxima()
    print("PASS transition counts and even-maxima examples")
    check_families(args.grid, all_words, args.top)
    check_factorizations()
    for n in range(1,args.brute+1):
        brute(n,all_words)
        print("PASS brute",n)


if __name__ == "__main__":
    main()

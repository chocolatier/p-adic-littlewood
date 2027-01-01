"""Integer-only regression tests for README.md and CARRIES.md.

No dependencies. Run with assertions enabled. Finite tests supplement the proofs.
"""
from collections import Counter
from itertools import product
from math import comb, gcd, isqrt
from fractions import Fraction

from seeds import letter, lower_bounds


def v2(a):
    assert a > 0
    return (a & -a).bit_length() - 1


def value(digits, base):
    v = 0
    for a in digits:
        v = base*v + a
    return v


def word(n, h, varied=False):
    """The ordinary stationary signed word, or the periodic change of masks."""
    if not varied or h == 2:
        return letter(n, h)
    i = v2(n)
    w = (n >> i) % (2*h)
    k = i % (v2(h)+2)
    mask = [1] if k == 0 else ([1, 1+h//2] if k == 1 else [h-1])
    return int(w in mask) - int(w-h in mask)


def folds(n, eps):
    return eps[v2(n) % len(eps)] * letter(n, 2)


def witness_test(b, h, k, s, G, fn):
    """Check the repeat, gcd, and a certified enclosure of the actual score.

    X is the shifted fractional series. Use the first 2n+6 differences of
    DX-W and the geometric bound for all later terms. Round no real values.
    """
    N = 1 << k
    n, start = h*N, s*N
    D = b**n - 1
    data = [fn(start+i) for i in range(1, 3*n+7)]
    assert data[:n-1] == data[n:2*n-1]
    W = value(data[:n], b)
    assert D % G == W % G == 0
    d = D//G
    assert gcd(d, b) == 1
    diffs = [v-u for u, v in zip(data, data[n:])]
    T = len(diffs)
    err = abs(value(diffs, b))
    # score <= d/G * (err+2/(b-1)) / b^T
    upper = Fraction(d*((b-1)*err + 2), G*(b-1)*b**T)
    assert upper <= Fraction(2*b, (b-1)*G**2)
    return W, D, upper


def regular():
    count = 0
    for b in (3, 5, 7, 11, 13, 17, 19, 31, 41, 97):
        for k in range(1, 10):
            N = 1 << k
            f = lambda i: letter(i, 2)
            W, D, upper = witness_test(b, 2, k, 1, N, f)
            assert gcd(D, W) == (b*b-1)*N//(1 if k % 2 else 2)
            assert abs(N*N*upper - 2) <= Fraction(6, b**N)
            # Independent check of the numerator of the first k layers.
            z = b**N
            low = sum((D//(b**(2 << i)+1))*b**(1 << i) for i in range(k))
            assert (W-z*low-z+1) % D == 0
            if b == 3 and k == 2:
                assert (W, D, gcd(W, D), z*(D//16)) == (1328, 6560, 16, 33210)
            count += 1
    print(f"Regular odd-base witnesses, exact gcd and score enclosures: {count}")


def find_start(eps, k, A, B):
    a, b = eps[k % len(eps)], eps[(k+1) % len(eps)]
    choices = {(b, -a): (1, 9), (-b, a): (3, 11),
               (-b, -a): (5, 21), (b, a): (7, 23)}
    hits = [s for s in choices[A, B] if
            [folds((s+i) << k, eps) for i in (1, 2, 3)] == [A, B, A]]
    assert len(hits) == 1
    return hits[0]


def arbitrary():
    count, controls = 0, 0
    for eps in product((-1, 1), repeat=5):
        for A, B in product((-1, 1), repeat=2):
            find_start(eps, 0, A, B)
            controls += 1
        f = lambda n: folds(n, eps)
        for k in (1, 3, 6):
            witness_test(3, 2, k, find_start(eps, k, 1, -1), 1 << k, f)
            count += 1
        for j in range(3):
            k, G = j+1+(1 << j), (1 << (2 << j))+1
            s = find_start(eps, k, -eps[j], -eps[j])
            witness_test(2, 2, k, s, G, f)
            count += 1
    # A larger check in base 2 with the explicit start s=21.
    witness_test(2, 2, 12, 21, 65537, lambda i: letter(i, 2))
    print(f"Instruction table controls: {controls}. Generalized witnesses: {count+1}")


def carries():
    count = 0
    example = []
    for b in (3, 5, 7, 11, 17, 31):
        sigma = v2(b*b-1)-1
        for k in range(1, 9):
            N, n = 1 << k, 2 << k
            D = b**n-1
            r = [pow(b, -i-1, N) for i in range(n)]
            q = [(b*t-r[i-1])//N for i, t in enumerate(r)]
            assert value(q[::-1], b) == D//N and all(0 <= t < b for t in q)
            J = max(0, k-sigma-1)
            expected = {(2*i-J)*(1 << sigma): (n >> J)*comb(J, i)
                        for i in range(J+1)}
            S, rem = divmod(sum(r), N)
            assert rem == 0
            for eps in ((1,), (-1, -1, 1, -1, 1)):
                s = find_start(eps, k, 1, -1)
                letters = [folds(s*N+i, eps) for i in range(1, 2*n+1)]
                assert letters[:n-1] == letters[n:2*n-1]
                for binary in (False, True):
                    w = [(a+1)//2 if binary else a for a in letters]
                    # Direct convolution with the actual, nonperiodic tail.
                    raw = [sum(x*y for x, y in zip(q, w[j:j+n])) for j in range(n)]
                    # Integer part of the digit-by-digit product before carrying.
                    partial = center0 = 0
                    for i in range(n):
                        center0 += q[i]*partial
                        partial = b*partial+w[i]
                    assert partial % N == 0
                    C = [partial//N-center0]
                    for a in raw:
                        C.append(b*C[-1]-a)
                    assert C[n] == C[0]
                    assert all(a % b == -c % b for a, c in zip(raw, C[1:]))
                    if k >= 2*sigma+1:
                        T = N >> sigma
                        assert C[:T] * (n//T) == C[:-1]
                        assert all((C[j]-C[j+T//2]) % b for j in range(T//2))
                        lengths = list(lower_bounds([x % b for x in C[:-1]], b))
                        assert N >> (2*sigma) <= lengths[-1] <= T
                    histogram = dict(Counter(C[:-1]))
                    target = {(S+v)//2 if binary else v: freq
                              for v, freq in expected.items()}
                    assert histogram == target
                    for j in (0, 1, n//2, n-1):
                        assert C[j]*N == sum(t*u for t, u in zip(r, w[j:j+n]))
                    if b == 3 and k == 6 and eps == (1,):
                        example.append(sorted(histogram.items()))
                    count += 1
    print(f"Signed and binary carry histograms, raw columns, periods and recurrence bounds: {count}")
    print("p=3 N=64 signed and binary (carry, count):", *example)

def layer_checks():
    count, masks, mixed = 0, 0, 0
    for p in range(3, 300, 2):
        if any(p % i == 0 for i in range(2, isqrt(p)+1)):
            continue
        r = v2(p-1)
        h = 1 << r
        roots = [v for v in range(1, p) if pow(v, h//2, p) == p-1]
        assert len(roots) == h//2
        assert all(pow(v, (p-1)//2, p) == p-1 for v in roots)
        for u in range(1, 4*h, 2):
            a = sum(pow(v, (u-1)//2, p) for v in roots)
            assert (a-(h//2)*letter(u, h)) % p == 0
        count += 1
        for layer in range(r+2):
            if h == 2 or layer == 0:
                exps = [h-1]
            elif layer == 1:
                exps = [h-1, h//2-1]
            else:
                exps = [1]
            # Evaluate B(t)/t at t^2 = v.
            for v in roots:
                assert sum(pow(v, (e-1)//2, p) for e in exps) % p
            for i in range(1, 4*h, 2):
                a = sum((1 if i % (2*h) == h-e else 0)
                        - (1 if i % (2*h) == 2*h-e else 0) for e in exps)
                assert a == word(i << layer, h, True)
            masks += 1
    for b in (3, 5, 7, 11, 17):
        for h in (4, 8, 16, 32, 64):
            for k in (0, v2(h)+2):
                if h*(1 << k) > 8192:
                    continue
                f = lambda i: word(i, h, True)
                W, D, _ = witness_test(b, h, k, 1, 1 << k, f)
                assert (W+D//(b-1)) % (1 << k) == 0
                mixed += 1
    print(f"Root sums for primes below 300: {count}. Coprime masks: {masks}. "
          f"Modified-word witnesses: {mixed}")


def stationary():
    count = 0
    for b in (5, 13, 17, 41):
        h = 1 << v2(b-1)
        for k in range(1, 5):
            N = 1 << k
            n, z = h*N, b**N
            D = b**n-1
            for A, B in ((1, -1), (h//2, b-h//2), (h//2, -h//2)):
                coding = [0, A, B]  # -1 indexes the last entry
                for s in range(2*h):
                    a = [coding[letter(s*N+i, h)] for i in range(1, 2*n+N+1)]
                    W = value(a[:n], b)
                    top = value(a[N-1:n:N], z)
                    for t in range(N):
                        assert value(a[t:t+n], b) % D == (W*pow(b, t, D)) % D
                        assert any(a[t+i] != a[t+n+i] for i in range(n-N))
                    for i in range(k):
                        y, m = b**(1 << i), 1 << (k-i)
                        E = y**h+1
                        H = -(A-B)*m*pow(z, s, E)*y**(h-1) + 2*top
                        for ell in range(i+1, k):
                            H += ((A+B)*pow(z, s, E)*(1 << (k-ell))
                                  * pow(b, (h-1)*(1 << ell), E))
                        assert (2*W-H) % E == 0
                    count += 1
    print(f"Stationary higher-order blocks, rotations, forced mismatches and residues: {count}")


def blocks():
    from blocks import best_block
    count = 0
    for b, alphabet in ((2, [0, 1]), (3, [-1, 0, 1]), (5, [0, 2, 4])):
        low, high = min(alphabet), max(alphabet)
        for a in product(alphabet, repeat=6):
            periods = range(1, len(a)+1)
            w = best_block(b, a, periods, lo=low, hi=high)
            # Comparison to a direct left-to-right search, retaining all starts.
            bound = None
            for n in periods:
                D = b**n-1
                for u in range(len(a)+1-n):
                    W = value(a[u:u+n], b)
                    m = 0
                    while u+n+m < len(a) and a[u+m] == a[u+n+m]:
                        m += 1
                    x = Fraction((high-low)*D, (b-1)*b**m*gcd(W, D)**2)
                    bound = x if bound is None else min(bound, x)
            assert w.upper == bound
            assert gcd(w.unit, b) == gcd(w.unit, w.center) == 1
            # The center covers the entire interval, including its two ends.
            center = w.unit*value(a[:w.start], b)+w.center
            for tail in (low, high):
                end = (value(a, b)+Fraction(tail, b-1))/b**len(a)
                assert w.unit*abs(w.q*end-center) <= w.upper
            count += 1
    print(f"Exhaustive six-letter comparisons with direct search and interval endpoints: {count}")


def returns():
    count = 0
    for eps in product((-1, 1), repeat=5):
        for k in (1, 3, 6):
            N = 1 << k
            for A, B in product((-1, 1), repeat=2):
                s = find_start(eps, k, A, B)
                assert all(folds(i, eps) == folds(i+32*N, eps)
                           for i in range(s*N+1, (s+4)*N))
                count += 1
    for h in (4, 8, 16, 32):
        N = 1 << (v2(h)+2)
        assert all(word(i, h, True) == word(i+4*h*h*N, h, True)
                   for i in range(N+1, (2*h+1)*N))
        count += 1
    print(f"Returns of the full factors used in the cutoff bounds: {count}")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O. The tests rely on assertions.")
    regular()
    arbitrary()
    carries()
    layer_checks()
    stationary()
    blocks()
    returns()
    print("All finite checks passed.")

"""Finite checks for SLOPE-AUDIT §§17–19. Python standard library only."""
from itertools import product
from collections import Counter

def valuation(p, value):
    assert value
    e = 0
    while value % p == 0:
        e += 1
        value //= p
    return e

def check(p, steps, signs=(-1, 1), a=3, expand=False):
    lengths = [(1, 1)]
    rules = []
    b = a
    h = a
    depths = [h]
    for e in steps:
        d, s = 2 * p**e, p**(e + 2)
        rules.append((d, s))
        b += e+1
        h += b
        depths.append(h)
        v, u = lengths[-1]
        lengths.append((s*u, d*v + s*u))
    M = p**(h+4)
    ident = (1, 0, 0, 1)
    def mul(X, Y):
        a, b, c, d = X
        u, v, w, x = Y
        return ((a*u+b*w)%M, (a*v+b*x)%M, (c*u+d*w)%M, (c*v+d*x)%M)
    def power(X, e):
        if e < 0:
            a, b, c, d = X
            det = (a*d-b*c) % M
            X = ((det*d)%M, (-det*b)%M, (-det*c)%M, (det*a)%M)
            e = -e
        Y = ident
        while e:
            if e % 2:
                Y = mul(Y, X)
            X = mul(X, X)
            e //= 2
        return Y
    def action(y, X):
        a, b, c, d = X
        return ((b+y*d)*pow(a+y*c, -1, M)) % M
    def eigen(X, sign):
        a, b, c, d = X
        y = sign
        for _ in range((h+4).bit_length()):
            y = (y-(b+(d-a)*y-c*y*y)*pow(d-a-2*c*y, -1, M)) % M
        assert action(y, X) == y
        return y
    V = (p**(a+1), 1, 1, 0)
    U = (p**a, 1, 1, 0)
    pairs = [(V, U)]
    b = a
    for e, (d, s) in zip(steps, rules):
        T = power(U, s)
        U = mul(power(V, d), T)
        V = T
        pairs.append((V, U))
        b += e+1
        assert valuation(p, V[0]+V[3]) == b+1
        assert valuation(p, U[0]+U[3]) == b
    roots = []
    tested = Counter()
    for sign in signs:
        q = eigen(U, sign)
        roots.append(q % (p**(h+1)))
        for i, (d, s) in enumerate(rules):
            v, u = pairs[i]
            assert valuation(p, (action(q, v)-q) % M) == depths[i]
            assert valuation(p, (action(q, u)-q) % M) == depths[i+1]
            tested['matrix steps'] += 1
        if not expand:
            continue
        # Tile at the top of the diagram is the long one.
        types = [[1]]
        markers = []
        for d, s in reversed(rules):
            W = []
            flags = []
            for j, bit in enumerate(types[-1]):
                L = d * bit
                W.extend([0]*L + [1]*s)
                flags.extend((j, t, L) for t in range(L+s))
            types.append(W)
            markers.append(flags + [(len(types[-2]), 0, 0)])
        types.reverse()
        markers.reverse()
        y = q
        codes = []
        for pos, bit in enumerate(types[0]):
            x = pos
            c = 0
            prev = 1
            digits = []
            for i, (d, s) in enumerate(rules):
                j, u, L = markers[i][x]
                if u == 0:
                    x, z, c = j, -c, 0
                elif u >= L:
                    x, z, c = j+1, -c, L+s-u
                elif u == d-1 and c == 0:
                    x, z, c = j+1, -prev, s
                    tested['overflow carries'] += 1
                else:
                    x, z, c = j, prev*u-c, 0
                assert -prev <= z <= prev*(d-1)-1
                prev = s
                digits.append(z)
            z = q
            for i in range(len(steps)-1, -1, -1):
                A = pairs[0][0] if i == 0 else pairs[i-1][1]
                z = action(z, power(A, digits[i]))
            assert (y-z) % p**h == 0
            codes.append(y % p**h)
            y = action(y, pairs[0][bit])
            tested['digit cuts'] += 1
        assert (y-q) % p**h == 0
        cand = set()
        for i, e in enumerate(steps):
            cand.add(depths[i])
            for j in range(e + (steps[i-1]+2 if i else 0)):
                cand.add(depths[i+1]-j-1)
        expected = len(set(codes))
        prev = 1
        for l in range(1, h+1):
            count = len(set(c % (p**l) for c in codes))
            if count > prev:
                assert l-1 in cand
            prev = count
        assert prev == expected
        tested['distinct terminal codes'] += expected
        for i in range(1, len(depths)):
            last = {}
            v, u = lengths[i-1]
            min_gap = min(u, v*rules[i-1][0])
            for pos, c in enumerate(codes):
                item = c % (p**depths[i])
                if item in last:
                    assert pos - last[item] >= min_gap
                    tested['repeated codes'] += 1
                last[item] = pos
    return roots, tested

if __name__ == "__main__":
    tally = Counter()
    for p in (3, 5, 7):
        seen = set()
        for steps in product((0, 1), repeat=8):
            roots, tested = check(p, steps)
            assert all(q not in seen for q in roots)
            seen.update(roots)
            tally.update(tested)
        tally['distinct eigenrows'] += len(seen)
    for steps in product((0, 1), repeat=3):
        _, tested = check(3, steps, expand=True)
        tally.update(tested)
    print(tally)

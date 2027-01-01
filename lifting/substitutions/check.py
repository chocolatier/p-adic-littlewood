"""Arithmetic checks for this directory. Run with assertions enabled."""
from collections import Counter
from itertools import product
from random import Random

from coding_check import matrix_pair, scan, singular_cycle, trace_step
from cycles import I, O, allowed, complement, jet_step, primitive_half_length, states, step, test
from power_witness import IDENTITY, build, matmul, transfer, valuation
from trace_check import check_word, family, identity, periodic_states, trace_poly


def witness_checks():
    rnd = Random(1735718)
    counts = Counter()
    largest = 0
    for p, k in product((2, 3, 5, 7), (1, 2, 3)):
        for _ in range(20):
            prefix = tuple(rnd.randint(1, 9) for _ in range(rnd.randint(0, 10)))
            word = tuple(rnd.randint(1, 9) for _ in range(rnd.randint(1, 3)))
            result = build(prefix, word, p, k)
            counts[result['a'] > k//2] += 1
            largest = max(largest, result['Q'].bit_length())
            E = 6 if p == 2 else p+int(p % 4 == 3)
            assert result['e'] <= E
            assert result['used'] <= result['copies'] <= E*(p**k+(k//2+1)//2)
    assert min(counts.values()) > 0
    print('Finite witnesses:', sum(counts.values()), 'stripping branches:',
          counts[False], counts[True], 'largest bit length:', largest)
    default = build((1, 3), (2, 1), 5, 2)
    assert (default['e'], default['d'], default['j'], default['vector'],
            default['valuation']) == (3, 1, 25, (1, -4), 3)
    assert default['copies'] == 75
    deep = build((1, 3), (1,)*144+(2,)*144, 2, 1)
    assert deep['d'] >= 4 and deep['a'] > 0
    print('Default and high starting-depth examples passed')


def matrix_jet_checks():
    # At 61 all 14 trace states split and the relevant roots are simple.
    # Realize a pair directly with X=(t,-1;1,0), Y=(0,z;-1/z,t).
    # Then v=z+1/z. Take finite differences in t,z modulo 61^2.
    p, mod = 61, 61**2
    phi = next(x for x in range(mod) if (x*x-x-1) % mod == 0)

    def reduce(x):
        return (x[0]+phi*x[1]) % mod

    zs = {(x+pow(x, -1, mod)) % mod: x for x in range(mod) if x % p}

    def actual(w, t, z):
        x = (t, -1, 1, 0)
        y = (0, z, -pow(z, -1, mod), t)

        def word(a, b):
            d = IDENTITY
            for c in w:
                d = matmul(d, a if c == 'a' else b, mod)
            return d

        a, b = word(x, y), word(y, x)
        assert (a[0]+a[3]-b[0]-b[3]) % mod == 0
        c = matmul(a, b, mod)
        return (a[0]+a[3]) % mod, (c[0]+c[3]) % mod

    rng = Random(3948581)
    trials = 0
    assert len(list(states())) == 14
    for state in states():
        t, v = map(reduce, state)
        z = zs[v]
        dv = (1-pow(z, -2, p)) % p
        assert dv
        for _ in range(20):
            u = ''.join(rng.choice('ab') for _ in range(rng.randint(1, 12)))
            h = complement(u)
            w = (u+(h[::-1] if trials % 2 else h))*rng.randint(1, 3)
            a = actual(w, t, z)
            b = actual(w, t+p, z)
            c = actual(w, t, z+p)
            for jet, x, y, r in zip(jet_step(w, state), a, b, c):
                assert reduce(jet.x) == x
                assert (x+p*reduce(jet.t)-y) % mod == 0
                assert (x+p*dv*reduce(jet.v)-r) % mod == 0
            trials += 1
    print('Direct matrix checks of values and first derivatives:', trials)
    assert test('aaabbbba') and not test('ababab')
    for i in range(20):
        u = ''.join(rng.choice('ab') for _ in range(1+i % 7))
        h = complement(u)
        w = (u+(h[::-1] if i % 2 else h))*(1+i % 2)
        a, b = (2, 1), (3, 7, 2)
        for p in (2, 3, 5, 7):
            mod = p**5
            pair = matrix_pair(w, a, b, mod)
            for n in (3, 4, 5):
                pair = trace_step(w, pair, mod)
                assert pair == matrix_pair(w, a, b, mod, n)
    print('Modular trace updates against direct substitution products: 240')


def palindromes():
    code = {'a': (1, 2), 'b': (3, 4, 1)}

    def M(w):
        return transfer(sum((code[i] for i in w), ()))

    def adj(m):
        a, b, c, d = m
        return d, -b, -c, a

    x, y = M('a'), M('b')
    K = tuple(a-b for a, b in zip(matmul(x, y), matmul(y, x)))
    assert K[0]*K[3] != K[1]*K[2] and K[0]+K[3] == 0
    for A, B, P in [('aabbaa', 'abaaba', ''), ('aababa', 'abaaab', 'a')]:
        def tau(w):
            return ''.join(A if c == 'a' else B for c in w)

        X, Y, T = 'a', 'b', ''
        for n in range(1, 4):
            X, Y, T = tau(X), tau(Y), tau(T)+P
            assert X.startswith(T) and T == T[::-1]
            h = len(T)//2
            D, c = T[:h], T[h:len(T)-h]
            L = matmul(M(T), K)
            Q = matmul(matmul(M(D), matmul(M(c), K)), adj(M(D)))
            assert Q == L
            for W in (X, Y):
                assert W+T == T+W[::-1]
                assert matmul(M(W), L) == matmul(L, adj(M(W)))
    code3 = {'a': '01', 'b': '02'}
    sigma = {'0': '01', '1': '0102020101', '2': '0201010201'}
    for x, w in [('a', 'aabbaa'), ('b', 'abaaba')]:
        assert ''.join(sigma[c] for c in code3[x]) == ''.join(code3[c] for c in w)
    print('Palindromic midpoint identities and ternary return example passed')


def reverse_words():
    for m in range(1, 8):
        for letters in product('ab', repeat=m-1):
            u = 'a'+''.join(letters)
            w = u+complement(u)[::-1]
            x, y = transfer((1, 2, 1)), transfer((2, 2))
            mod = 5**6

            def mul(a, b):
                z = IDENTITY
                for c in w:
                    z = matmul(z, a if c == 'a' else b, mod)
                return z

            for i in range(6):
                x, y = mul(x, y), mul(y, x)
                if i % 2:
                    assert x[1] == x[2] and y[1] == y[2]
                else:
                    assert x == (y[0], y[2], y[1], y[3])
    print('Transpose-pair alternation: 127 half-words over six levels')


def root_checks():
    """Compare the length shortcut against the unshortened trace test."""
    assert primitive_half_length('abbaabba') == 2
    assert primitive_half_length('abababab') == 1
    assert singular_cycle('abbaabba', 5) is None
    assert singular_cycle('aaabbbba'*2, 5) == ((-1, 1), 1)
    words = set()
    for m in range(1, 7):
        for u in map(''.join, product('ab', repeat=m)):
            for suffix in (complement(u), complement(u)[::-1]):
                w = u+suffix
                for i in range(len(w)):
                    for k in range(1, 4):
                        words.add((w[i:]+w[:i])*k)
    direct = 0
    for w in sorted(words):
        # Brute-force root extraction independent of cyclic shifts.
        d = next(j for j in range(1, len(w)+1)
                 if w[:j]*(len(w)//j) == w)
        assert primitive_half_length(w)*2 == d
        if len(w) % 3 == 0:
            assert singular_cycle(w, 5) is None
            continue
        expected = None
        for t in (1, -1):
            s = ((t, 0), I)
            if step(w, s) == (s, O):
                a, b = jet_step(w, s)
                expected = (t, 1), valuation(a.t[0]+b.v[0], 5)
        assert singular_cycle(w, 5) == expected
        direct += 1
    print('Rotations and powers:', len(words), 'root checks,', direct,
          'direct A4 Jacobian comparisons away from the order-3 exclusion')


def family_checks():
    assert family('a', 'baabbab') == ([0, 4], [])
    assert not identity('aaabbabb')
    assert not check_word('aaabbabb', (1, 2), (2, 1))
    for n in range(0, 60, 2):
        w = 'a'+'ab'*n+'baabbab'
        if n >= 2:
            assert not allowed(w)
        actual = {s: det for s, _, det in periodic_states(w)}
        expected = {}
        if n % 6 in (0, 4):
            sign = -1 if n % 6 == 0 else 1
            expected[((sign, 0), I)] = (-4*(n//6), 0)
        if n % 10 == 2:
            j = n//10
            x, y = 8+28*j, 4+24*j
            expected[((-1, 1), (1, -1))] = (x, y)
            expected[((0, -1), (0, 1))] = (x+y, -y)
        assert actual == expected
    print('Affine Jacobian table for a(ab)^n baabbab checked on two periods')
    rng = Random(2123)
    for _ in range(100):
        # Exact trace polynomials against matrices of determinant one.
        x = transfer((rng.randint(1, 5), rng.randint(1, 5)))
        y = transfer((rng.randint(1, 5), rng.randint(1, 5)))
        xy = matmul(x, y)
        t, u, v = x[0]+x[3], y[0]+y[3], xy[0]+xy[3]
        w = ''.join(rng.choice('ab') for _ in range(rng.randint(1, 25)))
        p = IDENTITY
        for c in w:
            p = matmul(p, x if c == 'a' else y)
        assert sum(c*t**i*u**j*v**k for (i, j, k), c in trace_poly(w).items()) == p[0]+p[3]
    print('Three-variable trace polynomials against integer products: 100')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    witness_checks()
    matrix_jet_checks()
    palindromes()
    reverse_words()
    root_checks()
    family_checks()
    scan(13, 4, 5, 12)
    scan(13, 4, 5, 12, reverse=True)

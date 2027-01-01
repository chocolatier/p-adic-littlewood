"""Exact finite trace test for a cyclic or reverse-cyclic complement.

Run python cycles.py --halves 8 or python cycles.py aaabbb.
A PASS is a sufficient condition in CYCLIC.md. A cycle with zero Jacobian
is an obstruction to this test only. No package dependencies.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product

# (a,b) denotes a+b*phi where phi^2=phi+1.
O = (0, 0)
I = (1, 0)
F = (0, 1)
B = (1, -1)  # conjugate of phi
T = (2, 0)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[0], -x[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c+b*d, a*d+b*c+b*d


def states():
    tr = {I, neg(I), F, neg(F), B, neg(B)}
    for x, y in product(sorted(tr), repeat=2):
        k = plus(T, times(plus(y, neg(T)), plus(plus(y, T), neg(times(x, x)))))
        if k in tr or k == O:
            yield x, y


# First-order jets (value, d/dt, d/dv) in Z[phi].
class Jet:
    def __init__(self, x=O, t=O, v=O):
        self.x, self.t, self.v = x, t, v

    def __add__(self, b):
        return Jet(plus(self.x, b.x), plus(self.t, b.t), plus(self.v, b.v))

    def __neg__(self):
        return Jet(neg(self.x), neg(self.t), neg(self.v))

    def __sub__(self, b):
        return self + (-b)

    def __mul__(self, b):
        return Jet(times(self.x, b.x),
                   plus(times(self.x, b.t), times(self.t, b.x)),
                   plus(times(self.x, b.v), times(self.v, b.x)))


def jet_step(word, state):
    t, v = Jet(state[0], I), Jet(state[1], O, I)
    a, b, c, d = Jet(I), Jet(), Jet(), Jet()
    q = v-t*t
    for symbol in word:
        # Right multiplication on coefficients of I, X, Y, XY.
        if symbol == 'a':
            a, b, c, d = -b+c*q-d*t, a+(b+c)*t+d*v, c*t+d, -c
        else:
            a, b, c, d = -c, -d, a+c*t, b+d*t
    u = a+a+(b+c)*t+d*v
    f = b+c+d*t
    z = Jet(T)+(v-Jet(T))*f*f
    return u, z


def step(word, state):
    u, z = jet_step(word, state)
    jac = plus(times(u.t, z.v), neg(times(u.v, z.t)))
    return (u.x, z.x), jac


def complement(word):
    return word.translate(str.maketrans('ab', 'ba'))


def allowed(word):
    return (bool(word) and set(word) == {'a', 'b'}
            and (complement(word) in word+word
                 or complement(word)[::-1] in word+word))


def primitive_half_length(word):
    """Half the length of the primitive root, for either allowed symmetry."""
    if not allowed(word):
        raise ValueError('The complement must rotate the word or its reversal.')
    # The least positive cyclic shift fixing the word is its root length.
    # Either symmetry descends to the root, which is therefore balanced.
    d = (word+word).find(word, 1)
    assert d >= 2 and d % 2 == 0 and word[:d]*(len(word)//d) == word
    return d//2


def test(word):
    if not allowed(word):
        raise ValueError('The complement must rotate the word or its reversal.')
    graph = {s: step(word, s) for s in states()}
    failures = []
    for s, (target, jac) in graph.items():
        if jac != O:
            continue
        # Follow the forward path. The singular transition matters only
        # on a periodic orbit, never on a preperiod.
        path = [s]
        while target in graph and target not in path:
            path.append(target)
            target = graph[target][0]
        if target == s:
            failures.append(tuple(path))
    return failures


def typ(failed):
    return tuple(sorted({'3' if u[1] == v[1] == 0 else '5'
                         for cycle in failed for u, v in cycle}))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--halves', type=int, default=0)
    parser.add_argument('--reverse', action='store_true')
    parser.add_argument('word', nargs='?', default='')
    args = parser.parse_args()
    if args.word and not allowed(args.word):
        parser.error('The complement must rotate the word or its reversal.')
    if args.halves < 0:
        parser.error('The number of half lengths must be nonnegative.')
    assert len(list(states())) == 14
    if args.halves:
        print('Half length   PASS   3-only   5-only   both')
        for m in range(1, args.halves+1):
            counts = Counter()
            for rest in product('ab', repeat=m-1):
                u = 'a'+''.join(rest)
                h = complement(u)
                counts[typ(test(u+(h[::-1] if args.reverse else h)))] += 1
            print(f"{m:11d} {counts[()]:6d} {counts[('3',)]:8d}"
                  f" {counts[('5',)]:8d} {counts[('3','5')]:6d}")
    if args.word:
        failed = test(args.word)
        print('Unresolved cycles' if failed else 'PASS', *failed)

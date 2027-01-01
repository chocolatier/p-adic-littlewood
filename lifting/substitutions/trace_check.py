"""Trace identities for balanced complement substitutions.

A PASS uses the proof in TRACE.md. With no coding specified, require a
universal trace identity. Alternatively give coding blocks of equal trace
and determinant using --u and --v. The --family option checks all words
prefix (ab)^n suffix, n>=0, by the universal identity and finitely many
affine Jacobian tests. Singular parameters are inconclusive only.
"""
from argparse import ArgumentParser
from collections import defaultdict

from cycles import O, neg, plus, states, step, times
from power_witness import parse_word, transfer


def balanced(word):
    return bool(word) and set(word) == {'a', 'b'} and word.count('a')*2 == len(word)


def polynomial(*terms):
    """Sum (scale, x-power, y-power, v-power, coefficient dictionary)."""
    out = defaultdict(int)
    for scale, i, j, k, f in terms:
        for (r, s, t), c in f.items():
            out[r+i, s+j, t+k] += scale*c
    return {key: val for key, val in out.items() if val}


def trace_poly(word):
    """Trace of word(X,Y) for det X=det Y=1 and x=tr X,y=tr Y,v=tr XY."""
    a, b, c, d = {(0, 0, 0): 1}, {}, {}, {}
    for symbol in word:
        # Coefficients on I,X,Y,XY, using YX=(v-xy)I+yX+xY-XY.
        if symbol == 'a':
            a, b, c, d = (
                polynomial((-1, 0, 0, 0, b), (1, 0, 0, 1, c),
                           (-1, 1, 1, 0, c), (-1, 0, 1, 0, d)),
                polynomial((1, 0, 0, 0, a), (1, 1, 0, 0, b),
                           (1, 0, 1, 0, c), (1, 0, 0, 1, d)),
                polynomial((1, 1, 0, 0, c), (1, 0, 0, 0, d)),
                polynomial((-1, 0, 0, 0, c)))
        elif symbol == 'b':
            a, b, c, d = (
                polynomial((-1, 0, 0, 0, c)),
                polynomial((-1, 0, 0, 0, d)),
                polynomial((1, 0, 0, 0, a), (1, 0, 1, 0, c)),
                polynomial((1, 0, 0, 0, b), (1, 0, 1, 0, d)))
        else:
            raise ValueError('Use the binary letters a,b.')
    return polynomial((2, 0, 0, 0, a), (1, 1, 0, 0, b),
                      (1, 0, 1, 0, c), (1, 0, 0, 1, d))


def identity(word):
    if not balanced(word):
        return False
    f = trace_poly(word)
    return all(f.get((j, i, k)) == c for (i, j, k), c in f.items())


def equal_coding(u, v):
    if not u or not v or min(u+v) < 1 or u+v == v+u:
        raise ValueError('Give noncommuting nonempty blocks of positive digits.')
    x, y = transfer(u), transfer(v)
    return len(u) % 2 == len(v) % 2 and x[0]+x[3] == y[0]+y[3]


def periodic_states(word):
    """Yield source, image and determinant on the cycles of the 14-state graph."""
    graph = {s: step(word, s) for s in states()}
    for s, (target, det) in graph.items():
        t = target
        for _ in graph:
            if t == s:
                yield s, target, det
                break
            if t not in graph:
                break
            t = graph[t][0]


def check_word(word, u=None, v=None):
    if not balanced(word):
        raise ValueError('Use a nonempty balanced binary word.')
    coding = equal_coding(u, v) if u is not None or v is not None else False
    if not coding and not identity(word):
        raise ValueError('Neither the universal nor the equal-coding trace test applies.')
    return [s for s, _, det in periodic_states(word) if det == O]


def family(prefix, suffix):
    def word(n):
        return prefix+'ab'*n+suffix

    if not all(identity(word(n)) for n in (0, 1)):
        raise ValueError('The first two words fail the universal trace test.')
    isolated = set()
    progressions = set()
    for r in range(30):
        for state, target, d0 in periodic_states(word(r)):
            t1, d1 = step(word(r+30), state)
            t2, d2 = step(word(r+60), state)
            delta = plus(d1, neg(d0))
            assert t1 == t2 == target and d2 == plus(d1, delta)
            if delta == O:
                if d0 == O:
                    progressions.add(r)
                continue
            j = 0 if delta[0] else 1
            q = -d0[j]//delta[j]
            if q >= 0 and plus(d0, times(delta, (q, 0))) == O:
                isolated.add(r+30*q)
    return sorted(isolated), sorted(progressions)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--family', nargs=2, metavar=('prefix', 'suffix'))
    parser.add_argument('--u', type=parse_word)
    parser.add_argument('--v', type=parse_word)
    parser.add_argument('word', nargs='?')
    args = parser.parse_args()
    try:
        if args.family:
            if args.word or args.u is not None or args.v is not None:
                raise ValueError('Use the family option by itself.')
            isolated, progressions = family(*args.family)
            print('PASS except for the following inconclusive parameters')
            print('Isolated n:', isolated)
            print('Residues mod 30:', progressions)
        elif args.word:
            unresolved = check_word(args.word, args.u, args.v)
            print('Singular cycle states' if unresolved else 'PASS', *unresolved)
        else:
            parser.print_help()
    except ValueError as exc:
        parser.error(str(exc))

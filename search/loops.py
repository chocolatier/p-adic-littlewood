"""Generate or verify explicit lower witnesses for the binary tail windows.
With no options this reads only the small JSON file, not the large graphs.
All operations use integers, without truncation or floating point.
"""
import argparse
import json
from pathlib import Path

DEFAULT = Path(__file__).resolve().parents[1] / "results" / "loops.json"
I = 1, 0, 0, 1
M = dict(D=(2, 0, 0, 1), A=(2, 1, 0, 1), F=(1, 0, 0, 2),
         S=(1, 0, -1, 2), W=(1, 1, 1, -1))


def insist(test):
    if not test:
        raise ValueError("invalid circuit certificate")


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def det(m):
    a, b, c, d = m
    return a*d-b*c


def matrix(word):
    m = I
    for s in word:
        m = mul(m, (int(s, 36), 1, 1, 0))
    return m


def conjugate(h, m, cmax):
    # Test whether m h m^(-1) is a nonempty digit matrix at the given cap.
    u, v, w, z = m
    g = mul(mul(m, h), (z, -v, -w, u))
    if any(a % det(m) for a in g):
        return None
    g = tuple(a // det(m) for a in g)
    r, word = g, []
    while r != I:
        a, b, c, d = r
        if c <= 0 or d < 0 or a < c or b < d:
            return None
        digit = min(a//c, b//d if d else cmax+1)
        if not 1 <= digit <= cmax:
            return None
        # A single unbounded step in a two-hit profile can emit digits
        # up to 34. Values through 15 have the same spelling as in hex.
        word.append("0123456789abcdefghijklmnopqrstuvwxyz"[digit])
        r = c, d, a-digit*c, b-digit*d
    word = ''.join(word)
    if not word:
        return None
    insist(matrix(word) == g and mul(m, h) == mul(g, m))
    return g, word


def search(a, b, cap, depth, last=I, free=None):
    if depth == 0:
        return ""
    maximum = 2*cap+2 if free == 1 else cap
    for name, m in M.items():
        if not any(k % 2 for k in mul(m, last)):
            continue
        ra = conjugate(a, m, maximum)
        if ra is None:
            continue
        rb = conjugate(b, m, maximum)
        if rb is None:
            continue
        branch = search(ra[0], rb[0], cap, depth-1, m, free-1 if free is not None else None)
        if branch is not None:
            return name + branch
    return None


def verify(row):
    cap, depth, a, b, states = (row[k] for k in ('C', 'N', 'a', 'b', 'states'))
    insist(2 <= cap <= 16 and len(states)+1 == depth)
    insist(all(1 <= int(ch, 36) <= cap for ch in a+b))
    insist(a+b != b+a)
    x, y = matrix(a), matrix(b)
    product = I
    for j, letter in enumerate(states, 1):
        m = M[letter]
        product = mul(m, product)
        insist(abs(det(product)) == 2**j and any(t % 2 for t in product))
        maximum = 2*cap+2 if row.get('free') == j else cap
        xa, yb = conjugate(x, m, maximum), conjugate(y, m, maximum)
        insist(xa and yb)
        x, u = xa
        y, v = yb
        insist(u+v != v+u and mul(product, matrix(a)) == mul(x, product))
        insist(mul(product, matrix(b)) == mul(y, product))
    print(f"PASS cap {cap:2}, {depth:2} multiples, loop lengths {len(a)} + {len(b)}")


def candidates(a, b):
    # Optional shortening. Recheck from scratch regardless of this heuristic.
    if len(a) > len(b):
        a, b = b, a
    if not a or a+b == b+a:
        return
    yield a, b
    if b.startswith(a):
        yield from candidates(a, b[len(a):])
    elif b.endswith(a):
        yield from candidates(a, b[:-len(a)])


def extract(path, free=None):
    header, *lines = path.read_text().splitlines()
    cap, depth = map(int, header.split())
    possible = {pair for line in lines for pair in candidates(*line.split())}
    trials = sorted(possible, key=lambda p: (len(p[0])+len(p[1]), p))
    for a, b in trials:
        states = search(matrix(a), matrix(b), cap, depth, free=free)
        if states is not None:
            result = dict(C=cap, N=depth+1, a=a, b=b, states=states)
            if free is not None:
                result["free"] = free
            return result
    raise ValueError(f"No two circuits found from {path}")


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--from-graph', type=Path, nargs='+', help='return-word files from branch.cpp')
    cli.add_argument('--file', type=Path, default=DEFAULT)
    args = cli.parse_args()
    if args.from_graph:
        records = [extract(p) for p in args.from_graph]
    else:
        records = json.loads(args.file.read_text())
    for row in records:
        verify(row)
    if args.from_graph:
        args.file.write_text(json.dumps(records, indent=2)+'\n', encoding='ascii')

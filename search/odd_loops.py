"""Check small odd-prime lower witnesses. Read the full graph tables only
when rediscovering the witnesses with --extract. Uses exact integers."""
from argparse import ArgumentParser
from pathlib import Path
import json
from math import isqrt
from loops import I, mul, det, candidates, conjugate, insist, matrix
from transducer import dom

ROOT = Path(__file__).resolve().parents[1]
RESULT = ROOT / "results" / "odd-loops.json"


def find(x, y, prime, cap, n, mats, last=I):
    if n == 0:
        return []
    for m in mats:
        if not any(v % prime for v in mul(m, last)):
            continue
        a = conjugate(x, m, cap)
        if not a:
            continue
        b = conjugate(y, m, cap)
        if not b:
            continue
        tail = find(a[0], b[0], prime, cap, n-1, mats, m)
        if tail is not None:
            return [m] + tail
    return None


def extract(p, work):
    header, *pairs = (work / f"odd{p}.txt").read_text().splitlines()
    c, depth = map(int, header.split())
    info, *data = (work / f"new-t-{p}.txt").read_text().splitlines()
    prime, cap, size, _ = map(int, info.split())
    insist((prime, cap) == (p, c))
    mats = [tuple(map(int, z.split())) for z in data[:size]]
    possible = {trial for line in pairs for trial in candidates(*line.split())}
    for a, b in sorted(possible, key=lambda w: (len(w[0])+len(w[1]), w)):
        states = find(matrix(a), matrix(b), p, cap, depth, mats)
        if states is not None:
            return dict(p=p, C=c, N=depth+1, a=a, b=b, matrices=states)
    raise ValueError(f"no closed pair for p={p}")


def verify(row):
    p, c, n, a, b, states = (row[k] for k in ('p', 'C', 'N', 'a', 'b', 'matrices'))
    insist(p >= 3 and all(p % r for r in range(2, isqrt(p)+1)))
    insist(n == 1+len(states) and a+b != b+a)
    insist(all(1 <= int(r,16) <= c for r in a+b))
    product = I
    x, y = matrix(a), matrix(b)
    for j, m in enumerate(states, 1):
        insist(abs(det(m)) == p and dom(m) is not None)
        product = mul(m, product)
        insist(any(v % p for v in product) and abs(det(product)) == p**j)
        xa, yb = conjugate(x, m, c), conjugate(y, m, c)
        insist(xa and yb)
        x, a1 = xa
        y, b1 = yb
        insist(a1+b1 != b1+a1)
        insist(mul(product,matrix(a)) == mul(x,product))
        insist(mul(product,matrix(b)) == mul(y,product))
    print(f"PASS p={p:2}, cap {c:2}, {n:2} multiples, loop lengths {len(a)} + {len(b)}")


if __name__ == '__main__':
    cli = ArgumentParser(description=__doc__)
    cli.add_argument('--extract', type=int, nargs='+', metavar='PRIME')
    cli.add_argument('--work', type=Path, default=ROOT/'.work')
    cli.add_argument('--file', type=Path, default=RESULT)
    args = cli.parse_args()
    records = [extract(p, args.work) for p in args.extract] if args.extract else json.loads(args.file.read_text())
    for record in records:
        verify(record)
    if args.extract:
        args.file.write_text('[\n  '+',\n  '.join(json.dumps(r) for r in records)+'\n]\n', encoding='ascii')

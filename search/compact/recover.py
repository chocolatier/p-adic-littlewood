"""Recover short doubling witnesses from paired words or a packed graph dump.

Use base-36 characters (g denotes digit 16). The exact matrix checks do not
depend on a graph or on whether the candidates minimize the word lengths.
"""
from argparse import ArgumentParser
from collections import Counter
from heapq import heappop, heappush
from itertools import combinations
import json
from math import gcd
from pathlib import Path

I = (1, 0, 0, 1)
M = dict(D=(2, 0, 0, 1), A=(2, 1, 0, 1), F=(1, 0, 0, 2),
         S=(1, 0, -1, 2), W=(1, 1, 1, -1))
ALPHABET = "0123456789abcdefg"


def check(ok, message="invalid doubling ladder"):
    if not ok:
        raise ValueError(message)


def mul(m, n):
    a, b, c, d = m
    e, f, g, h = n
    return a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h


def det(m):
    a, b, c, d = m
    return a * d - b * c


def word(data):
    p = I
    for digit in data:
        a = int(digit, 36) if isinstance(digit, str) else digit
        p = mul(p, (a, 1, 1, 0))
    return p


def divide(x, m):
    a, b, c, d = m
    z = mul(x, (d, -b, -c, a))
    check(all(v % det(m) == 0 for v in z))
    return tuple(v // det(m) for v in z)


def entrance(states):
    # A positive primitive bottom row in the row lattice of the final product.
    p = I
    for s in states:
        p = mul(M[s], p)
    a, b, c, d = p
    modulus = abs(det(p))
    check(modulus == 1 << len(states) and any(v & 1 for v in p))

    def prefix(u, v):
        data = []
        while v:
            q, r = divmod(u, v)
            u, v = v, r
            data.append(q)
        check(u == 1)
        return [0, *reversed(data)]

    for radius in range(1, 50):
        for i in range(-radius, radius + 1):
            for j in range(-radius, radius + 1):
                if max(abs(i), abs(j)) != radius:
                    continue
                u, v = i * a + j * c, i * b + j * d
                if u > v > 0 and gcd(u, v) == 1:
                    return prefix(u, v)
    # A larger prefix always exists. Normalize an odd coordinate modulo
    # 2^n, then lift it to coprime coordinates with u > v > 0.
    a, b = (a, b) if (a | b) & 1 else (c, d)
    if b & 1:
        return prefix(a * pow(b, -1, modulus) % modulus + 2 * modulus, 1)
    v = b * pow(a, -1, modulus) % modulus or modulus
    return prefix(1 + v * modulus, v)


def emit(s, w, cap):
    """Try a complete turn returning to the same five-state residual."""
    start, out = s, []
    for i, x in enumerate(w):
        a = int(x, 36)
        if s in "DA":
            small = (w[i + 1] == "1") if i + 1 < len(w) else start == "S"
            d = 2 * a + (s == "A") + small
            if d > cap:
                return None
            out.append(ALPHABET[d])
            s = "S" if small else "F"
        elif s == "F":
            if a == 1:
                return None
            out.append(ALPHABET[a // 2])
            if a % 2:
                out.append("1")
            s = "W" if a % 2 else "D"
        elif s == "S":
            if a != 1:
                return None
            s = "W"
        elif a == 1:
            s = "A"
        elif a == 2:
            out.append("2")
        else:
            out.extend(("1", ALPHABET[(a - 1) // 2]))
            if a % 2 == 0:
                out.append("1")
            s = "D" if a % 2 else "W"
    if s == start and out:
        return "".join(out)
    return None


def search(a, b, cap, steps, previous=I):
    if not steps:
        return ""
    for s, m in M.items():
        if not any(x & 1 for x in mul(m, previous)):
            continue
        u = emit(s, a, cap)
        v = emit(s, b, cap) if u else None
        if u and v:
            tail = search(u, v, cap, steps - 1, m)
            if tail is not None:
                return s + tail
    return None


def verify(row):
    cap, n, a, b, states = (row[k] for k in ("C", "N", "a", "b", "states"))
    check(2 <= cap <= 16 and n == len(states) + 1)
    check(a + b != b + a)
    prefix = entrance(states)
    g = word(prefix)
    layers = [(g, a, b)]
    x, y, p = word(a), word(b), I
    for j in range(n):
        check(a and b and all(1 <= int(d, 36) <= cap for d in a + b))
        check(abs(det(g)) == 1 and abs(det(p)) == 1 << j and any(v & 1 for v in p))
        check(a + b != b + a)
        if j == n - 1:
            break
        s = states[j]
        m = M[s]
        check(abs(det(m)) == 2)
        g1 = divide(mul(M["D"], g), m)
        check(mul(M["D"], g) == mul(g1, m))
        u, v = emit(s, a, cap), emit(s, b, cap)
        check(u and v)
        x1, y1 = word(u), word(v)
        check(mul(m, x) == mul(x1, m) and mul(m, y) == mul(y1, m))
        x, y, p = x1, y1, mul(m, p)
        g, a, b = g1, u, v
        layers.append((g, a, b))
    print(f"PASS cap {cap}, {n} levels, lengths {len(row['a'])} + {len(row['b'])}, "
          f"prefix {prefix}")
    return prefix, layers


def read_graph(path):
    header, *lines = path.read_text(encoding="ascii").splitlines()
    cap, level, n, m = map(int, header.split())
    check(n == len(lines) and n % 2 == 0)
    adj = [[] for _ in lines]
    pred = [[] for _ in lines]
    tag = []
    tally = Counter()
    for v, line in enumerate(lines):
        i, t, k, *parts = line.split()
        check(int(i) == v and len(parts) == 2 * int(k))
        tag.append(int(t))
        for u, w in zip(parts[::2], parts[1::2]):
            u, w = int(u), "" if w == "-" else w
            check(0 <= u < n and all(1 <= int(d, 36) <= cap for d in w))
            adj[v].append((u, w))
            pred[u].append((v, w))
            tally[v, u, w] += 1
    check(sum(tally.values()) == m)
    for (v, u, w), count in tally.items():
        check(tally[u ^ 1, v ^ 1, w[::-1]] == count)
        check(tag[v ^ 1] == (0, 2, 1, 3)[tag[v]])
        z = tag[u]
        for d in reversed(w):
            z = ((int(d, 36) & 1) & z) ^ (z >> 1) ^ ((z & 1) << 1)
        check(z == tag[v])
    return cap, level, adj, pred


def shortest(root, adj):
    """Minimize total digits, breaking ties by edge count."""
    q, dist, prev = [(0, 0, root)], {root: (0, 0)}, {}
    while q:
        digits, length, v = heappop(q)
        if (digits, length) != dist[v]:
            continue
        for u, w in adj[v]:
            cost = digits + len(w), length + 1
            if u not in dist or cost < dist[u]:
                dist[u] = cost
                prev[u] = v, w
                heappush(q, (*cost, u))
    return prev


def returns(adj, pred):
    for r, edges in enumerate(adj):
        if len(edges) < 2:
            continue
        back = shortest(r, pred)
        words = []
        for u, w in edges:
            if u != r and u not in back:
                continue
            path = [w]
            while u != r:
                u, e = back[u]
                path.append(e)
            words.append("".join(path))
        for a, b in combinations(words, 2):
            if a + b != b + a:
                yield a, b


def candidates(a, b):
    if len(a) > len(b):
        a, b = b, a
    if a + b == b + a:
        return
    yield a, b
    if b.startswith(a):
        yield from candidates(a, b[len(a):])
    elif b.endswith(a):
        yield from candidates(a, b[:-len(a)])
    elif a[0] == b[0]:
        i = next(i for i, (s, t) in enumerate(zip(a, b)) if s != t)
        yield a[i:] + a[:i], b[i:] + b[:i]


def extract(path):
    if path.suffix == ".graph":
        cap, level, adj, pred = read_graph(path)
        pairs = returns(adj, pred)
    else:
        header, *lines = path.read_text(encoding="ascii").splitlines()
        cap, level = map(int, header.split())
        pairs = (s.split() for s in lines)
    trials = {pair for a, b in pairs for pair in candidates(a, b)}
    order = lambda ab: (sum(map(len, ab)), ab[0][0] == ab[1][0], ab)
    for a, b in sorted(trials, key=order):
        states = search(a, b, cap, level)
        if states is not None:
            return dict(C=cap, N=level + 1, a=a, b=b, states=states)
    raise ValueError(f"No certified pair found in {path}")


def lean(row, prefix, layers, path):
    def mat(m):
        return "⟨" + ", ".join(map(str, m)) + "⟩"

    def digits(w):
        z = sum(int(d, 36) << (5 * i) for i, d in enumerate(w))
        return f"unpack {len(w)} 0x{z:x}"

    cap, depth = row["C"], row["N"] - 1
    data = ",\n".join(
        f"    ({mat(M[s])}, ⟨{mat(g)},\n      {digits(a)},\n      {digits(b)}⟩)"
        for s, (g, a, b) in zip(row["states"], layers[1:]))
    src = f"""module

public import PadicLittlewood.Circuits

/-! Generated by search/compact/recover.py. -/

@[expose] public section
namespace PadicLittlewood.Circuits.PackedCap{cap}

set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/-- Base-32 digits, least significant first. -/
def unpack : ℕ → ℕ → List ℕ
  | 0, _ => []
  | n+1, z => z%32 :: unpack n (z/32)

def entrance : List ℕ := {prefix}

def start : Layer := ⟨word entrance,
  {digits(row["a"])},
  {digits(row["b"])}⟩

private def transitions : List (Mat × Layer) :=
  [
{data} ]

theorem different_orders : start.left ++ start.right ≠ start.right ++ start.left := by
  decide +kernel

theorem certified : Ladder {cap} start {depth} :=
  ladder_of_check {cap} start transitions (by decide +kernel)

end PadicLittlewood.Circuits.PackedCap{cap}
"""
    path.write_text(src, encoding="utf-8")


if __name__ == "__main__":
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("input", type=Path, help="*.graph, loops*.txt or a witness JSON array")
    cli.add_argument("--file", type=Path, help="write the verified JSON array")
    cli.add_argument("--lean", type=Path, help="emit a kernel-checkable Lean ladder")
    opts = cli.parse_args()
    records = (json.loads(opts.input.read_text()) if opts.input.suffix == ".json"
               else [extract(opts.input)])
    for record in records:
        prefix, layers = verify(record)
        if opts.lean:
            check(len(records) == 1, "choose one witness for Lean export")
            lean(record, prefix, layers, opts.lean)
    if opts.file:
        opts.file.write_text(json.dumps(records, indent=2) + "\n", encoding="ascii")

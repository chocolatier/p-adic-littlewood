"""Integer check of equal-arm periodic or two-loop lower witnesses.

The input contains a cap C, a depth h, the three normalized kernel
coordinates and one or two words. This script reads no search graph.
"""
import argparse
import itertools
import json
import math
from collections import defaultdict
from functools import lru_cache
from pathlib import Path


def require(ok, *args):
    if not ok:
        raise ValueError(args)


def line(s, t, q):
    """The chart index within the three parity classes."""
    if s % 2:
        y = t * pow(s, -1, q) % q
        return y % 2, y
    return 2, s * pow(t, -1, q) % q


def advance(rows, a, q):
    x, y, z = rows
    out = [None] * 3
    for s, t in ((1, x), (1, y), (z, 1)):
        i, k = line(t, s - a * t, q)
        require(out[i] is None)
        out[i] = k
    return tuple(out)


@lru_cache(maxsize=2)
def columns(cap, h):
    # Use the larger M=cap+2 in the necessary first-failure bound.
    # No common-column or residue exclusions are imported from the graph.
    table = defaultdict(list)
    for j in range(1, h + 1):
        q = 1 << j
        limit = math.isqrt(((cap + 2) * q - 1) // (cap + 1))
        for a in range(1, cap // 2 + 1):
            for t in range(1, limit + 1):
                if t * (cap + 1) >= 2 * q:
                    break
                for s in range(1, a * t):
                    u = a * t - s
                    if s * u * (cap + 1) >= a * q or math.gcd(s, t) != 1:
                        continue
                    i, x = line(s, t, q)
                    c = -pow(s, -1, t)
                    table[q, a, i, x].append((s, t, u, c))
    return table


def radius(h):
    m, a, b = 0, 0, 1
    while b <= 1 << h:
        m, a, b = m + 1, b, a + b
    return m


def sample(block, q):
    # A rational strictly inside the cylinder. The chosen block length
    # excludes any floor jump strictly inside this cylinder.
    n, d = 1, 2
    for a in reversed(block):
        n, d = d, n + a * d
    require(d > q)
    return n, d


def failure(cap, h, table, rows, a, left, right):
    n, d = left
    v, w = right
    for j in range(1, h + 1):
        q = 1 << j
        if rows[0] % q == 0:
            value = q * a + q * n // d + q * v // w
            if value > cap:
                return j, 1, 0, value
        for i, x in enumerate(rows):
            for s, t, u, c in table.get((q, a, i, x % q), ()):
                l = s * d + t * n
                r = u * w + t * v
                value = q * (d + c * l) // (t * l) + q * (w - c * r) // (t * r)
                if value > cap:
                    return j, s, t, value
    return None


def contexts(words, m, reverse):
    pending, done = {()}, set()
    while pending:
        old = pending.pop()
        for word in words:
            w = old + (tuple(reversed(word)) if reverse else word)
            if len(w) >= m:
                done.add(w[:m])
            else:
                pending.add(w)
    return done


def verify(cap, h, rows, words):
    q = 1 << h
    m = radius(h)
    table = columns(cap, h)
    past, future = contexts(words, m, True), contexts(words, m, False)
    checked = 0
    for word in words:
        current = rows
        for i, a in enumerate(word):
            left = {sample((tuple(reversed(word[max(0, i - m):i])) + x)[:m], q) for x in past}
            right = {sample((word[i + 1:i + m + 1] + x)[:m], q) for x in future}
            for l, r in itertools.product(left, right):
                bad = failure(cap, h, table, current, a, l, r)
                require(bad is None, "floor failure", h, i, word, bad)
                checked += 1
            current = advance(current, a, q)
        require(current == rows, "not closed", current, rows)
    return checked


def lift_offsets(cap, h, rows, word):
    # The period acts as a permutation of the eight lifts of this triple.
    # A surviving lift would complete its orbit in at most eight periods.
    q, m = 2 << h, radius(h + 1)
    table = columns(cap, h + 1)
    sides = []
    for i in range(len(word)):
        def tail(step):
            return sample(tuple(word[(i + step * j) % len(word)] for j in range(1, m + 1)), q)
        sides.append((tail(-1), tail(1)))
    blocked = []
    for bits in itertools.product((0, 1), repeat=3):
        start = tuple(x + (b << h) for x, b in zip(rows, bits))
        current = start
        for i in range(8 * len(word)):
            k = i % len(word)
            a = word[k]
            bad = failure(cap, h + 1, table, current, a, *sides[k])
            if bad:
                require(bad[0] == h + 1)
                blocked.append(i)
                break
            current = advance(current, a, q)
            if k + 1 == len(word) and current == start:
                blocked.append(None)
                break
        else:
            raise ValueError("lift orbit overflow")
    return blocked


def check_entry(obj):
    cap, h, rows = obj["cap"], obj["depth"], tuple(obj["kernel"])
    require(4 <= cap <= 19 and 3 <= h <= 18)
    require(len(rows) == 3 and all(0 <= x < 1 << h for x in rows))
    x, y, z = rows
    require(x % 2 == 0 and y % 2 == 1 and z % 2 == 0)
    delta = (y - x) * (1 - y * z) * (x * z - 1) % 8
    part = int(delta in (3, 5))
    require(part == obj["part"])
    words = tuple(tuple(map(int, s)) for s in obj["words"])
    require(len(words) in (1, 2))
    for word in words:
        require(word and all(1 <= a <= cap // 2 for a in word))
    if len(words) == 2:
        u, v = words
        require(u + v != v + u, "commuting loops")
    count = verify(cap, h, rows, words)
    stops = []
    if obj.get("exclude_lifts") or "surviving_lifts" in obj:
        require(len(words) == 1)
        stops = lift_offsets(cap, h, rows, words[0])
        require(stops.count(None) == obj.get("surviving_lifts", 0), "lift count", stops)
    print(f"C={cap} h={h} part={part} lengths={list(map(len, words))} "
          f"contexts={count} failed_lift_offsets={stops}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path)
    args = parser.parse_args()
    entries = json.loads(args.file.read_text())
    require(entries)
    for obj in entries:
        check_entry(obj)


if __name__ == "__main__":
    main()

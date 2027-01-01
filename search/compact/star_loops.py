"""Recover small witness candidates from an equi.cpp projected layer.

Search data are dispensable once check_star.py accepts the output.
This reader expects the little-endian 32-bit layout of the recorded runs.
"""
import argparse
from collections import deque
import json
import mmap
from pathlib import Path
import struct
import sys

sys.dont_write_bytecode = True
from check_star import check_entry, require, verify


class Layer:
    def __init__(self, path):
        with path.open("rb") as f:
            self.b = b = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ)
        tag, self.cap, self.h, _, self.part, self.n, self.m = struct.unpack_from("<7I", b)
        self.high = 0 if tag == 0x45515531 else tag - 0x45515100
        require((tag == 0x45515531 or 0 < self.high <= 29) and self.cap <= 19 and not (self.n & 1))
        self.arcs = 28 + 4 * (self.n + 1)
        self.triples = self.arcs + 4 * self.m
        self.extra = self.triples + 10 * self.n
        size = 4 * ((self.m + 15) // 16) if self.high else 0
        require(len(b) == self.extra + size + 8)

    def rows(self, v):
        x, y, z = struct.unpack_from("<3I", self.b, self.triples + 12 * (v // 2))
        if not v & 1:
            return x, y, z
        q = 1 << self.h
        return -z % q, -pow(y, -1, q) % q, -x % q

    def edges(self, v, past):
        i, j = struct.unpack_from("<2I", self.b, 28 + 4 * (v ^ past))
        require(i < j <= self.m)
        for k in range(i, j):
            edge, = struct.unpack_from("<I", self.b, self.arcs + 4 * k)
            if self.cap <= 17:
                w = (edge >> 4) | (((edge - 1) & 8) << 25)
                a = ((edge - 1) & 7) + 1
            else:
                w, a = edge >> 4, edge & 15
            if self.high:
                upper, = struct.unpack_from("<I", self.b, self.extra + 4 * (k // 16))
                w |= ((upper >> (2 * (k % 16))) & 3) << self.high
            w ^= past
            require(w < self.n and 0 < a <= self.cap // 2)
            yield w, a

    def entry(self, v, words, exclude=False):
        rows = self.rows(v)
        x, y, z = rows
        d = (y - x) * (1 - y * z) * (x * z - 1) % 8
        part = int(d in (3, 5))
        require(self.part in (part, 2))
        data = {
            "cap": self.cap, "depth": self.h, "part": part, "kernel": rows,
            "words": ["".join(map(str, word)) for word in words],
        }
        if exclude:
            data["exclude_lifts"] = True
        check_entry(data)
        return data

    def cycles(self, exclude):
        require(self.n == self.m and self.n < 1000000)
        seen = set()
        for start in range(self.n):
            if start in seen:
                continue
            v, word = start, []
            while v not in seen:
                seen.add(v)
                (v, a), = self.edges(v, False)
                word.append(a)
            require(v == start)
            yield self.entry(start, [word], exclude)

    def returns(self, v, limit):
        # The two breadth-first trees supply paths out of v and into v.
        parent = [{v: None}, {v: None}]
        queue = [deque([v]), deque([v])]

        def path(k, w):
            out = []
            while w != v:
                w, a = parent[k][w]
                out.append(a)
            return out

        seen = set()
        for _ in range(limit):
            if not any(queue):
                break
            for k in range(2):
                if not queue[k]:
                    continue
                u = queue[k].popleft()
                for w, a in self.edges(u, k):
                    if w not in parent[k]:
                        queue[k].append(w)
                        parent[k][w] = (u, a)
                    if w not in parent[1 - k]:
                        continue
                    x, y = (w, u) if k else (u, w)
                    word = tuple(path(0, x)[::-1] + [a] + path(1, y))
                    if word not in seen:
                        seen.add(word)
                        yield word

    def pair(self, v, limit):
        rows = self.rows(v)
        valid = []
        for w in self.returns(v, limit):
            try:
                verify(self.cap, self.h, rows, [w])
            except ValueError:
                continue
            for u in valid:
                if w + u == u + w:
                    continue
                try:
                    verify(self.cap, self.h, rows, [u, w])
                except ValueError:
                    continue
                return self.entry(v, [u, w])
            valid.append(w)
        return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layer", type=Path)
    parser.add_argument("--file", type=Path, required=True)
    parser.add_argument("--exclude", action="store_true")
    parser.add_argument("--root", type=int, action="append")
    parser.add_argument("--limit", type=int, default=100000)
    opt = parser.parse_args()
    g = Layer(opt.layer)
    if opt.root:
        for v in opt.root:
            require(0 <= v < g.n)
            pair = g.pair(v, opt.limit)
            if pair:
                entries = [pair]
                print(f"root={v}")
                break
        else:
            raise SystemExit("No pair at these roots, inconclusive")
    else:
        entries = list(g.cycles(opt.exclude))
    opt.file.write_text(json.dumps(entries, indent=2) + "\n")


if __name__ == "__main__":
    main()

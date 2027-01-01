"""Verify the last lifts directly with integer factorizations and ordinary SCCs."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.dont_write_bytecode = True
from recover import M, I, ALPHABET, check, det, mul, read_graph, word


def apply(m, tag):
    a, b, c, d = m
    x, y = tag % 2, tag // 2
    return (a * x + b * y) % 2 + 2 * ((c * x + d * y) % 2)


def factor(x, cap):
    """Strip the first digit using both consecutive convergents."""
    start, out = x, []
    while x != I:
        a, b, c, d = x
        if min(x) < 0 or not c:
            return None
        k = min(a // c, b // d if d else cap + 1)
        if not 1 <= k <= cap:
            return None
        out.append(ALPHABET[k])
        x = c, d, a - k * c, b - k * d
    w = "".join(out)
    check(word(w) == start)
    return w


def quotient(start, x, end, cap):
    a, b, c, d = end
    numerator = mul(mul(start, x), (d, -b, -c, a))
    denominator = det(end)
    if any(z % denominator for z in numerator):
        return None
    return factor(tuple(z // denominator for z in numerator), cap)


def product(adj, tags, cap):
    # Keep every endpoint factorization, including the empty word.
    # Any intermediate cap-respecting run gives such a factorization.
    ids, new_tags = {}, []
    for i, tag in enumerate(tags):
        for s in M.values():
            if apply(s, tag):
                ids[i, s] = len(new_tags)
                new_tags.append(apply(s, 1) or apply(s, 2))
    out = [[] for _ in new_tags]
    for i, edges in enumerate(adj):
        for j, w in edges:
            x = word(w)
            for s in M.values():
                if (i, s) not in ids:
                    continue
                for t in M.values():
                    if (j, t) not in ids:
                        continue
                    u = quotient(s, x, t, cap)
                    if u is not None:
                        out[ids[i, s]].append((ids[j, t], u))
    return out, new_tags


def reduce(adj, tags, level):
    n = len(tags)
    rev = [[] for _ in tags]
    for i, edges in enumerate(adj):
        for j, _ in edges:
            rev[j].append(i)
    seen, order = set(), []
    for i in range(n):
        if i in seen:
            continue
        todo = [(i, False)]
        while todo:
            j, done = todo.pop()
            if done:
                order.append(j)
            elif j not in seen:
                seen.add(j)
                todo.append((j, True))
                todo.extend((k, False) for k, _ in adj[j] if k not in seen)
    group, ids = {}, {}
    cycles = branches = 0
    for i in reversed(order):
        if i in group:
            continue
        comp, todo = [], [i]
        while todo:
            j = todo.pop()
            if j not in group:
                group[j] = i
                comp.append(j)
                todo.extend(rev[j])
        count = sum(group.get(k) == i for j in comp for k, _ in adj[j])
        cycles += count >= len(comp)
        if count > len(comp):
            branches += 1
            for j in comp:
                ids[j] = len(ids)
    new = [[(ids[k], w) for k, w in adj[j] if group[j] == group[k]] for j in ids]
    print(level, n, sum(map(len, adj)), cycles, branches, len(new), sum(map(len, new)), sep=",")
    return new, [tags[j] for j in ids]


def main():
    cli = ArgumentParser(description=__doc__)
    cli.add_argument("graph", type=Path)
    cli.add_argument("--through", type=int, required=True)
    args = cli.parse_args()
    cap, level, adj, _ = read_graph(args.graph)
    tags = [int(row.split()[1]) for row in args.graph.read_text().splitlines()[1:]]
    print("level,vertices,edges,cycles,branches,kept_vertices,kept_edges")
    adj, tags = reduce(adj, tags, level)
    while adj and level < args.through:
        adj, tags = product(adj, tags, cap)
        level += 1
        adj, tags = reduce(adj, tags, level)
    if adj:
        raise SystemExit("Component survives, inconclusive")


if __name__ == "__main__":
    main()

"""Independent scalar-equation audit of DD* at depth four.

The fourteen independent variables are the two entries of P, the four
difference parameters at the top and the eight at the next two tests.
All rank operations are over Q. No state expansion or saved output is used.
"""
from collections import Counter
from itertools import product
from math import gcd


def add(x, y, s=1):
    return tuple(a + s*b for a, b in zip(x, y))


def mul(x, s):
    return tuple(a*s for a in x)


def unit(i):
    return tuple(int(i == j) for j in range(14))


def reduced(row, equations):
    for j, v in equations:
        if row[j]:
            row = tuple(w*v[j] - q*row[j] for w, q in zip(row, v))
            d = gcd(*row)
            if d > 1:
                row = tuple(x // d for x in row)
    return row


def basis(equations, more):
    result = list(equations)
    for row in more:
        row = reduced(row, result)
        if any(row):
            pivot = next(i for i, c in enumerate(row) if c)
            result.append((pivot, row))
    return result


def viable(equations, vectors):
    # Reject a required nonzero pair if both forms vanish on the kernel.
    return all(any(any(reduced(row, equations)) for row in v) for v in vectors)


def plus(p, q, s=1):
    return tuple(add(x, y, s) for x, y in zip(p, q))


def differences(offset):
    # Scale the four free parameters by two to avoid fractions.
    x = [unit(offset+j) for j in range(4)]
    u = x + [mul(z, -1) for z in x]
    return [(mul(x[i], 2), add(mul(u[i+1], 2), u[i+2], -5)) for i in range(4)]


def options(occupied):
    if occupied:
        return ((1, 'C', 1), (1, 'C', -1), (2, 'D', 0))
    return ((0, 'A', 0), (2, 'B', 0))


def next_layer(occupied, sums, diff):
    for pattern in product(*(options(b) for b in occupied)):
        cost = sum(z[0] for z in pattern)
        letters = {z[1] for z in pattern}
        # Only use the original VectorMasks charge. This independently
        # checks that the improved charges in MasksAudit are unnecessary
        # for the claim at depth four.
        charge = int('C' in letters and letters <= {'A', 'C'})
        eq, nz = [], []
        for k, (_, typ, sign) in enumerate(pattern):
            if typ in 'AC':
                eq.extend(plus(diff[k], sums[k], -sign))
            elif typ == 'B':
                nz.append(diff[k])
            else:
                for s in (1, -1):
                    nz.append(plus(sums[k], diff[k], s))
        yield cost + charge, eq, nz


def possibilities(bit, lone):
    p = (unit(0), unit(1))
    q = p if bit else (mul(p[0], -1), mul(p[1], -1))
    diff = differences(2)
    parents = [p, q, p, q]
    for signs in product((-1, 1), repeat=len(lone)):
        loc = dict(zip(lone, signs))
        eq, nz = [], [p]
        occupied = [False] * 8
        sums = [None] * 8
        for i in range(4):
            if i in loc:
                eq.extend(plus(diff[i], parents[i], -loc[i]))
            for eps in (1, -1):
                idx = i + (4 if eps == -1 else 0)
                a, b = plus(parents[i], diff[i], eps)
                # Child coordinates double the second component. A common
                # factor two on both components is absorbed by the new
                # freely chosen difference parameters.
                sums[idx] = (a, mul(b, 2))
                if i not in loc or loc[i] == eps:
                    occupied[idx] = True
                    nz.append(sums[idx])
        tree = basis([], eq)
        if not viable(tree, nz):
            continue
        leaves = [[], []]
        for j in (0, 1):
            layer = next_layer(occupied[j::2], sums[j::2], differences(6+4*j))
            for cost, more, active in layer:
                if viable(basis(tree, more), nz + active):
                    leaves[j].append((cost, more, active))
        for (ca, ea, na), (cb, eb, nb) in product(*leaves):
            if ca + cb > 10:
                continue
            kernel = basis(tree, ea + eb)
            if viable(kernel, nz + na + nb):
                yield ca + cb, 14 - len(kernel)


if __name__ == '__main__':
    # Representatives of the cyclic orbits of subsets of four positions.
    patterns = [(), (0,), (0, 1), (0, 2), (0, 1, 2), (0, 1, 2, 3)]
    for bit in (0, 1):
        counts = [Counter(possibilities(bit, lone)) for lone in patterns]
        assert all(set(c) <= {(10, 2)} for c in counts)
        total = [c[10, 2] for c in counts]
        assert total == [1024, 960, 144, 96, 0, 0]
        print(f'{bit}DD* depth four, below ten: none, cost ten and nullity two: {total}')

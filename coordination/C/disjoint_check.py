"""Check the short group examples in DISJOINT.md by exact arithmetic."""

from itertools import product

from check import det, inv, mat, mul, tr


def canonical(x):
    return x if next(a for a in x if a) > 0 else tuple(-a for a in x)


def differences(words):
    ref = inv(mat((1, 1, 1)))
    return {canonical(mul(mat(tuple(map(int, word))), ref)) for word in words}


def closed(group):
    return all(canonical(mul(x, y)) in group for x, y in product(group, repeat=2))


def main():
    full = differences("23 412 3112 52 322 111".split())
    rotations = differences("111 412 322".split())
    assert len(full) == 6 and closed(full)
    assert len(rotations) == 3 and closed(rotations)
    assert rotations == {m for m in full if det(m) == 1}
    adjacent = differences("111 21 12".split())
    group = {canonical(mul(x, y)) for x, y in product(adjacent, repeat=2)}
    group |= {canonical(mul(x, y)) for x, y in product(group, adjacent)}
    assert len(group) == 6 and closed(group)
    reflections = {m for m in full | group if det(m) == -1}
    count = 0
    for size in range(1, 6):
        for w in product((1, 2, 3), repeat=size):
            g = mat(w)
            for a in reflections:
                h = mul(mul(a, g), mul(a, inv(g)))
                assert (tr(h)+2)*det(g) == tr(g)**2 - tr(mul(a, g))**2
                assert abs(tr(h)) >= 2 or w == (1,)
                count += 1
    print(f"Groups of sizes 6, 3, 6 confirmed. Checked {count} reflection identities.")


if __name__ == "__main__":
    main()

"""Finite consistency check of the signed count test in §22."""

from itertools import product
from math import gcd


def inverse(word):
    return tuple(-x for x in reversed(word))


def cyclic(word):
    stack = []
    for x in word:
        if stack and stack[-1] == -x:
            stack.pop()
        else:
            stack.append(x)
    i, j = 0, len(stack)
    while i < j and stack[i] == -stack[j-1]:
        i += 1
        j -= 1
    return tuple(stack[i:j])


def conjugate(u, v):
    return len(u) == len(v) and any(u == v[i:] + v[:i] for i in range(len(v)))


def apply(rule, word):
    a, b = rule
    images = {1: a, 2: b, -1: inverse(a), -2: inverse(b)}
    return tuple(z for x in word for z in images[x])


def balanced(u, v):
    if u == v:
        assert u == 1
        return 1, -2
    if u > v:
        return apply(((1,), (2, -1)), balanced(u-v, v))
    return apply(((1, -2), (2,)), balanced(u, v-u))


def row_times_rule(row, rule):
    u, v = row
    x, y = rule
    return tuple(u*x.count(a) + v*y.count(a) for a in (1, 2))


def verify(ops):
    a, b = (1,), (2,)
    for op in ops:
        a, b = apply((a, b), op[0]), apply((a, b), op[1])
    h, j, k, l = a.count(1), a.count(2), b.count(1), b.count(2)
    if not j or not k or not (h or l):
        return 0, 0
    for sign in (-1, 1):
        if (h-sign)*(l-sign) != j*k:
            continue
        factor = gcd(k, h-sign)
        u, v = k//factor, (h-sign)//factor
        row = u, -v
        good = True
        for op in reversed(ops):
            if op[0] in ((1, 1), (1, 1, 1)):
                good &= abs(row[1]) == 1
            if op[1] in ((2, 2), (2, 2, 2)):
                good &= abs(row[0]) == 1
            row = row_times_rule(row, op)
            assert row[0] * row[1] < 0
        assert row == (sign*u, -sign*v)
        word = balanced(u, v)
        actual = cyclic(apply((a,b), word))
        match = conjugate(actual, word if sign == 1 else inverse(word))
        assert not good or match, (ops, word, actual)
        return int(good), int(not good and match)
    return 0, 0


if __name__ == "__main__":
    alphabet = [((2,), (1,)), ((1, 2), (2,)), ((2, 1), (2,)),
                ((1,), (1, 2)), ((1,), (2, 1)),
                ((1, 1), (2,)), ((1,), (2, 2)),
                ((1, 1, 1), (2,)), ((1,), (2, 2, 2))]
    cases = 0
    passed = missed = 0
    for length in range(1, 6):
        for sequence in product(alphabet, repeat=length):
            if not any(op in alphabet[5:] for op in sequence):
                continue
            cases += 1
            positive, extra = verify(sequence)
            passed += positive
            missed += extra
    print(f"{passed} positive count tests in {cases} operation lists")
    print(f"{missed} additional conjugacies among tested signed words")

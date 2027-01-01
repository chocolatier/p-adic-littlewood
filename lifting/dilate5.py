"""Finite checks and Hadamard cutoff for doubling the entire witness.

All comparisons are integral. The printed decimal diagnostics are not used
in any of the decisions. No packages are required.
"""
from math import log

from witness5 import S, L, M, word, block, hankel, difference


def prefix(s, n):
    """Combine chunks in pairs to avoid quadratic single-digit accumulation."""
    chunks = [block(s+i, min(160, n-i)) for i in range(0, n, 160)]
    width = 160
    while len(chunks) > 1:
        b = 5**width
        last = 5**((n-1) % width+1)
        chunks = [x*(b if j+2 < len(chunks) else last)+chunks[j+1]
                  if j+1 < len(chunks) else x
                  for j, x in enumerate(chunks) if not j % 2]
        width *= 2
    return chunks[0]


def best_residual(v, b, bound):
    """Consecutive convergents straddling the denominator cutoff."""
    r, t, h, d = b, v, 0, 1
    while True:
        j, rem = divmod(r, t)
        following = h+j*d
        if following >= bound:
            break
        r, t, h, d = t, rem, d, following
    # Verify the unimodular basis independently using actual numerators.
    c, c1 = (d*v+b//2)//b, (following*v+b//2)//b
    e, e1 = d*v-c*b, following*v-c1*b
    assert 1 <= d < bound <= following
    assert abs(c*following-c1*d) == 1 and e*e1 <= 0
    assert abs(e) == t and abs(e1) == rem
    return t, d


def test(m):
    z = 5**m
    width = (L+M)*m+5
    v = prefix(S*m, width)
    b = 5**width
    bound = 5*z**L
    t, d = best_residual(v, b, bound)
    if m == 1:
        assert (t+bound)*z**M < b
    else:
        assert (t-bound)*z**M > b
    # (t-bound)/b is positive in these tests.
    print(f'{m:4d}  {width:7d}    {d/bound:.9f}    '
          f'{(log(t-bound)-log(b))/log(5)+M*m:10.5f}', flush=True)


def cutoff():
    g = difference(word(S, L+M))
    assert hankel(g)[194] == 2
    # A nonzero leading 194-square minor forces both ranks needed.
    # A row of any 193-square minor has squared length at most 9*193.
    # The coefficients of C have size <= 3*(192*m+1)+1.
    k = 512
    B = 3*(L*k+1)+1
    assert (194*2*B)**2*(9*193)**193 < 5**(2*k)
    print('Hadamard cutoff verified at 512. The bound improves thereafter.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    for width in (159, 160, 161, 320, 333, 480, 1120, 12345):
        assert prefix(5, width) == block(5, width)
    cutoff()
    print('scale  digits    d/bound       log5(lower * 5^(202 scale))')
    for k in range(9):
        test(1 << k)

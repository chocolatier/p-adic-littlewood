"""Exact finite checks for the Fourier formulas in SPARSE5.md.
Run python lifting/sparse5.py. No third-party dependencies.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from witness5 import a, block


def signed_fold(terms, b):
    """Evaluate coefficient vector at all primitive b-th roots simultaneously."""
    y = [0]*(b//2)
    for e, c in terms:
        j = e % b
        y[j % (b//2)] += c if j < b//2 else -c
    return y


def check_layer(v, B):
    R = 4*B
    letters = [a(v+j) for j in range(1, R+1)]
    z = sum(x for j, x in enumerate(letters, 1) if (v+j) % B == 0)-5
    assert -3 <= z <= 4
    b = 8
    while b <= B:
        # Fourier signs as in the note. The shifted input enters with +j.
        lhs = signed_fold(((j, 2*x) for j, x in enumerate(letters, 1)), b)
        rhs = signed_fold([(-v, 2*z), (-v+b//8, -2*(R//b)),
                           (-v+b//4, 5*(R//b))], b)
        assert lhs == rhs
        b *= 2


def parents(active, modulus):
    # A child with no sibling forces its parent, two can cancel.
    count = Counter(i % (modulus//2) for i in active)
    forced = {i for i, n in count.items() if n == 1}
    optional = [i for i, n in count.items() if n == 2]
    for bits in product([0, 1], repeat=len(optional)):
        yield forced | {i for i, bit in zip(optional, bits) if bit}


def local_rule(active, parent, b):
    for base in range(b//8):
        pairs = [base+(b//8)*j for j in range(4)]
        used = [i for i in pairs if i in active or i+b//2 in active]
        if len(used) < 3:
            # The two vectors of differences have support at most two.
            if any(i not in active or i+b//2 not in active or i not in parent
                   for i in used):
                return False
    return True


def check_masks():
    # Verify support lower bound for (3) by checking 1- and 2-point
    # supports. Any row of the restricted map with one nonzero entry
    # forces the corresponding x coordinate to vanish.
    for n in [1, 2]:
        for A in combinations(range(4), n):
            assert any(sum(1 for j in A if (j-k) % 4 in (1, 2)) == 1
                       for k in range(4) if k not in A)
    # Three levels: one active leaf is impossible, while equal antipodal
    # entries satisfy the local rule. The leftover levels in (5) use this.
    for j in range(8):
        assert not local_rule({j}, {j % 4}, 8)
        assert local_rule({j, (j+4) % 8}, {j % 4}, 8)
    # Occupied classes at level 4. No pattern of <=3 can meet both rules.
    total = 0
    for count in range(1, 4):
        for v in combinations(range(16), count):
            top = set(v)
            total += 1
            for mid in parents(top, 16):
                if not local_rule(top, mid, 16):
                    continue
                for low in parents(mid, 8):
                    assert not local_rule(mid, low, 8)
    assert total == 696
    for count in range(1, 6):
        for v in combinations(range(8), count):
            top = set(v)
            for mid in parents(top, 8):
                assert mid or not local_rule(top, mid, 8)


def check_growth():
    # At the exact cutoff in (5), log2(B/4) leaves three extra levels.
    for h in range(33):
        B = 512*16**h
        levels = (B//4).bit_length()-1
        assert 4*2**levels == B
        groups, extra = divmod(levels, 4)
        assert (groups, extra) == (h+1, 3)
        high_r = 6*4**h-1
        assert 4**groups <= high_r < 2*4**groups
        assert B//16**h == 4*128


def check_period(m, N):
    # An actual long run, d=5^(4m)-1. At 2m the 4m-block repeats
    # for 3m-1 further places, giving a strictly tiny error.
    s, d = 2*m, 5**(4*m)-1
    L, width = 3*m-1, 7*m+6
    c = block(s, 4*m)
    err = d*block(s, width)-c*5**width
    assert (abs(err)+d)*5**L < 5**width
    B = 1 << (((L//N-1)//4).bit_length()-1)
    assert B >= 8
    data = [(-1, 0), (1, 4*m)]
    j0 = min(range(N), key=lambda j: sum(abs(ci)*5**((s+i+j) % N)
                                        for ci, i in data))
    terms = [(ci*5**((s+i+j0) % N), (s+i+j0)//N) for ci, i in data]
    F = [sum(w*a(v+t) for w, v in terms) for t in range(1, 4*B+1)]
    assert F[:-4] == F[4:]
    for t in range(4*B-3):
        j = j0+t*N
        def carry(k):
            return (5**k*c-sum(ci*block(s, i+k) for ci, i in data))
        assert carry(j) == carry(j+4*N)
    return B


def main():
    check_masks()
    print('All 8 three-level singleton masks excluded.')
    print('All 696 nonempty four-level masks with <=3 leaves excluded.')
    print('All first activations at modulus >=8 require >=6 leaves.')
    check_growth()
    print('Growth at B=512*16^h, h=0..32: h+1 complete groups and 3 extra levels.')
    rng = Random(21696637)
    for i in range(3, 10):
        B = 2**i
        for v in [0, 1, B-1, B, 2*B+1, 3*B-2, 2**52-4*B+1] + [
                rng.randrange(2**52) for _ in range(32)]:
            check_layer(v, B)
    print('Exact signed Fourier identity for 273 shifted blocks, B=8..512.')
    for m, N in [(64, 2), (128, 4), (256, 2), (512, 8)]:
        B = check_period(m, N)
        print(f'm={m} N={N} B={B} signed window and integer carries OK')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()

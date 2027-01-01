"""Rule out bounded-degree dyadic filters at every shift of a fixed word.

Python 3.10+, standard library. Integer arithmetic only. See README.md section 6.
The search rules out even the zero-column constraints, without imposing A(1)=0.
"""
from math import isqrt

MOD = 1000003


def letter(n, h):
    """Lai-Sprang mask after removing the scalar h/2. Positions start at 1."""
    odd = n // (n & -n)
    return (1 if odd % (2*h) == 1 else -1) if odd % h == 1 else 0


def windows(h, width):
    """One representative of each width-window, covering *all* nonnegative shifts.

    Let L be a power of 2 at least width. Off the multiples of L the word
    has period hL, and our window contains at most one multiple Lw. Vary
    its index w by multiples of h. If h does not divide w, v2(w) < log2 h
    is fixed and one cycle takes 2^(1+v2(w)) <= h choices. If h divides
    w, all three letters occur at w/h = 1,3,h+1 (h >= 4). No information
    about a longer prefix of the sequence is needed.
    """
    assert h >= 4 and h & (h-1) == 0
    L = 1 << (width-1).bit_length()
    f = [letter(i, h) for i in range(1, h*L + width)]
    for start in range(h*L):
        w = 1 + start // L
        hole = L*w - start - 1
        block = f[start:start+width]
        if hole >= width:
            yield start, block
            continue
        replacements = {}
        for turn in range(h+1):
            replacements.setdefault(letter(w + turn*h, h), turn)
        for a, turn in replacements.items():
            block[hole] = a
            yield start + turn*h*L, block[:]


def lower_bounds(seq, p):
    """Lower bounds for the recurrence lengths of all prefixes, modulo p.

    Invariant for each t processed: there is a C with constant 1 of degree
    <= l such that C*U=P mod X^t, deg(P)<l for U=sum seq[j] X^j.
    A discrepancy at index t forces any solution through t to have length
    l' >= t+1-l, since P'C-PC' then has order t and degree < l+l'.
    This proves the bound update. Subtract a multiple of the shifted last
    length-increasing pair to cancel the discrepancy. Its degree cost is
    (t-t_old)+l_old=t+1-l. At the very first increase the new length
    t+1 needs no correction in the constrained rows. This is the usual
    Berlekamp-Massey recurrence, used here only for its lower bounds.
    """
    c = [1]
    old = [1]
    length, shift, inv = 0, 1, 1
    for t in range(len(seq)):
        delta = sum(a*x for a, x in zip(c, seq[t-length:t+1][::-1])) % p
        if delta:
            scale = delta * inv % p
            grow = 2*length <= t
            if grow:
                before = c[:]
                c.extend([0]*(t+1-2*length))
            for i, a in enumerate(old):
                c[i+shift] = (c[i+shift] - a*scale) % p
            if grow:
                old, inv, length, shift = before, pow(delta, -1, p), t+1-length, 0
        shift += 1
        yield length


def trial(block, h, limit, p):
    """A hit is a candidate only, and never certifies a rational solution."""
    diff = [b-a for a, b in zip(block, block[h:])]
    best = -1
    for t, length in enumerate(lower_bounds(diff, p), 1):
        if length > limit-h:
            break
        surplus = t - 2*length
        best = max(best, surplus)
        if surplus >= h-1:
            return length+h, best
    return None, best


def rank_test(block, h, limit, p):
    """Small-instance independent check by ordinary rectangular elimination."""
    g = [b-a for a, b in zip(block, block[h:])]
    for d in range(h, limit+1):
        l = d-h
        mat = [g[i:i+l+1] for i in range(d-1)]
        for k in range(l+1):
            pivot = next((j for j in range(k, d-1) if mat[j][k] % p), None)
            if pivot is None:
                return d
            mat[k], mat[pivot] = mat[pivot], mat[k]
            inv = pow(mat[k][k], -1, p)
            for i in range(k+1, d-1):
                if mat[i][k]:
                    a = mat[i][k]*inv % p
                    mat[i] = [(x-a*y) % p for x, y in zip(mat[i], mat[k])]
    return None


def run(h, limit, p):
    max_surplus, count = -1, 0
    for start, block in windows(h, 2*limit-1):
        count += 1
        d, best = trial(block, h, limit, p)
        max_surplus = max(best, max_surplus)
        if d is not None:
            return f"inconclusive modulo {p}, h={h}, shift={start}, degree={d}"
    return (f"h={h:2d}   degree <= {limit:3d}   all shifts   windows={count:5d}"
            f"   max surplus={max_surplus:2d} < {h-1:2d}   full column rank mod {p}")


def main():
    assert __debug__ and all(MOD % i for i in range(2, isqrt(MOD)+1))
    # The signed paperfolding seed is a positive control.
    assert trial([1, -1, 1], 2, 2, MOD)[0] == 2
    for h in (4, 8):
        for s, w in windows(h, 23):
            assert w == [letter(i, h) for i in range(s+1, s+24)]
            for p in (3, 5, MOD):
                assert trial(w, h, 12, p)[0] == rank_test(w, h, 12, p)
    print("Window and small-matrix controls passed.", flush=True)
    for h in (4, 8, 16, 32):
        print(run(h, 96, MOD), flush=True)


if __name__ == "__main__":
    main()

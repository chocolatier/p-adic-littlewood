"""Find an exact reduced-period witness in a finite prefix.

    python lifting/blocks.py
    python lifting/blocks.py 3 001212021202120 --period 4
    python lifting/blocks.py 3 ++-++--+++-- --signed --period 2 4 8

The input is a prefix, or a factor known to begin after --offset letters.
The score guarantee covers every continuation in the specified alphabet.
A single witness does not bound a liminf. See README.md, section 2.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import gcd, isqrt
import sys


@dataclass(frozen=True)
class Witness:
    base: int
    start: int
    period: int
    match: int
    common: int
    center: int                 # Integer center after removing the prefix.
    unit: int                   # Prime-free part of the witness denominator.
    upper: Fraction

    @property
    def q(self):
        return self.base**self.start * self.unit


def best_block(base, digits, periods, *, lo=0, hi=None, offset=0):
    """Return the best bound (1) with the exact factor 1-b^(-period).

    One backward pass per period. Consecutive starts with agreeing
    letters rotate the block and need no new gcd. Only the earliest
    start in that stretch can improve the bound for the same period.
    Set lo=-1, hi=1 for signed words. For a subword with a known offset,
    the prime-free part and the bound are independent of the offset.
    """
    if base < 2 or any(base % i == 0 for i in range(2, isqrt(base)+1)):
        raise ValueError("base must be prime")
    if hi is None:
        hi = base - 1
    a = tuple(digits)
    if offset < 0 or lo >= hi or not all(isinstance(x, int) and lo <= x <= hi for x in a):
        raise ValueError("check the offset and the alphabet bounds")
    best = None
    for n in periods:
        if not 1 <= n <= len(a):
            raise ValueError("a period must fit in the given prefix")
        power = base**n
        D = power-1
        W = 0
        for x in a[-n:]:
            W = base*W + x
        m = 0
        for s in range(len(a)-n, -1, -1):
            if s == 0 or a[s-1] != a[s-1+n]:
                G = gcd(D, W)
                bound = Fraction((hi-lo)*D, (base-1)*base**m*G**2)
                if best is None or (bound, s+offset) < (best.upper, best.start):
                    best = Witness(base, s+offset, n, m, G, W//G, D//G, bound)
            if s:
                m = m+1 if a[s-1] == a[s-1+n] else 0
                W = (W+a[s-1]*power-a[s-1+n])//base
    if best is None:
        raise ValueError("supply at least one period")
    return best


def show(w):
    print(f"Start after {w.start} letters, period {w.period}, agreement {w.match}.")
    def number(v):
        # Decimal conversion of arbitrary-size integers is limited on modern Python.
        return str(v) if v.bit_length() < 2000 else hex(v)
    print(f"Common divisor {number(w.common)}")
    print(f"q = {w.base}^{w.start} * {number(w.unit)}")
    print(f"Shifted center {number(w.center)}")
    print(f"Score <= {number(w.upper.numerator)} / {number(w.upper.denominator)}")


def main():
    if len(sys.argv) == 1:
        # A length-19 prefix ending one letter before the second block ends.
        a = [1 if (i//(i & -i)) % 4 == 1 else -1 for i in range(1, 20)]
        show(best_block(3, a, [8], lo=-1, hi=1))
        return
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=int)
    parser.add_argument("digits", help="use 0-9 and A-Z, or +, 0, - in signed mode")
    parser.add_argument("--signed", action="store_true")
    parser.add_argument("--offset", type=int, default=0)
    parser.add_argument("--period", type=int, nargs="+", required=True)
    args = parser.parse_args()
    alphabet = {"+": 1, "-": -1, "0": 0}
    try:
        digits = [alphabet[c] if args.signed else int(c, 36) for c in args.digits]
        show(best_block(args.base, digits, args.period, offset=args.offset,
                        lo=-1 if args.signed else 0, hi=1 if args.signed else None))
    except (KeyError, ValueError) as err:
        parser.error(str(err))


if __name__ == "__main__":
    main()

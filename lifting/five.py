"""Two exact liminf witnesses for the stationary Lai-Sprang word in base 5.

Run from the project root with python lifting/five.py. Shift and width are
hints only. Recompute candidate denominators by integer continued fractions,
then verify them directly on the closed interval of possible continuations.
"""


def digit(n, signed):
    while n % 2 == 0:
        n //= 2
    if n % 8 == 1:
        return 2
    if n % 8 == 5:
        return -2 if signed else 3
    return 0


def get_candidate(V, D):
    """Convergents of the rational prefix V/D. Return the best certified d."""
    r, t = D, V % D
    old, d = 0, 1
    best = (0, 1)
    while t and d*d < D:
        if d % 5:
            best = max(best, ((D-1)//(d*(t+d)), d))
        q, rem = divmod(r, t)
        old, d, r, t = d, old+q*d, t, rem
    return best[1]


def check(signed, shift, width, period, target):
    a = [digit(i, signed) for i in range(shift+1, shift+width+1)]
    # Each index is displaced by a multiple of 8 times its exact 2-part.
    assert all(period % (8*(i & -i)) == 0
               for i in range(shift+1, shift+width+1))
    D = 5**width
    V = 0
    for x in a:
        V = 5*V + x
    d = get_candidate(V, D)
    c = (d*V+D//2)//D
    E = abs(d*V-c*D)+d
    assert d > 0 and d % 5 != 0 and target*d*E < D
    # Every shifted tail differs from V/D by <= 1/D. Count guaranteed
    # columns at the chosen integer center (signed residuals are allowed).
    m = 0
    while 5**(m+1)*E < D:
        m += 1
    digits = []
    P = prefix = 0
    val = d
    while val:
        val, v = divmod(val, 5)
        P += v*prefix
        prefix = 5*prefix+a[len(digits)]
        digits.append(v)
    assert len(digits)+m-1 <= width
    carries = [c-P]
    nonzero = 0
    for j in range(m):
        raw = sum(v*a[j+i] for i, v in enumerate(digits))
        nonzero += int(raw % 5 != 0)
        carries.append(5*carries[-1]-raw)
    assert max(abs(y) for y in carries) <= sum(digits)+1
    print("Signed" if signed else "Least nonnegative", "base 5")
    print(f"  shift={shift} width={width} return step={period}")
    print(f"  d={d}")
    print(f"  center={c}")
    print(f"  strict upper bound 1/{(D-1)//(d*E)}")
    print(f"  multiplier digits={len(digits)} nonzero raw columns={nonzero}/{m}")
    print(f"  carry range [{min(carries)}, {max(carries)}]")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(False, 121, 600, 4096, 21696637)
    check(True, 6052, 800, 32768, 728875)

"""Finite integer checks for BALANCE5.md, independent of the search windows."""
from itertools import combinations
from random import Random

from balance5 import balance, residue_order
from five import digit
from witness5 import carries, value, word

RNG = Random(20261231)


def det(a):
    if not a:
        return 1
    return sum((-1)**i*x*det([row[:i]+row[i+1:] for row in a[1:]])
               for i, x in enumerate(a[0]))


def masks():
    # All length-20 factors are captured. With grid 32 there is at most
    # one multiple of 32 and all other letters have period dividing 128.
    # For fixed phase modulo 128 the quotient of the hole has fixed class
    # modulo 4. Adding 0,4,...,28 covers every possible value of the
    # odd-part letter in this class, including when the class is zero.
    W = sorted({tuple(word(s, 20)) for s in range(1024)})
    print('coarse length-20 factors', len(W))
    for l in range(4, 10):
        worst = 0
        for w in W:
            rows = [[w[j+i+4]-w[j+i] for i in range(l-3)] for j in range(l)]
            k = l-4
            sub = next(a for a in combinations(rows, k)
                       if det([row[1:] for row in a]) % 5)
            coeff = [(-1)**i*det([r[:i]+r[i+1:] for r in sub])
                     for i in range(k+1)]
            assert coeff[0] % 5
            y = [sum(x*z for x,z in zip(row,coeff)) for row in rows]
            assert any(t % 5 for t in y)
            assert sum(t != 0 for t in y) <= 4
            worst = max(worst, *map(abs, coeff))
        if l <= 7:
            assert worst <= 141
        print(f'l={l} rank {l-3} nonzero first minor and first unit, max height {worst}')


def mean4(t, N):
    """Four times the periodic conditional mean."""
    if N < 4:
        return 5
    a = t % N
    if a % (N//4):
        return 4*digit(a, False)
    return (5, 10, 5, 0)[a//(N//4)]


def shifts(N):
    for r in range(4, N.bit_length()):
        b = 2**r
        assert all(mean4(i, b)+mean4(i+b//2, b) == 2*mean4(i, b//2)
                   for i in range(b//2))
        for i in range(b):
            expected = {b//8: -2, 5*b//8: 2, b//4: 5, 3*b//4: -5}.get(i, 0)
            assert mean4(i,b)-mean4(i+b//2,b) == 2*expected


def check(L):
    N = 1 << (L.bit_length()-1)
    shifts(N)
    seq = [RNG.randrange(5) for _ in range(L)] + [RNG.randrange(1,5)]
    d, D = value(seq[::-1]), 5**L
    # For every lift, z_i is a prescribed fractional part plus an integer.
    target = [RNG.randrange(-7, 8) for _ in range(L+1)]
    target[0] += (d-value(target[::-1])) % 25
    for m in (1, 5, 25):
        q = balance(seq, target, m)
        assert value(q[::-1]) == d
        z0, t = [], 0
        for a in q[:-1]:
            t, rem = divmod(t+a*D, 5)
            assert not rem
            z0.append(t)
        assert all((z0[i]-d*5**(L-i-1)) % D == 0 for i in range(L))
        running = 0
        for i in residue_order(L):
            running += z0[i]
            assert abs(2*running) <= m*D
        assert all(abs(sum(z0[r::b])) <= m*D
                   for b in (1 << j for j in range(L.bit_length()+1))
                   for r in range(b))
        s = RNG.randrange(1000)
        w = word(s, L+2*N)
        U, C = carries(w, q, (d*value(w)+5**len(w)//2)//5**len(w))
        assert max(map(abs, U)) <= 6*(4+m*(5*(L-1).bit_length()+3))
    # Change all lifts at will. Direct means are scaled by 4*5^L.
    z = [x+RNG.randrange(-100,101)*D for x in z0]
    q = [(5*z[i]-(z[i-1] if i else 0))//D for i in range(L)] + [(d-z[-1])//D]
    assert value(q[::-1]) == d
    F = [sum(z[i]*mean4(i+j,N) for i in range(L)) for j in range(N)]
    for j in range(N):
        assert sum(D*q[i]*mean4(j+i,N) for i in range(L+1)) == (
            5*F[j]-F[(j+1)%N]+d*mean4(j+L,N))
        used = set()
        for r in range(4, N.bit_length()):
            b = 2**r
            row = {b//8: -2, 5*b//8: 2, b//4: 5, 3*b//4: -5}
            y = 0
            here = set()
            for i in range(L):
                a = row.get((j+i)%b, 0)
                if not a:
                    continue
                u, k = (a, i) if abs(a) == 2 else (a//5, i-1)
                if k < 0:
                    continue
                assert k not in used and k not in here
                here.add(k)
                y += u*z[k]
            assert here
            used.update(here)
            t = sum(F[j%b::b])-sum(F[(j+b//2)%b::b])
            assert (t-2*(N//b)*y) % (2*(N//b)*D) == 0


if __name__ == '__main__':
    masks()
    for L in list(range(1, 40)) + [45, 61, 64, 85, 128, 190, 255, 256, 490, 512]:
        check(L)
    print('49 lengths: independent exact rounding, cyclic rows, means, '
          'disjoint digit supports, arbitrary lift congruences passed')

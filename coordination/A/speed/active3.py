"""Exact replacement for the three-active branch of lifting/pulses5.update.

No dependencies, no modification of the reference. The caller supplies the
ordinary (unpacked) columns once. See bench_active3.py for comparisons.
"""
from collections import defaultdict
from itertools import product


def meet(rows):
    """Solve a*x+b*y+c*z=t over F5 by a 25+5 meet in the middle."""
    index = defaultdict(list)
    for z in range(5):
        index[tuple((c*z)%5 for a,b,c,t in rows)].append(z)
    for x,y in product(range(5), repeat=2):
        goal = tuple((t-a*x-b*y)%5 for a,b,c,t in rows)
        for z in index.get(goal, ()):
            yield x,y,z


def solve(rows):
    """Echelon solve. All free variables are retained, including rank zero."""
    piv = [None,None,None]
    for a,b,c,d in rows:
        a,b,c = a%5,b%5,c%5
        if a:
            if piv[0] is None:
                inv = pow(a,-1,5)
                piv[0] = (b*inv%5,c*inv%5,d*inv%5)
                continue
            t,u,v = piv[0]
            b,c,d = (b-a*t)%5,(c-a*u)%5,(d-a*v)%5
        if b:
            if piv[1] is None:
                inv = pow(b,-1,5)
                piv[1] = (c*inv%5,d*inv%5)
                continue
            u,v = piv[1]
            c,d = (c-b*u)%5,(d-b*v)%5
        if c:
            if piv[2] is None:
                piv[2] = d*pow(c,-1,5)%5
                continue
            d = (d-c*piv[2])%5
        if d:
            return
    if all(x is not None for x in piv):
        z = piv[2]
        y = (piv[1][1]-piv[1][0]*z)%5
        yield (piv[0][2]-piv[0][0]*y-piv[0][1]*z)%5,y,z
        return
    # Preserve the reference's lexicographic output order for singular systems.
    solutions = []
    for z in range(5) if piv[2] is None else [piv[2]]:
        for y in range(5) if piv[1] is None else [(piv[1][1]-piv[1][0]*z)%5]:
            for x in range(5) if piv[0] is None else [(piv[0][2]-piv[0][0]*y-piv[0][1]*z)%5]:
                solutions.append((x,y,z))
    yield from sorted(solutions)


def update3(columns, syndrome, prev, m, solver=solve):
    """prev must have three nonzero positions in strictly increasing order."""
    (i,u),(j,v),(k,w) = prev
    if not i < j < k:
        raise ValueError("expected a sorted support")
    rows = []
    for a,b,c,s in zip(columns[i],columns[j],columns[k],syndrome,strict=True):
        d,r = divmod(s-u*a-v*b-w*c,m)
        if r:
            raise ValueError("invalid previous lift")
        rows.append((a,b,c,d%5))
    for x,y,z in solver(rows):
        yield ((i,u+m*x),(j,v+m*y),(k,w+m*z))

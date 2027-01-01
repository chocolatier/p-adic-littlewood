"""Cheap independent arithmetic checks for pulse_fast.py. Requires NumPy."""
from itertools import product
from random import Random
from statistics import median
from time import perf_counter
from pathlib import Path
import sys
import numpy as np
import pulse_fast as pf

sys.path.insert(0,str(Path(__file__).resolve().parents[2] / "A" / "speed"))
from active3 import update3

def check():
    rand = Random(200128)
    for r in (1,2,5,10,16,17):
        cols = [tuple(rand.randrange(625) for _ in range(r)) for _ in range(7)]
        cols += [cols[0], (0,)*r]
        P = pf.DigitSearch(cols)
        for a,b in product(range(5),repeat=2):
            x = [rand.randrange(5) for _ in range(r)]
            y = [rand.randrange(5) for _ in range(r)]
            x[-1],y[-1]=a,b
            assert P.sub(pf.pack(x),pf.pack(y)) == pf.pack(a-b for a,b in zip(x,y))
        for w in ([0]*r,cols[0], [rand.randrange(5) for _ in range(r)]):
            target = tuple(x%5 for x in w)
            ref = sorted(pf.base.new_digits(cols,target,3))
            assert ref == sorted(P.initial(pf.pack(target),True))
            assert ref == sorted(P.initial(pf.pack(target),False))
    print("Packed subtraction and enumeration agree, including duplicate and zero columns.")
    w=pf.base.word(pf.base.S,pf.base.L+pf.base.M)
    H = np.lib.stride_tricks.sliding_window_view(np.array(w,dtype=np.int64),pf.base.L+1)
    for m in [5,25,125,625,3125]:
        R,C = pf.checks(w,m,True)
        assert not np.any((np.array(R) @ (H[:,1:]-5*H[:,:-1]))%m)
        assert not np.any((np.array(C) @ H[:,1:])%m)
        assert R == [[v%m for v in row] for row in R]
        # Over F5 each matrix must have all ten pivots. Reduce the transpose.
        pf.base.rref(list(map(list,zip(*R))),pf.base.M-pf.base.L)
        pf.base.rref(list(map(list,zip(*C))),pf.base.M-pf.base.L)
    print("Both exact matrix identities and ten pivots verified at 5 through 3125.")
    d,c=pf.base.witness()
    q=pf.base.digits(d)
    times=[]
    for _ in range(5):
        answer,elim,total=pf.fast(w,q,c,True,update3)
        assert [[len(v) for v in r.values()] for r in answer]==[[537,43,5,1],[537,0,0,0]]
        times.append(total)
    print("Five accelerated runs (seconds)",[round(t,4) for t in times],"median",round(median(times),4))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    check()


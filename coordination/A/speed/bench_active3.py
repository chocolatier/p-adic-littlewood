"""Full raw/carry survivor audit and timed replay of three-active parents."""
import sys
from pathlib import Path
from itertools import product
from random import Random
from time import process_time, perf_counter

from active3 import update3, meet, solve
sys.path.insert(0,str(Path(__file__).resolve().parents[3]/'lifting'))
import pulses5 as ref


def check_tiny():
    rng = Random(1730)
    for rep in range(500):
        width = rep % 4
        rows = []
        for _ in range(1+rep%10):
            row = [rng.randrange(-200,625) if i<width else 0 for i in range(3)]
            rng.shuffle(row)
            rows.append((*row,rng.randrange(5) if rep%3 else 0))
        expected = [(x,y,z) for x,y,z in product(range(5),repeat=3)
                    if all((a*x+b*y+c*z-d)%5==0 for a,b,c,d in rows)]
        assert list(meet(rows))==list(solve(rows))==expected
    print("PASS 500 small systems, including inconsistent and singular cases",flush=True)


def run(kind):
    d,c=ref.witness()
    q,w=ref.digits(d),ref.word(ref.S,ref.L+ref.M)
    P,_=ref.nulls(w,kind,625)
    columns=list(zip(*P))
    raw,C=ref.carries(w,q,c)
    s=ref.matvec(P,raw if kind=="raw" else C[1:],625)
    survivors=[()]
    jobs=[]
    counts=[]
    for m in [1,5,25,125]:
        results=[[] for _ in range(3)]
        for prev in survivors:
            if len(prev)<3:
                vals=list(ref.update(columns,s,prev,m))
                for r in results:r.extend(vals)
            else:
                jobs.append((m,prev))
                for i,fn in enumerate([ref.update,
                        lambda *args: update3(*args,solver=meet),update3]):
                    vals=list(fn(columns,s,prev,m))
                    results[i].extend(vals)
        assert results[0]==results[1]==results[2]
        survivors=results[0]
        counts.append(len(survivors))
        assert len(set(survivors))==len(survivors)
        for z in survivors:
            assert all((sum(v*columns[j][i] for j,v in z)-a)%(5*m)==0 for i,a in enumerate(s))
    assert counts==([537,43,5,1] if kind=="raw" else [537,0,0,0])
    print(kind,counts,"three-active parents",len(jobs),flush=True)
    # Quantize time only once per timed batch on Windows.
    for label,steps,fn in [('reference',1,ref.update),
                           ('meet',3,lambda *args:update3(*args,solver=meet)),
                           ('solve',10,update3)]:
        wall,cpu=perf_counter(),process_time()
        n=0
        for _ in range(steps):
            n+=sum(1 for m,z in jobs for _ in fn(columns,s,z,m))
        print(label,'wall',round((perf_counter()-wall)/steps,6),
              'cpu',round((process_time()-cpu)/steps,6),'outputs',n//steps,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('run with assertions enabled')
    check_tiny()
    for kind in ('raw','carry'):
        run(kind)

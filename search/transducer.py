"""Generate a finite CF multiplier, checking arbitrary input prefixes too.

Output is consumed by cascade.rs. A state M acts on z>1 on the open set
where M*(z,1) = (u,v) has u>v>0. No floating point is used.
"""
from fractions import Fraction
import argparse
from math import isqrt

I = (1, 0, 0, 1)


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h


def H(j):
    return j,1,1,0


def dom(m):
    """Open interval of allowed inputs, None for empty. Upper None means infinity."""
    a,b,c,d = m
    lo,hi = Fraction(1),None
    for u,v in ((c,d),(a-c,b-d)):  # uz+v>0
        if u>0:
            lo=max(lo,Fraction(-v,u))
        elif u<0:
            bound=Fraction(-v,u)
            hi=bound if hi is None else min(hi,bound)
        elif v<=0:
            return None
    return None if hi is not None and lo>=hi else (lo,hi)


def image(m):
    a,b,c,d=m
    sign=1 if a*d-b*c>0 else -1
    return dom((d*sign,-b*sign,-c*sign,a*sign))


def transitions(m,i):
    """Extract common digits, then branch once on a bounded nonconstant digit."""
    t=mul(m,H(i))
    w=()
    while True:
        it=image(t)
        if it is None:
            return []
        lo,hi=it
        if hi is None:
            return [(t,w)]
        a,b,c,d=t
        j0,j1=int(lo),-(-hi//1)
        choices=[((c,d,a-j*c,b-j*d),w+(j,)) for j in range(j0,j1)]
        if len(choices)>1:
            return choices
        t,w=choices[0]


def verify(cond):
    if not cond:
        raise ArithmeticError("state table certification failed")


def verify_row(state,i,row,allowed):
    """Check the matrix identities and exact coverage of irrational tails."""
    product=mul(state,H(i))
    intervals=[]
    for target,w in row:
        verify(target in allowed and all(b>=1 for b in w))
        tmp=target
        for a in reversed(w):
            tmp=mul(H(a),tmp)
        verify(tmp==product)
        verify(dom(target) is not None)
        intervals.append(dom(target))
    if not row:
        verify(dom(product) is None)
        return
    intervals.sort(key=lambda it:it[0])
    verify((intervals[0][0],intervals[-1][1])==dom(product))
    for (_,hi),(lo,_) in zip(intervals,intervals[1:]):
        verify(hi==lo)  # shared endpoints rational, hence irrelevant


def make(p,cap):
    verify(p>=2 and all(p%k for k in range(2,isqrt(p)+1)))
    verify(1<=cap<=100)
    # No empirical cutoff. Representatives b=2p+1,...,3p will be proved
    # valid with the same target states for every digit b+kp, k>=0.
    states=[(p,0,0,1)]
    ids={states[0]:0}
    for m in states:
        for i in range(1,3*p+1):
            for t,_ in transitions(m,i):
                if t not in ids:
                    ids[t]=len(states)
                    states.append(t)
    out=[]
    for j,m in enumerate(states):
        a,b,c,d=m
        verify(abs(a*d-b*c)==p)
        for i in range(1,max(3*p,cap)+1):
            row=transitions(m,i)
            verify_row(m,i,row,ids)
            if i<=cap:
                for t,w in row:
                    if all(z<=cap for z in w):
                        out.append((j,i,ids[t],len(w),*w))
            if 2*p<i<=3*p:
                extended=transitions(m,i+p)
                verify_row(m,i+p,extended,ids)
                if not row:
                    # No tail is admissible here or at any subsequent digit.
                    verify((c<=0 and c*i+d<=0) or
                           (a-c<=0 and (a-c)*i+b-d<=0))
                    continue
                verify(dom(mul(m,H(i)))==(1,None))
                verify(len(extended)==len(row))
                for (n,w),(n1,w1) in zip(row,extended):
                    verify(n==n1 and len(w)==len(w1))
                    diffs=[v-u for u,v in zip(w,w1) if u!=v]
                    # Both sides of the identity are affine in k.
                    verify(len(diffs)==1 and diffs[0]>0)
    print(p,cap,len(states),len(out))
    for m in states:
        print(*m)
    for r in out:
        print(*r)


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("prime",type=int)
    parser.add_argument("cap",type=int)
    opts=parser.parse_args()
    make(opts.prime,opts.cap)

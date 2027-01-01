"""Test the reverse continued fraction directly from the smaller block.

Run python -B lifting/reverse5.py. The variable cut is not an input.
All decisions use integers. Logarithms only predict two search boundaries.
"""
from argparse import ArgumentParser
from collections import Counter
from math import gcd, log2
from half5 import inverse, digits_cf
from descent5 import smaller, inverse as slope
from stream5 import matrix, ndigits
from parent5 import val


def boundaries(cf,B,u,delta):
    """First and last eligible denominators. Verify adjacent integers on each side."""
    low=(2*B-u/2)*log2(5)+log2(146)-log2(delta)
    high=(3*B-u/2)*log2(5)+log2(146)-log2(delta)
    v=x=0.
    lo,hi=len(cf),len(cf)
    for i,a in enumerate(cf):
        if x>=low and lo==len(cf):
            lo=i
        if x>high:
            hi=i
            break
        x+=log2(a+v)
        v=1/(a+v)
    base=146**2
    # Comparing squares avoids an irrational threshold if u is odd.
    def edge(i,exp,strict):
        target=base*5**(exp*B-u)
        while True:
            q,prior,_,_=matrix(cf,0,i)
            def reached(z):
                lhs=(delta*z)**2
                return lhs>target if strict else lhs>=target
            if i and reached(prior):
                i-=1
            elif i<len(cf) and not reached(q):
                i+=1
            else:
                assert (i==0 or not reached(prior)) and (i==len(cf) or reached(q))
                return i
    return edge(lo,4,False),edge(hi,6,True)


def scan(B,u,report=True):
    """Choose the deepest eligible denominator from scale B and earlier cut u."""
    if B<4 or B&(B-1) or u>=B:
        raise ValueError('Use a power of two B >= 4 and an earlier depth u < B')
    y,F,E,a,K,_,V=smaller(B)
    J,L=slope(B,2,inverse)
    g=6*B
    c=(25*J+50*g)%L
    delta=gcd(c,L)
    v=L//delta
    if v==1:
        if report:
            print('Integral rotation, no nonfinal convergents.')
        return None
    # Construct the forward rotation of a single modular inverse.
    base=inverse(c//delta,v)
    w=(base*pow(5,u,v))%v
    assert (w*(c//delta)-pow(5,u,v))%v==0
    cf=list(digits_cf(v,w))
    lo,hi=boundaries(cf,B,u,delta)
    cap=20
    while True:
        hist=Counter()
        depth=-1
        idx=-1
        q,prior=1,0
        mod=5**cap
        for i,digit in enumerate(cf[:hi]):
            if i>=lo:
                if q==0:
                    break
                t=val(q)
                hist[t]+=1
                if t>depth:
                    depth=t
                    idx=i
            q,prior=(digit*q+prior)%mod,q
        else:
            break
        cap*=2
    if report:
        print('B',B,'u',u,'common divisor',delta,'reverse length',len(cf),
              'middle indices',lo,hi-1,'histogram',dict(sorted(hist.items())),flush=True)
    if depth<=0 or min(B,u+depth)<2:
        if report:
            print('No positive match meeting the depth conditions in this interval.')
        return None
    Q,_,P,_=matrix(cf,0,idx)
    assert val(Q)==depth
    e=Q*w-v*P
    assert abs(e)*Q<=v and 2*abs(e)<v
    q=abs(e)
    r=g*q
    assert q%5
    t=min(B,u+depth)
    h=t-u
    sign=1 if e>0 else -1
    R=sign*delta*Q
    # If the reverse rotation has complementary orientation then e
    # changes sign. The original continued fraction still uses q>0.
    T=(R//(5**h))*5**t-50*r
    d,rem=divmod(E*T+V*r,146)
    assert rem==0 and d%5
    assert (r+2*d)%5**t==0 and (t==B or (r+2*d)%5**(t+1)!=0)
    # Independently check the original lattice without building J_t/M_t.
    D=E*F
    assert ((K+E*y**2*a)*d-r)%D==0
    # Lower and upper endpoints for the actual score at this center.
    den=5**t*D*y**6
    num=abs(d)*(r*y**6+2*abs(d))
    assert 5**h*num<4*den
    lower=(den-1)//num
    if report:
        print('reverse index',idx,'next',cf[idx],'Q digits',ndigits(Q),
              'valuation',depth,'used',h,'s',4*B-t,'d digits',ndigits(abs(d)),
              'inverse greater than',lower,flush=True)
    return (idx,depth,ndigits(Q),4*B-t,ndigits(abs(d)),lower,cf[idx])


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    cli=ArgumentParser(description=__doc__)
    modes=cli.add_mutually_exclusive_group()
    modes.add_argument('--controls',action='store_true')
    modes.add_argument('--case',type=int,nargs=2,metavar=('B','U'),
                       help='dyadic B >= 4, earlier depth U < B (shift 4B-U)')
    args=cli.parse_args()
    if args.case:
        scan(*args.case)
    elif args.controls:
        for k in range(5,13):
            scan(1<<k,1<<(k-1))
    else:
        for B,u in ((32,-3),(8192,3788),(131072,69043)):
            scan(B,u)

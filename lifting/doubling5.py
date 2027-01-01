"""The fixed half-shift under doubling. Integer arithmetic, standard library.

The fast construction of c/L uses the rotated layer identity, not the
large modular inverse. A separate direct check uses DESCENT5.
"""
from argparse import ArgumentParser
from functools import lru_cache
from math import gcd
from half5 import digits_cf, inverse
from inverse5 import C, G, LOW, phase, padic_constant
from stream5 import matrix

G0,G1,G2=G
LAM=-1540*G0//3+224*G1
OFFSET=-35*G0+368*G1-7872*G2
PER=288


@lru_cache(None)
def phase0(b):
    assert 9<=b<9+PER
    z=(phase(b+1)+OFFSET*pow(4,b-3,C))*pow(5,-(1<<(b-1)),C)
    return LOW+1+(z-LOW-1)%C


def rotated_phase(b):
    assert b>=9
    return phase0(9+(b-9)%PER)


def orientation(b):
    t=2*(rotated_phase(b)-LOW)-C
    assert t not in (0,1)
    return 1 if t<0 else -1


@lru_cache(None)
def padic(k):
    return padic_constant(k)


def chi(b,k):
    assert b>=9 and k>0 and (k-1).bit_length()<=b-3
    m=5**k
    w=rotated_phase(b)-padic(k)+LAM*pow(4,b-3,m)
    return w*pow(C,-1,m)%m


def tau(b,k):
    x=chi(b,k)
    return x if orientation(b)==1 else (1-x)%(5**k)


def coeff(b,k):
    m=5**k
    e0=orientation(b)
    e1=orientation(b+1)
    s=4*e1*e0
    intercept=(e1*(rotated_phase(b+1)-4*rotated_phase(b)+3*padic(k))*pow(C,-1,m)
               +(1-e1)//2-s*((1-e0)//2))%m
    return s,intercept


def lift_phase(b,k,target=0):
    """Return b+288*j giving specified tau modulo 5^k, if possible."""
    assert k>=1 and b>=9
    if (tau(b,1)-target)%5:
        return None
    # The phase formula is exact at the required precision once b is
    # large enough. Solve the finite congruence using only the exponents.
    n=0
    for j in range(2,k+1):
        step=5**(j-2)
        m=5**j
        matches=[]
        for t in range(5):
            bn=b+PER*(n+step*t)
            x=(rotated_phase(bn)-padic(j)+LAM*pow(4,bn-3,m))*pow(C,-1,m)%m
            if orientation(bn)<0:
                x=1-x
            if (x-target)%m==0:
                matches.append(n+step*t)
        assert len(matches)==1
        n,=matches
    bn=b+PER*n
    while bn-3<(k-1).bit_length():
        bn+=PER*5**(k-1)
    assert tau(bn,k)==target%5**k
    return bn


def direct(b):
    from descent5 import inverse as slope
    B=1<<b
    j,L=slope(B,2,inverse)
    c=(25*j+50*6*B)*inverse(5**(B//2),L)%L
    return c,L


def V0(w):
    return -20-8*w+125*w**2+50*w**3


def layer_pair(b):
    """Compute L and rotated numerator in PARENT5 notation."""
    if b<9:
        return direct(b)
    B=1<<b
    s=b-3
    t=5
    n=0
    for i in range(s):
        t4=t**4
        n=(t4+1)*n-(t4-1)*G0*4**i*V0(t)
        t=t*t
    z=t*t
    x=z*z
    x2=x*x
    x4=x2*x2
    x8=x4*x4
    F=x8-1
    e=4**s
    n=n*(x+1)+e*G0*(x-1)*V0(t)
    n=n*(x2+1)+4*e*G0*(x2-1)*(-125-50*z-20*x-8*x*z)
    n=n*(x4+1)+16*e*G1*(x4-1)*(14-67*x-24*x2-23*x*x2)
    n+=64*e*G2*x*(11+37*x2+5*x4+123*x4*x2)
    # The previous recurrence has denominator x^8-1.
    total=rotated_phase(b)*F+n
    c,r=divmod(73*total,3*B*C)
    assert r==0
    L,r=divmod(73*F,3*B)
    assert not r and 0<c<L and (c*2<L)==(orientation(b)>0)
    return c,L


def cf_pair(b,verify=False):
    """Get G_B using one forward Euclidean algorithm and reflection."""
    c,L=layer_pair(b)
    a=list(digits_cf(L,c))
    r=a[::-1]
    if len(a)%2==0:
        r[:1]=[1,r[0]-1]
    if r[-1]==1:
        r[-2:]=[r[-2]+1]
    m,v,w,z=matrix(r,0,len(r))
    delta,rem=divmod(L,m)
    assert not rem and v*delta==min(c,L-c)
    if verify:
        assert (c,L)==direct(b) and gcd(c,L)==delta
        assert w==inverse(c//delta,m)
        assert r==list(digits_cf(m,w))
    return c,L,delta,r,(m,v,w,z)


def depth(x):
    assert x
    t=0
    while x%5==0:
        x//=5
        t+=1
    return t


def sample(b,verify=False,cap=16):
    from reverse5 import boundaries
    from collections import Counter
    B=1<<b
    c,L,delta,r,K=cf_pair(b,verify)
    m,v,w,z=K
    n=len(r)
    sig=1 if c*2<L else -1
    assert (-1)**n==-sig
    lo,hi=boundaries(r,B,B//2,delta)
    assert 0<lo<hi<n-1
    h=5**cap
    if b>=9:
        assert cap<=B//8
        assert (c-L*chi(b,cap))%h==0
        assert sig==orientation(b)
        assert (m*tau(b,cap)-v)%h==0
    hist=Counter()
    states=set()
    # q,p are the first column of the reversed suffix. At j the
    # corresponding denominator is |m p - v q|, up to the modular sign.
    q,q0,p,p0=1,0,0,1
    mm,vv=m%h,v%h
    cut={}
    peak=-1
    for j in range(n-1,lo-1,-1):
        if j in (lo,hi):
            cut[j]=(q,q0,p,p0)
        if j<hi:
            Q=(mm*p-vv*q)%h
            t=depth(Q)
            hist[t]+=1
            if t>=peak:
                peak,index=t,j
            if q%5:
                states.add((p*pow(q,-1,h))%h)
        d=r[j]
        q,q0,p,p0=(q*d+q0)%h,q,(p*d+p0)%h,p
    # Independent forward walk, and a separate exact integer check at the peak.
    H=Counter()
    Q,prior=1,0
    for j,d in enumerate(r[:hi]):
        if j>=lo:
            H[depth(Q)]+=1
        Q,prior=(d*Q+prior)%h,Q
    assert H==hist
    Q=matrix(r,0,index)[0]
    assert depth(Q)==peak and 146*5**(7*B//4)<=Q*delta<=146*5**(11*B//4)
    cover=[]
    for k in range(1,cap+1):
        mod=5**k
        cnt=len({x%mod for x in states})
        if cnt<mod:
            break
        cover.append(k)
    return (delta,n,lo,hi-1,hist,index,peak,len(cover),cnt,
            tuple(x%h for x in K),cut)


def table(lo,hi,verify_b):
    print('b delta n low high peak index coverage nextCount Kmod5 tailLowMod5 tailHighMod5 countsByDepth')
    def small(K):
        return ''.join(str(x%5) for x in K)
    for b in range(lo,hi+1):
        delta,n,i,j,hist,index,peak,cover,cnt,K,cut=sample(b,b<=verify_b)
        print(b,delta,n,i,j,peak,index,cover,cnt,small(K),small(cut[i]),small(cut[j+1]),
              ','.join(str(hist[k]) for k in range(peak+1)),flush=True)


def check_phases():
    from collections import Counter
    keys=range(9,9+PER)
    off=[rotated_phase(b)-LOW for b in keys]
    assert len(set(off))==PER
    print('C G lambda correction',C,G,LAM,OFFSET)
    print('phase offsets, min/max and minimum |2*offset-C|',
          min(off),max(off),min(abs(2*d-C) for d in off))
    for f in [chi,tau]:
        counts=Counter(f(b,1) for b in keys)
        assert all(any(f(b,1)!=f(b+p,1) for b in keys)
                   for p in range(1,PER) if PER%p==0)
        print(f.__name__,'period mod 5',PER,'counts',[counts[i] for i in range(5)])
    zeros=[b for b in keys if tau(b,1)==0]
    assert len(zeros)==45
    print('zero phase representatives',*zeros)
    for b in keys:
        for k in [1,2,3,6,20]:
            s,t=coeff(b,k)
            assert (tau(b+1,k)-s*tau(b,k)-t)%5**k==0
            assert depth(abs(tau(b+PER,2)-tau(b,2)))==1
        if b in zeros:
            lift_phase(b,10)
    for b in (14,30,61):
        print('lifts from',b,*[lift_phase(b,k) for k in range(1,10)])
    for b in range(9,15):
        c,L=layer_pair(b)
        assert (c,L)==direct(b)
        k=1<<(b-3)
        assert (c-L*chi(b,k))%5**k==0
    print('checked all 288 phases and direct b=9..14 through k=B/8')


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--windows',type=int,metavar='B_EXPONENT',
                        help='tabulate the exact middle windows for b=5 through this exponent')
    parser.add_argument('--check-through',type=int,default=13,metavar='B_EXPONENT',
                        help='also compare both direct inversions through this exponent')
    args=parser.parse_args()
    if args.windows is not None:
        if args.windows<5:
            parser.error('windows requires b>=5')
        table(5,args.windows,args.check_through)
    else:
        check_phases()

"""Compute the full canonical continuant K_{2^b} modulo 5^k for b>=9.

No input of length proportional to 2^b is required. The optional small
checks use a separate full Euclidean algorithm. See DOUBLING5.md.
"""
from functools import lru_cache
from math import gcd,lcm
from doubling5 import G0,G1,G2,C,rotated_phase,orientation,tau,cf_pair,PER
from fractions import Fraction as f

def strip(A):
    while A and not A[-1]: A.pop()
    return A

def add(*args):
    R=[0]*max(map(len,args))
    for A in args:
        for i,a in enumerate(A): R[i]+=a
    return strip(R)

def scale(a,A):
    return strip([a*x for x in A])

def sub(A,B):
    return add(A,scale(-1,B))

def mul(A,B):
    C=[0]*(len(A)+len(B)-1)
    for i,a in enumerate(A):
        if a:
            for j,b in enumerate(B): C[i+j]+=a*b
    return strip(C)

def divrem(A,B):
    R=A[:]
    Q=[0]*(len(A)-len(B)+1)
    while len(R)>=len(B):
        t=len(R)-len(B)
        s=Q[t]=f(R[-1],B[-1])
        R=sub(R,[0]*t+scale(s,B))
    return strip(Q),R

def rem(A,B):
    return divrem(A,B)[1]

def unit(A,F):
    S,T=[1],[]
    a,b=A,F
    while b:
        q,r=divrem(a,b)
        a,b=b,r
        S,T=T,sub(S,mul(q,T))
    assert len(a)==1
    U=rem(scale(f(1,a[0]),S),F)
    assert rem(mul(A,U),F)==[1]
    return U

def mono(n):
    return [0]*n+[1]

def red(z,p):
    return f(z).numerator*pow(f(z).denominator,-1,p)%p



L0=16*13*73
W2=[0,11,0,37,0,5,0,123]
V0=[-20,-8,125,50]
W0=[-125,-50,-20,-8]
W1=[14,-67,-24,-23]
Z4=[1,0,0,0,1]


def subst(P,q):
    v=[]
    for a in reversed(P):
        v=add([a],mul(v,q))
    return v


def eval_at(P,z,m=None):
    y=0
    for a in reversed(P):
        y=y*z+a
        if m:
            y%=m
    return y


def integral(P):
    assert all(f(x).denominator==1 for x in P)
    return [int(x) for x in P]


@lru_cache(None)
def local(j):
    """Find R_j/D_j = 2 X A_j / (146 + (100-V(Y)) A_j)."""
    assert j>=1
    x=(None,[0,1],[0,0,1],[-1])[j] if j<=3 else [1]
    y=rem(mul(x,x),Z4)
    A=[-1,0,-5,2] if j==1 else scale(1<<(j-1),[0,0,-5,2])
    H=rem(add([146],mul(subst([123,11,37,5],y),A)),Z4)
    num=rem(scale(2,mul(x,A)),Z4)
    Q=rem(mul(num,unit(H,Z4)),Z4)
    D=lcm(*(f(a).denominator for a in Q))
    R=integral(scale(D,Q))
    assert D%5 and not rem(sub(mul(R,H),scale(D,num)),Z4)
    assert len(R)==4
    P=(W1 if j==1 else W0 if j==2 else V0)
    # B_i(z) = 4^i times poly
    poly=scale(G1 if j==1 else (G0 if j in (2,3) else -G0),P)
    # W_2(X) with X reduced to x, before reduction modulo Z^4+1.
    W=integral(subst(W2,x))
    # All terms in the numerator remaining after dividing by 4^i.
    residue=add(scale(-(1<<j),poly),scale((4**j)*G2,W))
    top=sub(scale(146,mul(R,residue)),[36*(4**j)*C*D])
    Q0,zero=divrem(top,Z4)
    assert not zero,(j,zero)
    return D,R,poly,integral(x),integral(Q0)


def local_f(z,j,m):
    """Return f_j, d_j where f_j=(z^(2^j)-1)/(z+1)=-2^j+(z+1)d_j."""
    assert j>=1
    a=z-1
    d=1
    t=z*z%m
    for r in range(1,j):
        d=((t+1)*d-(1<<r)*a)%m
        a=a*(t+1)%m
        t=t*t%m
    return a,d


def divided(P,x,z,m):
    """(P(x)-P(z))/(x-z), including the derivative when x=z."""
    v=d=0
    for t in reversed(P):
        d=(x*d+v)%m
        v=(z*v+t)%m
    return d


def component(b,i,d,check=None):
    """Get S_i=R_j L/P_i and u_i=(c R_j-g D_j)/P_i modulo d.

    Only the leave-one-out product of the E's and its first variation
    are needed. The self term is divided by Z^4+1 as a polynomial.
    """
    g=6<<b
    m=L0*d*g*C
    z=5
    fi,du=624,0
    j=b-i
    D,R,poly,x,Q0=local(j)
    for s in range(b):
        B0s=4**s*eval_at(local(b-s)[2],z,m)%m
        Es=(pow(z,4,m)+1)%m
        if s==i:
            y,Ei,B0=z,Es,B0s
        else:
            fi,du=fi*Es%m,(fi*B0s+du*Es)%m
        X=z
        z=z*z%m
    M=rotated_phase(b)
    top=4**b*G2
    tot=((M*fi+du)*Ei+fi*B0+top*eval_at(W2,X,m))%m
    c,t=divmod(146*tot,g*C)
    assert not t
    LP,t=divmod(292*fi,g)
    assert not t
    c%=L0*d
    L=LP*(Ei//2)%(L0*d)
    a,slope=local_f(Ei-1,j,m)
    assert (a-fi)%m==0
    x0=eval_at(x,y,m)
    w=0 if j<=2 else 1 if j==3 else local_f(Ei-1,j-3,m)[0]
    assert (w*Ei+x0-X)%m==0
    r=eval_at(R,y,m)
    topdiff=top*w*divided(W2,X,x0,m)
    num=(146*r*(M*fi+du+slope*B0+topdiff)+4**i*eval_at(Q0,y,m))%m
    u,t=divmod(2*num,g*C)
    assert not t
    assert (c*r-g*D-(Ei//2)*u)%d==0
    S=(r*LP)%d
    if check:
        pp=(5**(4<<i)+1)//2
        rr=eval_at(R,5**(1<<i))
        v,t=divmod(check[0]*rr-g*D,pp)
        assert not t and v%d==u%d and S==rr*(check[1]//pp)%d
        assert (c,L)==tuple(t%(L0*d) for t in check)
    return c,L,S,u%d


def constants(b):
    ds=[292*(1<<j)*local(j)[0] for j in range(b,0,-1)]
    H=L0*lcm(*ds)
    assert H%5
    return H,[H//d for d in ds]


def egcd(x,y):
    a,b,c,d=1,0,0,1
    while y:
        q,r=divmod(x,y)
        x,y=y,r
        a,b,c,d=c,d,a-q*c,b-q*d
    return x,a,b


def get_residue(b,H,h,check=None):
    S=0
    W=H//L0
    delta=1
    pairs=[]
    for i,t in enumerate(h):
        d=H//t
        c,L,s,u=component(b,i,d,check)
        S+=t*s
        W+=t*u
        delta=lcm(delta,gcd(c,L,L0*d))
        pairs.append((c,L,L0*d))
    if check:
        assert delta==gcd(*check)
    S%=H
    W%=H
    N,mod=0,1
    for c,L,d in pairs:
        if delta>1:
            c,L=mod_cL(b,d*delta)
        a,m=c//delta,L//delta
        r,u0,v0=egcd(m,a)
        assert gcd(r,d)==1
        value=delta*(u0*(S%d)+v0*(W%d))*pow(r,-1,d)%d
        assert (m*value-delta*S)%d==0 and (a*value-delta*W)%d==0
        # Merge residues without assuming pairwise coprimality.
        e=gcd(mod,d)
        diff,rr=divmod(value-N%d,e)
        assert not rr
        q=d//e
        N+=mod*(diff*pow((mod%d)//e,-1,q)%q)
        mod*=q
    assert mod==H and 0<=N<H
    return delta,N


def mod_cL(b,H):
    g=6<<b
    m=H*g*C
    F,t=624,0
    y=5
    for i in range(b):
        E=(pow(y,4,m)+1)%m
        p=local(b-i)[2]
        F,t=F*E%m,(t*E+F*4**i*eval_at(p,y,m))%m
        X=y
        y=y*y%m
    T=(rotated_phase(b)*F+t+4**b*G2*eval_at(W2,X,m))%m
    c,r=divmod(146*T,g*C)
    assert not r
    L,r=divmod(146*F,g)
    assert not r
    return c%H,L%H


def lifted_integer(b,delta,N,H,h):
    # N is the required residue modulo H. Locate its integer representative
    # inside the open interval of length H by a certified rational truncation.
    norm=1+2*delta**2*sum(t*sum(map(abs,local(b-i)[1])) for i,t in enumerate(h))
    cut=0
    z=5
    while cut<b and z<=8*norm:
        z*=z
        cut+=1
    y=5
    S,F=0,624
    for i in range(min(b,cut+3)):
        R=local(b-i)[1]
        p=2*delta**2*h[i]*eval_at(R,y)
        S,F=S*(F+2)+F*p,F*(F+2)
        y*=y
    q,r=divmod(S-N*F,H*F)
    assert r
    if b>cut+3:
        # Omitted terms are smaller than norm/z^8. The first
        # nonintegral coefficient after multiplying by z^4-1 is nonzero.
        assert local(b-cut)[1][3]!=0 and z>8*norm
        assert min(r,H*F-r)>norm*(F//z**8+1)
    return N+H*(1+q)


def bottom(b,k,check=None):
    """Return the cancellation divisor, G_B mod 5^k, and the integer phase."""
    assert b>=9 and k>=1
    H,h=constants(b)
    delta,N=get_residue(b,H,h,check)
    J=lifted_integer(b,delta,N,H,h)
    m=5**k
    s=0
    y=5
    for i,t in enumerate(h):
        v=eval_at(local(b-i)[1],y,m)
        s=(s+2*delta**2*(t%m)*v*pow((pow(y,4,m)+1),-1,m))%m
        y=y*y%m
    return delta,(J-s)*pow(H,-1,m)%m,J


def full(b,k,check=False):
    """The entire canonical continuant of G_B, modulo 5^k."""
    assert 1<=k and b>=9
    pair=None
    if check:
        c,L,delta,r,K=cf_pair(b,verify=b<=12)
        pair=c,L
    d,G,J=bottom(b,k,pair)
    mod=5**k
    m=(-73*pow(3*(1<<b)*d,-1,mod))%mod
    if (k-1).bit_length()<=b-3:
        v=tau(b,k)*m%mod
    else:
        c0,L0res=mod_cL(b,mod)
        v=(c0 if orientation(b)>0 else L0res-c0)*pow(d,-1,mod)%mod
    w=G*m%mod
    z=(G*v-orientation(b)*pow(m,-1,mod))%mod
    row=m,v,w,z
    if check:
        assert d==delta and row==tuple(x%mod for x in K)
    return d,row


def audit(last,collision):
    print('b delta Kmod5 Kmod125 (flat row order)')
    data={}
    for b in list(range(9,max(19,last+1)))+[23,30,50,51,64]+([297,298] if collision else []):
        if b in data:
            continue
        d,K=full(b,32,check=b<=last)
        short=tuple(x%5 for x in K)
        data[b]=(d,short)
        print(b,d,''.join(map(str,short)),tuple(x%125 for x in K),flush=True)
    if last>=9:
        print('matched all four entries modulo 5^32 and delta against the full CF through b',last)
    assert data[14]==data[50] and data[15]!=data[51]
    print('same K mod 5 at b=14 and 50, different successors')
    if collision:
        assert data[9]==data[297] and data[10]!=data[298]
        assert data[10][0]==data[298][0]==1
        assert rotated_phase(9)==rotated_phase(297)
        assert rotated_phase(10)==rotated_phase(298)
        print('same K mod 5, phase and delta at 9 and 297, different successors with delta 1')


if __name__=='__main__':
    from argparse import ArgumentParser
    p=ArgumentParser(description=__doc__)
    p.add_argument('--matrix',type=int,nargs=2,metavar=('b','k'))
    p.add_argument('--check-through',type=int,default=14,metavar='b')
    p.add_argument('--collision',action='store_true',help='include b=297 and 298 in the audit')
    a=p.parse_args()
    if a.matrix:
        b,k=a.matrix
        if b<9 or k<1:
            p.error('use b>=9, k>=1')
        d,K=full(b,k)
        print('b',b,'k',k,'delta',d,'K',K)
    else:
        audit(a.check_through,a.collision)

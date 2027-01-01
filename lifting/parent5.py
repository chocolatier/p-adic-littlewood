"""Recover backward gains without using the final cut or the large digit.

Run from the project root. Inputs are the dyadic scale B and *earlier*
depth u, not the winning multiplier, t, or h. All decisions are integral.
"""
from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from math import gcd

from descent5 import inverse as reduced, smaller
from half5 import digits_cf, inverse
from stream5 import matrix, ndigits, prefix


def five(x,n):
    assert 0<=x<5**n
    out=''
    for _ in range(n):
        x,i=divmod(x,5)
        out=str(i)+out
    return out


def decimal(a,b,n=9):
    """Truncate a positive ratio, for display only."""
    u,v=divmod(a*10**n//b,10**n)
    return f'{u}.{v:0{n}d}'


def val(x):
    assert x
    k=0
    while x%5==0:
        k+=1
        x//=5
    return k


def converse(B,u,t,C,L,d,r):
    """Verify the reverse convergent at u+1 from signed original coordinates.

    The caller has checked primitivity and the real parent quality.
    No earlier denominator, pulse template or target index is supplied.
    """
    assert 2<=t<B and t-u>=2 and d%5
    Y,F,E,a,K,_,V=smaller(B)
    b,f=5**max(u,0),5**max(-u,0)
    assert 25*Y**12*b<=d*d*f<=Y**14*b
    g=6*B
    q,rem=divmod(abs(r),g)
    assert not rem and q%5
    if r<0:
        d,r=-d,-r
    T,rem=divmod(146*d-V*r,E)
    assert not rem
    # R1 is already at u+1.
    R1,rem=divmod(f*(T+50*r),5*b)
    assert not rem and R1
    C1=(C+(-C*pow(L,-1,5)%5)*L)//5
    delta=gcd(C1,L)
    m=L//delta
    omega=inverse(C1//delta,m)
    Q,rem=divmod(abs(R1),delta)
    assert not rem
    P,rem=divmod(Q*omega-(q if R1>0 else -q),m)
    assert not rem and gcd(Q,P)==1 and 2*q*Q<m
    assert 146**2*Y**4*f<=5*b*R1**2<=146**2*Y**6*f
    h=val(Q)
    assert h>=t-u-1
    if (r+2*d)%5**(t+1):
        assert h==t-u-1
    return h,ndigits(Q)


class Parent:
    def __init__(self,B,u):
        assert B>=4 and B&(B-1)==0 and u<B
        self.B,self.u,self.g=B,u,6*B
        self.b,self.f=5**max(u,0),5**max(-u,0)
        self.Y,self.F,self.E,_,_,_,self.V=smaller(B)
        self.D=self.F*self.E
        J,self.L=reduced(B,2,inverse)
        self.U=25*J%self.L
        assert self.L*self.g==146*self.F and self.L%5
        inv=inverse(self.b,self.L) if u>0 else self.f
        self.C=(self.U+50*self.g)*inv%self.L
        assert (self.b*self.C-self.f*(self.U+50*self.g))%self.L==0
        self.raw=self.b*self.C-50*self.f*self.g
        self.den=self.L*self.b
        # These examples need no integer translation.
        assert 0<self.raw<self.den

    def match(self,cf):
        """Read every nonfinal prefix modulo 5^k. Increase k on saturation."""
        k=20
        while True:
            m=5**k
            v,w=self.C%m,(-self.L)%m
            hist=Counter()
            best=(-1,-1)
            for i,a in enumerate(cf):
                if not v:
                    break
                j=val(v)
                hist[j]+=1
                best=max(best,(j,i))
                v,w=(a*v+w)%m,v
            else:
                if hist[best[0]]!=1:
                    raise ValueError('largest depth has a tie')
                return best,dict(sorted(hist.items()))
            # An exact zero cannot occur in the nonfinal prefixes of C/L.
            # The raw cut is also checked in order to avoid an infinite loop.
            if k>2*ndigits(self.den)+2:
                raise ValueError('exact zero in an auxiliary prefix')
            k*=2

    def select(self):
        cf=list(digits_cf(self.L,self.C))
        (h,i),hist=self.match(cf)
        print('rotated length',len(cf),'valuation counts',hist,flush=True)
        q,v,p,w=matrix(cf,0,i)
        R=self.C*q-self.L*p
        assert q*w-p*v==(-1)**i
        assert val(R)==h and abs(self.C*v-self.L*w)//abs(R)==cf[i]
        n=len(cf)
        j=n-i-1
        Q,_,_,_=matrix(cf[::-1],0,j)
        delta=gcd(self.L,self.C)
        assert delta*Q==abs(R) and delta%5 and val(Q)==h
        print('rotated index',i,'next',cf[i],'reversed index',j,
              'gcd',delta,'reversed denominator digits',ndigits(Q))
        print('q digits',ndigits(q),'sign of R',1 if R>0 else -1,
              'R/5^h mod 5',R//5**h%5,'rotated inverse',
              decimal(self.L,abs(R)*q))
        return q,p,v,i,h,cf[i]

    def raw_test(self,q,p,v,i,h):
        cf=list(digits_cf(self.den,self.raw))
        best,hist=self.match(cf)
        print('raw length',len(cf),'match counts',hist,flush=True)
        assert best==(h,i)
        assert matrix(cf,0,i)[:3]==(q,v,p)
        m=5**(h+1)
        a=-self.C*pow(self.L,-1,m)%m
        x=-p*pow(q,-1,m)%m
        assert a%(m//5)==x%(m//5) and a!=x
        print('raw parent index',i,'next',cf[i],'nearby',cf[i-4:i],cf[i+1:i+5])
        print('base 5, first mismatch on left, -C/L',five(a,h+1),'-p/q',five(x,h+1))
        return cf[i]


@dataclass
class Hit:
    owner: Parent
    q: int
    p: int
    v: int
    h: int

    def __post_init__(self):
        a=self.owner
        self.t=a.u+self.h
        assert self.h>0 and 2<=self.t<a.B and self.q%5
        self.s=4*a.B-self.t
        self.R=a.C*self.q-a.L*self.p
        self.r=a.g*self.q
        self.scale=5**self.h
        self.w,rem=divmod(self.R,self.scale)
        assert not rem and self.w%5
        self.T=5**self.t*self.w-50*self.r
        self.z,rem=divmod(self.T,25)
        assert not rem
        self.d,rem=divmod(a.E*self.T+a.V*self.r,146)
        assert not rem and self.d%5
        assert (self.r+2*self.d)%5**(self.t+1)!=0
        assert (self.r+2*self.d)%5**self.t==0

    def inside(self):
        """The prospective height and quality test of the note."""
        a=self.owner
        return (25*a.Y**2*a.b<=self.r**2*a.f and
                25*self.r**2*a.f<=a.Y**4*a.b and
                3*a.L<=25*self.q*abs(self.R) and
                20*self.q*abs(self.R)<=9*a.L)

    def forward(self):
        """Reconstruct the final J/M, checking each printed quotient."""
        a=self.owner
        m=self.scale
        W=(-a.C*pow(a.L,-1,m))%m
        self.pt,rem=divmod(self.p+W*self.q,m)
        assert not rem
        # Exact CRT recurrence. No search of the final fraction is needed.
        self.J,rem=divmod(a.raw+W*a.den,25*a.f)
        assert not rem
        self.M=a.L*5**(self.t-2)
        assert 0<self.J<self.M
        assert self.J*self.q-self.M*self.pt==self.z
        assert (25*self.J-a.U)%a.L==0
        assert (self.J+2*a.g)%5**(self.t-2)==0
        err=a.raw*self.q-a.den*self.p
        assert err*self.z>0
        left=(self.v*m)%self.q
        self.vt=left
        A,f=divmod(a.den-self.v*abs(err),self.q*abs(err))
        assert A>0 and 0<=f<self.q*abs(err)
        stairs=[5**j*A+(5**j*self.v)//self.q+
                (5**j*f)//(self.q*abs(err)) for j in range(self.h+1)]
        print('raw quotient path',stairs)
        self.stairs=stairs
        self.next=stairs[-1]
        assert self.next==(self.M-left*abs(self.z))//(self.q*abs(self.z))
        # Determine the target index independently using the finite p/q.
        cf=list(digits_cf(self.q,self.pt))
        if (-1)**len(cf)!=(1 if self.z>0 else -1):
            cf[-1]-=1
            cf.append(1)
        q,v,p,w=matrix(cf,0,len(cf))
        assert (q,v,p)==(self.q,self.vt,self.pt)
        assert (self.J*v-self.M*w)*self.z<0
        assert abs(self.J*v-self.M*w)//abs(self.z)==self.next
        print('final reduced index',len(cf),'next',self.next,
              'floor',self.M//(self.q*abs(self.z)),flush=True)
        return A

    def certify(self):
        """Check the actual real word, including its center, without a CF heuristic."""
        a=self.owner
        d=abs(self.d)
        sign=1 if self.d>0 else -1
        t=self.t
        s=self.s
        A=prefix(4*a.B,8*a.B)
        c,rem=divmod(A*d-sign*self.r,a.D)
        assert not rem
        c,rem=divmod(c+d*prefix(s,t),5**t)
        assert not rem and (c+d*prefix(s-1,1))%5
        self.center=c
        N=5**t*a.D
        Y6=a.Y**6
        lo=d*(self.r*Y6-2*d)
        hi=d*(self.r*Y6+2*d)
        m=N*Y6
        assert 0<2*self.scale*hi<m<10*self.scale*lo
        floor=m//hi
        assert floor*hi<m<(floor+1)*lo
        L=ndigits(d)-1
        M=14*a.B+t-ndigits(self.r*Y6+2*d)
        while 5**M*(self.r*Y6+2*d)>=m:
            M-=1
        assert 5**M*(self.r*Y6+2*d)<m<5**(M+1)*(self.r*Y6-2*d)
        assert L>=6*a.B and t+6*a.B<=M<t+7*a.B
        print('t',t,'shift',s,'real parent shift',s+self.h,
              'd digits',L+1,'error window',M,'gain',self.h,
              'real inverse floor',floor,flush=True)
        return floor


def example(B,u,strict=True):
    print('B',B,'u',u,flush=True)
    a=Parent(B,u)
    q,p,v,i,h,rot=a.select()
    hit=Hit(a,q,p,v,h)
    assert hit.inside() or not strict
    raw=a.raw_test(q,p,v,i,h)
    assert hit.forward()==raw==rot
    hit.certify()
    h1,n1=converse(B,u,hit.t,a.C,a.L,hit.d,hit.r)
    print('converse cut',u+1,'reverse denominator digits',n1,'valuation',h1,flush=True)
    return hit


def blind(B):
    """At the fixed cut u=B/2 take the deepest eligible proper lift.

    Count all nonfinal prefixes in the specified size and product
    intervals. Use the larger convergent index to break ties.
    """
    assert B>=32
    u=B//2
    a=Parent(B,u)
    low=5**(B+u//2+1)
    high=5**(2*B-1)
    r0,r1=a.L,a.C
    p,q,w,v=0,1,1,0
    i=0
    hist=Counter()
    best=None
    while r1 and a.g*q<=high:
        if a.g*q>=low:
            mass=q*r1
            if 3*a.L<=25*mass and 20*mass<=9*a.L:
                h=val(r1)
                hist[h]+=1
                if 1<=h<B-u and (best is None or (h,i)>best[:2]):
                    best=h,i,p,q,v,r0//r1
        z,m=divmod(r0,r1)
        r0,r1=r1,m
        p,w=z*p+w,p
        q,v=z*q+v,q
        i+=1
    print('B',B,'u',u,'eligible',sum(hist.values()),'counts',dict(sorted(hist.items())))
    if best is None:
        print('no eligible positive depth')
        return
    h,i,p,q,v,nxt=best
    hit=Hit(a,q,p,v,h)
    assert hit.inside()
    assert a.L//abs(q*hit.R)>=nxt
    print('chosen index',i,'rotated next',nxt)
    hit.certify()


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('--controls',action='store_true')
    cli.add_argument('--case',type=int,nargs=2,metavar=('B','U'))
    args=cli.parse_args()
    if args.controls:
        for k in range(5,13):
            blind(1<<k)
    if args.case:
        example(*args.case,strict=False)
    if not (args.controls or args.case):
        for B,u in [(32,-3),(8192,3788),(131072,69043)]:
            example(B,u,strict=B!=8192)

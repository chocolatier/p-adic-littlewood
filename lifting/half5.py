"""Divide-and-conquer continued fractions of positive rational numbers.

Every prefix predicted from high bits is checked on the full integers
by applying the inverse continuant matrix. No rounded input is trusted.
"""
from math import gcd
from random import Random


def advance(u, q):
    a,b,c,d=u
    return q*a+b,a,q*c+d,c


def compose(u, v):
    a,b,c,d=u
    e,f,g,h=v
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


I=(1,0,0,1)


def checked(a,b,qs,M,m):
    """Undo any excessive prediction. A>B>=0 certifies the digits."""
    p,q,r,s=M
    x,y=s*a-q*b,p*b-r*a
    if len(qs)%2:
        x,y=-x,-y
    while qs and (x<=y or y<0 or (y==0 and qs[-1]==1) or x.bit_length()<=m):
        t=qs.pop()
        x,y=t*x+y,x
        p,q,r,s=q,p-t*q,s,r-t*s
    assert x>=y>=0 and (x!=y or not qs) and x.bit_length()>m
    return x,y,(p,q,r,s)


def half(a,b):
    """Return exact digits up to the first remainder of at most m bits."""
    n=a.bit_length()
    m=(n+1)//2
    if b.bit_length()<=m:
        return a,b,[],I
    M=I
    qs=[]
    if n>320:
        _,_,qs,U=half(a>>m,b>>m)
        a,b,M=checked(a,b,qs,U,m)
        if b.bit_length()>m:
            t,r=divmod(a,b)
            qs.append(t)
            M=advance(M,t)
            a,b=b,r
        if b.bit_length()>m:
            j=2*m-a.bit_length()
            # Never recur at unchanged size, even for a large quotient.
            if 0<j<m:
                _,_,ts,U=half(a>>j,b>>j)
                a,b,U=checked(a,b,ts,U,m)
                M=compose(M,U)
                qs+=ts
    while b.bit_length()>m:
        t,r=divmod(a,b)
        qs.append(t)
        M=advance(M,t)
        a,b=b,r
    return a,b,qs,M


def digits_cf(a,b):
    assert a>=b>0
    while b and a.bit_length()>320:
        a,b,qs,_=half(a,b)
        yield from qs
        if b:
            q,r=divmod(a,b)
            yield q
            a,b=b,r
    while b:
        q,r=divmod(a,b)
        yield q
        a,b=b,r


def inverse(a,m):
    """Bézout coefficient using complete, exact continued fractions."""
    a%=m
    assert 0<a<m
    M=I
    neg=False
    x,y=m,a
    while y:
        if x.bit_length()>320:
            x,y,qs,U=half(x,y)
            M=compose(M,U)
            neg^=bool(len(qs)%2)
        if y:
            q,r=divmod(x,y)
            M=advance(M,q)
            neg=not neg
            x,y=y,r
    assert x==1
    t=(-M[1] if not neg else M[1])%m
    assert (a*t)%m==1
    return t


def controls():
    tests=0
    rng=Random(87968)
    for bits in (1,2,7,20,144,320,321,322,323,511,512,513,1096,2048,4096,8953):
        for _ in range(10):
            z=1<<bits
            a=rng.randrange(z,2*z)
            for b in (a,a-1,a//2,a//2+1,rng.randrange(1,a+1),
                      rng.randrange(1,(1<<(bits//2))+1),rng.randrange(1,min(z,30))):
                p,q,r,s=I
                order=0
                x,y=a,b
                for t in digits_cf(a,b):
                    assert t==x//y
                    x,y=y,x-t*y
                    p,q,r,s=advance((p,q,r,s),t)
                    order+=1
                assert y==0 and x==gcd(a,b)
                assert p*x==a and r*x==b and p*s-q*r==(-1)**order
                if x==1 and a>1 and a!=b:
                    assert inverse(b,a)==pow(b,-1,a)
                tests+=1
    print('Exact continued fractions and inverse checks passed on',tests,'pairs.')


if __name__=='__main__':
    controls()

"""Exact small-scale cross-checks of PARENT5, including capped depths."""
from collections import Counter
from functools import lru_cache
from math import gcd

from descent5 import inverse as reduced, smaller
from stream5 import euclid, prefix
from parent5 import val, converse


@lru_cache(maxsize=2)
def true_word(s,n):
    return prefix(s,n)


def convergents(a,b):
    p,q,w,v=0,1,1,0
    for digit in euclid(b,a):
        yield p,q,w,v,digit
        p,q,w,v=digit*p+w,digit*q+v,p,q


def check(B,counts):
    Y,F,E,_,_,_,V=smaller(B)
    D=F*E
    A=prefix(4*B,8*B)
    g=6*B
    J,L=reduced(B,2)
    U=25*J%L
    C0=(U+50*g)%L
    delta=gcd(C0,L)
    m=L//delta
    inv=pow(C0//delta,-1,m)
    # Rebuild each target directly rather than rotating it.
    targets={t:reduced(B,t) for t in range(2,B+1)}
    blocks={t:prefix(4*B-t,t) for t in targets}
    # WITNESS5 §4 at N=2B. The shifted numerator includes the preceding block.
    for t, block in blocks.items():
        assert (A+D*block+2) % 5**t == 0
    for u in range(-3,B):
        b,f=5**max(u,0),5**max(-u,0)
        C=C0*pow(5,-u,L)%L
        omega=inv*pow(5,u,m)%m
        assert gcd(C,L)==delta and (C//delta)*omega%m==1
        assert (b*C-f*(U+50*g))%L==0
        # For the short cases below there is no integer translation.
        assert 0<b*C-50*g*f<b*L
        if u>=2:
            j,l=targets[u]
            assert (b*C-50*g)*l==b*L*j
        counts['cuts']+=1
        for P,Q,_,_,_ in convergents(omega,m):
            e=omega*Q-m*P
            assert 0<Q*abs(e)<=m
            if Q%5:
                continue
            h=min(B-u,val(Q))
            t=u+h
            if t<2:
                continue
            q=abs(e)
            R=delta*Q*(1 if e>0 else -1)
            p,rest=divmod(C*q-R,L)
            assert not rest and q%5 and gcd(p,q)==1
            assert val(R)==val(Q)
            assert val(R)<B-u or t==B
            if t==B:
                counts['capped']+=1
            counts['reverse']+=1
            if (146**2*Y**4*f<=(delta*Q)**2*b<=146**2*Y**6*f):
                counts['middle']+=1
                test(A,B,D,Y,E,g,f,b,u,t,R,p,q,V,targets,blocks,counts,C,L)
        for typ,(a0,b0) in enumerate(((C,L),(b*C-50*g*f,b*L))):
            for p,q,w,v,digit in convergents(a0,b0):
                counts['nonfinal']+=1
                R=C*q-L*p
                if not R or R%5:
                    continue
                h=min(B-u,val(R))
                t=u+h
                if t<2:
                    continue
                assert q%5
                assert (p+q*(-C*pow(L,-1,5**h)))%5**h==0
                if t<B:
                    assert (p+q*(-C*pow(L,-1,5**(h+1))))%5**(h+1)!=0
                if not typ:
                    if not (25*Y**2*b<=f*(g*q)**2 and 25*(g*q)**2*f<=Y**4*b):
                        continue
                    if not (3*L<=25*q*abs(R) and 20*q*abs(R)<=9*L):
                        continue
                    check_real=test(A,B,D,Y,E,g,f,b,u,t,R,p,q,V,targets,blocks,counts,C,L)
                    assert check_real
                    counts['strong']+=1
                    continue
                error=a0*q-b0*p
                if 2*q*abs(error)>=b0 or q==1:
                    continue
                right=abs(a0*v-b0*w)-digit*abs(error)
                assert 0<=right<abs(error)
                Jt,Mt=targets[t]
                p1=(p+q*((-C*pow(L,-1,5**h))%5**h))//5**h
                z=Jt*q-Mt*p1
                assert 5**h*z*b0==error*Mt
                assert gcd(p1,q)==1
                v1=(-pow(p1,-1,q)*(1 if z>0 else -1))%q
                assert v1==v*5**h%q
                next_a=(Mt-v1*abs(z))//(q*abs(z))
                assert next_a==digit*5**h+v*5**h//q+right*5**h//abs(error)
                counts['quotient']+=1


def test(A,B,D,Y,E,g,f,b,u,t,R,p,q,V,targets,blocks,counts,C,L):
    h=t-u
    R1,rest=divmod(b*R,f)
    assert not rest
    r=g*q
    z,rest=divmod(R1-50*r,25)
    assert not rest
    j,l=targets[t]
    pt,rem=divmod(j*q-z,l)
    assert not rem and gcd(pt,q)==1
    # The final numerator must come from an integral lifted parent.
    assert (pt*5**h-p)%q==0
    d,rem=divmod(25*E*z+V*r,146)
    assert not rem and d%5 and (A*d-r)%D==0
    c,rem=divmod(d*(A+blocks[t]*D)-r,5**t*D)
    assert not rem and gcd(c,d)==1
    y=5**h*c-d*prefix(4*B-t,h)
    assert gcd(d,y)==1
    if t<B:
        assert val(2*d+r)==t
        assert (c+d*prefix(4*B-t-1,1))%5
    # A direct fresh prefix of the nonperiodic word.
    scale=5**(16*B+40)
    err=abs(d*true_word(4*B-u,16*B+40)-scale*y)
    lo=abs(d)*(err-abs(d))
    hi=abs(d)*(err+abs(d))
    assert hi<4*scale
    counts['real checks']+=1
    if (2<=h and t<B and 2*hi<scale and 25*Y**12*b<=d*d*f<=Y**14*b):
        converse(B,u,t,C,L,d,r)
        counts['converse']+=1
    return 10*lo>scale and 2*hi<scale


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    total=Counter()
    for B in (4,8,16,32,64,128):
        counts=Counter()
        check(B,counts)
        print('B',B,dict(sorted(counts.items())))
        total+=counts
    print('Total',dict(sorted(total.items())))

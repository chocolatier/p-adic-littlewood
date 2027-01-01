"""Finite consistency checks for SLOPE-AUDIT §§20–22. Python standard library only."""
from collections import Counter
from random import Random
from itertools import product

def val(n, p):
    assert n
    return 0 if n % p else 1+val(n//p, p)

def check(p, bits, rng, test_connectors=False):
    a=3
    bs=[a]
    ks=[a]
    for e in bits:
        bs.append(bs[-1]+1+e)
        ks.append(ks[-1]+bs[-1])
    precision=ks[-1]+6
    mod=p**precision
    def inv(n):
        return pow(n, -1, mod)
    def mul(A,B):
        x,y,z,t=A; u,v,w,r=B
        return ((x*u+y*w)%mod,(x*v+y*r)%mod,(z*u+t*w)%mod,(z*v+t*r)%mod)
    def power(A,n):
        B=(1,0,0,1)
        if n<0:
            x,y,z,t=A
            d=(x*t-y*z)%mod
            A=((d*t)%mod,(-d*y)%mod,(-d*z)%mod,(d*x)%mod)
            n=-n
        while n:
            if n%2:
                B=mul(B,A)
            A=mul(A,A)
            n//=2
        return B
    def act(q,A):
        x,y,z,t=A
        return ((y+t*q)*inv(x+z*q))%mod
    def eig(A,sign):
        x,y,z,t=A
        w=sign
        for _ in range(precision.bit_length()):
            w=(w-(y+(t-x)*w-z*w*w)*inv(t-x-2*z*w))%mod
        lam=(x+z*w)%mod
        assert act(w,A)==w and lam%p==sign%p
        return w,lam
    pairs=[((p**(a+1),1,1,0),(p**a,1,1,0))]
    for e in bits:
        V,U=pairs[-1]
        C=power(U,p**(e+2))
        pairs.append((C,mul(power(V,2*p**e),C)))
    tally=Counter()
    for sign in (1,-1):
        q=eig(pairs[-1][1],sign)[0]
        Rprev=None
        for i,(V,U) in enumerate(pairs):
            b,k=bs[i],ks[i]
            root,lam=eig(U,sign)
            root2=eig(U,-sign)[0]
            A=inv(eig(V,sign)[1]**2)
            B=inv(lam**2)
            X,Y=A-1,B-1
            assert val(X,p)==b+1 and val(Y,p)==b
            R=X//p**(b+1) * inv(Y//p**b) % mod
            assert (R-(1 if i%2==0 else inv(2)))%p==0
            if Rprev is not None:
                assert (R-inv(2*Rprev+p))%p**max(0,bs[i-1]-3)==0
                tally['ratio recurrences']+=1
            Rprev=R
            if k<=3*b or i+3>len(bits):
                continue
            m=p**(3*b)
            e=bits[i]
            l=p**e
            s=p**(e+2)
            lp=p**bits[i+1]
            v=act(root,V)
            tau=(v-root)*inv(root2-v)*inv(1+A)%mod
            assert val(tau,p)==k
            def norm(y):
                w=(y-root)*inv(root2-y)%mod
                assert w%p**k==0
                return w//p**k*inv(tau//p**k)%m
            Q=norm(q)
            assert (Q-l*(X-X*X*inv(2)+s*(inv(2)-lp)*X*Y))%m==0
            tally['second order roots']+=1
            for _ in range(4):
                z=rng.randrange(-s,s*(2*lp-1))
                sp=p**(bits[i+1]+2)
                u=rng.randrange(-sp,sp*(2*p**bits[i+2]-1))
                w=act(act(q,power(pairs[i+1][1],u)),power(U,z))
                C=z+s*(inv(2)-(-1 if u%2 else 1)*lp)
                pred=(-1 if z%2 else 1)*l*(X-X*X*inv(2)+C*X*Y)
                assert (norm(w)-pred)%m==0
                tally['arbitrary digit probes']+=1
    if test_connectors:
        q=eig(pairs[-1][1],1)[0]
        # Start with the row of the initial digit 1.
        r=1
        for i,e in enumerate(bits):
            V,U=pairs[i]
            T=mul(V,U)
            k=ks[i]
            L=ks[i+1]-k
            m=p**(k+L)
            assert (r-q)%p**k==0
            n=0
            for j in range(L):
                k1=p**(k+j+1)
                candidates=[n+u*p**j for u in range(p) if (act(r,power(T,n+u*p**j))-q)%k1==0]
                assert len(candidates)==1
                n=candidates[0]
            n+=p**L
            B=mul(V,power(U,1+2*p*p))
            assert (act(r,power(T,n))-q)%m==0
            if n<15000:
                for u in range(n):
                    r=act(r,B if u.bit_count()%2 else T)
                tally['connector letters']+=n
                tally['explicit connectors']+=1
            else:
                for _ in range(8):
                    w=(q+p**k*rng.randrange(p**L))%mod
                    assert (act(w,T)-act(w,B))%m==0
                r=act(r,power(T,n))
                tally['orbit checks']+=1
            assert (r-q)%m==0
    return tally

if __name__=='__main__':
    rng=Random(717)
    tally=Counter()
    for p in (3,5,7):
        for j in range(10):
            bits=tuple(rng.randrange(2) for _ in range(15))
            tally.update(check(p,bits,rng))
    for bits in product((0,1), repeat=3):
        tally.update(check(3,bits,rng,True))
    print(tally)

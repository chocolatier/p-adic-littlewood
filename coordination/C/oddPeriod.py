"""Finite checks of normalized cycles and kernel conjugation, §§26–32."""
from collections import Counter
from itertools import product

counts = Counter()
I = 1,0,0,1

def mm(A,B):
    a,b,c,d=A
    w,x,y,z=B
    return a*w+b*y, a*x+b*z, c*w+d*y, c*x+d*z

def det(A):
    return A[0]*A[3]-A[1]*A[2]

def tr(A):
    return A[0]+A[3]

def adj(A):
    return A[3],-A[1],-A[2],A[0]

def div(A,n):
    assert all(x%n==0 for x in A)
    return tuple(x//n for x in A)

def val(n,p):
    assert n
    return 1+val(n//p,p) if n%p==0 else 0

def md(A,n):
    return tuple(x%n for x in A)

def modpow(A,n,N):
    if n<0:
        A=md(tuple(x*pow(det(A),-1,N) for x in adj(A)),N)
        n=-n
    B=I
    while n:
        if n%2: B=md(mm(B,A),N)
        A=md(mm(A,A),N)
        n//=2
    return B

def basis(q,n):
    a,c,b,d=n,0,-(q%n),1
    while True:
        d1=a*a+c*c
        d2=b*b+d*d
        if d2<d1:
            a,b,c,d=b,-a,d,-c
            continue
        t=(2*(a*b+c*d)+d1)//(2*d1)
        if t==0: break
        b-=a*t
        d-=c*t
    A=a,b,c,d
    assert det(A)==n
    assert (a+q*c)%n==(b+q*d)%n==0
    return A

def check(p,bits):
    b=[3]
    k=[3]
    for e in bits:
        b.append(b[-1]+1+e)
        k.append(k[-1]+b[-1])
    N=p**(k[-1]+10)
    U=[(p**3,1,1,0)]
    V=(p**4,1,1,0)
    for e in bits:
        W=modpow(U[-1],p**(e+2),N)
        U.append(md(mm(modpow(V,2*p**e,N),W),N))
        V=W
    def eig(sign):
        a,b0,c,d=U[-1]
        q=sign
        for _ in range((k[-1]+10).bit_length()):
            q=(q-(b0+(d-a)*q-c*q*q)*pow(d-a-2*c*q,-1,N))%N
        assert (b0+(d-a)*q-c*q*q)%N==0
        return q
    def row(q,A):
        a,b0,c,d=A
        return ((b0+d*q)*pow(a+c*q,-1,N))%N
    for sign in (-1,1):
        q=eig(sign)
        for i in range(len(bits)-2):
            h=k[i+1]+b[i]
            n=p**h
            B=basis(q,n)
            G=div(mm(mm(adj(B),mm(U[i],U[i])),B),n)
            assert tr(G)%(p*p)==2 and md(G,p)!=I
            X=tuple((a-b0)%p**2 for a,b0 in zip(G,I))
            assert modpow(G,p,p**2)==tuple((a+p*c)%(p*p) for a,c in zip(I,X))
            counts['unipotent cycles']+=1
            rows=[]
            for m in range(2,p*p+2):
                r=row(q,modpow(U[i],-2*m,N))
                a,b0,c,d=B
                rows.append(div((a+r*c,b0+r*d),n))
            for m in range(len(rows)):
                for l in range(m):
                    assert val(det(rows[m]+rows[l]),p)==val(m-l,p)
                    counts['normalized wedges']+=1
            s=k[i+1]-1
            for loss in range(0,min(s,b[i]+1)):
                u=q+(p**(s-loss) if loss else 0)
                B=basis(u,p**s)
                X=None
                for v in range(i,len(bits)-1):
                    C=div(mm(mm(adj(B),U[v]),B),p**(s-loss))
                    if X is None: X=md(C,p)
                    assert X==md(C,p)
                    assert X[1] or X[2] or X[0]!=X[3]
                    W=div(mm(mm(adj(B),mm(U[v],U[v])),B),p**s)
                    assert min(val(a-y,p) for a,y in zip(W,I) if a!=y)==b[v]-loss
                    counts['conjugation depths']+=1
        if p>3 or bits[:2]!=(0,1): continue
        for ell in (0,1,4,7,13):
            j=next(i for i in range(len(bits)) if k[i+1]>ell)
            r=j+2
            u=q+p**ell if ell else 0
            assert max(val(u-eig(sign0),p) for sign0 in (sign,-sign))==ell
            seen=set()
            for choices in product(*(range(p**(1+e)) for e in bits[j:r])):
                A=I
                for t,x in enumerate(choices,j):
                    A=md(mm(A,modpow(U[t],2*x,N)),N)
                w=row(u,modpow(A,-1,N))
                assert (w-u)%p**(ell+b[j])==0
                seen.add(w%p**(ell+b[r]))
                counts['filled descendants']+=1
            assert len(seen)==p**(b[r]-b[j])

for p in (3,5,7):
    for bits in product((0,1),repeat=6): check(p,bits)
print(counts)

"""Checks for the transfer obstructions in DOUBLING5.md. Standard library only.

The first check is exact over Q[T]. The rank calculation uses a fixed
prime and is also checked by the full linear system at small depths.
"""
from fractions import Fraction as f
from math import gcd
from continuant5 import (add,sub,mul,rem,divrem,unit,subst,scale,mono,eval_at,
                         local,red,Z4)
from doubling5 import depth,layer_pair,cf_pair
from reverse5 import boundaries
from stream5 import matrix


def short_transfer():
    """Solve at U and E independently, and then combine the two solutions."""
    U=[int(i%4==0) for i in range(29)]
    E=add([1],mono(32))
    O=sub(mono(4),[1])
    C=D=[]
    for j,h in enumerate((4,2,1),1):
        Z=add([1],mono(4*h))
        subpoly=mono(h)
        def ratio(k):
            d,r,_,_,_=local(k)
            return scale(d,unit(subst(r,subpoly),Z))
        V,zero=divrem(U,Z)
        assert not zero
        idem=mul(V,unit(V,Z))
        C=add(C,rem(mul(idem,ratio(j)),U))
        D=add(D,rem(mul(idem,scale(2,ratio(j+1))),U))
    J=scale(f(1,193),add([-1022],scale(6049,mono(8)),
                         scale(1752,mono(16)),scale(-14919,mono(24))))
    assert not rem(sub(mul(J,subst(local(1)[1],mono(8))),[2*local(1)[0]]),E)
    S=rem(mul(C,unit(D,U)),U)
    K=unit(J,E)
    R=rem(scale(f(1,2),mul(O,sub(S,mul(K,C)))),E)
    W=add(S,mul(U,R))
    V=mul(U,K)
    A=mul(O,V)
    for P,Q in ((W,C),(A,[-2]),(V,U)):
        assert not rem(sub(mul(J,P),Q),E)
        assert not rem(sub(mul(D,P),C if P is W else []),U)
    assert [len(x)-1 for x in (K,W,V,A)]==[24,59,52,56]
    assert W[-1]==f(377914689285965905463067,461723933186308538686442354)
    assert K[-1]==-f(21739835,4630883122)
    print('degree 59 leading coefficient',W[-1],'mod 5',red(W[-1],5))
    print('degree 56 and 52 leading coefficient',K[-1])
    # Alternative obstruction via division by J.
    h=rem(rem(mul(O,sub(mul(J,S),C)),E),J)
    assert len(h)==24 and red(h[-1],5)==1
    print('second check, degree 23 leading coefficient',h[-1],'mod 5',red(h[-1],5))
    return U,E,C,W,V,A


def evaluate_transfer():
    polys=short_transfer()
    for b in range(5,12):
        B=1<<b
        T=5**(B//8)
        g=6*B
        c,L=layer_pair(b)
        cp,Lp=layer_pair(b+1)
        dp=gcd(cp,Lp)
        wp=pow(cp//dp,-1,Lp//dp)
        U,E,C,W,V,A=[eval_at(P,T) for P in polys]
        t=(f(c,g)-C)/U
        for a,beta in [(1,0),(0,1),(5,3),(-2,1)]:
            Q=a*L+beta*c
            Z=beta*(W+t*V)+f(146*a,g*g)*A
            res=(Q*wp-dp*Z)/(U*E)
            # No division modulo an auxiliary prime is assumed.
            assert res.denominator<10**65*g*g
    print('verified the two-residue identity numerically for b=5..11')


Pmat=([381323,-8030,161165],[-83731,671417,-12045],[1168,9946],[6049,0,14919])


def raw(n):
    x=[0,1] if n==1 else [0,0,1] if n==2 else [-1] if n==3 else [1]
    y=rem(mul(x,x),Z4)
    A=[-1,0,-5,2] if n==1 else scale(1<<(n-1),[0,0,-5,2])
    H=rem(add([146],mul(subst([123,11,37,5],y),A)),Z4)
    N=rem(scale(2,mul(x,A)),Z4)
    return H,N,y


def row(j):
    H,N,y=raw(j)
    H1,N1,_=raw(j+1)
    A,B,C,D=Pmat
    p=rem(sub(mul(N1,subst(A,y)),mul(H1,subst(C,y))),Z4)
    q=rem(sub(mul(N1,subst(B,y)),mul(H1,subst(D,y))),Z4)
    cols=[rem(mul(l,u),Z4) for l in (p,q) for u in (H,N)]
    return [[int(col[j]) if j<len(col) else 0 for col in cols]for j in range(4)]


I=[[int(i==j) for j in range(4)]for i in range(4)]
O4=[[0]*4 for _ in range(4)]

def mm(A,B,p):
    return [[sum(u*v for u,v in zip(r,c))%p for c in zip(*B)] for r in A]


def ad(A,B,p,s=1):
    return [[(u+s*v)%p for u,v in zip(r,c)] for r,c in zip(A,B)]


def op(C):
    """Multiply the four columns by z in Q[z]/(z^4+1)."""
    return [[-v for v in C[-1]]]+C[:-1]


def solve(C,p):
    """Return det(C), C^(-1) Z C over the prime field."""
    M=[a+b for a,b in zip(C,op(C))]
    d=1
    for j in range(4):
        i=next((i for i in range(j,4) if M[i][j]%p),None)
        if i is None:
            return 0,None
        if j!=i:
            M[j],M[i]=M[i],M[j]
            d=-d
        d=d*M[j][j]%p
        t=pow(M[j][j],-1,p)
        M[j]=[a*t%p for a in M[j]]
        for i in range(4):
            if i==j:
                continue
            t=M[i][j]
            M[i]=[(x-t*y)%p for x,y in zip(M[i],M[j])]
    L=[r[4:] for r in M]
    assert mm(C,L,p)==ad(op(C),O4,p)
    return d,L


def seq(p,n):
    """Evaluate the four-dimensional polynomial recursion at 1,-1 and i."""
    pos=neg=real=I
    imag=O4
    ds=[]
    for j in range(1,n+1):
        R=row(j)
        C=ad(mm(R,real,p),mm(op(op(R)),imag,p),p)
        d,L=solve(C,p)
        if d==0:
            break
        ds.append(d)
        A=mm(pos,L,p)
        # S_j(t)=S_(j-1)(t^2) (t I - L).
        real,imag=ad(O4,mm(neg,L,p),p,-1),neg
        neg=ad(O4,ad(pos,A,p),p,-1)
        pos=ad(pos,A,p,-1)
    return ds


def dense(j,p):
    """Independent rank by polynomial interpolation at all j factors."""
    r=(1<<j)-1
    A=[]
    for h in range(1,j+1):
        m=1<<(j-h)
        Z=4*m
        B=[[0]*(4*r) for _ in range(Z)]
        for k,cols in enumerate(row(h)):
            for i,a in enumerate(cols):
                for l in range(r):
                    d,u=divmod(k*m+l,Z)
                    B[u][r*i+l]=(-a if d%2 else a)%p
        A+=B
    n=len(A)
    assert n==4*r
    for j0 in range(n):
        a=next((s for s in range(j0,n) if A[s][j0]),None)
        if a is None:
            return False
        A[j0],A[a]=A[a],A[j0]
        q=pow(A[j0][j0],-1,p)
        for i in range(j0+1,n):
            if A[i][j0]:
                t=A[i][j0]*q%p
                A[i]=[(x-t*y)%p for x,y in zip(A[i],A[j0])]
    return True


def check_ranks():
    A,B,C,D=Pmat
    J=[-1022,6049,1752,-14919]
    for a,c in ((A,C),(B,D)):
        assert not rem(sub(scale(386,a),mul(J,c)),Z4)
    k=2404420635
    assert sub(mul(A,D),mul(B,C))==scale(k,Z4)
    print('top determinant coefficient',k,'valuation at 5',depth(k))
    assert (A[0]+3*B[0],C[0]+3*D[0])==(5*26026,5*3863)
    print('saturated constant matrix',26026,B[0],3863,D[0])
    M=row(1)
    print('first coefficient matrix mod 5',ad(M,O4,5))
    values=[]
    for i in range(4):
        d,_=solve(M,97)
        assert d
        values.append(d)
        T=op(M)
        M=[[r[0],s[1],r[2],s[3]] for r,s in zip(M,T)]
    print('first four rotations, determinants mod 97',values)
    ds=seq(97,80)
    assert len(ds)==80 and all(ds)
    print('successive rank determinants mod 97',*ds)
    for j in range(1,6):
        for p in (5,7,13,97):
            assert dense(j,p)==(len(seq(p,j))==j)
    print('direct polynomial systems checked at depths 1..5 mod 5,7,13,97')


def check_saturation():
    for b in range(5,13):
        B=1<<b
        cp,Lp,delta,r,K=cf_pair(b+1)
        m,_,w,_=K
        Y=5**B
        E=Y**4+1
        g=6*B
        a,u,c,v=[eval_at(t,Y) for t in Pmat]
        assert (a+3*u)%5==(c+3*v)%5==0
        a,c=(a+3*u)//5,(c+3*v)//5
        assert a*v-u*c==480884127*E
        for x,y in ((Lp,0),(cp,2*g)):
            assert 2*(v*x-u*y)%E==2*(a*y-c*x)%E==0
        j0,j1=boundaries(r,2*B,B,delta)
        probes=[j0,(j0+j1)//2,j1-1]
        # Include the largest middle valuation in each test.
        Q,Q0=1,0
        t,best=-1,None
        for j,digit in enumerate(r[:j1]):
            if j>=j0 and depth(Q)>t:
                t,best=depth(Q),j
            Q,Q0=(digit*Q+Q0)%5**20,Q
        for j in probes+[best]:
            Q,_,P,_=matrix(r,0,j)
            x,y=delta*Q,2*g*(w*Q-m*P)
            i,l=divmod(2*(v*x-u*y),E)
            h,r0=divmod(2*(a*y-c*x),E)
            assert l==r0==0 and a*i+u*h==2*480884127*x
            assert c*i+v*h==2*480884127*y
            assert (2*480884127*delta*Q-26026*i+83731*h)%5**(B-1)==0
            if Q%5==0:
                assert h%5!=0
        print('b',b,'doubled peak',t,'at',best,'passes saturated row')


def hp_det(n,p):
    """Hermite-Pade coefficient determinant after removing the initial identity."""
    size=3*n
    c=[0]*size
    for j in range(size.bit_length()):
        w=1<<j
        for h in range(1,(size-1)//w+1):
            c[w*h]=(c[w*h]+4**j*(50,125,-8,-20,-50,-125,8,20)[(h-1)%8])%p
    sq=[sum(c[j]*c[i-j] for j in range(i+1))%p for i in range(size)]
    rows=[[s[i-j] if i>=j else 0 for s in (c,sq) for j in range(n)] for i in range(n,size)]
    d=1
    for i in range(2*n):
        h=next((h for h in range(i,2*n) if rows[h][i]),None)
        if h is None:
            return 0
        if i!=h:
            d=-d
            rows[i],rows[h]=rows[h],rows[i]
        d=d*rows[i][i]%p
        u=pow(rows[i][i],-1,p)
        for h in range(i+1,2*n):
            q=rows[h][i]*u%p
            rows[h]=[(v-q*w)%p for v,w in zip(rows[h],rows[i])]
    return d%p


if __name__=='__main__':
    assert hp_det(64,5)==3
    print('Hermite-Pade coefficient determinant for n=64 mod 5 is 3')
    evaluate_transfer()
    check_ranks()
    check_saturation()

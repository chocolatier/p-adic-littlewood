"""Rank checks for all pairs of positions in the two middle windows.

The unknowns are coefficients of four polynomials, one per entry of the
matrix. The two equations on the new factor are kept separate. All ranks
are over the finite field of 1009 elements. See RELAY5.md.
"""
from math import gcd
from relay5 import raw
from continuant5 import rem,mul,scale,Z4,integral,eval_at
from doubling5 import layer_pair,digits_cf
from reverse5 import boundaries
from stream5 import matrix


def data(r):
    """Rows and substitutions z=T^l, in descending order of l."""
    H,A,_=raw(1)
    H,A=integral(H),integral(A)
    out=[(1<<r,[A,[],scale(-1,H),[]]),(1<<r,[[],A,[],scale(-1,H)])]
    for j in range(1,r+1):
        G,M,_=raw(j+1)
        row=[integral(rem(mul(x,z),Z4)) for x in (M,scale(-1,G)) for z in (H,A)]
        out.append((1<<(r-j),row))
        H,A=G,M
    return out


def block(L,degrees,p,shift=0,next_shift=0):
    """Expand row conditions modulo T^(4*l)+1, all coefficients low to high.

    The input shift acts on column two at old factors. The next shift
    acts on the first output row at all factors.
    """
    T=[]
    for index,(l,cols) in enumerate(L):
        out=[[0]*sum(degrees) for _ in range(4*l)]
        offset=0
        for col,(n,poly) in enumerate(zip(degrees,cols)):
            rot=shift if index>=2 and col%2 else 0
            if col<2:
                rot+=next_shift
            for j,y in enumerate(poly):
                for a in range(n):
                    q,t=divmod(l*j+a+rot,4*l)
                    out[t][offset+a]=(-y if q%2 else y)%p
            offset+=n
        T.extend(out)
    return T


def rank(T,p):
    r=0
    for j in range(len(T[0])):
        k=next((k for k in range(r,len(T)) if T[k][j]),None)
        if k is None:
            continue
        T[k],T[r]=T[r],T[k]
        q=pow(T[r][j],-1,p)
        for i in range(r+1,len(T)):
            if T[i][j]:
                g=T[i][j]*q%p
                T[i][j:]=[(x-g*y)%p for x,y in zip(T[i][j:],T[r][j:])]
        r+=1
    return r


def boxes(r,wide=False):
    n=1<<r
    if wide==2:
        return [(i,j) for i in range(9*n//2+1) for j in range(n//2,5*n+1)
                if -n<=j-i<=2*n and 2*n-1<=i+j<=8*n+1]
    if wide:
        return [(i,j) for i in range(n//2,4*n+1) for j in range(n,9*n//2+1)
                if -n<=j-i<=2*n and 3*n-1<=i+j<=7*n+1]
    return [(i,j) for i in range(3*n//4,15*n//4+1) for j in range(5*n//4,17*n//4+1)
            if -n//2<=j-i<=3*n//2 and 3*n-1<=i+j<=7*n+1]


def samples(r,g,p=1009,shift=0,wide=False,next_shift=0):
    L=data(r)
    n=1<<r
    bad=[]
    for i,j in boxes(r,wide):
        d=[max(0,x+g+1) for x in (i,j,4*n-j,4*n-i)]
        assert min(d)>=0
        T=block(L,d,p,shift,next_shift)
        assert len(T)==12*n-4 and len(T[0])==sum(d)
        v=rank(T,p)
        if v!=sum(d):
            bad.append((i,j,sum(d)-v))
    return bad


def basis(b,u):
    """Two physical columns at the midpoint of the index interval."""
    B=1<<b
    c,L=layer_pair(b)
    c=c*pow(5,B//2-u,L)%L
    d=gcd(c,L)
    m=L//d
    w=pow(c//d,-1,m)
    word=list(digits_cf(m,w))
    lo,hi=boundaries(word,B,u,d)
    assert lo<hi
    q,r,p,t=matrix(word,0,(lo+hi)//2)
    g=6*B
    Z=(d*q,d*r,g*(w*q-m*p),g*(w*r-m*t))
    assert abs(det(Z))==146*(5**(4*B)-1)
    return Z


def det(M):
    a,b,c,d=M
    return a*d-b*c


def product(M,N):
    a,b,c,d=M
    e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h


def replay(b,u,v,r):
    B=1<<b
    n=1<<r
    L=data(r)
    x=basis(b,u)
    y=basis(b+1,v)
    mat=product(y,(x[3],-x[1],-x[2],x[0]))
    div=gcd(det(x),*mat)
    q=det(x)//div
    M=tuple(z//div for z in mat)
    assert q%5 and product(M,x)==tuple(z*q for z in y)
    unit=B//n
    i,t=divmod(u-B//2+unit//2,unit)
    j,w=divmod(v-B+unit//2,unit)
    t-=unit//2
    w-=unit//2
    h=[z*5**((max(t,0) if l%2 else max(-t,0))+
              (max(w,0) if l<2 else max(-w,0))) for l,z in enumerate(M)]
    T=5**unit
    for index,(l,cols) in enumerate(L):
        z=T**l
        m=(z**4+1)//2
        score=0
        for a,poly in enumerate(cols):
            shift=(i if index>=2 and a%2 else 0)+(j if a<2 else 0)
            score+=eval_at(poly,z,m)*pow(T,shift,m)*h[a]
        assert score%m==0
    return abs(q)


def audit():
    p=1009
    assert all(p%j for j in range(2,32))
    for b in range(5,10):
        B=1<<b
        pairs=[(B//2,B),(0,0),(B,2*B),(B//8,11*B//8),
               (B//3,2*B//3),(B-1,1)]
        dens=[replay(b,u,v,2) for u,v in pairs]
        assert dens[0]==replay(b,B//2,B,3)
        print('b',b,'common denominators in bits, six exact cut pairs',
              *[d.bit_length() for d in dens],flush=True)
    assert len(boxes(2,2))==175
    assert len(boxes(2,1))==123
    assert len(boxes(2,0))==85
    assert len(boxes(3,0))==297
    assert not samples(2,1,p)
    print('fixed shifts, 85 full column ranks at r=2, g=1',flush=True)
    assert not samples(3,5,p)
    print('fixed shifts, 297 full column ranks at r=3, g=5',flush=True)
    for u in range(-2,3):
        # The 123 one-variable pairs of rounded sizes are a subset.
        assert set(boxes(2,1))<=set(boxes(2,2))
        for v in range(-4,5):
            assert not samples(2,1,p,u,2,v)
        print('r=2, g=1, first rotation',u,'all 9 second rotations x 175 boxes passed',flush=True)


if __name__=='__main__':
    audit()

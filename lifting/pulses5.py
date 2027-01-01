"""Exhaust all outputs on <=3 positions, with exact integer multiplier fixed."""
from collections import Counter, defaultdict
from itertools import combinations, product
from math import gcd
from fractions import Fraction
from witness5 import S, L, M, BASE, rref, carries, digits, witness, word, value, block, coarse, cert25

def nulls(w,kind,mod):
    matrix=[]
    for j in range(M):
        row = w[j+1:j+1+L]
        if kind=="raw":
            row = [x-5*y for x,y in zip(row,w[j:j+L])]
        matrix.append(row+[int(i==j) for i in range(M)])
    det,mat=rref(matrix,L,mod)
    assert det%5!=0
    T=[row[L:] for row in mat]
    return T[L:],T[:L]

def matvec(rows,y,m):
    return tuple(sum(x*z for x,z in zip(row,y))%m for row in rows)

def sub(x,y):
    return tuple((a-b)%5 for a,b in zip(x,y))

def scale(x,c):
    return tuple(a*c%5 for a in x)

def new_digits(columns,target,allow):
    # Introduce at most three nonzero positions in a base-5 digit plane.
    if allow==0:
        if not any(target):yield ()
        return
    if not any(target):yield ()
    lookup=defaultdict(list)
    for j,v in enumerate(columns):
        for a in (1,2,3,4):
            lookup[scale(v,a)].append((j,a))
    for t in lookup.get(target,()):
        yield (t,)
    if allow<2:return
    for x,choices in lookup.items():
        for i,j in product(choices,lookup.get(sub(target,x),())):
            if i[0]<j[0]:yield i,j
    if allow<3:return
    data=[[(scale(v,a),(j,a)) for a in (1,2,3,4)] for j,v in enumerate(columns)]
    for A,D in combinations(data,2):
        for x,i in A:
            t=sub(target,x)
            for y,j in D:
                for k in lookup.get(sub(t,y),()):
                    if j[0]<k[0]:yield i,j,k

def update(columns,syndrome,prev,m):
    # prev is a sparse vector already valid modulo m=5^k
    t=tuple(a-sum(v*columns[j][i] for j,v in prev) for i,a in enumerate(syndrome))
    assert not any(v%m for v in t)
    target=tuple(v//m%5 for v in t)
    active={i for i,_ in prev}
    for digits0 in product(range(5),repeat=len(prev)):
        goal=target
        entries=[]
        for (j,v),delta in zip(prev,digits0):
            goal=sub(goal,scale(columns[j],delta))
            entries.append((j,v+delta*m))
        for extra in new_digits(columns,goal,3-len(prev)):
            if not active.intersection(i for i,_ in extra):
                yield tuple(sorted(entries+[(i,v*m) for i,v in extra]))

def show(z):
    return tuple((i+1,v) for i,v in z)

def all_three(w,q,c,kind):
    precision=625
    P,T=nulls(w,kind,precision)
    columns=list(zip(*P))
    raw,C=carries(w,q,c)
    y=raw if kind=="raw" else C[1:]
    s=matvec(P,y,precision)
    survivors=[()]
    out={}
    for m in [1,5,25,125]:
        survivors=[z for z0 in survivors for z in update(columns,s,z0,m)]
        assert len(set(survivors))==len(survivors)
        for z in survivors:
            assert all((sum(v*columns[j][i] for j,v in z)-a)%(5*m)==0 for i,a in enumerate(s))
        print(kind,m*5,dict(Counter(map(len,survivors))),flush=True)
        if len(survivors)<10:
            for z in survivors:print(' ',show(z))
        else:
            print('  up to two', [show(z) for z in survivors if len(z)<=2][:12])
        out[m*5]=[show(z) for z in survivors]
    return out,P

def template(B=32):
    out=[0]*(6*B+1)
    for j,v in enumerate([-6,-2,-9,0,6,2,9]):out[j*B]=v
    return out


def projected_checks(w):
    """At any dyadic dilation a non-grid output costs >=2 positions."""
    G=coarse(w)
    for n in [L,L+1]:
        mat=[row[:n]+[int(i==j)-int(i==j+4) for i in range(M)]
             for j,row in enumerate(G)]
        det,P=rref(mat,n)
        assert det
        T=[row[n:] for row in P[n:]]
        loc=[j+1 for j,v in enumerate(zip(*T)) if not any(v)]
        assert loc==([] if n==L else [135])
    h=cert25(w)
    assert h[0]==2
    print('Projected single positions off grid: none. On grid: 135. No mod-25 singleton.')
    # Later rows suffice to force a large carry independently of C_0.
    # rref() specializes to powers of 5, so use direct elimination at 7.
    def det7(rows):
        a=[[x%7 for x in row] for row in rows]
        assert len(a)==L and all(len(row)==L for row in a)
        d=1
        for i in range(L):
            j=next(j for j in range(i,L) if a[j][i])
            if i!=j:
                a[i],a[j]=a[j],a[i]
                d=-d
            d=d*a[i][i]%7
            unit=pow(a[i][i],-1,7)
            for j in range(i+1,L):
                f=a[j][i]*unit%7
                if f:
                    a[j][i:]=[(y-f*x)%7 for x,y in zip(a[i][i:],a[j][i:])]
        return d
    assert det7([row[:L] for row in G[6:]])==6
    assert det7([w[j-1:j-1+L] for j in range(9,M+1) if j not in (103,135)])==4
    print('Late 192-row determinants modulo 7: 6, 4')


def valuation(a):
    assert a
    k=0
    while a%5==0:
        k+=1
        a//=5
    return k


def v5(x):
    return valuation(x.numerator)-valuation(x.denominator)


def staircase(j):
    if j<7:return j
    if j<103:return j-5
    if j<135:return j-102
    return j-135


def size(k):
    return min(6,k-1)+min(96,max(0,k-2))+min(32,k-1)+min(68,k)


def representative(q,target,m):
    """Add (T-5)R with R balanced modulo m."""
    R=[0]*(L+1)
    for j in range(L,0,-1):
        R[j-1]=(target[j]-q[j]+5*R[j]+m//2)%m-m//2
    return [x+y-5*z for x,y,z in zip(q,[0]+R,R)]


def maxabs(x):
    return max(map(abs,x))


def exact(w,d,c,q,raw,carry,T):
    b=32
    P=template(b)
    D=value(P[::-1])
    assert D>d and gcd(d,D)==1
    lam=Fraction(d,D)
    # The integer template produces exactly three specified raw outputs.
    F,unused=carries(w,P,0)
    assert [(j+1,x) for j,x in enumerate(F) if x]==[(7,25),(103,5),(135,-37)]
    virtual=[lam*r for r in P]
    U,C=carries(w,virtual,c)
    assert value(virtual[::-1])==d
    assert maxabs(C)<1
    assert all(v5(y)==staircase(j) for j,y in enumerate(C))
    assert [len(raw[m]) for m in (5,25,125,625)]==[537,43,5,1]
    assert [len(carry[m]) for m in (5,25,125,625)]==[537,0,0,0]
    assert raw[625]==[((7,175),(103,35),(135,616))]
    assert [r for r in raw[25] if len(r)==2]==[((103,10),(135,16))]
    assert min(map(len,raw[125]))==3
    # Check uniqueness of the three amplitudes by an invertible minor.
    columns=list(zip(*T))
    a,b,c1=(columns[i] for i in (6,102,134))
    assert all(any((x*e+y*f+z*g)%5 for x,y,z in zip(a,b,c1))
               for e,f,g in product(range(5),repeat=3) if e or f or g)
    print('Exact rational carries, gcd, all valuations and support rank verified.')
    # Construct actual integer representatives at several precisions.
    table=[]
    for k in [1,2,3,4,5,6,7,8,16,32,64,96,97,98,128,192,256]:
        m=5**k
        v=d*pow(D,-1,m)%m
        target=[v*p%m for p in P]
        x=representative(q,target,m)
        assert all((i-j)%m==0 for i,j in zip(x,target))
        assert value(x[::-1])==d
        R,Q=carries(w,x,c)
        assert all((D*r-d*f)%m==0 for r,f in zip(R,F))
        assert all((y*u.denominator-u.numerator)%m==0 for y,u in zip(Q,C))
        assert sum(y%m!=0 for y in Q[1:])==size(k)
        assert 5*maxabs(x)>=m and maxabs(x)<=3*m+1
        assert 6*maxabs(Q)>=m
        if k<=4:
            assert tuple((i+1,v%m) for i,v in enumerate(R) if v%m) in raw[m]
        if k==2:
            assert [(i,v%m) for i,v in enumerate(Q) if v%m]==[
                (0,3),(1,15),(103,15),(135,9),(136,20)]
        if k<=7:table.append((x,R,Q))
        print(f'k={k:3} raw-support={sum(z%m!=0 for z in R)} '
              f'carry-support={size(k):3} max|C|/5^k={maxabs(Q)/m:.4f}')
    return table


def block_link(d,c):
    for k in range(0,11):
        B=1<<k
        Z=5**B
        K=-Z**3+3*Z**2-2
        P=9*Z**2+2*Z+6
        F,E=Z**4-1,Z**4+1
        A=block(4*B,8*B)
        Dstar=F*P
        assert (P*K-5*Z+37)%E==0 and A%E==K%E
        Astar,rem=divmod(P*A-5*Z+37,E)
        assert not rem
        assert (Astar+Dstar*block(3*B,B)-25)%Z==0
        if B==32:
            c0=5**7*c-block(121,7)*d
            r=A*d-E*F*c0
            rstar=Dstar*c0-d*Astar
            assert E*rstar==d*(5*Z-37)-P*r
            assert valuation(rstar)==2 and valuation(rstar+25*d)==7
            assert valuation(rstar//25+d)==5
            print(f'r*={rstar}, v5(r*)=2, v5(r*/25+d)=5')
    print('Cofactor and last-block identities checked at B=1,2,...,1024 dyadic.')


def save_table(w,table):
    import csv
    with (BASE/'pulses5.csv').open('w',encoding='utf-8',newline='') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(['j','a(121+j)']+[f'{name}_k{k}' for k in range(1,len(table)+1)
                     for name in ['q','U','C']])
        for j in range(len(w)+1):
            row=[j,w[j-1] if j else '']
            for q,U,C in table:
                row.extend([q[j] if j<=L else '',U[j-1] if 0<j<=M else '',
                            C[j] if j<=M else ''])
            out.writerow(row)


def main():
    import argparse
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data',action='store_true')
    args=p.parse_args()
    d,c=witness()
    w=word(S,L+M)
    q=digits(d)
    raw,T=all_three(w,q,c,'raw')
    carry,_=all_three(w,q,c,'carry')
    projected_checks(w)
    table=exact(w,d,c,q,raw,carry,T)
    block_link(d,c)
    if args.data:save_table(w,table)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    main()

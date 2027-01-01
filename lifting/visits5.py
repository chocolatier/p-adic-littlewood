"""Projective visits inside the fixed half-shift middle window.

Each block is measured with a fresh identity as entering matrix.
A full block hits every target for every invertible entering matrix.
"""
from argparse import ArgumentParser
from array import array
from doubling5 import layer_pair,digits_cf
from continuant5 import full
from reverse5 import boundaries


def projective(a,b,m):
    """The two disjoint charts of P^1(Z/m) for m=5^k."""
    if a%5:
        return (b*pow(a,-1,m))%m
    assert b%5
    return m+(a*pow(b,-1,m)%m)//5


def directions(digits,k):
    m=5**k
    x,u,y,v=1,0,0,1
    yield 0
    for a in digits:
        x,u,y,v=(x*a+u)%m,x,(y*a+v)%m,y
        yield projective(x,y,m)


def stats(codes,K,k):
    """Count directions, shortest full subinterval and maximal disjoint packing."""
    size=6*5**(k-1)
    freq=[0]*size
    have=left=0
    best=None
    next_start=blocks=0
    small=5**k
    m=5**K
    A=array('I')
    for right,c in enumerate(codes):
        z=c%small if c<m else small+(c-m)%(small//5)
        A.append(z)
        if not freq[z]:
            have+=1
        freq[z]+=1
        if have==size:
            while freq[A[left]]>1:
                freq[A[left]]-=1
                left+=1
            if left>=next_start:
                blocks+=1
                next_start=right+1
            cand=right-left+1,left,right
            if best is None or cand<best:
                best=cand
    return have,best,blocks


def visit(b):
    B=1<<b
    c,L=layer_pair(b)
    if b>=9:
        d,_=full(b,1)
    else:
        from math import gcd
        d=gcd(c,L)
    a=list(digits_cf(L,c))
    a.reverse()
    if len(a)%2==0:
        a[:1]=[1,a[0]-1]
    if a[-1]==1:
        a[-2:]=[a[-2]+1]
    lo,hi=boundaries(a,B,B//2,d)
    # Columns indexed lo,...,hi-1. The first entering matrix is discarded.
    middle=a[lo:hi-1]
    K=1
    while 6*5**(K-1)<=hi-lo:
        K+=1
    codes=array('I',directions(middle,K))
    assert len(codes)==hi-lo
    best=None
    blocks=0
    k=1
    while True:
        count,temp,n=stats(codes,K,k)
        if temp is None:
            break
        best,blocks=temp,n
        k+=1
    size,left,right=best
    assert size==right-left+1
    assert len(set(directions(middle[left:right],k-1)))==6*5**(k-2)
    print(b,lo,hi-1,k-1,size,lo+left,lo+right,blocks,count,6*5**(k-1),flush=True)


def universal():
    assert all(len(set(directions(([1,2]*(3*5**(k-1)))[:-1],k)))==6*5**(k-1)
               for k in range(1,8))



def apply(A,t,m):
    """Projective action in the two charts used by projective()."""
    a,b,c,d=A
    x,y=(1,t) if t<m else (5*(t-m),1)
    return projective(a*x+b*y,c*x+d*y,m)


def orbit_sizes(matrices,k):
    m=5**k
    todo=set(range(6*m//5))
    sizes=[]
    while todo:
        seen={todo.pop()}
        stack=list(seen)
        while stack:
            x=stack.pop()
            for g in matrices:
                y=apply(g,x,m)
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        sizes.append(len(seen))
        todo.difference_update(seen)
    return sorted(sizes)


def return_example():
    from doubling5 import cf_pair
    from stream5 import matrix
    _,_,d,a,_=cf_pair(9)
    lo,hi=boundaries(a,512,256,d)
    word=[1,2,1,2,1]
    assert set(directions(word,1))==set(range(6))
    indices=[u for u in range(lo,hi-len(word)) if a[u:u+len(word)]==word]
    assert indices==[1294,1479,1753]
    M=[tuple(t%25 for t in matrix(a,x,y)) for x,y in zip(indices,indices[1:])]
    assert M==[(7,14,5,17),(10,19,1,12)]
    assert orbit_sizes(M,2)==[30]
    fixed=[[s for s in range(6) if apply(g,s,5)==s] for g in M]
    assert fixed==[[0],[4]]
    all_states=set(range(150))
    missing=all_states-set(directions(a[lo:hi-1],3))
    suffix=all_states-set(list(directions(a[::-1],3))[len(a)-hi:len(a)-lo])
    assert missing=={65} and suffix=={4}
    print('B=512, word',word,'after indices',*indices)
    print('two return matrices mod 25',M,'fixed lines mod 5',fixed)
    print('orbit sizes mod 25',orbit_sizes(M,2),'and mod 125',orbit_sizes(M,3))
    print('missing at 125, with local entry',missing,'and in reversed suffix chart',suffix)


def checks():
    from stream5 import matrix
    universal()
    assert matrix([1,2],0,2)==(3,1,2,1)
    for k in range(1,8):
        r=3*5**(k-1)
        assert orbit_sizes([(3,1,2,1)],k)==[r,r]
    print('all directions from (1,2) repeated 3*5^(k-1) times through k=7')
    # A long word whose denominators are all units.
    assert all(s<5 for s in directions([1,2]+[1]*1000+[2]*1000,1))
    return_example()


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--first',type=int,default=5)
    p.add_argument('--last',type=int,default=13)
    p.add_argument('--checks',action='store_true',help='check the return example and stop')
    a=p.parse_args()
    if a.checks:
        checks()
        raise SystemExit
    if a.first<5 or a.first>a.last:
        p.error('use 5 <= first <= last')
    universal()
    print('b lo hi fullDepth minWidth first last disjoint nextCount nextTotal')
    for b in range(a.first,a.last+1):
        visit(b)

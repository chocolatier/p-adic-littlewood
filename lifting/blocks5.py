"""Universal projective coverage for two families of continued-fraction blocks.

All finite checks used in the standard-word and Thue-Morse examples in
VISITS5.md. The 25 classes include 0, interpreted as a positive multiple
of 25 when a positive continued-fraction digit is needed.
"""
from itertools import combinations,combinations_with_replacement
from visits5 import directions

I=(1,0,0,1)


def times(U,V,p):
    a,b,c,d=U
    e,f,g,h=V
    return tuple(z%p for z in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h))


def tm_orbit(a,b):
    A,B=(a,1,1,0),(b,1,1,0)
    seen={}
    states=[]
    while (A,B) not in seen:
        seen[A,B]=len(states)
        states.append((A,B))
        A,B=times(A,B,5),times(B,A,5)
    return states,seen[A,B]


def group_order(matrices):
    seen={I}
    todo=[I]
    while todo:
        v=todo.pop()
        for U in matrices:
            w=times(v,U,5)
            if w not in seen:
                seen.add(w)
                todo.append(w)
    return len(seen)


def pair_at(a,b,n,m):
    A,B=(a,1,1,0),(b,1,1,0)
    for _ in range(n):
        A,B=times(A,B,m),times(B,A,m)
    return A,B


def tiles(a,b,n):
    u,v=[a],[b]
    for _ in range(n):
        u,v=u+v,v+u
    return u,v


def trace_depth(a,b):
    t1=a*b+2
    t2=(a*b+1)**2+a*a+b*b+1
    t3=t1*t1*(t2-2)+2
    n=t2*t3
    assert n
    h=0
    while n%5==0:
        n//=5
        h+=1
    return h


def mixed(a,b):
    h=trace_depth(a,b)
    assert h>=2
    A,B=pair_at(a,b,5,25)
    assert A==B==I
    U,V=tiles(a,b,5)
    S=set(directions(U+V,2))
    A,B=pair_at(a,b,5,125)
    assert A==B
    if h>2:
        assert A==I
    else:
        x,y,z,t=A
        assert (((x-t)**2+4*y*z)//625)%5 in (2,3)
    if len(S)<30:
        return 'hole25'
    if h>2:
        return 'hole125'
    return 'full'


def classification():
    exceptional=[]
    for a,b in combinations(range(5),2):
        states,pre=tm_orbit(a,b)
        if a*b==0 or (a+b)%5==0:
            orders=[group_order(s) for s in states[1:]]
            assert set(orders)=={120}
            print('digits',a,b,'preperiod',pre,'period',len(states)-pre,
                  'group orders starting at level 1',*orders)
        elif a*b%5==3:
            assert pair_at(a,b,3,5)==(I,I)
            U,V=tiles(a,b,3)
            missed=set(range(6))-set(directions(U+V,1))
            assert len(missed)==1
            print('digits',a,b,'miss mod 5',sorted(missed))
        else:
            assert a*b%5==2
            exceptional.append((a,b))
    accepted=[]
    for aa,bb in exceptional:
        pairs=[(a,b) for a in range(aa,25,5) for b in range(bb,25,5)]
        result={p:mixed(*p) for p in pairs}
        for case in ('full','hole125','hole25'):
            chosen=[p for p in pairs if result[p]==case]
            print('base',aa,bb,case,len(chosen),chosen if case!='hole25' else '')
            if case=='full':
                accepted.extend(chosen)
    assert set(accepted)=={(6,7),(11,2),(21,7),(21,22),
                           (3,4),(18,4),(18,19),(23,14)}
    # A separate direct test that does not use the trace calculation.
    count=0
    for a,b in combinations_with_replacement(range(25),2):
        ok=(a%5!=b%5 and (a*b%5==0 or (a+b)%5==0
                           or (a,b) in accepted or (b,a) in accepted))
        u,v=tiles(a,b,8)
        if not ok:
            assert len(set(directions(u+v,3)))<150
        else:
            count+=1
    assert count==158
    print('universal unordered pairs mod 25 including the diagonal',count,'of',325)
    u,v=tiles(1,2,5)
    print('1,2 missing at level 2',sorted(set(range(30))-set(directions(u+v,2))))


def examples():
    for k in range(1,6):
        u,v=[1],[2]
        for i in range(2,27):
            u,v=v,v+u
            if len(set(directions(v,k)))==6*5**(k-1):
                print('standard 1,2 depth',k,'first index',i,'length',len(v))
                break
        else:
            raise AssertionError(k)
    for a,b in ((3,4),(5,2),(1,4)):
        for k in range(1,5):
            for i in range(1,20):
                u,v=tiles(a,b,i)
                if all(len(set(directions(word,k)))==6*5**(k-1) for word in (u,v)):
                    print('Thue-Morse',a,b,'depth',k,'first joint level',i)
                    break
            else:
                raise AssertionError((a,b,k))


if __name__=='__main__':
    classification()
    examples()

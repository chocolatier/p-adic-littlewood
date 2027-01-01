"""Sanity checks by integral matrices for formulas (59)–(61)."""
from itertools import product
from collections import Counter
from random import Random


I = (1, 0, 0, 1)
G = (0, -1, 1, -1)
T = (0, 1, 1, 0)


def mul(*args):
    a,b,c,d = I
    for u,v,w,x in args:
        a,b,c,d = a*u+b*w,a*v+b*x,c*u+d*w,c*v+d*x
    return a,b,c,d


def powg(k):
    return mul(*([G]*(k%3)))


def adj(X):
    a,b,c,d = X
    return d,-b,-c,a


def val(x):
    return (x & -x).bit_length()-1 if x else 9999


def det_coords(X):
    a,b,c,d = X
    return a+b-c-d,-c,b


def dep(X):
    return min(map(val,det_coords(X)))


def bracket(X,n):
    assert dep(X)>=n
    return tuple(((u>>n)*X[0])%4 for u in det_coords(X))


def main():
    counts=Counter()
    rng=Random(39)
    for b,h in product((-1,0,1),range(2,9)):
        J=mul(powg(2+b),T,powg(-2))
        for k in range(h+2,2*h+3):
            for _ in range(50):
                # An odd scalar normalization is immaterial here.
                V=tuple(x+(y<<h)+(rng.randrange(-8,9)<<k) for x,y in zip(I,J))
                R=mul(V,G)
                K=[mul(powg(-i),*([R]*i)) for i in range(4)]
                S=mul(adj(K[1]),T,K[1+b])
                C=[mul(T,K[i],S,adj(K[i+b])) for i in (1,2)]
                n=min(dep(K[3]),dep(C[1]))
                assert h+2<=n<=2*h+1
                E=bracket(mul(C[1],adj(C[0])),n)
                assert E==bracket(mul(powg(-2-b),J,V,J,adj(V),powg(2+b)),n)
                assert all(E[j]==E[(-b-j)%3] for j in range(3))
                u=bracket(K[3],n)
                assert len(set(u))==1
                chi=(2*u[0]+sum(E))%4
                assert val(chi)==min(9999,2*h+1-n) if n>=2*h else chi==0
                shift=det_coords(V)[(-1-b)%3]
                assert val(shift)>=n-1 and E[b%3]==(-(shift>>(n-1)))%4
                for i in range(3):
                    step=mul(K[i+1],adj(K[i]))
                    assert (det_coords(step)[(1-b-i)%3]-shift)%(1<<(n+1))==0
                counts[min(2*h+1-n,2)]+=1
    print('matrix cases by truncated valuation of chi',dict(sorted(counts.items())))


if __name__=='__main__':
    main()

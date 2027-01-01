"""Exhaustive finite test for the smallest branching residue graph.

Only the abstract graph of projective classes and digit transitions is
tested. A real continuation with d(K)>0 is not inferred from success.
"""
from itertools import product
import argparse


def mul(x, y):
    a,b,c,d = x
    e,f,g,h = y
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def determinant(m):
    return m[0]*m[3]-m[1]*m[2]


def fixes(m, u, v, mod):
    a,b,c,d=m
    return ((a*u+c*v)*v - (b*u+d*v)*u) % mod == 0


def run(uv, word, p, mod):
    u,v = uv
    states = []
    for digit in word:
        states.append((u,v))
        u,v = (digit*u+v)%mod,u
        if u%p:
            u,v = 1,v*pow(u,-1,mod)%mod
        else:
            u,v = u*pow(v,-1,mod)%mod,1
    if (u,v) != uv:
        raise ValueError("loop did not return")
    return states


def enumerate_ears(p, cap, max_vertices, valuation_cap=None):
    # Sorted by total length, so the first hit has the minimum size.
    best = {}
    words = [[((), (1,0,0,1))]]
    for length in range(1,max_vertices+1):
        words.append([(w+(d,),mul(m,(d,1,1,0))) for w,m in words[-1]
                      for d in range(1,cap+1)])
    for total in range(2,max_vertices+2):
        for i in range(1,total):
            for j in range(1,total-i+1):
                for (a,x),(b,y) in product(words[i],words[j]):
                    # Exchange the two paths so that a starts smaller.
                    if a[0]>=b[0] or a[-1]==b[-1]:
                        continue
                    for c,z in words[total-i-j]:
                        f,g=mul(x,z),mul(y,z)
                        d=determinant([s-t for s,t in zip(mul(f,g),mul(g,f))])
                        if not d:
                            raise ValueError("zero determinant at a branch")
                        mod,k = 1,0
                        roots = [(1,0),(0,1)]
                        while d%(mod*p)==0 and roots:
                            k += 1
                            children=[]
                            for u,v in roots:
                                for t in range(1 if k==1 and u==0 else p):
                                    pair=(u,v+t*mod) if u%p else (u+t*mod,v)
                                    if all(fixes(m,*pair,p*mod) for m in (f,g)):
                                        children.append(pair)
                            roots=children
                            mod*=p
                            if k in best:
                                continue
                            for r in roots:
                                vertices=set(run(r,a+c,p,mod)+run(r,b+c,p,mod))
                                if valuation_cap is not None and k>valuation_cap:
                                    bound=p**(valuation_cap+1)
                                    if any(w%bound==0 for u,v in vertices
                                           for w in (u,v,u+v,u-v)):
                                        continue
                                if len(vertices)==total-1:
                                    best[k]=(total-1,r,a,b,c)
                                    break
    return best


if __name__ == "__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("p",type=int)
    parser.add_argument("cap",type=int)
    parser.add_argument("max_vertices",type=int)
    parser.add_argument("--valuation-cap",type=int)
    args=parser.parse_args()
    if args.p<2 or any(args.p%i==0 for i in range(2,args.p)):
        parser.error("expected a prime")
    for k,witness in sorted(enumerate_ears(**vars(args)).items()):
        print(k,*witness)

"""Sign correction on two counters in DIRECTION-SEARCH."""
from cube import phase_data,reach
from itertools import product,combinations
from collections import Counter

phase,group=phase_data((1,3))
Q=range(4)
TR=range(3)
ZERO=(0,0,0)
SECOND={
    -1:(ZERO,(-1,1,0),(0,1,-1)),
     0:(ZERO,(1,0,-1),(1,-1,0)),
     1:(ZERO,(0,-1,1),(-1,0,1)),
}
SPECIAL=((ZERO,(1,0,-1),(0,1,-1)),
         (ZERO,(0,-1,1),(1,-1,0)),
         ((-2,1,1),(-1,1,0),(-1,0,1)))


def correction(d,i,j):
    return SPECIAL[i][j] if d==2 else SECOND[d][j]

class Model:
    def __init__(self,b,d,a,t,c):
        self.params=(b,d,a,t,c)
        self.points=list(product(TR,TR,Q))
        self.edges={}
        self.back={x:[] for x in self.points}
        self.table={}
        self.domain={}
        for x in self.points:
            i,j,z=x
            R=((i+1)%3,(j+(d!=2))%3,(z+t+a*(i==2))%4)
            edges=[] if d==2 and i and not j else [(0,R)]
            if i and (j or d==2):
                S=((i+b)%3,(j+(1 if d==2 else d))%3,(-z+c+a*(i==2 and b==1))%4)
                edges.append((1,S))
            self.edges[x]=edges
            for _,y in edges:self.back[y].append(x)
            info={}
            for l in TR:
                p=(1-b-l)%3
                k=l,i==(p+2)%3,correction(d,i,j)[l]
                value=(z-a*(p==2 and i==0))%4
                info[k]=value
                self.domain.setdefault(k,[]).append((x,value))
            self.table[x]=info
        self.found=set()
        self.seen=set()
    def solve(self,A):
        if A in self.seen:return
        self.seen.add(A)
        rest=set(A)
        while rest:
            x=next(iter(rest))
            fwd=reach(x,lambda u:(v for _,v in self.edges[u] if v in rest))
            scc=reach(x,lambda u:(v for v in self.back[u] if v in fwd))
            rest-=scc
            graph={p:[(l,q) for l,q in self.edges[p] if q in scc] for p in scc}
            if not any(len(row)==2 for row in graph.values()):continue
            if any(len({p[0] for p in scc for l,q in graph[p] if l==letter})<3-letter
                   for letter in (0,1)):continue
            def lift(p):
                u,g=p
                return ((v,phase[g][l]) for l,v in graph[u])
            if len(reach((x,0),lift))<6*len(scc):continue
            for k,data in self.domain.items():
                hit={v for u,v in data if u in scc}
                if len(hit)<=2:continue
                for L in combinations(hit,2):
                    self.solve(frozenset(scc-{u for u,v in data if v not in L}))
                break
            else:
                self.found.add(frozenset(scc))
    def tops(self):
        self.solve(frozenset(self.points))
        return [s for s in self.found if not any(s<t for t in self.found)]

def main():
    stats=Counter()
    for b,d in product((-1,0,1),(-1,0,1,2)):
        if b==d or (d==2 and b!=1):continue
        for a,t,c in product((0,1,2),Q,(0,1)):
            if a!=1 and t!=1:continue
            model=Model(b,d,a,t,c)
            for s in model.tops():
                degree=sum(all(v in s for _,v in model.edges[x]) and len(model.edges[x])==2 for x in s)
                stats[(a,t,c,len(s),degree)]+=1
                print(model.params,len(s),degree, *(''.join(map(str,x)) for x in sorted(s)))
    for k,n in stats.items():print(k,n)
if __name__=='__main__':main()

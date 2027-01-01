"""SCC tests for several prescribed positions after a long low stretch.

Each input is a graph dump from compact/packed.cpp. The last compressed
word in a level-l graph is at exponent l, so the initial low run has
length l+1. The new levels have unbounded integer digits until capped.
"""
from argparse import ArgumentParser
from pathlib import Path
from compact.recover import read_graph, check

KERNEL = (1,1,2,2,3)
IMAGE = (2,3,1,3,3)
D,A,F,S,W = range(5)


def read(path):
    c,level,adj,_ = read_graph(path)
    tags = [int(line.split()[1]) for line in path.read_text().splitlines()[1:]]
    graph = {v:(tags[v], [(w,tuple(int(x,36) for x in z),0) for w,z in row])
             for v,row in enumerate(adj)}
    return c,level+1,graph


def transitions(state, word, cap):
    out = []
    for j,a in enumerate(word):
        if state==D or state==A:
            g = 2*a+state
            if j+1 == len(word):
                if not cap or g<=cap:
                    yield F, (*out,g)
                if not cap or g+1<=cap:
                    yield S, (*out,g+1)
                return
            one = word[j+1]==1
            out.append(g+one)
            state = S if one else F
        elif state==F:
            if a==1:
                return
            out.append(a//2)
            if a%2:
                out.append(1)
            state = W if a%2 else D
        elif state==S:
            if a!=1:
                return
            state=W
        elif a==1:
            state=A
        elif a==2:
            out.append(2)
        else:
            out.extend((1,(a-1)//2))
            if not a%2:
                out.append(1)
            state = D if a%2 else W
        if cap and out and max(out[-3:])>cap:
            return
    yield state,tuple(out)


def core(g,need=0):
    seen = set()
    order = []
    pred = {v:[] for v in g}
    for v,(_,row) in g.items():
        for w,_,_ in row:
            pred[w].append(v)
    for v in g:
        stack = [v]
        while stack:
            w = stack.pop()
            if w<0:
                order.append(~w)
            elif w not in seen:
                seen.add(w)
                stack.append(~w)
                stack.extend(u for u,_,_ in g[w][1])
    check(len(order)==len(g))
    result = {}
    while order:
        v = order.pop()
        if v not in seen:
            continue
        todo = [v]
        group = set()
        while todo:
            w = todo.pop()
            if w in seen:
                group.add(w)
                seen.remove(w)
                todo.extend(pred[w])
        mask = 0
        edges = 0
        for w in group:
            for u,_,m in g[w][1]:
                if u in group:
                    edges += 1
                    mask |= m
        if edges>len(group) and mask&need == need:
            for w in group:
                result[w] = (g[w][0], [e for e in g[w][1] if e[0] in group])
    return result


def lift(g,cap,mark=0,threshold=0,need=0):
    h = {}
    for v,(tag,row) in g.items():
        for a in range(5):
            if KERNEL[a]==tag:
                continue
            arcs = []
            for u,w,mask in row:
                for b,z in transitions(a,w,cap):
                    if KERNEL[b]!=g[u][0]:
                        hit = mark and any(d>threshold for d in z)
                        arcs.append((5*u+b, z, mask|(mark if hit else 0)))
            h[5*v+a] = IMAGE[a],arcs
    return core(h,need)


def size(g):
    return len(g),sum(len(a) for _,a in g.values())


def test(path,depth,tail,limit):
    c,L,g = read(path)
    check(g)
    for j in range(depth):
        if size(g)[1]>limit:
            raise ValueError('budget reached')
        h = lift(g,c)
        print(c,L,j,1,*size(h),sep=',',flush=True)
        for r in range(2,tail+1):
            if not h:
                break
            h = lift(h,c)
            print(c,L,j,r,*size(h),sep=',',flush=True)
        if j+1<depth:
            g = lift(g,0)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('graphs',nargs='+',type=Path)
    parser.add_argument('--depth',type=int,default=5,help='positions tested after the run')
    parser.add_argument('--tail',type=int,default=1,help='maximum length of second low run')
    parser.add_argument('--limit',type=int,default=50000,help='limit on uncapped graph arcs')
    args = parser.parse_args()
    print('cap,left,free,right,vertices,edges')
    for path in args.graphs:
        test(path,args.depth,args.tail,args.limit)

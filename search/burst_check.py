"""Check graphs from bursts.cpp, with separate exact lower witnesses.

The --collect mode reads the small threshold subgraphs from the C++ run.
Ordinary verification needs only the committed JSON and CSV files. The
optional --python N reconstructs the first N steps independently.
"""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from itertools import combinations
from pathlib import Path
import json

import bursts
from compact.recover import (M, I, read_graph, check, det, mul, shortest,
                             search, word)

STATES = 'DAFSW'


def dual(m):
    """Twice the inverse, including its sign."""
    a,b,c,d = m
    t = det(m)//2
    check(abs(t)==1)
    return d*t,-b*t,-c*t,a*t


def move(pair, states, cap=0, matrices=True):
    for s in states:
        k = STATES.index(s)
        out = []
        for w in pair:
            opts = [v for j,v in bursts.transitions(k,w,cap) if k==j and v]
            check(len(opts)==1, "expected one closed walk")
            v, = opts
            if matrices:
                check(mul(M[s],word(w))==mul(word(v),M[s]),"word identity")
            out.append(v)
        pair = tuple(out)
    return pair


def verify(o, matrices=True):
    c, left, reach, target = o["cap"],o["left"],o["offset"],o["threshold"]
    slow, fast = o['low'],o['far']
    check(len(slow)+1==left and len(fast)==reach>=1)
    check(c>=1 and target>=1)
    pair = tuple(tuple(int(x,36) for x in o[k]) for k in ('a','b'))
    a,b = pair
    check(a and b and a+b!=b+a and 1<=min(a+b)<=max(a+b)<=c)
    near = move(pair,slow,c,matrices)
    far = move(pair,fast,0,matrices)
    check(max(map(max,far))==target)
    for u,v in (near,far):
        check(u+v!=v+u)
    # Starting at the opposite end of the low run, use the inverse of
    # each first transport in reverse order, then the indicated forward
    # steps. The same integral identities hold for twice each inverse.
    chain = [dual(M[s]) for s in reversed(slow)] + [M[s] for s in fast]
    product = I
    for n,m in enumerate(chain,1):
        product = mul(m,product)
        check(abs(det(product))==1<<n and any(t&1 for t in product))
    return len(a)+len(b)


def read_sub(path, edges, k):
    header, *lines = path.read_text(encoding='ascii').splitlines()
    bound,n,m = map(int,header.split())
    check(n==len(lines))
    codes, origins = {}, {}
    adj, pred = defaultdict(list),defaultdict(list)
    for line in lines:
        x,base,z,*data = map(int,line.split())
        check(x not in codes and z>=0 and len(data)%2==0 and len(data)>0)
        states = ''
        for _ in range(k):
            z,t = divmod(z,5)
            states = STATES[t]+states
        check(z==0)
        codes[x]=states
        origins[x]=base
    count = 0
    for line in lines:
        x,base,z,*data = map(int,line.split())
        for y,i in zip(data[::2],data[1::2]):
            u,v,w = edges[i]
            check(u==base and v==origins[y])
            adj[x].append((y,w))
            pred[y].append((x,w))
            count+=1
    check(count==m)
    return bound,codes,adj,pred


def trials(codes,adj,pred):
    for x,row in adj.items():
        if len(row)<2:
            continue
        back = shortest(x,pred)
        parts = []
        for y,label in row:
            path = [label]
            while y!=x:
                y,label = back[y]
                path.append(label)
            parts.append(''.join(path))
        for a,b in combinations(sorted(parts,key=len),2):
            if a+b!=b+a:
                yield a,b,codes[x]


def collect(graph, subdir, k):
    c,level,rows,_ = read_graph(graph)
    edges = [(i,j,w) for i,row in enumerate(rows) for j,w in row]
    bound,codes,adj,pred = read_sub(subdir/f'T{c}-{k}.sub',edges,k)
    for a,b,fast in sorted(set(trials(codes,adj,pred)),key=lambda t:(len(t[0])+len(t[1]),t)):
        slow = search(a,b,c,level,dual(M[fast[0]]))
        if slow is None:
            continue
        rec = dict(cap=c,left=level+1,offset=k,threshold=bound,
                   a=a,b=b,low=slow,far=fast)
        verify(rec,False)
        return rec
    raise ValueError(f"no lift pair for {c}/{k}")


def cut(g,c):
    return bursts.core({v:(t,[edge for edge in row if max(edge[1],default=0)<=c])
                        for v,(t,row) in g.items()})


def run(graph, table, cert, subdir=None, depth=0):
    c,length,g = bursts.read(graph)
    with table.open(encoding='ascii') as f:
        rows = [{key:int(value) for key,value in row.items()} for row in DictReader(f)]
    check(rows)
    if subdir is None:
        proofs = json.loads(cert.read_text(encoding='ascii'))
        check(len(proofs)==len(rows))
    else:
        proofs = []
    for k,r in enumerate(rows,1):
        n = r['threshold']
        check((c,length,k)==(r["cap"],r["left"],r["offset"]))
        if k<=depth:
            g = bursts.lift(g,0)
            check(bursts.size(g)==(r["vertices"],r["edges"]))
            check(not cut(g,n-1) and bursts.size(cut(g,n))==(r["at_v"],r["at_e"]))
        if subdir is not None:
            proofs.append(collect(graph,subdir,k))
        e = proofs[k-1]
        check(all(r[t]==e[t] for t in ('cap','left','offset','threshold')))
        total = verify(e)
        print(f"PASS cap {c} run {length} offset {k}, minimum {n}, {total} digits",flush=True)
    if subdir is not None:
        cert.write_text(json.dumps(proofs,indent=2)+'\n',encoding="ascii")


if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('caps',nargs='*',type=int,default=[12,14,15,16])
    parser.add_argument('--folder',type=Path,default=Path("results/bursts"))
    parser.add_argument('--collect',type=Path,metavar='SUBGRAPH_DIR')
    parser.add_argument('--python',type=int,default=0,metavar='DEPTH')
    args=parser.parse_args()
    for cap in args.caps:
        base=args.folder
        path={15:Path('results/compact/scc15.42.graph'),
              16:Path('results/compact/full16.42.graph')}.get(cap,base/f'start{cap}.40.graph')
        run(path,base/f'T{cap}.csv',base/f'witness{cap}.json',args.collect,args.python)

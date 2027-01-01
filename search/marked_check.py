"""Validate gap coverage from the marked SCC runs and the two forced hits.

This checks the structure of the logs and reruns the final marked steps
in Python. Reproducing the large earlier graphs needs branch.cpp and
compact/packed.cpp as documented in FREQUENCY.md.
"""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path
from bursts import check, core, lift, read, size


def forced(graph):
    c, left, g = read(graph)
    check(g and core(g))
    # H: a hit, L: a low. Given the initial low run, rule out
    # H L and H H L. One bit per required hit, preserved by each lift.
    for m in (1, 2):
        need = (1 << m) - 1
        g = lift(g, 0, 1 << (m - 1), c, need)
        if not g:
            break
        check(not lift(g, c, need=need),f"possible low at offset {m+1}")
    print(f"cap {c}: {left} lows then one hit force two more hits")
    return c,left


def marked(path,graph):
    c,forced_start=forced(graph)
    table={}
    with path.open(encoding="ascii") as f:
        for r in DictReader(f):
            check(int(r['cap'])==c)
            key=(int(r['left']),int(r['right']))
            v,e=int(r['vertices']),int(r['edges'])
            check(key not in table and ((e>v>0) or (e==v==0)))
            table[key]=v>0
    lengths=[i for i,j in table if j==-1]
    gmax=max(lengths)-1
    check(gmax==41 and not table[gmax+1,-1])
    start=min(i for i,j in table if j==0)
    possible=set()
    for i in range(1,gmax+1):
        check(table[i,-1])
        if i<start:
            possible.update((i,j) for j in range(1,i+1))
            continue
        for j in range(i+1):
            check((i,j) in table)
            if not table[i,j]:
                break
            if j:
                possible.add((i,j))
    bound=max(i+j for i,j in possible)
    check(bound>=forced_start-1)
    # Pair excess is at most gmax-bound. Each large individual gap
    # has two adjacent pairs, paid for by its own following 00 pair.
    check(2*(gmax-bound)<=bound)
    print(f"checked {path.name}: positive neighbor sum <= {bound}, "
          f"hit density >= 2/{bound+2}")


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("caps",nargs="*",type=int,default=[12,13,14])
    parser.add_argument("--root",type=Path,default=Path("results/bursts"))
    args=parser.parse_args()
    for c in args.caps:
        a=30 if c==12 else 38
        marked(args.root/f"M{c}.csv",args.root/f"start{c}.{a}.graph")

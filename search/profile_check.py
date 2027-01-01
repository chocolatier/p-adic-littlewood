"""Audit the profile table and independently check the small lower witnesses.
Only --collect requires raw per-cap graph output from --gaps or --fold-gaps.
The audit checks logged coverage, not SCC-finding, for the upper bounds.
"""
import argparse
import csv
import json
from pathlib import Path
import loops

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT/'results'
HEADER = ['cap','left','right','vertices','edges']


def read(t):
    with t.open() as f:
        r = csv.DictReader(f)
        loops.insist(r.fieldnames == HEADER)
        return [tuple(int(line[k]) for k in HEADER) for line in r]


def audit(rows, c, *, verbose=True):
    table = {(l,r):(v,e) for cap,l,r,v,e in rows if cap==c}
    loops.insist(len(table)==sum(row[0]==c for row in rows))
    n = max(l for l,r in table)-1
    start = min(l for l,r in table if r==0)
    loops.insist(1 <= start <= n)
    loops.insist(table[n+1,-1] == (0,0))
    expected = {(n+1,-1)}
    for l in range(1,n+1):
        expected.add((l,-1))
        v, e = table[l,-1]
        loops.insist(v>0 and e>0)
        if l>=start:
            for r in range(l+1):
                expected.add((l,r))
                v, e = table[l,r]
                if (v,e)==(0,0):
                    break
                loops.insist(v>0 and e>0)
    loops.insist(set(table)==expected)
    # The folded graph need not be trimmed again after contraction.
    # Count every nonempty case as possibly surviving, even if e <= v.
    # For tied lengths prefer a split with branching evidence for extraction.
    b, _, neg_l, r = max((l+r,e>v,-l,r) for (l,r),(v,e) in table.items() if v>0 and r>=0)
    l = -neg_l
    loops.insist(b>=max(n,2*(start-1)))
    # For any exceptional position in a block of b+2 positions,
    # the longer side is too long or the graph has already died.
    for i in range(b+2):
        x, y = max(i,b+1-i),min(i,b+1-i)
        if x<=n:
            loops.insist(any(table[x,j]==(0,0) for j in range(y+1)))
    if verbose:
        print(f'C={c}, shortest one-hit length {n+1}, two-hit length {b+2}, split {l}+1+{r}')
    return l,r


def write_log(path, rows):
    with path.open('w',newline='',encoding='ascii') as f:
        out=csv.writer(f,lineterminator='\n')
        out.writerow(HEADER)
        out.writerows(rows)


def compare(rows, other):
    caps = sorted(set(row[0] for row in other))
    loops.insist(caps and caps == list(range(2,max(caps)+1)))
    rust = {r[:3]:r[3:] for r in rows if r[0] in caps}
    cpp = {r[:3]:r[3:] for r in other}
    # Check the two logs independently even where contraction leaves
    # transient states. Such states may delay a death, never advance one.
    for c in caps:
        loops.insist(audit(other,c,verbose=False)==audit(rows,c,verbose=False))
    loops.insist(cpp.keys() <= rust.keys())
    differences = {k for k in cpp if bool(cpp[k][0]) != bool(rust[k][0])}
    delayed = {k for k in differences if cpp[k] == (0,0) and rust[k][0] > 0}
    loops.insist(differences == delayed)
    loops.insist(all(any((c,l,i) in delayed for i in range(r))
                     for c,l,r in rust.keys()-cpp.keys()))
    # Pin the known difference so a new discrepancy requires fresh review.
    expected = {(14,38,3)} if 14 in caps else set()
    loops.insist({k for k in delayed if k[0] <= 14} == expected)
    if expected:
        loops.insist(rust[14,38,3] == (2,2) and rust[14,38,4] == (0,0))
    print(f'Agreed on {len(cpp)-len(delayed)}/{len(cpp)} common emptiness tests. '
          f'Same sharp one- and two-hit windows through cap {max(caps)}.')
    for k in sorted(delayed):
        print(f'  {k}: folded Rust {rust[k]}, C++ {cpp[k]}')


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--collect',type=int,help='collect raw outputs through this cap')
    parser.add_argument('--collect-audit',type=int,help='collect independent C++ outputs through this cap')
    parser.add_argument('--work',type=Path,default=ROOT/'.work')
    parser.add_argument('--results',type=Path,default=OUT)
    args=parser.parse_args()
    log=args.results/'profiles.csv'
    js=args.results/'profile-witnesses.json'
    check=args.results/'profile-audit.csv'
    if args.collect:
        rows=[]
        previous=[]
        for c in range(2,args.collect+1):
            rows.extend(read(args.work/f'gap{c}.csv'))
    else:
        rows=read(log)
        previous=json.loads(js.read_text())
    data=[]
    caps=sorted(set(r[0] for r in rows))
    loops.insist(caps and caps==list(range(2,max(caps)+1)))
    if not args.collect:
        loops.insist(caps==[record['C'] for record in previous])
    for c in caps:
        l,r=audit(rows,c)
        if args.collect:
            if r:
                record=loops.extract(args.work/f'proof{c}-{l}-{r}.txt',free=l)
            else:
                # No constraint on the final exponent. A one-hit witness
                # for the preceding l positions needs no extra matrix.
                base=json.loads((OUT/'loops.json').read_text())
                record=next(row for row in base if row['C']<=c and row['N']==l)
                record.update(C=c,free=l)
        else:
            record=next(row for row in previous if row['C']==c)
        loops.insist(record['free']==l and record['C']==c and record['N']==l+r+int(r>0))
        loops.verify(record)
        data.append(record)
    if args.collect:
        write_log(log,rows)
        js.write_text(json.dumps(data,indent=2)+'\n',encoding='ascii')
    if args.collect_audit:
        other=[]
        for c in range(2,args.collect_audit+1):
            other.extend(read(args.work/f'double{c}.csv'))
        compare(rows,other)
        write_log(check,other)
    elif check.exists():
        compare(rows,read(check))

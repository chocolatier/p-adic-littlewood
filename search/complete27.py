"""Targeted checks on the lower parts of the existing E=27 gaps.

The original journal is read-only in this tool. A separate writer works
on disjoint starting ranges, and each result is checked by the same Lean
native evaluator before it becomes a journal row. Gaps are measured on the
union of the actual intervals. The merge is a separate step after both
workers have stopped.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from time import monotonic

from fork_grid import Proofs
from grid import ROOT, DEN, HALF, gaps, require
from native_grid import dump, parse_row, identifier

base = ROOT / "results" / "grid27.jsonl"
extra = ROOT / ".work" / "grid27-fill.jsonl"
cache = ROOT / ".work" / "fork27-fill"
main_cache = ROOT / ".work" / "fork27"
snapshot_size = 2093


def read(path):
    if not path.exists():
        return []
    data = path.read_bytes()
    valid = data[:data.rfind(b"\n")+1]
    return [parse_row(x, 27) for x in valid.splitlines()]


def check_rows(rows):
    require(len({identifier(r) for r in rows}) == len(rows), "duplicate batch")
    require(all(0 <= r["lo"] < r["hi"] <= HALF and r["E"] == 27
                for r in rows), "invalid row")


def ranges(rows, snapshot):
    old = list(gaps(snapshot))
    current = list(gaps(rows))
    groups = [[] for _ in old]
    for a, b in current:
        hits = [i for i,(c,d) in enumerate(old) if c <= a < b <= d]
        require(len(hits) == 1, "range not in baseline")
        groups[hits[0]].append((a,b))
    return old, current, groups


def report(rows, snapshot, details=False):
    old, missing, groups = ranges(rows,snapshot)
    length = sum(b-a for a,b in missing)
    left = [j+1 for j,g in enumerate(groups) if g]
    print(f"rows={len(rows)} steps={sum(r['steps'] for r in rows):,} "
          f"gaps={len(missing)} originals={len(left)}/{len(old)} "
          f"length={length/sum(b-a for a,b in old):.8%} "
          f"closed={[j+1 for j,g in enumerate(groups) if not g]}",flush=True)
    if details:
        for j,g in enumerate(groups):
            if g:
                a,b=old[j]
                print(f"{j+1:2d} {len(g):3d} {sum(y-x for x,y in g)/(b-a):8.4%} "
                      f"{min(x for x,y in g)/DEN:.10f}-{max(y for x,y in g)/DEN:.10f}")


def run(args, snapshot):
    main = read(base)
    new = read(extra)
    if extra.exists():
        require(extra.read_bytes().endswith(b"\n") or not extra.stat().st_size,
                "incomplete auxiliary record")
    check_rows(main+new)
    prover = Proofs(27, cache)
    # A single upper boundary inside each large baseline gap. The normal
    # descending sweep stays above this point for the initial passes.
    cut = {i: a+(b-a)*37//100 for i,(a,b) in enumerate(gaps(snapshot),1)
           if i not in (17,23,24)}
    pending={}
    added=steps=0
    start=monotonic()
    with extra.open("a",encoding="ascii",newline="\n") as log, ThreadPoolExecutor(args.jobs) as pool:
        while True:
            main=read(base)
            require(main[:len(snapshot)]==snapshot,"baseline changed")
            rows=main+new
            _,missing,groups=ranges(rows,snapshot)
            tasks=[]
            ours={row['lo'] for row in new}
            for i,pieces in enumerate(groups,1):
                if i not in cut or i in pending.values():
                    continue
                for a,b in pieces:
                    h=min(b,cut[i])
                    if a < h and (h < b or b in ours):
                        # Never chase a range whose upper end is being
                        # served by a concurrent writer.
                        tasks.append((h-a,i,a,h))
            for _,i,a,h in sorted(tasks, reverse=True):
                if len(pending)>=args.jobs or added+len(pending)>=args.batches:
                    break
                if i not in pending.values():
                    pending[pool.submit(prover.make,h,a,args.batch)] = i
            if not pending:
                break
            ready,_=wait(pending,return_when=FIRST_COMPLETED)
            for job in ready:
                i=pending.pop(job)
                row=job.result()
                require(row["hi"]<=cut[i] and row["hi"]>list(gaps(snapshot))[i-1][0],
                        "not the target")
                require(prover.present(row),"proof record missing")
                new.append(row)
                log.write(dump(row)+"\n")
                log.flush()
                steps+=row["steps"]
                added+=1
                if added<=5 or added%10==0:
                    print(f"aux={len(new)} added={added} target={i} "
                          f"rate={steps/max(monotonic()-start,.01):,.0f}/s",flush=True)
                    report(read(base)+new,snapshot)
    report(read(base)+new,snapshot,True)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--status",action="store_true")
    p.add_argument("--jobs",type=int,default=8)
    p.add_argument("--batches",type=int,default=480)
    p.add_argument("--batch",type=int,default=6_000_000)
    opt=p.parse_args()
    require(1<=opt.jobs<=16 and opt.batches>0 and opt.batch>0,"arguments")
    primary=read(base)
    snap=primary[:snapshot_size]
    require(len(snap)==snapshot_size and len(list(gaps(snap)))==24, "expected baseline")
    if opt.status:
        report(primary,snap)
        aux=read(extra)
        check_rows(primary+aux)
        report(primary+aux,snap,True)
    else:
        run(opt,snap)

"""Independent interval accounting and selected exact arithmetic checks for E=27.

The endpoint sweep runs in increasing order at the common denominator
2^128. It is independent of the descending proof assembly. Every selected
witness is regenerated, checked against its fingerprint and replayed using
Python integers, including signed centers and memo references for trees.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
import json
import re

import check_fork
import check_tree
from finish27 import all_rows, base, read, snapshot_size, is_tree, regenerate, ROOT
from native_grid import identifier,dump

DEN=1<<128
TOP=1<<127
BASE_SHA="4d613aa5f2fb53c85e368d381b9506535e5a12d7624f9b671a3e68801f3712fb"


def require(test,message):
    if not test:
        raise ValueError(message)


def endpoints(rows):
    # Process starts before ends at equal endpoints. A singleton boundary
    # between consecutive closed intervals cannot open a gap.
    events=Counter()
    events[0]=events[TOP]=0
    seen=set()
    for r in rows:
        require(r["E"]==27 and all(type(r[k]) is int for k in ("hi","lo","steps","bytes")),
                "invalid integer fields")
        l,h=r["lo"],r["hi"]
        require(0<=l<h<=TOP and 0<r["steps"]<=r["bytes"],"invalid range")
        require(re.fullmatch("[0-9a-f]{64}",r["sha256"]),"bad SHA-256 data")
        require(r["kind"]=="bridge" or r["kind"]==("tree" if is_tree(r) else "grid"),
                "bad witness kind")
        if is_tree(r):
            require(2<=r["depth"]<=40 and 2<=r["budget"]<=4096 and
                    r.get("rounding") in (None,"mesh") and
                    ("gain" not in r or (r.get("rounding")=="mesh" and
                     type(r["gain"]) is int and 0<r["gain"]<=16)),"bad tree parameters")
        key=identifier(r)
        require(key not in seen,"duplicate row")
        seen.add(key)
        events[l]+=1
        events[h]-=1
    depth=previous=0
    missing=[]
    covered=0
    for x,delta in sorted(events.items()):
        if previous<x:
            if depth:
                covered+=x-previous
            else:
                missing.append((previous,x))
        depth+=delta
        require(depth>=0,"inconsistent event order")
        previous=x
    require(depth==0 and covered+sum(b-a for a,b in missing)==TOP,"inconsistent cover")
    return missing


def original_ranges(rows,baseline):
    digest=sha256("".join(dump(r)+"\n" for r in baseline).encode("ascii")).hexdigest()
    require(digest==BASE_SHA,"the normalized 2,093-record snapshot has changed")
    original=endpoints(baseline)
    holes=endpoints(rows)
    require(len(original)==24,"expected 24 initial gaps")
    report={}
    for k,(lo,hi) in enumerate(original,1):
        rem=sum(max(0,min(hi,b)-max(lo,a)) for a,b in holes)
        report[k]=[lo,hi,rem]
    length=sum(y-x for x,y in holes)
    size=sum(y-x for x,y in original)
    require(sum(z for _,_,z in report.values())==length,"new gap outside snapshot")
    done=[i for i,(_,_,z) in report.items() if not z]
    print(f"{len(rows)} rows, {len(holes)} uncovered intervals, {24-len(done)}/24 "
          f"original gaps remaining, closed {done}",flush=True)
    print(f"Uncovered numerator sum {length}/{size} = {float(Fraction(length,size)):.9%} "
          f"of starting length",flush=True)
    return report


def gap_report(rows,summary,path):
    """Persist the 24 original endpoints and the actual open pieces in each."""
    holes=endpoints(rows)
    entries=[]
    for k,(lo,hi,rem) in summary.items():
        pieces=[[a,b] for a,b in holes if lo<=a<b<=hi]
        require(sum(b-a for a,b in pieces)==rem,"incorrect snapshot subdivision")
        entries.append(dict(interval=k,lo=lo,hi=hi,open=pieces,uncovered=rem))
    require(len(holes)==sum(len(s["open"]) for s in entries),"unassigned piece")
    result=dict(E=27,denominator=DEN,top=TOP,snapshot_rows=snapshot_size,
                snapshot_sha256_lf=BASE_SHA,checked_rows=len(rows),
                journal_sha256_lf=sha256("".join(dump(r)+"\n" for r in rows).encode("ascii")).hexdigest(),
                remaining_originals=sum(bool(s["open"]) for s in entries),
                remaining_pieces=len(holes),intervals=entries)
    path.write_bytes((json.dumps(result,indent=2)+"\n").encode("ascii"))


def replay_one(r):
    a,b,count=r["lo"],r["hi"],r["steps"]
    if is_tree(r):
        blob=regenerate(r)
        nums=check_tree.replay(27,a,b,blob,depth=r["depth"],steps=count)
    else:
        blob=check_fork.bytes_for(r)
        forks=check_fork.replay(27,a,b,DEN,blob,count)
        nums=Counter(steps=count,four=forks)
    require(len(blob)==r["bytes"] and sha256(blob).hexdigest()==r["sha256"],"fingerprint")
    return dict(id=identifier(r),lo=a,hi=b,kind=r["kind"],counts=dict(nums))


def samples(rows,summary):
    # Pick one substantial stream per original gap. Prefer an interior
    # stream when there are many, and include both tree rounding methods.
    chosen={}
    for lo,hi,_ in summary.values():
        candidates=[r for r in rows if r["kind"]!="bridge" and lo<r["hi"]<=hi]
        if candidates:
            r=max(candidates,key=lambda x:(x["steps"],x["hi"]))
            chosen[identifier(r)]=r
    for change in (None,"mesh"):
        candidates=[r for r in rows if r["kind"]=="tree" and r.get("rounding")==change]
        if candidates:
            r=max(candidates,key=lambda z:(z["bytes"],z["steps"]))
            chosen[identifier(r)]=r
    return list(chosen.values())

def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--journal",type=Path,help="final gap-free journal; use the running union by default")
    p.add_argument("--gap-report",type=Path,help="write exact residuals grouped by the fixed 24-gap snapshot")
    p.add_argument("--bridges",action="store_true",help="check all short exact bridges")
    p.add_argument("--samples",action="store_true",help="check a stream in each of the original gaps")
    p.add_argument("--all",action="store_true",help="replay every witness individually")
    p.add_argument("--jobs",type=int,default=1)
    p.add_argument("--take",type=int,help="check at most this many further rows, largest streams first")
    p.add_argument("--defer-ids",type=Path,help="partial replay only, defer rows assigned to another worker pool")
    p.add_argument("--out",type=Path,help="append successful replays and skip those already logged")
    opt=p.parse_args()
    rows=all_rows() if opt.journal is None else [json.loads(x) for x in opt.journal.read_bytes().splitlines()]
    baseline=read(base)[:snapshot_size]
    summary=original_ranges(rows,baseline)
    if opt.gap_report:
        gap_report(rows,summary,opt.gap_report)
    if opt.journal:
        require(all(not rem for _,_,rem in summary.values()),"final cover has gaps")
    todo=samples(rows,summary) if opt.samples else []
    if opt.bridges:
        todo=[r for r in rows if r["kind"]=="bridge"]+todo
    if opt.all:
        todo=rows
    if opt.defer_ids is not None:
        require(opt.all and opt.out is not None,"use --all and --out with a partial replay")
        assigned=set(opt.defer_ids.read_text(encoding="ascii").splitlines())
        require(all(re.fullmatch(r"B[0-9a-f]{24}",s) for s in assigned),"invalid batch identifier")
        todo=[r for r in rows if identifier(r) not in assigned]
        print(f"Partial replay, deferring {len(rows)-len(todo)} of {len(rows)} records",flush=True)
    if not todo:
        return
    logs={}
    if opt.out and opt.out.exists():
        logs={z["id"]:z for z in map(json.loads,opt.out.read_bytes().splitlines())}
    if opt.take is not None:
        require(opt.take>0 and opt.out is not None,"use --out with positive --take")
        notchecked=[z for z in todo if identifier(z) not in logs]
        todo=sorted(notchecked,key=lambda z:z["bytes"],reverse=True)[:opt.take]
        print(f"Limited replay of {len(todo)} of {len(notchecked)} new records",flush=True)
    done=len([r for r in todo if identifier(r) in logs])
    print(f"Exact replay of {len(todo)} chosen rows ({done} previously logged)",flush=True)
    with ProcessPoolExecutor(max_workers=opt.jobs) as pool:
        for rec in pool.map(replay_one,[r for r in todo if identifier(r) not in logs]):
            require(rec["id"] not in logs,"duplicate replay")
            logs[rec["id"]]=rec
            if opt.out:
                with opt.out.open("a",encoding="ascii",newline="\n") as f:
                    f.write(json.dumps(rec,separators=(",",":"),sort_keys=True)+"\n")
            done+=1
            if done%50==0 or rec["kind"]!="bridge":
                print(f"Checked {done}/{len(todo)} {rec['id']} {rec['counts']}",flush=True)
    total=Counter()
    for row in todo:
        res=logs[identifier(row)]
        require((row["lo"],row["hi"],row["kind"],row["steps"])==
                (res["lo"],res["hi"],res["kind"],res["counts"]["steps"]),"inconsistent replay log")
        total.update(res["counts"])
    print("PASS",len(todo),"selected exact replays",dict(total),flush=True)


if __name__=="__main__":
    main()

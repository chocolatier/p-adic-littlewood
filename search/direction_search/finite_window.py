"""Finite horizontal path budget from the cap-17 triple search logs.

This checks numerical summaries, not the large graph calculation itself.
"""
import csv
from pathlib import Path


BASE = Path(__file__).resolve().parents[2]/"results"/"compact"


def records(name, part):
    with (BASE/f"{name}17-{part}.csv").open(encoding="utf-8-sig") as f:
        result=[]
        for r in csv.DictReader(f):
            assert int(r["C"])==17 and int(r["part"])==part
            result.append({k:int(v) for k,v in r.items() if k!="seconds"})
        return result


def first_steps(r,prev):
    assert r["cycles"] in (1,-1)
    raw=r["raw_vertices"]
    refined=r["vertices"]
    out=r["projected_vertices"]
    n=r["level"]
    lifted=8 if n==2 else prev*(4 if n==3 else 8)
    assert lifted>=raw>=out and refined>=raw
    # raw peel, four interval rounds, exact peel, two endpoint trims and two tightening rounds
    return lifted-raw+(8 if n>2 else 0)+refined-out+2+4


def sparse_steps(r,prev,pairs):
    assert r["cycles"]==-1
    raw=r["raw_vertices"]
    out=r["projected_vertices"]
    assert 8*prev>=raw>=out
    # Each of the two in-place sweeps costs two cuts per depth-six pair at each end.
    return 8*prev-out+8*pairs+4


def terminal_steps(r):
    b=r["branches"]
    assert b in (0,1)
    n=r["level"]
    assert n in (14,15)
    # At most three turns order the arms. Each new depth doubles the required turns.
    period=3*2**(17-n)
    # A repetition across the period plus both 26-digit margins would lift periodically.
    return (8+r["vertices"]-r["projected_vertices"]+r["cycles"]-1
            +period*r["kept"]+52*(r["cycles"]-b)+6*b)


def budget(part):
    exact=records("equi",part)
    thin=records("thin",part)
    finish,=records("term",part)
    final=records("final",part)
    assert [r["level"] for r in exact]==list(range(2,12))
    assert [r["level"] for r in thin]==[12,13,14]
    assert [r["level"] for r in final]==list(range(15,16+2*part))
    assert not final[-1]["projected_edges"] and not final[-1]["raw_vertices"]
    prev=0
    total=4
    for rows,steps in ((exact,first_steps),(thin,sparse_steps)):
        subtotal=0
        for r in rows:
            if r["level"]==6:
                pairs=r["projected_vertices"]//2
            subtotal+=steps(r,prev,pairs) if rows is thin else steps(r,prev)
            prev=r["projected_vertices"]
        total+=subtotal
        print("layers",rows[0]["level"],"to",rows[-1]["level"],subtotal)
    assert finish["level"]==14 and finish["branches"]==1 and finish["raw_vertices"]==prev
    hit=terminal_steps(finish)
    total+=hit
    print("subdivision at 14",hit)
    prev=finish["projected_vertices"]
    last=final[0]
    assert last["raw_vertices"]<=8*prev
    hit=8*prev-last["raw_vertices"]
    if part:
        assert not last["branches"]
        hit+=terminal_steps(last)
    total+=hit
    print("last part",hit)
    print("total",part,total)
    return total


if __name__=="__main__":
    # No two successive reduced moves at one unordered reversal pair mod 64.
    # H(a) itself is nonscalar and cannot act on a triple at this modulus.
    for a in range(1,9):
        for b in range(1,9):
            t=a*b+2
            if a%2 and b%2:
                assert (t*t-1)%64
            elif (a+b)%2:
                assert t%64
            else:
                assert a%64
    W=max(budget(part) for part in (0,1))+1
    print("excluded path length",W)

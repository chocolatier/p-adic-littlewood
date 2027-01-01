"""Check the exact import paths listed in a mixed E=27 Lean setup.

Run with the saved --setup and --journal to audit the chosen copy of
each module after deduplication. This is a file consistency check.
The separate Lean invocation is responsible for checking the theorem.
"""
from argparse import ArgumentParser
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import json

from grid import ROOT,require
from native_grid import PARTS,digest,dump,identifier


def audit_imports(setup,rows,out=None,provers=None):
    data=json.loads(setup.read_bytes())
    imports=data["importArts"]
    prefix="CheckedGrid27."
    keys=[identifier(r) for r in rows]
    require(len(set(keys))==len(rows)>0,"duplicate or missing row")
    require(set(imports)=={prefix+k for k in keys},"wrong import list")
    if provers is not None:
        require(len(provers)==len(rows),"missing proof location")

    def audit(i):
        r=rows[i]
        k=keys[i]
        groups=imports[prefix+k]
        require(list(map(len,groups))==[2,1],"incomplete setup "+k)
        paths=[Path(x) for group in groups for x in group]
        folder=paths[0].parent
        require(folder.name=="CheckedGrid27" and
                paths==[folder/(k+suffix) for suffix in PARTS],"unexpected artifact path "+k)
        marker=folder/(k+".json")
        record=json.loads(marker.read_bytes())
        require(record["row"]==r,"wrong journal record "+k)
        if provers is not None:
            p=provers[i]
            require(folder==p.target and record["stamp"]==p.stamp(r),
                    "wrong cached module or version "+k)
        output=record["output"]
        require(f"'checked_{k}' depends on axioms" in output and
                f"checked_{k}._native.native_decide.ax_" in output and
                output.count("native_decide.ax_")==1 and
                "sorry" not in output and "error:" not in output,"unexpected proof log "+k)
        actual={s:digest(f) for s,f in zip(PARTS,paths)}
        require(actual==record["artifacts"],"digest mismatch "+k)
        # The path recorded here identifies the cache actually imported,
        # even when a second cache holds a proof with the same identifier.
        name=folder.relative_to(ROOT).as_posix() if folder.is_relative_to(ROOT) else str(folder)
        return dict(id=k,folder=name,artifacts=actual,stamp=record["stamp"])

    with ThreadPoolExecutor(max_workers=5) as pool:
        entries=list(pool.map(audit,range(len(rows))))
    ledger="".join(dump(e)+"\n" for e in entries).encode("ascii")
    if out is not None:
        out.write_bytes(ledger)
    counts=Counter(e["folder"] for e in entries)
    print(f"PASS {len(rows)} selected paths, {3*len(rows)} artifact hashes, "
          f"ledger SHA-256 {sha256(ledger).hexdigest()}",flush=True)
    for path,n in sorted(counts.items()):
        print(f"  {path}  {n}",flush=True)
    return entries


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument("--setup",type=Path,required=True)
    cli.add_argument("--journal",type=Path,required=True)
    cli.add_argument("--out",type=Path)
    opt=cli.parse_args()
    rows=[json.loads(line) for line in opt.journal.read_bytes().splitlines()]
    audit_imports(opt.setup,rows,opt.out)


if __name__=="__main__":
    main()

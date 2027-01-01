"""Run the E=27 variable-depth interval checks and combine them with
the three-level batches. The generator proposes data. Only imported Lean
theorems and a kernel endpoint test enter the proof of the bound.
"""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from time import monotonic
import json
import re
import shutil
import subprocess

from grid import DEN, HALF, ROOT, EXE, gaps, require, bridge
from native_grid import LIB, EXT, PARTS, dump, identifier, digest, setup_env
from fork_grid import Proofs as ForkProofs
from complete27 import (base, extra, main_cache, cache as extra_cache,
                        read, check_rows, ranges, report, snapshot_size)
from join_native import render
from check_imports27 import audit_imports

tree = ROOT / ".work" / "grid27-tree.jsonl"
supplement = ROOT / ".work" / "grid27-supplement.jsonl"
tree_cache = ROOT / ".work" / "fork27-tree"
program = ROOT / ".work" / ("tree" + EXE)
exact_program = ROOT / ".work" / ("tree_exact" + EXE)
fast_program = ROOT / ".work" / ("tree_fast" + EXE)
work = ROOT / ".work" / "complete27"
package = "CheckedGrid27"


def read_tree(path):
    if not path.exists():
        return []
    data = path.read_bytes()
    return [json.loads(line) for line in data[:data.rfind(b"\n")+1].splitlines()]


def generate(hi, limit, lo=0, depth=24, budget=160, kind="tree", exact=True, gain=0):
    require(0<=gain<=16 and (not gain or exact), "invalid gain")
    use_bridge = kind == "bridge"
    if not use_bridge:
        require(kind == "tree" and 2 <= depth <= 40 and 2 <= budget <= 4096,"tree parameters")
        exe = exact_program if exact else program
        if gain:
            exe=fast_program
        args = [exe, "--tree", "27", str(limit), str(lo), str(hi), str(depth), str(budget), "-"]
        if gain:
            args.append(str(gain))
        p = subprocess.run(args, capture_output=True)
        require(p.returncode in (0,1,2),p.stderr.decode(errors="replace")[-1200:])
        fields = dict(u.split("=") for u in p.stderr.decode().split())
        require([int(fields[k]) for k in ("E","maxdepth","budget")]==[27,depth,budget],"generator")
        require(int(fields.get("gain",0))==gain,"generator gain")
        data = p.stdout
        bottom = int(fields["bottom"])
        count = int(fields["steps"])
        if count == 0:
            require(p.returncode==2 and bottom==hi and not data,"unexpected empty proof")
            use_bridge = True
        else:
            require(0<count<=limit and data,"step count")
    if use_bridge:
        # An ordinary bridge has no byte 255 in exponent position.
        data,bottom,count = bridge(27,hi,limit if kind=="bridge" else None)
    require(0 <= bottom < hi <= HALF and count>0 and data, "no progress")
    row=dict(E=27,hi=hi,lo=bottom,steps=count,bytes=len(data),
             kind="bridge" if use_bridge else kind,depth=depth,budget=budget,
             sha256=sha256(data).hexdigest())
    if exact:
        row["rounding"]="mesh"
    if gain:
        row["gain"]=gain
    return row,data


def regenerate(row):
    cand,data=generate(row["hi"],row["steps"],depth=row["depth"],
                       budget=row["budget"],kind=row["kind"],exact=row.get("rounding")=="mesh",
                       gain=row.get("gain",0))
    require(cand==row, f"regeneration failed {row}")
    return data


def source(row):
    return f'''module
public import PadicLittlewood.Antecedent
meta import PadicLittlewood.Antecedent
open PadicLittlewood
private def bytes : String := include_str "data.txt"

set_option maxHeartbeats 4000000 in
public theorem checked_{identifier(row)} :
    ∃ data, Antecedent.check 27 {row['lo']} {DEN} {row['hi']} {DEN} data = true :=
  ⟨bytes, by native_decide⟩
#print axioms checked_{identifier(row)}
'''

class TreeProofs(ForkProofs):
    def __init__(self, directory):
        self.work = directory.resolve()
        self.package=package
        self.target=self.work/package
        self.target.mkdir(exist_ok=True,parents=True)
        self.env=setup_env(self.work)
        self.flags=[]
        bits=[]
        for mod in ("Segment","Antecedent"):
            dll=list(LIB.glob("*padicLittlewood_PadicLittlewood_"+mod+EXT))
            require(len(dll)==1,"Run lake build PadicLittlewood.Antecedent:dynlib")
            self.flags.append("--load-dynlib="+str(dll[0]))
            bits.extend(digest(f) for f in (dll[0], LIB/"PadicLittlewood"/(mod+".olean"),
                                              ROOT/"PadicLittlewood"/(mod+".lean")))
        self.key="".join(bits)

    def stamp(self, row):
        return sha256((self.key+source(row)).encode("utf-8")).hexdigest()

    def prove(self, row, data):
        name = identifier(row)
        with TemporaryDirectory(prefix="tree-",dir=self.work) as temp:
            p = Path(temp)/package
            p.mkdir()
            txt = data.decode("latin1").replace("\0","\u0100").replace("\r","\u010d").replace("\n","\u010a")
            (p/"data.txt").write_bytes(txt.encode("utf-8"))
            del txt
            src=p/(name+".lean")
            src.write_text(source(row),encoding="utf-8")
            cmd=["lean","-j1","-R",temp,*self.flags,str(src),"-o",str(p/(name+".olean"))]
            proc=subprocess.run(cmd,cwd=ROOT,env=self.env,capture_output=True)
            msg=(proc.stdout+proc.stderr).decode("utf-8",errors="replace").strip()
            require(proc.returncode==0 and "error:" not in msg and "sorry" not in msg
                    and msg.count("native_decide.ax_")==1
                    and f"'checked_{name}' depends on axioms" in msg,
                    f"Lean check failed for {name} exit {proc.returncode} {msg[-1200:]}")
            artifacts={}
            for suffix in PARTS:
                part=name+suffix
                artifacts[suffix]=digest(p/part)
                shutil.copyfile(p/part,self.target/part)
            rec=dict(row=row,stamp=self.stamp(row),artifacts=artifacts,output=msg)
            (p/"record.json").write_text(dump(rec)+"\n",encoding="utf-8")
            (p/"record.json").replace(self.target/(name+".json"))
        return row

    def make(self, hi, lo, limit, depth=24, budget=160, gain=0):
        while True:
            row,data=generate(hi,limit,lo,depth,budget,gain=gain)
            try:
                return self.prove(row,data)
            except ValueError as err:
                if "is false" not in str(err) or row["kind"]=="bridge":
                    raise
                # No theorem and no journal entry for a rejected proposal.
                # Recompute a shorter prefix, or use an ordinary exact bridge.
                print("Rejected proposal",dump(row),flush=True)
                if row["steps"]==1:
                    return self.prove(*generate(hi,None,lo,depth,budget,"bridge",gain=gain))
                limit=row["steps"]//2

    def replay(self,row,fresh=False):
        if not fresh and self.present(row):
            return "cached"
        self.prove(row,regenerate(row))
        return "rebuilt"


def is_tree(r):
    return "depth" in r


def union_rows(*streams):
    """Two separately checked frontiers can reach the very same bridge.
    Preserve the journals and share only identical rows across writers.
    """
    result={}
    for part in streams:
        check_rows(part)
        for r in part:
            key=identifier(r)
            require(result.setdefault(key,r)==r,"inconsistent rows with the same identifier")
    return list(result.values())


def all_rows():
    return union_rows(read(base),read(extra),read_tree(tree),read_tree(supplement))


def solo_slots(groups, busy, count, only=None):
    """Partition just the unreserved part of the open set.

    Targets of pending jobs are reservations, never proof of coverage.
    A job may stop early or certify beyond its target. After each result
    the caller recomputes the open set from certified endpoints.
    """
    if count<=0:
        return []
    occupied=sorted(busy)
    free=[]
    for i,pieces in enumerate(groups,1):
        if only and i not in only:
            continue
        for a,b in pieces:
            for l,h in occupied:
                if b<=l:
                    break
                if h<=a:
                    continue
                if a<l:
                    free.append((l-a,i,a,l))
                a=max(a,h)
                if a>=b:
                    break
            if a<b:
                free.append((b-a,i,a,b))
    # Give idle workers separate targets even if only one original gap
    # remains. Very short pieces go straight to a single worker. Splits
    # are local to this call, so a restart never depends on queue state.
    while 0<len(free)<count:
        widest=max(free)
        w,i,a,b=widest
        if w < (1<<52):
            break
        m=(a+b)//2
        free.remove(widest)
        free.extend(((m-a,i,a,m),(b-m,i,m,b)))
    return sorted(free,reverse=True)[:count]


def targeted(args, snap):
    primary=read(base)
    require(primary[:len(snap)]==snap,"snapshot")
    parent=list(gaps(snap))
    # The supplement takes over *after* the three-level filler stops.
    # Keep a separate journal while the first tree writer finishes, and
    # reserve its original gap numbers until that writer has returned.
    journal,other=(supplement,tree) if args.supplement else (tree,supplement)
    old=read_tree(journal)
    if journal.exists():
        require(not journal.stat().st_size or journal.read_bytes().endswith(b"\n"),"incomplete row")
    fixed=union_rows(primary,read(extra),read_tree(other))
    fill_edges={r["lo"] for r in read(extra)} if args.supplement else set()
    union_rows(fixed,old)
    prover=TreeProofs(tree_cache)
    # In parallel mode work below an interior point of the original
    # gap. Never use a frontier being checked by either other program.
    cuts={i:a+(b-a)*args.percent//100 for i,(a,b) in enumerate(parent,1)}
    pending={}
    added=steps=0
    start=monotonic()
    with journal.open("a",encoding="ascii",newline="\n") as log, ThreadPoolExecutor(args.jobs) as pool:
        while True:
            outside=[] if args.solo else read_tree(other)
            allr=(fixed if args.solo else read(base)+read(extra)+outside)+old
            _,missing,groups=ranges(allr,snap)
            limit=args.batches-added-len(pending) if args.batches else args.jobs
            count=min(args.jobs-len(pending),limit)
            if args.solo:
                slots=solo_slots(groups,pending.values(),count,args.only)
            else:
                ours={r["lo"] for r in old}|fill_edges
                outside_edges={r["lo"] for r in outside} if args.supplement else set()
                eligible=[[] for _ in groups]
                for i,pieces in enumerate(groups,1):
                    if args.only and i not in args.only: continue
                    for a,b in pieces:
                        if b in ours:
                            hi=b
                        elif args.reserved and i in args.reserved:
                            # The concurrent writer starts at 68% and
                            # descends. A disjoint upper slice is safe.
                            x,y=parent[i-1]
                            boundary=x+(y-x)*68//100
                            if boundary<=a<cuts[i]<b and b not in outside_edges:
                                hi=cuts[i]
                            else:
                                continue
                        elif b in outside_edges:
                            hi=b
                        elif a < cuts[i] < b:
                            hi=cuts[i]
                        else: continue
                        eligible[i-1].append((a,hi))
                if args.supplement and not args.reserved:
                    # When the older tree lane has stopped, idle workers
                    # may split our own pieces and no others.
                    slots=solo_slots(eligible,pending.values(),count)
                else:
                    slots=[(hi-a,i,a,hi) for i,pieces in enumerate(eligible,1)
                           for a,hi in pieces if all(h!=hi for _,h in pending.values())]
            for _,i,a,hi in sorted(slots, reverse=True)[:max(0,count)]:
                pending[pool.submit(prover.make,hi,a,args.batch,args.depth,args.budget,args.gain)]=a,hi
            if not pending:
                break
            done,_=wait(pending,return_when=FIRST_COMPLETED)
            for job in done:
                a,hi=pending.pop(job)
                row=job.result()
                require(row["hi"]==hi and prover.present(row),"missing tree proof")
                old.append(row)
                log.write(dump(row)+"\n")
                log.flush()
                steps+=row["steps"]
                added+=1
                if added<=4 or added%10==0:
                    print(f"tree={len(old)} added={added} rate={steps/max(.01,monotonic()-start):,.0f}/s",flush=True)
                    report(all_rows(),snap)
    report(all_rows(),snap,True)

def minimal(rows):
    """Greedy descending proof. Discard redundant intervals only from the join."""
    by_high=sorted(rows,key=lambda z:(z["hi"],-z["lo"]),reverse=True)
    p=0
    f=HALF
    result=[]
    while f>0:
        selected=None
        while p<len(by_high) and by_high[p]["hi"]>=f:
            z=by_high[p]
            p+=1
            if z["lo"]<f and (selected is None or z["lo"]<selected["lo"]):
                selected=z
        require(selected is not None, f"no certificate below {f}")
        result.append(selected)
        f=selected["lo"]
    require(not list(gaps(result)), "union check")
    return result


def combined_text(rows,partial=False):
    # Use the same balanced assembly as the three-level proof. In partial
    # mode only the verification of the given list is claimed.
    labels={identifier(r): ("fromTree" if is_tree(r) else "fromFork") for r in rows}
    require(len(labels)==len(rows)>0,"batch labels")
    if partial:
        # The renderer expects coverage. Build the list proof directly.
        text=render(27,rows,labels,partial=True)
    else:
        text=render(27,rows,labels)
    text=(text.replace("PadicLittlewood.SegmentProof","PadicLittlewood.AntecedentProof")
          .replace("SegmentsVerified","Antecedent.Verified")
          .replace("bound_of_joined","Antecedent.bound"))
    original=f"∃ steps, checkSegment 27 lo {DEN} hi {DEN} steps = true"
    require(text.count(original)==1,"assembly signature")
    text=text.replace(original, f"Antecedent.Certified 27 {DEN} hi lo")
    helpers=f"""private theorem fromTree {{hi lo : ℕ}}
    (h : ∃ data, Antecedent.check 27 lo {DEN} hi {DEN} data = true) :
    Antecedent.Certified 27 {DEN} hi lo := .inr h

private theorem fromFork {{hi lo : ℕ}}
    (h : ∃ steps, Fork.check 27 lo {DEN} hi {DEN} steps = true) :
    Antecedent.Certified 27 {DEN} hi lo := .inl h

"""
    text=text.replace("private theorem prepend",helpers+"private theorem prepend")
    def label(m):
        key=m.group(1)
        return f"prepend ({labels[key]} checked_{key})"
    text,n=re.subn(r"prepend checked_(B[0-9a-f]{24})",label,text)
    require(n==len(rows),"missing injection")
    if partial:
        missing=list(reversed(list(gaps(rows))))
        remaining=",\n  ".join(f"({hi}, {lo})" for lo,hi in missing)
        residual=f"""
/-- The exact, still unproved intervals of this checkpoint. -/
@[expose] public def remaining : List (ℕ × ℕ) := [
  {remaining}]

-- Structural recursion makes the endpoint test kernel-reducible.
private def interleave : ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, u, v => u ++ v
  | _ + 1, [], v => v
  | _ + 1, u, [] => u
  | n + 1, x :: u, y :: v =>
    if y.1 ≤ x.1 then x :: interleave n u (y :: v)
    else y :: interleave n (x :: u) v

private theorem member {{z : ℕ × ℕ}} (n : ℕ) (u v : List (ℕ × ℕ))
    (h : z ∈ interleave n u v) : z ∈ u ∨ z ∈ v := by
  induction n generalizing u v with
  | zero => exact List.mem_append.mp h
  | succ n ih =>
    cases u with
    | nil => exact .inr h
    | cons x u =>
      cases v with
      | nil => exact .inl h
      | cons y v =>
        rw [interleave] at h
        split at h
        · rcases List.mem_cons.mp h with h | h
          · exact .inl (List.mem_cons.mpr (.inl h))
          · exact (ih _ _ h).imp_left (fun t => List.mem_cons.mpr (.inr t))
        · rcases List.mem_cons.mp h with h | h
          · exact .inr (List.mem_cons.mpr (.inl h))
          · exact (ih _ _ h).imp_right (fun t => List.mem_cons.mpr (.inr t))

private def withRemaining : List (ℕ × ℕ) :=
  interleave {len(rows)+len(missing)} ranges remaining

private theorem endpoints_if_filled : joined {HALF} withRemaining = true := by
  decide +kernel

public theorem remaining_suffices
    (missing : Antecedent.Verified 27 {DEN} remaining)
    (x : ℝ) : lowerLimit 2 x < 1 / 27 := by
  have all : Antecedent.Verified 27 {DEN} withRemaining := by
    intro z hz
    exact (member {len(rows)+len(missing)} ranges remaining hz).elim (covered z) (missing z)
  have h := Antecedent.bound (E := 27) (den := {DEN}) (top := {HALF})
    (by decide) (by decide) (by decide) withRemaining endpoints_if_filled all x
  push_cast at h
  exact h

#check remaining_suffices
#print axioms endpoints_if_filled
#print axioms remaining_suffices"""
        require(text.count("#print axioms covered")==1,"checkpoint insertion point")
        text=text.replace("#print axioms covered",residual)
    return text


def audit_axioms(msg,rows,partial=False):
    """Require every dependency to be named, including every native evaluation."""
    if not partial:
        require("PadicLittlewood.Cover27.bound (x : ℝ) : lowerLimit 2 x < 1 / 27" in msg,
                "wrong final statement")
        require(re.search(r"'\S+\.PadicLittlewood\.Cover27\.endpoints' does not depend on any axioms",msg),
                "endpoint check must reduce in the kernel")
        theorem="'PadicLittlewood.Cover27.bound'"
    else:
        require(re.search(r"'\S+\.PadicLittlewood\.Cover27\.endpoints_if_filled' does not depend on any axioms",msg),
                "conditional endpoint check must reduce in the kernel")
        theorem="'PadicLittlewood.Cover27.remaining_suffices'"
    audit_dependencies(msg,rows,theorem)


def audit_dependencies(msg,rows,theorem):
    tag=theorem+" depends on axioms: ["
    require(msg.count(tag)==1 and msg.rstrip().endswith("]"),"axiom listing")
    items=[z.strip() for z in msg.partition(tag)[2].rstrip()[:-1].split(",")]
    want={"propext","Classical.choice","Quot.sound"}
    for r in rows:
        key=identifier(r)
        want.add(f"_private.CheckedGrid27.{key}.0.checked_{key}._native.native_decide.ax_1_1")
    got=set(items)
    require(got==want and len(items)==len(rows)+3 and msg.count("native_decide.ax_")==len(rows),
            f"unexpected dependencies {sorted(got-want)[:3]}, missing {sorted(want-got)[:3]}")


def expanded_check(folder,setup,rows):
    """Import the actual public theorem and use it at the expanded goal."""
    extra=dict(setup,name="Expanded27",importArts=dict(setup["importArts"]))
    paths=[str(folder/("Combine27"+suffix)) for suffix in PARTS]
    extra["importArts"]["Combine27"]=[paths[:2],paths[2:]]
    config=folder/"Expanded27.setup.json"
    src=folder/"Expanded27.lean"
    src.write_text("""module
public import Combine27

open Filter
namespace PadicLittlewood.Cover27

public theorem expanded (x : ℝ) :
    liminf (fun q : ℕ => (q : ℝ) * (padicNorm 2 q : ℝ) *
      |(q : ℝ)*x - (round ((q : ℝ)*x) : ℝ)|) atTop < (1 : ℝ) / 27 :=
  bound x

#check expanded
#print axioms expanded
end PadicLittlewood.Cover27
""",encoding="utf-8")
    config.write_text(json.dumps(extra),encoding="utf-8")
    cmd=["lean","-j2","-R",str(folder),"--setup",str(config),str(src),"-o",str(folder/"Expanded27.olean")]
    proc=subprocess.run(cmd,cwd=ROOT,env=setup_env(folder),capture_output=True)
    msg=(proc.stdout+proc.stderr).decode("utf-8",errors="replace")
    log=folder/"Expanded27.log"
    log.write_text(msg,encoding="utf-8")
    require(proc.returncode==0 and "error:" not in msg and "sorry" not in msg,
            f"reimport failed {proc.returncode} {log}\n{msg[:750]}")
    audit_dependencies(msg,rows,"'PadicLittlewood.Cover27.expanded'")
    print("PASS reimport and expanded liminf inequality",msg.splitlines()[0],flush=True)


def check_join(pairs, partial=False, name=None, folder=work):
    """Check every public interface against its marker, load it in Lean
    and inspect the exact axiom dependencies on the assembled result."""
    rows=[r for r,_ in pairs]
    check_rows(rows)
    if not partial:
        require(not list(gaps(rows)), "unfinished cover")
    text=combined_text(rows,partial)
    name=name or ("Checkpoint27" if partial else "Combine27")
    folder.mkdir(exist_ok=True,parents=True)
    imports={}
    for row,proof in pairs:
        lbl=identifier(row)
        files=[str(proof.target/(lbl+s)) for s in PARTS]
        imports[package+"."+lbl]=[files[:2],files[2:]]
    src=folder/(name+".lean")
    config=folder/(name+".setup.json")
    src.write_text(text,encoding="utf-8")
    setup=dict(name=name,package="padicLittlewood",plugins=[],dynlibs=[],
               options=dict(autoImplicit=False),isModule=True,importArts=imports)
    config.write_text(json.dumps(setup),encoding="utf-8")
    # Verify the actual setup file after deduplication. Recompute the
    # version stamp and all three hashes of the specific imported copy.
    provers=[p for _,p in pairs]
    before=audit_imports(config,rows,folder/(name+".imports.jsonl"),provers)
    cmd=["lean","-j2","-R",str(folder),"--setup",str(config),str(src),"-o",str(folder/(name+".olean"))]
    run=subprocess.run(cmd,cwd=ROOT,env=setup_env(folder),capture_output=True)
    msg=(run.stdout+run.stderr).decode("utf-8",errors="replace")
    path=folder/(name+".log")
    path.write_text(msg,encoding="utf-8")
    require(run.returncode==0 and "error:" not in msg and "sorry" not in msg,
            f"Lean error {run.returncode} {path}\n{msg[:1200]}")
    audit_axioms(msg,rows,partial)
    if not partial:
        expanded_check(folder,setup,rows)
        after=audit_imports(config,rows,folder/(name+".reaudited.jsonl"),provers)
        require(before==after,"imported modules changed during the Lean checks")
        print("PASS identical batch paths and hashes before and after Lean",flush=True)
    print(f"PASS {name}: {len(rows)} distinct native dependencies, {path}",flush=True)
    print(msg[:450])

def current_proofs():
    records={}
    tree_prover=TreeProofs(tree_cache)
    for rows,prover in ((read(base),ForkProofs(27,main_cache)),
                        (read(extra),ForkProofs(27,extra_cache)),
                        (read_tree(tree),tree_prover),(read_tree(supplement),tree_prover)):
        check_rows(rows)
        for r in rows:
            key=identifier(r)
            if key in records:
                require(records[key][0]==r and prover.present(r) and records[key][1].present(r),
                        f"duplicate without matching proof {key}")
                print("Shared identical batch across journals",key,flush=True)
            else:
                records[key]=r,prover
    return list(records.values())


def check_progress():
    pairs=current_proofs()
    pairs.sort(key=lambda rp:(rp[0]["hi"],rp[0]["lo"]),reverse=True)
    rows=[r for r,_ in pairs]
    report(rows,read(base)[:snapshot_size])
    payload="".join(dump(r)+"\n" for r in rows).encode("ascii")
    folder=work/"progress"/(str(len(rows))+"-"+sha256(payload).hexdigest()[:12])
    check_join(pairs,partial=True,folder=folder)
    (folder/"journal.jsonl").write_bytes(payload)


def finish():
    pairs=current_proofs()
    rows=[r for r,_ in pairs]
    check_rows(rows)
    report(rows,read(base)[:snapshot_size])
    require(not list(gaps(rows)), "cover has outstanding intervals")
    keep=minimal(rows)
    proof={identifier(r):v for r,v in pairs}
    check_join([(r,proof[identifier(r)]) for r in keep])
    # Only publish the combined journal and final theorem after Lean accepts.
    output=ROOT/"results"
    path=output/"grid27-all.jsonl"
    data="".join(dump(r)+"\n" for r in keep).encode("ascii")
    path.write_bytes(data)
    shutil.copyfile(work/"Combine27.lean",output/"Combine27.lean")
    shutil.copyfile(work/"Combine27.log",output/"grid27-axioms.log")
    shutil.copyfile(work/"Expanded27.lean",output/"Expanded27.lean")
    shutil.copyfile(work/"Expanded27.log",output/"grid27-expanded.log")
    print(f"Combined journal {len(keep)} rows ({len(rows)-len(keep)} redundant excluded), "
          f"sha256={sha256(data).hexdigest()}")
    print("Verified statement and proof log in results/Combine27.lean and results/grid27-axioms.log")


def external(args):
    # Offline checks must parse the entire file, including its final line.
    rows=[json.loads(z) for z in args.journal.read_bytes().splitlines()]
    check_rows(rows)
    require(rows and all(z["kind"] in ("grid","tree","bridge") and
                         (z["kind"]=="bridge" or (z["kind"]=="tree")==is_tree(z))
                         for z in rows), "invalid row type")
    require(not list(gaps(rows)), "journal has gaps")
    print(f"Exact coverage: {len(rows)} records, no gaps, {sum(r['steps'] for r in rows):,} steps, "
          f"{sum(r['bytes'] for r in rows):,} bytes.")
    if args.audit:
        return
    directory=args.work.resolve()
    if args.local_join:
        lookup={identifier(r):(r,proof) for r,proof in current_proofs()}
        pairs=[lookup[identifier(r)] for r in rows]
        require(all(r==a for r,(a,_) in zip(rows,pairs)),"checkpoint mismatch")
        check_join(pairs,folder=directory)
        return
    fork_prover=ForkProofs(27,directory)
    tree_prover=TreeProofs(directory)
    pairs=[(r,tree_prover if is_tree(r) else fork_prover) for r in rows]
    if args.replay:
        def rebuild(item):
            r,p=item
            return p.replay(r,args.fresh)
        count=0
        with ThreadPoolExecutor(args.jobs) as pool:
            for i,s in enumerate(pool.map(rebuild,pairs),1):
                count+=int(s=="rebuilt")
                if i%50==0 or i==len(rows):
                    print(f"Replayed {i}/{len(rows)} modules, {count} rebuilt",flush=True)
    check_join(pairs,folder=directory)


def parser():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--jobs",type=int,default=4)
    p.add_argument("--batches",type=int,default=1)
    p.add_argument("--batch",type=int,default=1_000_000)
    p.add_argument("--depth",type=int,default=24)
    p.add_argument("--budget",type=int,default=160)
    p.add_argument("--gain",type=int,default=0,help="require a branch to improve a jump by a factor above 2^gain")
    p.add_argument("--percent",type=int,default=68)
    p.add_argument("--only",type=int,nargs="+")
    p.add_argument("--supplement",action="store_true",help="take over the stopped filler's open pieces in a separate journal")
    p.add_argument("--reserved",type=int,nargs="+",help="respect the live tree writer's 68 percent starts in these gaps")
    p.add_argument("--solo",action="store_true",help="consume all remaining gaps after other jobs finish")
    p.add_argument("--journal",type=Path,default=ROOT/"results"/"grid27-all.jsonl")
    p.add_argument("--work",type=Path,default=ROOT/".work"/"replay27")
    p.add_argument("--fresh",action="store_true",help="rebuild even validated modules")
    mode=p.add_mutually_exclusive_group()
    mode.add_argument("--status",action="store_true")
    mode.add_argument("--verify-progress",action="store_true",help="assemble the current partial list in Lean")
    mode.add_argument("--finish",action="store_true",help="join the checked journals after completion")
    mode.add_argument("--audit",action="store_true",help="check the final journal endpoints")
    mode.add_argument("--replay",action="store_true",help="replay final journal and verify complete Lean theorem")
    mode.add_argument("--join",action="store_true",help="use replay cache to verify final theorem")
    mode.add_argument("--local-join",action="store_true",help="rejoin the final journal from the original search caches")
    return p


def main():
    args=parser().parse_args()
    require(1<=args.jobs<=28 and args.batches>=0 and args.batch>0 and 0<args.percent<100,"arguments")
    require(not args.reserved or (args.supplement and not args.solo),"reservations are for the parallel supplement")
    if args.audit or args.replay or args.join or args.local_join:
        external(args)
        return
    snap=read(base)[:snapshot_size]
    require(len(snap)==snapshot_size and len(list(gaps(snap)))==24, "invalid snapshot")
    if args.status:
        rows=all_rows()
        check_rows(rows)
        report(rows,snap,True)
    elif args.verify_progress:
        check_progress()
    elif args.finish:
        finish()
    else:
        targeted(args,snap)


if __name__=="__main__":
    main()

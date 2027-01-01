"""Build the small E=27 reproduction project without any old proof cache."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED

ROOT = Path(__file__).resolve().parents[1]
JOURNAL = "e820e9c8c860fe30129054370531a9cfc22d594d20a5cee681693fb874cccb88"
LEAN = """Antecedent AntecedentProof Basic Binary Cover Fork ForkProof
          Previous SCC Segment SegmentProof Stream""".split()
PYTHON = """audit27 check_fork check_imports27 check_tree complete27 finish27
            fork_grid grid join_native native_grid test_finish27""".split()
RUST = "grid grid_profile pregrid antecedent".split()
RESULTS = """Combine27.lean Expanded27.lean grid27-all.jsonl grid27.jsonl
             grid27-intervals.json grid27-axioms.log grid27-expanded.log""".split()

GUIDE = r"""# Reproducing the strict 2-adic bound of $1/27$

For every real $x$ the checked statement is
$$
 \liminf_{q\to\infty}q\,|q|_2\,\|qx\|<\frac1{27}.
$$
Here $q$ runs through natural numbers and $\|\cdot\|$ denotes distance to the nearest integer.
The [expanded formula](results/Expanded27.lean) imports [the joined proof](results/Combine27.lean).
The result leaves the conjectured value zero open.

The journal [grid27-all.jsonl](results/grid27-all.jsonl) holds the complete
6,306-batch chain and deterministic recipes for 17,576,214,025 steps.
The first 2,093 records of grid27.jsonl define the 24 original gaps for comparison.
The [interval report](results/grid27-intervals.json) gives integer endpoints
with common denominator $2^{128}$. No gap remains.

## Running the checks

Use a fresh directory. The archive contains source and expected results.
It includes no compiled modules or witness cache. Use Lean via elan with the
included toolchain and Lake manifest, Python 3.10 or later, and Rust with its
standard library and a working linker. No pip packages or Cargo crates are needed.
These commands are for a POSIX shell. On Windows add .exe to the four Rust
output names, run each continued command on one line, and use your Python executable.

~~~sh
mkdir -p .work
python3 -B search/finish27.py --audit
python3 -B search/test_finish27.py
python3 -B search/check_fork.py
python3 -B search/check_tree.py
lake exe cache get
lake build PadicLittlewood.Stream:dynlib PadicLittlewood.Fork:dynlib \
  PadicLittlewood.Antecedent:dynlib PadicLittlewood.AntecedentProof
lake env lean Verify27.lean
rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs -o .work/grid3
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search \
  search/grid.rs -o .work/tree
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search --cfg tree_exact \
  search/grid.rs -o .work/tree_exact
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search --cfg tree_exact \
  --cfg tree_quotients search/grid.rs -o .work/tree_fast
~~~

To check the full theorem, regenerate the bytes, compile each native decision
and run Lean on both statements. This can take hours. Omit `--fresh` to resume
after an interruption. The default work directory is `.work/replay27`.

~~~sh
lake env python3 -B -u search/finish27.py --replay --fresh --jobs 4
~~~

The final step compares the exact dependency set, checks the selected import
paths and file hashes before and after loading the proof, and reports
`PASS Combine27`. The command `lake env python3 -B search/finish27.py --join`
reruns the two final Lean checks using an already completed replay.
The files under results are comparison copies. The generated sources in
.work/replay27 need their generated imports and Lake environment.

A separate integer implementation checks the regenerated streams including
both sides of the rational exclusion intervals. Use a new output file to replay
from scratch, or keep the same file to resume. This too can take hours.

~~~sh
python3 -B -u search/audit27.py --journal results/grid27-all.jsonl --all --jobs 4 \
  --out .work/replayed27.jsonl --gap-report .work/intervals27.json
~~~

## What is trusted

Under the contrary inequality the limit inferior of the distances of $2^kx$
from an integer is an irrational $y$ in $(0,1/2)$. The proof checks implications
$2^{128}y<h\Longrightarrow 2^{128}y<l$ with $l<h$. The chain descends to
zero. Each batch uses ordinary rational exclusions together with either four
possible residue classes or a tree of preceding doublings. See
[the four-class proof](PadicLittlewood/ForkProof.lean) and
[the tree and assembly proof](PadicLittlewood/AntecedentProof.lean).

The endpoints use kernel reduction with no axioms. The final theorem has
the three standard dependencies `propext`, `Classical.choice` and `Quot.sound`,
and one `native_decide` evaluation per selected batch. This requires trust in
the native compiler and runtime. The independent Python replay and SHA-256
checks provide additional checks without removing that dependency.
The saved [axiom log](results/grid27-axioms.log) lists all dependencies.
"""


def inputs():
    names = ["lean-toolchain", "lake-manifest.json"]
    names += [f"PadicLittlewood/{mod}.lean" for mod in LEAN]
    names += [f"search/{mod}.py" for mod in PYTHON]
    names += [f"search/{mod}.rs" for mod in RUST]
    names += [f"results/{file}" for file in RESULTS]
    data = {name:(ROOT/name).read_bytes() for name in names}
    if sha256(data["results/grid27-all.jsonl"].replace(b"\r\n",b"\n")).hexdigest()!=JOURNAL:
        raise ValueError("unexpected final journal")
    # Use only the library. The original gridCheck executable is unnecessary.
    cfg=(ROOT/"lakefile.toml").read_text(encoding="utf-8").split("[[lean_exe]]")[0]
    data["lakefile.toml"]=(cfg.rstrip()+"\n").encode()
    data["PadicLittlewood.lean"]=b"module\npublic import PadicLittlewood.AntecedentProof\n"
    v=(ROOT/"Verify.lean").read_text(encoding="utf-8")
    tests=v[v.index("example : joined 10 "):]
    data["Verify27.lean"]=("""import PadicLittlewood.AntecedentProof
open PadicLittlewood
#print axioms Fork.bound
#print axioms Antecedent.constraints
#print axioms Antecedent.check_sound
#print axioms Antecedent.bound

"""+tests).encode("utf-8")
    data["README.md"]=GUIDE.encode("utf-8")
    data["SHA256SUMS"]="".join(f"{sha256(b).hexdigest()}  {name}\n"
                                for name,b in sorted(data.items())).encode("ascii")
    return data


def main():
    p=ArgumentParser(description=__doc__)
    p.add_argument("--output",type=Path,default=ROOT/".work"/"Proof27.zip")
    opt=p.parse_args()
    data=inputs()
    opt.output.parent.mkdir(parents=True,exist_ok=True)
    with ZipFile(opt.output,"w") as z:
        for path,content in sorted(data.items()):
            info=ZipInfo("Proof27/"+path,(2027,1,1,0,0,0))
            info.create_system=3
            info.external_attr=0o100644 << 16
            z.writestr(info,content,compress_type=ZIP_DEFLATED,compresslevel=9)
    with ZipFile(opt.output) as z:
        if z.testzip() is not None or any(z.read("Proof27/"+p)!=d for p,d in data.items()):
            raise ValueError("archive check failed")
    raw=opt.output.read_bytes()
    print(f"{len(data)} files, {len(raw)} bytes, SHA-256 {sha256(raw).hexdigest()}")


if __name__=="__main__":
    main()

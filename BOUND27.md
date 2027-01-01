# A strict 2-adic bound of $1/27$

**Lean accepted the complete cover on 1 January 2027.** For every real $x$,
$$
 L_2(x)=\liminf_{q\to\infty}q\,|q|_2\,\|qx\|<\frac1{27}.
$$

The [joined Lean theorem](results/Combine27.lean) is `PadicLittlewood.Cover27.bound (x : ℝ) : lowerLimit 2 x < 1 / 27`. It has no remaining interval hypotheses. A [separate import](results/Expanded27.lean) checks the expanded formula. The theorem improves the [earlier local $1/26$](GRID.md) and the $1/25$ entry in [Badziahin's Table 2](https://arxiv.org/pdf/2506.16860#page=7). It leaves the conjectured value zero open.

The [final journal](results/grid27-all.jsonl) covers $[0,1/2]$. The [endpoint report](results/grid27-intervals.json) shows **zero of the original 24 gaps remaining**. The [Lean dependency list](results/grid27-axioms.log) and [reimport report](results/grid27-expanded.log) each have the three standard axioms plus **6,306 native evaluations**. The endpoint check alone uses no axioms.

| Selected checker | Batches | Steps | Regenerable bytes |
|---|---:|---:|---:|
| Four classes, including 784 ordinary bridges | 3,901 | 15,987,289,311 | 68,055,986,864 |
| Variable-depth trees and ordinary steps | 2,405 | 1,588,924,714 | 27,939,699,808 |
| **Joined proof** | **6,306** | **17,576,214,025** | **95,995,686,672** |

One step may contain an entire tree. The final chain omits 193 redundant batches from 6,499 distinct checked records. Of its 6,305 joins, 5,983 share an exact endpoint and 322 overlap. The SHA-256 of the final journal with LF line endings is `e820e9c8c860fe30129054370531a9cfc22d594d20a5cee681693fb874cccb88`.

## What a batch proves

Write $D=2^{128}$ and $y=\liminf_k\|2^kx\|$. Suppose that $L_2(x)\ge 1/27$. Then $0<y<1/2$ and $y$ is irrational, by the [forward constraints](GRID.md#mathematical-certificate). A batch with integer endpoints $h>l$ establishes the implication
$$
 Dy<h\quad\Longrightarrow\quad Dy<l.
$$
All intermediate bounds are exact rational numbers. Only the batch endpoints need denominator $D$. A descending list with upper endpoint $D/2$, lower endpoint $0$ and no intervening gap contradicts $y>0$. Overlaps and equal endpoints are allowed.

Both checkers use the same [ordinary steps](PadicLittlewood/Segment.lean). They differ when the exponent byte equals 255.

* A row without a `depth` field uses the four [residue classes modulo 8](PREDECESSORS.md#2-four-simultaneous-checks-at-depth-three). The checker proves existence of a list satisfying `Fork.check`.
* A row with `depth` uses a tree of preceding doublings. The checker proves existence of a string satisfying `Antecedent.check`. The field `kind` selects a witness generator. In particular a `bridge` is a short string of ordinary steps and may occur with either checker.

## A tree of earlier iterates

[The common residue lemma](PREDECESSORS.md#1-one-common-residue) supplies one odd $r$ modulo $2^{40}$. For a node at depth $k$ put $t=2^k$ and let $0\le s<t$ be the offset. A bound stored at this node is conditional on $t\mid r+s$. The root is $(k,s)=(1,1)$. Splitting gives the two exhaustive cases $(k+1,s)$ and $(k+1,s+t)$.

At a denominator leaf take $d>0$ and choose $m$ nearest to $d(a/b+s)/t$ at the current frontier $a/b$. The signed center $c=tm-ds$ satisfies $c\equiv dr\bmod t$. Under the node condition,
$$
 t\le 27d\,|dy-c|.
$$
With $y<a/b\le (27dc+t)/(27d^2)$ the only possible side of the exclusion interval is
$$
 y<\frac{\max(0,27dc-t)}{27d^2}.
$$
Irrationality rules out equality. This argument needs only the upper-end test. The independent replay also checks that the proposed interval contains the frontier. For $d=1$ the stronger orbit estimate gives
$$
 y<\min\left(\frac{s}{t-1},\frac{t-s}{t+1}\right)
$$
by taking $c=-s$ and $c=t-s$.

The preorder stream encodes 0 for a split, 2 for the orbit estimate and 4 for a previously proved bound at the same depth and offset. The generator uses positive odd denominators for the other leaves. At a split the larger child bound is valid for both cases. A cached bound is a statement about $y$ conditional on a residue, so it stays true as the frontier decreases. [AntecedentProof.lean](PadicLittlewood/AntecedentProof.lean) proves the decoder invariant, the implication for a full batch and the mixed-list theorem. An empty cache lookup or a truncated tree cannot justify a step.

## Finding and checking witnesses

[The generator](search/antecedent.rs) probes continued-fraction denominators for $(a/D+s)/t$. The search can stop early or miss a good denominator without compromising the proof. In a row with `rounding` equal to `mesh` the generator keeps the low $k$ bits of $a$ and delays division until converting the jump to the original mesh. Earlier accepted rows retain their original recipe. An optional `gain` of $g$ asks for a tree jump greater than $2^g$ times the proposed ordinary jump. Neither the rounding recipe nor the gain appears in the mathematical statement.

During the search Lean rejected a proposed batch in original interval 7. Rounding the shifted point first had left the next proposed interval short of the exact rational frontier. The rejected stream was never entered in a journal. A corrected stream for the same endpoints passed both Lean and [independent integer replay](search/check_tree.py). Its SHA-256 begins `4629e8bfbb888fe9`.

The original 24 gaps are defined by the first 2,093 records of [the main checkpoint](results/grid27.jsonl). Sorting object keys, using compact JSON and ending every record with one LF gives SHA-256 `4d613aa5f2fb53c85e368d381b9506535e5a12d7624f9b671a3e68801f3712fb`. Their total length was $2596603165121217948608325927346080094/D$. Starting a search inside a gap can increase the number of open pieces. [The independent sweep](search/audit27.py) uses integer endpoints and reports the number of original intervals still affected separately from the number of pieces.

[The assembly script](search/finish27.py) preserves each journal. If two searches reach exactly the same batch, it checks both records and shares the proof once. For a complete cover it selects a descending chain, each time taking the farthest certified advance from the current endpoint. It imports the checked Lean modules, constructs the list proof, checks the exact endpoint chain by `decide +kernel` and reimports the resulting theorem at the expanded liminf formula.

## Trust boundary

The general implications `Antecedent.check_sound` and `Antecedent.bound` have only the standard dependencies `propext`, `Classical.choice` and `Quot.sound`. Each exported batch uses `native_decide`, which adds a native evaluation dependency and requires trust in the compiler and runtime. The final endpoint calculation uses kernel reduction alone. The audit compares the entire dependency list to the selected batch identifiers and the three standard axioms.

SHA-256 identifies the proposed bytes for reproduction. The equality tested by Lean concerns the actual decoded data. Neither hashes nor the search program supply mathematical premises. The Python replay uses signed centers, unbounded integer arithmetic and its own parsing of both formats. It provides an additional check and does not remove native dependencies from the Lean proof.

After a compute interruption, five incomplete files without journal entries were excluded. Another 31 journaled batches needed new public proof files. Each was regenerated from its recorded parameters and checked again by Lean. The 5,546-batch conditional checkpoint imported all 31 rebuilt modules. The [import audit](search/check_imports27.py) reads the exact paths from the Lean setup after duplicate removal and hashes all three public artifacts for each selected module. The assembly also checks the verifier version against its source and compiled libraries before invoking Lean.

The [final import audit](results/grid27-imports.log) found the same 18,918 hashes before and after the join. The selected chain used 30 rebuilt modules, including both instances where a second cache held an intact duplicate. The remaining rebuilt module was redundant. A second local assembly imported the same files and checked both statements again.

## Independent integer replay

The [second implementation](search/audit27.py) regenerated and replayed all 95,995,686,672 witness bytes for the selected chain. The two worker pools contributed 1,382 and 4,924 disjoint selected batches. Seven earlier replays were outside the final chain and were excluded. For each selected row, the replay checked the byte count and SHA-256, parsed the stream and tested the rational inequalities using Python integers. The witness generators are shared with the Lean run. The arithmetic and decoding in [the four-class checker](search/check_fork.py) and [the tree checker](search/check_tree.py) are separate implementations.

The [summary](results/grid27-replay.log) aggregates the [per-batch records](results/grid27-replay.jsonl) in final journal order. Matching all 6,306 identifiers, endpoints and step counts gave 16,937,285,069 ordinary steps, 323,885,499 four-class steps and 315,043,457 trees. Recomputing the union from these records left no uncovered interval.

The trees contain 8,185,287,530 internal splits and 8,500,330,987 leaves. These include 2,063,975,115 denominator tests, 111,168,633 orbit estimates and 6,325,187,239 previously established bounds. Of the denominator tests, 183,357,467 used a negative center. In every batch the leaf count equals the number of splits plus the number of trees. The LF-normalized record file has SHA-256 `8d0c733a4a861c4a3f046f8940b6e87ffb425488b2ef76559b5a5d0c1b7aca71`.

## Reproduction

The [standalone proof package](results/Proof27.zip) contains a smaller Lake project with the pinned dependencies, both checker implementations, the final journal, Lean statements and expected logs. Its 41 files total 1,395,375 bytes compressed. The archive SHA-256 is `bce83f294475ecad9abded86cb0263d54dc162e4f6266f78e6ba577cc94b508a`. The [packaging script](search/package27.py) builds it from source. The archive includes its own instructions and file hashes and omits compiled proofs and cached witnesses.

Use the [pinned project](README.md) from its root. The scripts use the Python standard library and Rust with no external crates. On Windows add `.exe` to each Rust output name and substitute the local Python executable for `python3`. The Rust executables can be built without CPU-specific options.

~~~sh
mkdir -p .work
lake build PadicLittlewood.Stream:dynlib PadicLittlewood.Fork:dynlib \
  PadicLittlewood.Antecedent:dynlib PadicLittlewood.AntecedentProof
rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs -o .work/grid3
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search \
  search/grid.rs -o .work/tree
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search --cfg tree_exact \
  search/grid.rs -o .work/tree_exact
rustc --edition=2021 -O -C overflow-checks=yes --cfg tree_search --cfg tree_exact \
  --cfg tree_quotients search/grid.rs -o .work/tree_fast
python3 -B search/test_finish27.py
~~~

For the running search, `python3 -B search/audit27.py --gap-report .work/gaps27-now.json` measures all locally available journals. The command `lake env python3 -B search/finish27.py --verify-progress` checks the conditional statement `remaining_suffices` with its list of still required proofs. It requires the original search caches.

The following commands use `results/grid27-all.jsonl`. The first checks coverage alone. The second regenerates the witnesses and builds each Lean theorem in a separate directory, then checks the join and the expanded statement. The third performs the separate arithmetic replay. Both full replays can take hours.

~~~sh
python3 -B search/finish27.py --audit
lake env python3 -B search/finish27.py --replay --fresh --jobs 4
python3 -B search/audit27.py --journal results/grid27-all.jsonl --all --jobs 4 \
  --out .work/replayed27.jsonl --gap-report .work/intervals27.json
~~~

For a fresh independent replay, choose a new output file. With an existing output file, the Python replay resumes from its completed records. The Lean replay can also resume by omitting `--fresh`. With all batch modules present, `--join` uses the replay cache and `--local-join` uses the original search caches. Both commands run through `lake env python3 -B search/finish27.py` and invoke Lean again.

# Checking a long binary interval cover

The [stronger $1/27$ proof](BOUND27.md) builds on the $1/26$ calculation documented here. It combines two predecessor checks in one Lean theorem.

**Verified on 1 January 2027.** The [assembled theorem](results/Combine26.lean) gives
$$
 L_2(x)<1/26\qquad\text{for every real }x.
$$
The [journal](results/grid26.jsonl) covers $[0,1/2]$ in 2,539 batches with 11,024,867,638 steps, 42,754,167,343 regenerable witness bytes and 118 bridges. The independent endpoint audit gives zero uncovered ranges. Lean checked each batch with native evaluation. The separate endpoint theorem reduces in the kernel and has no axioms. The [dependency log](results/grid26-axioms.log) for the combined result, `PadicLittlewood.Cover26.bound`, has 2,539 distinct native evaluation dependencies along with `propext`, `Classical.choice` and `Quot.sound`. These local results improve the $1/25$ entry of [Badziahin's Table 2](https://arxiv.org/pdf/2506.16860#page=7). There is no claim of optimality.

The generated source imports the batch modules built by the reproduction commands below. Those large temporary modules are outside the default Lake build.

## Mathematical certificate

For $L_2(x)=\liminf_q q|q|_2\Vert qx\Vert$ set $y=\liminf_k\Vert 2^k x\Vert$. The [real reduction and predecessor argument](RESULTS.md#proof-of-the-certificate-rule) show that $L_2(x)\ge 1/E$ would give an irrational $0<y<1/2$ satisfying the following constraints, with $t=2^n$ and $n,c\ge0$ integers.

* $y\le |ty-c|$.
* For $d\ge1$, $1/E\le (d/w)|tdy-c|$, with $w=2$ when $n=0$ and $d,c$ are both odd, and $w=1$ otherwise.

Consequently the following closed rational intervals exclude $y$.
$$
\left[\frac{c}{t+1},\frac{c}{t-1}\right]\quad(t>1),
\qquad
\left[\frac{Ecd-w}{Etd^2},\frac{Ecd+w}{Etd^2}\right].
$$
Equality at an endpoint is impossible by irrationality. The first kind uses code $(n,0)$, the second $(n,d)$. In both cases $c$ can be recovered by rounding the product at the current rational frontier to a nearest integer. If the interval contains the frontier, the assertion that $y$ is strictly below the frontier implies it is strictly below the left endpoint, clipped at zero.

For one batch set $D=2^{128}$ and use integers $0\le l<h\le D/2$. Starting at $h/D$, apply a finite stream of these transitions and require the last frontier to be at most $l/D$. Thus $y<h/D$ implies $y<l/D$. The internal frontiers are exact rationals and need not have denominator $D$. A chain of batches that starts at $D/2$ and reaches 0 without a gap contradicts $y>0$. Overlap is allowed.

## Search, checking and proof

1. [grid.rs](search/grid.rs) works with dyadic frontiers $a/D$. It tries descents and scans continued-fraction denominators of $2^n a/D$ for approximations. It rounds the distance advanced down and checks both dyadic endpoints with integer arithmetic. The check also verifies that the signed residuals refer to the same integer center. The continued-fraction cache affects the chosen candidates. The verifier does not assume they are optimal or that the scan is exhaustive.
2. When a dyadic step cannot make progress, [grid.py](search/grid.py) attempts a short bridge using arbitrary-precision rational arithmetic. If a gap cannot be bridged, the run is inconclusive. There is no rule for accepting a gap based on how small it is.
3. The candidate stream stores $n$ as one byte followed by $d$ in unsigned LEB128. [GridCheck.lean](GridCheck.lean) is a compiled executable that decodes these records and uses [advance](PadicLittlewood/Segment.lean) with arbitrary natural numbers. It checks the rational frontier after **each** move. A journal entry is written only on success. It records $E,h,l$, the step count, type of generator, byte count and SHA-256 digest. This keeps the journal small even when the stream is many gigabytes. A digest alone has no mathematical force.
4. [SegmentProof.lean](PadicLittlewood/SegmentProof.lean) proves the implications from a valid move, a valid batch and a gap-free list of valid batches to the strict bound for all reals. [Stream.lean](PadicLittlewood/Stream.lean) proves that acceptance by a constant-space fold gives an actual list of steps accepted by the batch predicate. The generic lemmas use only standard Lean axioms.
5. [native_grid.py](search/native_grid.py) regenerates the witness for every batch and checks its recorded endpoints, count and digest. It embeds the stream in a temporary Lean source, using one character per byte, and proves the existential batch assertion using `Stream.packed_sound` and `native_decide`. The digest is outside the Lean statement. Public proof modules are cached and can be regenerated from scratch.
6. [join_native.py](search/join_native.py) imports the public batch theorems and assembles the list of verified ranges. A balanced, parenthesized tree gives the same append order in the data and the proof. The endpoint coverage test uses `decide +kernel`. It applies `bound_of_joined`, prints the resulting theorem and inspects its axiom list. The final theorem has no unproved batch premises when this stage succeeds. It still relies on Lean's native evaluation mechanism once per batch in addition to the standard axioms.

## Reproduction

Run from the project root with the pinned Lean and Mathlib versions. The commands below use a POSIX shell and Python 3.10 or later. On Windows use the Python executable in the [main instructions](README.md#reproduce-the-numerical-bounds), use `.exe` for the Rust output and run the same Lake targets. No Python packages or external Rust crates are required.

~~~sh
mkdir -p .work
lake build gridCheck PadicLittlewood.Stream:dynlib PadicLittlewood.SegmentProof
rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs -o .work/grid
python3 -B search/grid.py 26 results/grid26.jsonl --audit
python3 -B search/grid.py 26 results/grid26.jsonl --sample 0
~~~

The audit checks the union of the logged ranges. The sample regenerates the first batch and passes it through the executable. Run the following for the full theorem, allowing several hours and considerable temporary disk I/O. A lower job count reduces peak memory use. The second command requires a complete cover.

~~~sh
python3 -B search/native_grid.py 26 results/grid26.jsonl --jobs 5 --fresh
lake env python3 -B search/join_native.py 26 results/grid26.jsonl
~~~

To try a small, independent run first, use an empty journal in a fresh directory.

~~~sh
mkdir -p .work/demo
python3 -B search/grid.py 18 .work/demo/grid18.jsonl --jobs 2 --bits 6 --batch 100000
python3 -B search/native_grid.py 18 .work/demo/grid18.jsonl --jobs 2
lake env python3 -B search/join_native.py 18 .work/demo/grid18.jsonl
~~~

For a new $E=26$ search use a fresh journal with `--jobs 8 --bits 10 --batch 5000000`. Running the same command again resumes from the remaining gaps. Batch order and partitions can depend on worker scheduling. Replay of any particular journal reconstructs each batch from the recorded high endpoint and step count.

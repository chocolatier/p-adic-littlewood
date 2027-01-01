# P-adic Littlewood research

**[Read the research catalogue](CATALOGUE.md)** for the precise statements, hypotheses, proof dependencies and reproduction steps. This is a research snapshot from 1 January 2027. The conjectured zero liminf remains open here.

* **Universal bounds.** For every real $x$, $\liminf_{n\to\infty} n|n|_2\|nx\|<1/27$. Here $\|y\|$ is distance to the nearest integer. The [Lean proof](BOUND27.md) uses 6,306 native decisions. A [separate integer replay](results/grid27-replay.log) checked all batches. [Ten odd primes](RESULTS.md) have separate strict bounds.
* **One base-5 number.** The [ordinary Lai–Sprang digit lift](CATALOGUE.md#b-the-base-5-lift) has a kernel-checked bound and a stronger bound from integer checks and digit returns. Unbounded middle valuations would give zero. The proved endpoint divisibility lies outside that window.
* **Dimension and returns.** [Fixed positive pair bounds](CATALOGUE.md#c-dimension-and-returns) give upper box dimension zero. The return-algebra obstruction assumes an exceptional number exists.

## Reproduce the numerical bounds

From the project root with Python 3.10+ and assertions enabled, check the saved records and the interval cover in seconds.

~~~sh
python -B checks/cover27.py
python -B search/test_finish27.py
python -B search/finish27.py --audit
~~~

These commands check recorded evidence. For witness regeneration, use the [standalone project](results/Proof27.zip) or the [full instructions](BOUND27.md#reproduction). Allow hours and space for generated files. For an odd prime, install Rust with a linker and run `python -B search/replay.py 13`. Add `--lean` to invoke Lean too, or omit `13` for the [whole manifest](results/covers.json). This regenerates missing files under `certificates/`.

## Lean and Mathlib

Use [Lean 4.37.1](lean-toolchain) and the [locked dependencies](lake-manifest.json). The [verification commands](CATALOGUE.md#verification) cover the library, separate Lean entry points and base-5 checks. The default build excludes the large generated proof.

This snapshot contains original research notes, code and computation records prepared with AI assistance. The catalogue distinguishes Lean results, exact computations, drafts, conditional implications and unsuccessful approaches. Literature references appear in the individual notes and [survey](SURVEY.md). No priority claim is intended. External libraries are fetched separately under their respective licenses.

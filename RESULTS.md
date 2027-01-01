# Exact small-prime bounds from finite covers

**Local computational result, 1 January 2027.** For the primes and denominators $E$ below, the certificates give

$$L_p(x)=\liminf_{q\to\infty} q|q|_p\|qx\| < \frac1E\qquad\text{for every real }x.$$

These improve the 2-adic bound and the nine odd-prime entries in [Badziahin's Tables 2–3](https://arxiv.org/pdf/2506.16860#page=7), with one extension to 31. No claim of priority, optimality or independent peer review is intended. These are positive upper bounds, so the zero conjecture remains open. The [tail-digit calculation for 2](TAIL-BOUND.md) has a different conclusion.

| Prime | Public bound | Local bound | Intervals | Lean replay |
|---:|---:|---:|---:|---|
| 2 | $1/25$ | **[$1/27$](BOUND27.md)** | 17,576,214,025 steps | 6,306 native checks and kernel join |
| 3 | $1/18$ | **$1/20$** | 54,413,788 | native |
| 5 | $1/15$ | **$1/17$** | 14,920,378 | native |
| 7 | $1/15$ | **$1/16$** | 17,763,769 | native |
| 11 | $1/13$ | **$1/14$** | 21,651,402 | native |
| 13 | $1/12$ | **$1/13$** | 8,660,199 | native |
| 17 | $1/12$ | **$1/13$** | 28,656,848 | native |
| 19 | $1/12$ | **$1/13$** | 46,740,640 | native |
| 23 | $1/11$ | **$1/12$** | 19,604,432 | native |
| 29 | $1/10$ | **$1/11$** | 20,029,604 | native |
| 31 | outside Table 3 | **$1/11$** | 39,697,511 | native |

The **ten odd-prime rows** use 272,138,571 intervals. The [manifest](results/covers.json) lists counts by type, file sizes and SHA-256 digests. Each passed a separate [Python check](search/check.py) and a [Lean native evaluation](results/native-replay.log).

The **binary row** uses the [final journal](results/grid27-all.jsonl), [Lean assembly](results/Combine27.lean) and [axiom report](results/grid27-axioms.log). The [reimport](results/Expanded27.lean) states the full liminf formula. A single step may examine a tree of earlier doublings. All 24 gaps in the original checkpoint are [closed](results/grid27-intervals.json). The endpoint check uses kernel reduction. The individual batches use native evaluation. A [separate integer replay](BOUND27.md#independent-integer-replay) verified the full chain. The [earlier $1/26$ proof](GRID.md) uses a one-step predecessor constraint and exact rational bridges.

## Proof of the certificate rule

This uses [Badziahin's minimum-orbit idea, §2](https://arxiv.org/pdf/2506.16860#page=2). We take the minimum on the set of subsequential limits. This gives the strict liminf statement directly, even at a threshold approached only in the limit.

Fix $x$ and set $z_k=\|p^k x\|$, $y=\liminf_k z_k$. Choose $k_i\to\infty$ with $z_{k_i}\to y$. We have $0\le y\le1/2$. Because $p^k x$ differs from $\pm z_k$ by an integer, for all integers $m,c\ge0$ we have $\|mp^k x\|\le |m z_k-c|$. For $t=p^n$, $n\ge0$, this gives the two simultaneous inequalities

$$y\le|ty-c|,\qquad L_p(x)\le d\,|tdy-c|\quad(d\ge1).$$

The first uses $z_{k_i+n}$. The second uses $q_i=p^{k_i+n}d\to\infty$ and $q_i|q_i|_p=d|d|_p\le d$. The subsequence defining $y$ is independent of $n,d,c$. No rate of convergence is needed.

Assume $L_p(x)\ge1/E$ where $E\ge2$ is an integer. Then $y$ is irrational, since $y=c/d$ would make the second right side zero with $n=0$. In particular $0<y<1/2$. Both of the following **closed** rational intervals exclude $y$. Interior points contradict the corresponding inequality and endpoints are rational.

1. For $t=p^n>1$ the **descent interval** is $[c/(t+1),c/(t-1)]$. Inside it $|ty-c|<y$.
2. For $t=p^n$ and $d\ge1$ the **approximation interval** is $[(Ecd-1)/(Etd^2),(Ecd+1)/(Etd^2)]$. Inside it $d|tdy-c|<1/E$.

Start at the frontier $a/b=1/2$. Require each interval to have left endpoint strictly below the frontier and right endpoint at least the frontier. Replace the frontier by the left endpoint, clipped at zero. By induction $y$ is strictly below every frontier. Reaching zero is a contradiction. This is an exhaustive cover of a continuum by rational inequalities. There is no grid or numerical tolerance.

## What the machine checks

The [Rust generator](search/cover.rs) tries a descent at each exponent and scans continued-fraction convergents of $p^n a/b$ for approximations. It uses a scale heuristic to limit the scan and fixed-size integer arithmetic with overflow checks. Any missed candidate is harmless to soundness. A stopped or partial run proves nothing.

Each record stores an exponent $n$ as one byte and $d$ in unsigned LEB128. Zero $d$ selects descent. The checker reconstructs $c$ by rounding $ta/b$ to the nearest integer for descent, with ties down, and $tda/b$ for approximation, with ties up. This convention matters at the initial frontier for odd primes. Only the following cross-products determine acceptance.

* For descent, require $t>1$, $(t-1)a\le cb$ and $cb<a(t+1)$. Continue at $c/(t+1)$.
* For approximation set $U=Ecd,\ V=Etd^2$. Require $Va\le(U+1)b$ and $\max(U-1,0)b<aV$. Continue at $\max(U-1,0)/V$.

Python keeps the final signed numerator, accepting a nonpositive value only at the end. Lean uses truncated natural subtraction and requires a final zero. Both enforce strict progress. The witnesses need not be reduced fractions. A hash authenticates a particular local byte sequence against the manifest, while the interval check establishes the mathematical conclusion.

## Verification boundary

* [Basic.lean](PadicLittlewood/Basic.lean) defines the actual real liminf using Mathlib's rational p-adic norm and proves the reduction above. [Cover.lean](PadicLittlewood/Cover.lean) proves `bound_of_check` for arbitrary prime $p$ and positive integer $E$. The theorem assumes only a list with a successful Boolean check. It makes no assumption about the program that found the list.
* [Example.lean](PadicLittlewood/Example.lean) gives two proofs using kernel reduction for $p=2,E=8$, with 29 and 14 steps. [Verify.lean](Verify.lean) lists the axioms and tests malformed certificates. The core and both examples use only the standard Lean axioms of propositional extensionality, classical choice and quotient soundness.
* The large instances were evaluated with `native_decide`. They additionally trust Lean's native computation mechanism, visible in [the recorded axiom output](results/native-replay.log). The [packing script](search/pack.py) only supplies a candidate list. The Lean theorem checks the list itself, so even a packing mistake cannot turn an invalid list into a valid proof unless the evaluation mechanism fails. Each instance is also independently checked with Python's arbitrary-size integers. See [reproduction instructions](README.md).
* The separate graph argument uses Rust and C++ and has no Lean certificate here.

## A useful refinement for 2

For the minimum $y$ above with $L_2(x)>0$, pass to a further subsequence on which $z_{k_i-1}$ tends to $w$. Then $w\ge y$, $w\in[0,1/2]$ and $\|2w\|=y$. Of the possibilities $w=y/2$ and $w=(1-y)/2$, positivity of $y$ rules out the first. For odd positive $d,c$ we obtain

$$L_2(x)\le d\left|dw-\frac{d-c}{2}\right|=\frac d2|dy-c|.$$

The nearest-integer argument also allows negative integer centers. This doubles the radius of the $n=0$ approximation intervals with $d,c$ odd. The pilot at $E=21$ used [24,978,689 steps](results/binary21.json) instead of [42,903,317](results/standard21.json), about 42% fewer. Both passed the independent integer check. The [binary lemma](PadicLittlewood/Binary.lean) proves the inequality by showing that along a suitable subsequence the closest integer to the doubled value must be odd. The [binary checker theorem](PadicLittlewood/Cover.lean) uses it, and the 24,978,689-step list also passed native evaluation in Lean. The odd-prime results above use only the original rules.

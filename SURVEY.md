# The p-adic Littlewood conjecture through 31 December 2026

**The one-prime, homogeneous conjecture appears open, even for 2.** I found no accepted proof, counterexample, or formal resolution. The most useful public numerical benchmark I located is Badziahin's small-prime table. The most relevant recent AI-assisted work studies doubling of continued fractions. The two benchmarks measure different things. This file reports the literature. [Our computations and proofs](RESULTS.md) are separate.

## What would count as a solution?

For a prime $p$, put $\|u\|=\min_{m\in\mathbb Z}|u-m|$ and $|q|_p=p^{-v_p(q)}$ for $q>0$. The [de Mathan–Teulié conjecture (2004)](https://doi.org/10.1007/s00605-003-0199-y) asks whether

$$L_p(x)=\liminf_{q\to\infty}q|q|_p\|qx\|=0 \qquad\text{for every real } x.$$

Rationals work by taking multiples of their denominator. For irrationals every finite list of products is strictly positive, so the assertion at zero is equivalent to vanishing of the infimum. Writing $q=p^k d$ with $p\nmid d$ gives the exact identity

$$\inf_{q\ge1}q|q|_p\|qx\|=\inf_{k\ge0}m(p^kx),\qquad m(z)=\inf_{d\ge1}d\|dz\|.$$

On the right one can allow *all* $d$ because extracting another power of $p$ can only lower the product. Hence a counterexample must be badly approximable, with the **same** lower bound for every $p^k x$. In particular unbounded partial quotients of $x$ alone settle that $x$ immediately.

Write $M(z)=\sup_{j\ge1}a_j(z)$ and $B(z)=\limsup_{j\to\infty}a_j(z)$ for simple continued fractions, excluding the integer part. With $c(z)=\liminf_{d\to\infty}d\|dz\|$, standard convergent estimates give

$$\frac{1}{M(z)+2}\le m(z)\le\frac1{M(z)},\qquad
\frac{1}{B(z)+2}\le c(z)\le\frac1{B(z)}.$$

See [Vitorino–Vukusic, §2](https://arxiv.org/pdf/2506.04110). The original question for irrational $x$ is equivalent to $\sup_k M(p^k x)=\infty$. The stronger target $\sup_k B(p^k x)=\infty$ asks for large digits arbitrarily far along a **fixed** continued fraction for each desired size. A single very large digit near the start of every new multiple might push $M$ up while leaving $B$ small.

In particular $L_2(x)<1/25$ forces $\sup_k M(2^kx)\ge24$ for irrational $x$. It does not supply the same lower bound on $\sup_k B(2^kx)$. For a fixed threshold, a single good denominator need not bound the liminf. A cover valid for every real number does transfer, via the orbit argument in [RESULTS.md](RESULTS.md).

## Public quantitative benchmarks

[Badziahin, *Estimating the Lower Limit in the p-Adic Littlewood Conjecture*](https://doi.org/10.1080/10586458.2025.2595008), [open text, Theorem 1 and Tables 2–3](https://arxiv.org/pdf/2506.16860), gives **strict** inequalities $L_p(x)<1/E$ for all real $x$. The last row is approximate only where marked.

| Prime $p$ | 2 | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Published $E$ | 25 | 18 | 15 | 15 | 13 | 12 | 12 | 12 | 11 | 10 |
| Intervals, millions | ≈7,370 | 3.526 | 0.837 | 4.082 | 3.871 | 1.328 | 3.810 | 8.580 | 3.675 | 4.806 |

* The [2016 Farey-interval computation](https://doi.org/10.1080/10586458.2015.1031356) reached $1/9$ for 2. The threshold $1/10$ was already costly in that approach, as [Badziahin's later Table 1](https://arxiv.org/pdf/2506.16860#page=1) illustrates.
* [Vitorino and Vukusic, Mathematika (2026)](https://doi.org/10.1112/mtk.70073) use a continued-fraction multiplication algorithm. They get $\sup_k M(2^k x)\ge15$ and $\sup_k B(2^k x)\ge5$. Their [SageMath code](https://github.com/dinisvit/computer_aided_2LC) and [Tables and problem list](https://arxiv.org/pdf/2506.04110) are useful starting points. Their quadratic examples explain why a bounded window of doublings need not immediately exhibit a large tail digit.
* [Blackman, Journal of Number Theory (2023)](https://www.sciencedirect.com/science/article/pii/S0022314X23000598) gives an [equivalent obstruction](https://arxiv.org/abs/2101.05112). Some fixed modulus $p^m$ must make every $p^k x$ an infinite loop, meaning that no positive semiconvergent denominator is divisible by that modulus. This is another route from divisibility to a symbolic problem.
* Badziahin's newer idea is to exclude a *minimum* of a closed orbit under $x\mapsto px\bmod1$. This allows intervals on which some iterate moves closer to zero, even if no exceptionally good approximation has been found there. For $p=2$ the paper reports about 44 h 41 min on 12 cores at $E=25$. The author explicitly says the odd-prime runs were exploratory. These are certified thresholds, with no implication of optimality.
* There is a useful distinction between lowering a constant and obtaining a rate for all $x$. [Badziahin and Velani, Theorem 1](https://arxiv.org/pdf/1007.1848) give a set of Hausdorff dimension one with $\liminf_q(\log q)(\log\log q)q|q|_p\|qx\|>0$. Thus an attempted proof forcing that weighted liminf to vanish for every $x$ asks for too much. This leaves the unweighted problem open.

**Local comparison, 1 January 2027.** The [binary cover](BOUND27.md) gives $L_2(x)<1/27$ and hence $\sup_k M(2^k x)\ge26$ for irrational $x$. The [other finite covers](RESULTS.md) also improve all nine odd-prime entries above. The proofs use Lean with native evaluation. The separate [tail calculation](TAIL-BOUND.md) gives $\sup_k B(2^kx)\ge18$, using a mathematical reduction and compiled graph checks outside Lean. These are project results under review.

## What is known about the exceptional set?

| Result | Consequence for an attempted counterexample |
|---|---|
| [de Mathan–Teulié (2004), summarized by Bugeaud, §2](https://www.numdam.org/article/PMB_2014___1_5_0.pdf#page=6) | Quadratic irrationals satisfy even $\liminf_q(\log q)q\lvert q\rvert_p\Vert qx\Vert<\infty$. Periodic continued fractions cannot furnish counterexamples. |
| [Bugeaud–Drmota–de Mathan (2007), Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82088#page=3) | Arbitrarily high powers of a single fixed finite continued-fraction word settle the conjecture. For badly approximable slopes the theorem also allows any fixed shift in the $p$-adic factor. |
| [Aka–Shapira, Theorem 1.2 and Corollary 2.10](https://arxiv.org/pdf/1201.1280#page=6) | For a real quadratic irrational, the frequencies of each fixed pattern in the periods of $p^k x$ converge to its Gauss measure. All sufficiently large $k$ therefore see that pattern infinitely often. |
| [Einsiedler–Kleinbock (2007), Theorem 1.1](https://arxiv.org/pdf/math/0506514) | For each prime the exceptional set lies in a countable union of sets of box dimension zero, hence has packing and Hausdorff dimension zero. This is compatible with an uncountable exceptional set. |
| [Bugeaud–Haynes–Velani (2011), Theorem 1](https://arxiv.org/pdf/0909.3923) | For almost all $x$, $\liminf_q(\log q)^2 q\lvert q\rvert_p\Vert qx\Vert=0$. The logarithmic factor is significant. The unweighted almost-everywhere statement already follows from unbounded partial quotients. |
| [Badziahin–Bugeaud–Einsiedler–Kleinbock (2015), Theorems 2.1, 2.3, 3.3](https://arxiv.org/pdf/1405.5545) | If $P(n)$ counts distinct length-$n$ blocks of the continued fraction of a counterexample, then $\log P(n)=o(n)$ but $P(n)-n\to\infty$. No tail can be recurrent. A recurrent tail also gives $c(mx)=O_x(1/m)$, a stronger conclusion needed for the $B$ problem. |
| [Badziahin, continued-fraction limit words, Theorems 1–3](https://arxiv.org/pdf/1406.3594) | Studies limit words together with a $p$-adic projective coordinate in the set called LMad. In particular Sturmian words cannot be limit words of a counterexample. Periodic words can occur in the auxiliary space, so merely finding cycles in a relaxation is insufficient. |
| [Blackman–Kristensen–Northey (2024), Theorems 2.1, 2.6, 2.11, 2.13](https://arxiv.org/pdf/2306.09853) | In **base $p$ digits**, arbitrarily long repetitions of exponent bounded above 2 by a fixed margin are excluded. If a counterexample exists, one can choose one with uniformly recurrent base-$p$ expansion. Every purely morphic binary expansion satisfies the 2-adic conjecture. This is a different coding from continued fractions. |
| [Badziahin–Pavlenkov–Zorin (August 2026 preprint), Theorem 2.2](https://arxiv.org/pdf/2608.22078) | If a counterexample exists, even its closed $p$-orbit has positive Hausdorff measure for $h(r)=1/\log(1/r)$. The exceptional set would have continuum cardinality. Ordinary dimension zero and this logarithmic lower bound can coexist. |
| [Bugeaud–de Mathan (2026), Theorems 1.1 and 1.2](https://arxiv.org/pdf/2507.16503#page=3) | For their simultaneous real and $p$-adic problem (EK+), if either coordinate is quadratic, a counterexample is possible only for roots of the same irreducible quadratic. Both directions are useful at limits of continued-fraction cuts. |

The strongest qualitative tension is between the two codings. Base-$p$ recurrence is available by taking a minimal subsystem. Eventual recurrence of the continued fraction would settle the chosen point. There is no general passage from the first recurrence to the second in these papers. Positive-entropy methods face the same difficulty because a survivor already has zero entropy in both codings.

## What changed with recent AI-assisted work?

The following distinctions use the authors' own disclosures. A repository entry or an executable check of selected steps does not certify a whole theorem.

**November 2026, tail digits.** [David Niedbala Giraudin, Hexagon 2611.00009v1](https://hexagonmath.org/2611.00009v1) reports $\sup_{k\ge0}B(2^kx)\ge12$ for every irrational $x$, improving 5. The record declares Claude Opus assistance and no human-checked parts. The [paper, §§3–6](https://hexagonmath.org/pdf/2611.00009v1) uses synchronized Raney transducers, then removes vertices without indefinite predecessors or successors. At digit cap 11 it reports only cycles after 31 doublings. This is a finite graph calculation for an infinite statement. The accompanying computation and the mathematical reduction need separate checks. See [our independent calculation](RESULTS.md).

**November–December 2026, entropy.** [Aka and Gonen Cohen, v2, Theorem 1.4 and AI declaration](https://arxiv.org/pdf/2611.15558) report that for badly approximable $x$ with positive continued-fraction entropy, each finite pattern occurs infinitely often in the continued fraction of $p^kx$ for every sufficiently large $k$ in a density-one set, with the cutoff depending on the pattern. The authors credit GPT-6-Astra with helping develop arguments and take responsibility for the proof. [Corollary 1.9](https://arxiv.org/pdf/2611.15558#page=5) answers Vitorino–Vukusic Problem 7. For every prime, even the larger exceptional set $\{x\notin\mathbb Q:\sup_k B(p^kx)<\infty\}$ has Hausdorff dimension zero. The remaining difficulty is zero entropy.

**A further elementary consequence of that preprint.** The same exceptional set has *packing* dimension zero. Indeed each member has a bounded alphabet of digits and $\lim_n n^{-1}\log P_x(n)=0$ by the corollary's proof. Fix $\eta>0$. Group the points by integer part, alphabet, some $n$ with $P_x(n)\le e^{\eta n}$, and the exact finite set of allowed $n$-blocks. There are countably many groups. In one such group there are at most $e^{\eta n k}$ possible prefixes of length $nk$, by tiling with $k$ blocks. The corresponding cylinders have length at most $1/q_{nk}^2\le C\varphi^{-2nk}$, since the denominators grow at least as fast as Fibonacci numbers and $\varphi=(1+\sqrt5)/2$. Consecutive scales have constant ratio for each fixed group. Its upper box dimension is at most $\eta/(2\log\varphi)$. Countable stability of packing dimension and $\eta\downarrow0$ give the claim. This deduction uses the preprint's entropy theorem and is separate from the authors' stated corollary.

**October 2026, metric approximation.** [Chow and Jones, Theorems 1.9 and 1.11](https://arxiv.org/pdf/2610.15809) use the OpenAI weak inhomogeneous Duffin–Schaeffer result. They treat fixed real shift and fixed integer shifts at the primes, with a divergence test involving $\sum_n\psi(n)(\log n)^k$ for $k$ primes. The exceptional null set can depend on those shifts. Contrast [Aka, Gorodnik, Vishe and Yifrach, v2, Theorem 1.1](https://arxiv.org/pdf/2609.26137), which gives the unweighted conclusion simultaneously for all real and $p$-adic shifts for almost every slope, and also for every quadratic irrational.

**27 December 2026, arbitrary multipliers.** [OpenAI Codex and Cinna Davis](https://itsdavis.com/solved-conjectures/results/continued-fraction-patterns-multiples/) report that, for badly approximable $x$, any prescribed finite word is recurrent in the continued fraction of some $nx$, with $n$ divisible by any prescribed integer. The site provides [partial Lean formalization](https://itsdavis.com/solved-conjectures/results/continued-fraction-patterns-multiples/formalization/). Their [perfect-power extension](https://itsdavis.com/solved-conjectures/results/continued-fraction-patterns-multiples/powers/) lets the base vary. These conclusions allow extra prime factors in $n$. The one-prime problem fixes the base $p$ before choosing an exponent.

**28 December 2026, four new deposits by Tuomas Peronvuo.** These [Hexagon records](https://hexagonmath.org/search?q=Littlewood) declare primarily AI-generated text and no parts checked and understood by a human. Treat the claims as leads pending audit.

* [Thue–Morse blocks](https://hexagonmath.org/2612.10101v1) would rule out arbitrarily long factors shared with the continued-fraction coding of Thue–Morse by two noncommuting blocks, via a projective obstruction for every prime. The new issue is occurrence as a *limit word*. A slope whose entire continued fraction is Thue–Morse was already covered by recurrence.
* [An inhomogeneous disproof](https://hexagonmath.org/2612.10100v1) uses $\lvert q-y_p\rvert_p$ for a particular $p$-adic unit $y_p$. In fact the proposed slope $x=\sum_{j\ge1}p^{-(2^j-1)}$ visibly satisfies the original conjecture. Take $q=p^{2^m-1}$, so $q|q|_p=1$ and the remaining fractional tail starts at $p^{-2^m}$. This distinguishes the two claims without relying on the preprint's proof.
* [Exceptional slopes of packing dimension zero](https://hexagonmath.org/2612.10102v1) concerns slopes admitting even one exceptional pair of shifts. Its finite $1/10$ checks have different quantifiers from the small-prime table.
* [Full-dimensional exceptional shift sets](https://hexagonmath.org/2612.10103v1) concerns shifts over particular Liouville slopes. A small set of slopes may carry large fibers of shifts.

## How quickly can one lower the bound?

Write $m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|bx\|$. There are three separate questions here.

* **Almost every slope in Lebesgue measure.** [Bugeaud, Haynes and Velani](https://arxiv.org/pdf/0909.3923) give the logarithmic-square weighted liminf stated above. An exceptional null set could still contain sets of positive Hausdorff dimension.
* **Outside a set of Hausdorff dimension zero.** [Einsiedler and Kleinbock](https://arxiv.org/pdf/math/0506514) settle unweighted vanishing in this sense. [Aka and Gonen Cohen](https://arxiv.org/pdf/2611.15558#page=5) address the stronger qualitative conclusion on tails. Neither statement specifies a decay rate in the maximum allowed denominator $Q$. A positive logarithmic Hausdorff measure [conditional on a counterexample](https://arxiv.org/pdf/2608.22078) concerns the size of that exceptional set.
* **A barrier even after removing a small exceptional set.** The [Badziahin–Velani construction, Theorem 1](https://arxiv.org/pdf/1007.1848#page=5) implies that $m_p(x,Q)\gg_x 1/(\log Q\log\log Q)$ for all large $Q$ on a set of Hausdorff dimension one. Indeed the weight increases eventually and finitely many initial denominators contribute a positive minimum there.

Our [local draft](SLIDING.md) proposes $\exp((\log\log Q)^\xi)m_p(x,Q)\to0$ outside a Hausdorff-dimension-zero set for every fixed $0<\xi<1$. It addresses the second question and allows every sufficiently large $Q$. I found no direct implication of that estimate in the works surveyed. The exponent and its proof are under review. [Lean verification](QUANTITATIVE-DIMENSION.md) so far addresses a fixed lower bound.

## Common false leads

* [Schleischitz, March 2026, Theorem 3.1](https://arxiv.org/pdf/2603.12611) disproves the uniform demand $Q\min_{1\le q\le Q}|q|_p\|qx\|\to0$. The original asks only for arbitrarily good individual $q$ with weight $q$. [The December follow-up](https://arxiv.org/abs/2612.23536) also concerns uniform variants.
* For two distinct primes the product $q|q|_p|q|_\ell\|qx\|$ has zero liminf for every $x$ by the two-multiplier dynamics in [Bugeaud's survey, Theorem 11](https://www.numdam.org/article/PMB_2014___1_5_0.pdf#page=7). Dropping a factor makes the desired inequality harder.
* [Lai and Sprang, June 2026, Theorem 1.2](https://arxiv.org/pdf/2606.00633) disprove the polynomial analogue for every irreducible $P(t)$ over fields of odd characteristic. This extends work including [Adiceam–Badziahin](https://arxiv.org/abs/2509.12826). The polynomial problem is a useful warning about extrapolating finite searches, with no direct counterexample over the reals.
* Littlewood polynomials, the two-real Littlewood conjecture, and a general pair consisting of a real and a $p$-adic slope are distinct problems. A result for one must be specialized with the correct quantifiers to count here.

## Scope of the search

I checked the original and survey literature linked above, arXiv records and paper text, journal listings, the [aiXiv problem index](https://aixiv.online/problems/p-adic-littlewood-conjecture), Hexagon including papers posted in the final week of December, and public code and formalization searches. Search terms included the mixed and de Mathan–Teulié names, $2$-adic bounds, the numerical thresholds, continued fractions, transducers, limit words and filters for AI and Lean work. The aiXiv entry for the tail-digit computation and the Hexagon deposit describe the same work. No claim of exhaustive coverage or publication priority is intended. Version labels refer to the records reviewed by the cutoff above.

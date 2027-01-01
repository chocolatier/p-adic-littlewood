# Track 3. What BBEK controls at every scale

## The short answer

**Yes, the real projection has upper box dimension zero.** In [Badziahin, Bugeaud, Einsiedler and Kleinbock, *Compositio Mathematica* 151 (2015), 1654, Theorem 4.2](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8) the second conclusion is about the *whole set of pairs*

$$
E_\varepsilon=\{(\alpha,\beta)\in[0,1]\times\mathbb Z_p:
\max(a,b)|a\alpha-b|\,|a\beta-b|_p\ge\varepsilon
\ \text{for all integers }a\ge1,\ b\ge0\}.
$$

For each fixed $\varepsilon>0$, (4.4) gives $\overline{\dim}_{\rm B}E_\varepsilon=0$. This is precisely the requested range, including $b=0$. On it $\max(a,b)=\max(|a|,|b|)$. The projection to either factor is 1-Lipschitz for the maximum metric. In particular

$$
\overline{\dim}_{\rm B}\{\alpha:\exists\beta,\ (\alpha,\beta)\in E_{C/2}\}=0
\qquad(C>0\text{ fixed}).
$$

The witness $\beta$ may vary with $\alpha$. The **first** conclusion of the theorem, involving a countable union, would be insufficient for this inference at a varying bound. The distinction matters since upper box dimension is only finitely stable.

Three ways to check the reading are the explicit real projection $\pi_\infty$ and cover for **all** large $n$ in the proof of Theorem 2.1 on the same journal page, the use of the full product unstable group on [p. 1657](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=11), and the limsup definition immediately before [Einsiedler–Kleinbock, Proposition 4.1](https://arxiv.org/pdf/math/0506514#page=11). The corresponding [BBEK preprint pages are 9–10](https://arxiv.org/pdf/1405.5545#page=9).

## Checking the chart at the continued-fraction cut

Use the notation of [the cut identity](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). Let $[\ell]=[u:v]$ be represented by a primitive row in $\mathbb Z_p^2$. For all nonzero integer pairs assume

$$
D_{\theta,\rho}(s,t)|us+vt|_p\ge C,\qquad
D_{\theta,\rho}(s,t)=\frac{|s+t\rho|\,|s-t\theta|}{\theta+\rho},
\quad \theta>1,\quad 0<\rho<1. \tag{1}
$$

For $C=\inf_{k\ge0}c(p^kx)>0$ the lower bound holds at **every simultaneous limit cut** of $x$. One only needs the easy direction of the cut identity. For fixed $z=(s,t)^{\mathsf T}$ and each fixed $k$ with $\ell z\equiv0\bmod p^k$, the denominators $Q_i=sq_{n_i}+tq_{n_i-1}$ are eventually divisible by $p^k$ and $|Q_i|\to\infty$ since the limiting $\rho$ is irrational. With $R_i$ the same combination of numerators, $|Q_i||Q_i x-R_i|\to D_{\theta,\rho}(s,t)$. Thus $p^k C\le D_{\theta,\rho}(s,t)$. Take the largest such $k$. An infinite valuation is impossible.

* If $|v|_p=1$, put $(s,t)=(a,b)$. For $a\ge1,b\ge0$ and $H=\max(a,b)$,
  $$
  D_{\theta,\rho}(a,b)=
  \frac{\theta(a+b\rho)}{\theta+\rho}|a/\theta-b|\le 2H|a/\theta-b|,
  \qquad |ua+vb|_p=|a(-u/v)-b|_p.
  $$
  Therefore $(1/\theta,-u/v)\in E_{C/2}$. The minus sign matters. The positive quotient printed in the display defining $B$ in BBEK's proof of Theorem 2.1 needs a sign change when converting the **plus** in their (4.2) to the **minus** in (4.4). This does not affect the real projection.
* If $|v|_p<1$, then $|u|_p=|v-u|_p=1$. At the **same cut**, take $(s,t)=(a-b,b)$. The signs $a,b\ge0$ give $|a-(1-\rho)b|\le H$. Since $(1+\theta)/(\theta+\rho)\le 2$,
  $$
  D_{\theta,\rho}(a-b,b)\le 2H|a/(1+\theta)-b|,\qquad
  |u(a-b)+vb|_p=|a(-u/(v-u))-b|_p.
  $$
  Thus $(1/(1+\theta),-u/(v-u))\in E_{C/2}$. This uses the full integer-vector bound (1) because $a-b$ can be negative. It does not assert that $-u/v$ is integral here.

Thus all the limiting forward values belong to
$$
P\ \cup\ g(P\cap[0,1/2]),\qquad
P=\pi_\infty E_{C/2},\qquad g(y)=\frac{y}{1-y}.
$$
Indeed $g(1/(1+\theta))=1/\theta$ and $g$ is 4-Lipschitz on $[0,1/2]$. This proves zero upper box dimension even for an arbitrary collection of individual cuts satisfying (1) at the same $C$. There is no need to advance the cut, to bound the alphabet separately or to assume recurrence. For the backward endpoint when $u$ is a unit, $(s,t)=(-b,a)$ also gives $(\rho,v/u)\in E_{C/2}$ since $(b+a\theta)/(\theta+\rho)\le 2H$.

### Formal verification

**The fixed-bound pair theorem is proved in Lean.** With `import PadicLittlewood.TrackThree` and `open PadicLittlewood.TrackThree`, the theorem `uniformBBEK p` supplies `UniformBBEK p` for every prime $p$. The explicit form `fixedPairs_zero p ε hε` gives `ZeroBox (fixedPairs p ε)` for `hε : 0 < ε`. This includes the test $b=0$. Each cover works for the whole pair set at that bound.

[TrackThree.lean](PadicLittlewood/TrackThree.lean) exports the direct theorems. [TrackThreeBase.lean](PadicLittlewood/TrackThreeBase.lean) defines `fixedPairs` with exactly the quantifiers above. It represents $\mathbb Z_p$ by the closed unit ball in $\mathbb Q_p$. The definition `ZeroBox` requires, for each real $\delta>0$, covers with $N(r)r^\delta$ bounded at **all** radii $0<r\le1$. Centers may be external. The original implications from the pair bound remain available with the suffix `_of_uniformBBEK`.

* `forward_chart` and `shear_chart` verify both signs, the domain and the constant $C/2$ from (1).
* [SectorProjection](PadicLittlewood/SectorProjection.lean) proves `fixedPairs_real_zero` for the entire real projection. The lift to a projective row may vary with the input. `forwardValues_zero` then combines the two charts.
* [RegularEntropy](PadicLittlewood/RegularEntropy.lean) gives a direct proof for one expansion. `regular_forward_zero` takes only $C_p(x)>0$ and `regular_forward_zero_of_lowerLimit_pos` takes only $L_p(x)>0$, with primality implicit. `regular_word_entropy_zero` counts all blocks of the input, including those which occur only finitely often.

**Why the periodic argument alone does not suffice.** Excluding a periodic limit constrains repetitions of a fixed word. A covering estimate has to count distinct words as their lengths grow. Even the finite residue argument with identical margins supplies no linear bound on the margin length needed at a prescribed depth. The [finite entropy proof](ENTROPY.md) uses two different facts about the same cut bound.

1. A row ball always misses a descendant at a fixed relative depth. Conditional on a parent and the relevant matrix residue, the action on descendants is affine. [AffineEntropy](PadicLittlewood/AffineEntropy.lean) and [ConditionalAffine](PadicLittlewood/ConditionalAffine.lean) bound the entropy of the next translation digit by the mutual information with the input and output, up to an arbitrarily small error.
2. For two specified projective endpoints at depth linear in $n$, [PathCollision](PadicLittlewood/PathCollision.lean) bounds the number of length-$n$ spellings by $p^8(4Mn+5)$ for digit cap $M$. This is a projective bound, so different scalar representatives are allowed.

[InformationBound](PadicLittlewood/InformationBound.lean) sums the estimates across depths and consecutive blocks. [InformationLimit](PadicLittlewood/InformationLimit.lean) first lets the block length grow at fixed error. [FamilyEntropy](PadicLittlewood/FamilyEntropy.lean) transfers the zero rate from arbitrarily late blocks to all prefixes, using one cutoff per tile length across the entire family. [BlockEntropy](PadicLittlewood/BlockEntropy.lean) converts the word counts to covers at every radius.

**The second projection.** [SectorCover](PadicLittlewood/SectorCover.lean) takes a common prefix of length $2(pk+d)$ at target depth $k$. [SectorBalance](PadicLittlewood/SectorBalance.lean) ensures the shifted kernels have no short nonzero column below a fixed multiple of $p^{k/2}$, and [SectorShift](PadicLittlewood/SectorShift.lean) keeps a uniform sector bound. Equal prefixes and equal shifted projective codes determine the original $p$-adic coordinate modulo $p^k$. The prefix count costs $\exp(o(k))$ by the real argument.

[BalancedCount](PadicLittlewood/BalancedCount.lean) bounds the number of shifted codes. [BalancedWitness](PadicLittlewood/BalancedWitness.lean) attaches a short integral basis and two real coordinates to each code. Both coordinates satisfy fixed sector tests. Grouping them into pairs of intervals of diameter $p^{-6k}$ costs $\exp(o(k))$. Within each group [SectorAlignment](PadicLittlewood/SectorAlignment.lean) proves exact commutation and excludes singular differences. [TracePacking](PadicLittlewood/TracePacking.lean) bounds the multiplicity by a constant times $k+1$. The resulting theorem `fixedPairs_padic_zero` combines with `fixedPairs_real_zero` using the maximum product metric.

The checks in [VerifyTrackThree](VerifyTrackThree.lean) print the public types and their axioms. The final pair theorem uses only `propext`, `Classical.choice` and `Quot.sound`. The quantitative bounds and the return criteria below are available through the umbrella import `PadicLittlewood`. The [three scans](RETURN-ALGEBRA.md#4-computing-the-index-with-one-pair) use the separate import `PadicLittlewood.ScanBasis`. From the project root run

```sh
lake build PadicLittlewood PadicLittlewood.FillingResidues PadicLittlewood.FourthWords PadicLittlewood.RowCrossing PadicLittlewood.ScanBasis
lake env lean -DautoImplicit=false VerifyTrackThree.lean
lake env lean -DautoImplicit=false Verify.lean
```

### Checks on the proof in print

These details concern [BBEK §§4–5, pp. 1654–1657](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8). They do not change the uniform statement.

1. In Proposition 5.1, use $\delta=(\varepsilon/2)^{1/3}$ throughout, including at the end of §5. One may decrease $\varepsilon$ to lie in $(0,1)$. The proof gives the strict bound $2\delta^3=\varepsilon$ on a putative witness. The two endpoints $\alpha=0,1$ are excluded by $(a,b)=(1,0),(1,1)$ respectively.
2. In the short-vector argument the needed implication is $a=0\Rightarrow b=0$. Indeed the integral pair satisfies $|a\alpha-b|<1$, since $e^tp^{-n}\ge1$. Change the simultaneous sign to have $a>0$. Then $b\ge0$ follows, and $b=0$ is allowed. No reverse implication is needed.
3. The measure statement needed at the end of §5 excludes invariant ergodic measures **of positive entropy** supported on the compact set. Theorem 5.2 gives exactly that exclusion since the Haar measure has full support. It is unnecessary to exclude all invariant probabilities.

## A stronger local bound for limiting rows

The [Lean proof](PadicLittlewood/RelativeRows.lean) of the local bound uses a shared short basis and the uniform balanced count. The argument below gives a second derivation via the pair theorem. It uses (1) for **all** integral vectors, a stronger input than membership in $E_\varepsilon$ alone. It gives a restriction on branching even very deep inside a tiny residue ball.

Let $K_C$ consist of all primitive projective rows admitting some $\theta>1$, $0<\rho<1$ satisfying (1). Give rows the metric $d_p(r,s)=|\det(r,s)|_p$ using primitive representatives. Write $U_h(r)$ for their common residue ball modulo $p^h$. Then

$$
\sup_{h\ge1,\,r\in K_C}
\#\{[\ell]\bmod p^{h+j}:[\ell]\in K_C\cap U_h(r)\}
=\exp(o(j))\quad (j\to\infty) \tag{2}
$$

when $K_C$ is nonempty. In metric terminology $K_C$ has **Assouad dimension zero**. The uniformity in the starting depth $h$ is essential. Ordinary upper box dimension alone would not imply (2).

**Proof.** Put $N=p^h$. All rows in the ball define the same index-$N$ lattice
$$
\Lambda=\{z\in\mathbb Z^2:rz\equiv0\bmod N\}.
$$
Every nonzero $z\in\Lambda$ has $\|z\|_\infty\ge\sqrt{CN/2}$ by $D(z)\le 2\|z\|_\infty^2$. Consequently $\Lambda$ has an integral basis matrix $U$ with entries $O_C(\sqrt N)$. Indeed a shortest Euclidean vector $v_1$ has length $O(\sqrt N)$ by pigeonholing a square of integer points in the $N$ cosets. It is primitive in $\Lambda$. Complete it to a basis and subtract a multiple of $v_1$ so the second vector has parallel component at most $\|v_1\|/2$ and perpendicular component $N/\|v_1\|$.

For each row in the ball the new row $r'=N^{-1}\ell U$ is integral and primitive at $p$. The ideal $\ell\Lambda$ over $\mathbb Z_p$ is $p^h\mathbb Z_p$, as seen by using $p^he_i$ at a unit coordinate. The determinant formula gives
$$
d_p(r'_1,r'_2)=p^h d_p(\ell_1,\ell_2).
$$
The **same** $U$ is used throughout the ball. Substituting $Uz$ in (1) gives
$$
C\le \frac{D_{\theta,\rho}(Uz)}{N}|r'z|_p
\le M_C\|z\|_\infty\,|Lz|\,|r'z|_p \tag{3}
$$
for a real row $L$ of maximum norm 1 and a constant $M_C$ independent of the ball. Indeed factor $D$ using the rows $(1,\rho)$ and $(1,-\theta)/(\theta+\rho)$, each of maximum norm at most 1. Multiply each by $U/\sqrt N$, normalize one, and bound the other by a constant times $\|z\|_\infty$.

To use BBEK, among $e_1,e_2,e_1+e_2$ at least two vectors $f$ have $r'f$ a unit. These two form a unimodular basis, so one has $|Lf|\ge1/2$. Use that one as the second column and the other as the first. Add a bounded integral multiple of the second to the first so that minus the ratio of first to second real coefficients lies in $[0,1]$. The resulting matrices $V$ form a fixed finite set. With $z=V(a,b)^{\mathsf T}$, (3) puts the pair
$$
\left(-\frac{(LV)_1}{(LV)_2},-\frac{(r'V)_1}{(r'V)_2}\right)
\quad\text{in }E_{\varepsilon_C}
$$
for some $\varepsilon_C>0$ independent of $h,r,\ell$. The second denominator is a unit. The coordinate chart is an isometry and each $V$ acts isometrically. The finitely many inverse images of the $p$-adic projection have together $\exp(o(j))$ residues modulo $p^j$. Undoing the distance rescaling proves (2). $\square$

For comparison, [Peronvuo, Proposition 6](https://hexagonmath.org/pdf/2612.10101v1#page=6) uses BBEK to bound the global number of projective residues for forward trajectories. The [parallel rescaling proof](lifting/substitutions/ZOOM.md) also gives the relative bound starting just from a forward word and its row estimates. With three distinct rows tracking one word it controls the prefix matrices themselves. Nothing in either dimension calculation by itself excludes an infinite sparse set.

## What a single exceptional input would force

Write $C=C_p(x)$ for `tailConstant p x`. Since $0\le L_p(x)\le C$, the following consequences apply in particular to a counterexample with $L_p(x)>0$.

**A whole Cantor set at one bound.** If $C>0$, [PerfectReturns](PadicLittlewood/PerfectReturns.lean) proves `TrackThree.exceptional_cantor`. There is a continuous injection
$$
\{0,1\}^{\mathbb N}\longrightarrow
\operatorname{pr}_2(E_{C/2})\subseteq\mathbb Q_p .
$$
Thus countability of the second projection for every fixed positive bound would suffice for vanishing, as formalized in `zero_of_countable_projection`. The injection concerns the auxiliary pairs. It does not construct new counterexamples $x$. Even a compact uncountable set can have upper box dimension zero.

**Where the choices come from.** [RecurrentCut](PadicLittlewood/RecurrentCut.lean) selects a single limit cut $L$ using an idempotent ultrafilter of backward shifts. Finite observations include both suffixes and denominator residues. An ordinary cofinal subsequence realizes those observations at $L$. A backward shift can repeat any finite list of observations while preserving a prescribed residue depth. The quadratic-row exclusion prevents a nonempty positive word from fixing the projective row exactly. There is therefore a finite last depth of agreement. This gives `Returns.extendible_cut` and arbitrarily long chains, even if the original digit sequence has no recurrent tail.

For the Cantor conclusion, take all finite legal chains at that cut and move backwards through their selected words. Adding a deeper word produces a different projective row as close as desired. Inside the same depth-one ball the choice between the ordinary and sheared charts stays constant, and distance in the chosen chart equals the norm of the row determinant. The resulting set of second coordinates has no isolated points. Its closure remains in the projection since $E_{C/2}$ is compact. The perfect-set theorem gives the injection.

**How sparse the choices must be.** In [ReturnDepths](PadicLittlewood/ReturnDepths.lean), `Legal` requires every ordered subconcatenation to occur immediately before each chosen cut along its defining subsequence. `Chain` records strictly increasing last depths of agreement in $[h,h+j)$. For $t$ possible terminal rows, a permutation at each step compensates for the movement of the rows at the agreed depth. At least one component changes at the next digit. Reading the first different choice separates all $2^m$ resulting tuples for $m$ steps. This avoids assuming that arbitrary elements of the matrix group are legal.

[RelativeRows](PadicLittlewood/RelativeRows.lean) uses one short kernel basis for the whole starting ball, recording two bits for its signed column order. It applies the balanced count from the proof of the pair theorem to the rescaled rows. The [quantitative estimate](PadicLittlewood/RelativeRate.lean) and [tuple count](PadicLittlewood/ReturnRate.lean) give constants $K>0$ and $0<\sigma<1$ independent of $h,j,t$ such that
$$
m\le t K j^{1-\sigma}\qquad(h,j\ge1).
$$
In particular, [ReturnLog](PadicLittlewood/ReturnLog.lean) rules out a linear number of choices in windows of width $O(N\log N)$ at fixed $t$. [CountWindows](PadicLittlewood/CountWindows.lean) verifies this contradiction for depth increments controlled by valuations of a primitive two-component column satisfying `CountWindow`. The column and its transition estimates are additional hypotheses. [CountProducts](PadicLittlewood/CountProducts.lean) supplies a sufficient matrix criterion. [ReturnExceptions](PadicLittlewood/ReturnExceptions.lean) allows unrestricted jumps at zero entries when the selected depths are marked by the column sequence.

**The missing bound.** [ReturnGap](PadicLittlewood/ReturnGap.lean) proves `Returns.recurrent_delays`. At one extendible cut, for every fixed natural $B$ and all sufficiently large $N$, start at any depth $h\ge1$ and allow $D=B(1+\lfloor\log_2 N\rfloor)$ digits per choice. Some chain reachable within this allowance stops before $N$ choices. Every next legal separation costs more than $D$ digits, although a later separation exists. The cost counts the separating digit itself. This is an existence statement about a reachable chain. It does not bound every extension from above. A way to build sufficiently many choices with controlled total depth, or a proof that the projected Cantor set is impossible, would close the gap.

## First returns and the missing depth estimate

**The finite estimate.** [FirstDepth](PadicLittlewood/FirstDepth.lean) proves `first_depth`. At a single cut, let $m$ be the total length of the history already chosen, $H$ the next allowed depth, $M$ the integral digit bound and $b$ a forbidden recurrent power. Let $R$ count recurrent joint labels consisting of the last $m$ digits and the depth-$H$ projective code. A search through
$$
D=2(m+1)(m+2)(H+1)(H+2)bR
$$
digits gives an extension. The first available separating depth $k$ satisfies
$$
p^k\le (M+1)^{2\max(0,D-m-1)}.
$$
An extension with this depth bound and length at most $D$ also exists. These can be different extensions. [ReturnLength](PadicLittlewood/ReturnLength.lean) shows why iterating the estimate is expensive. At a single terminal cut the $2^N$ subchoices have distinct lengths, so $m\ge 2^N-1$ after $N$ choices.

**Minimizing the depth.** Let $r$ be the limiting denominator row at a cut $L$. Start with the empty suffix $s_0$. At level $i$ consider every word $w$ for which $s_iw$ is a past of $L$ and $P(w)\equiv I\bmod p^2$. Here a past means a suffix seen eventually along the subsequence defining $L$. Define $d_i$ as the largest depth through which **all** these words preserve the projective code of $r$. Choose any $u_i$ that moves it at $d_i+1$ and put $s_{i+1}=s_i u_i$. Overlaps are allowed. [TerminalSupply](PadicLittlewood/TerminalSupply.lean) gives the repeated pasts under $C>0$, and [GreedySupply](PadicLittlewood/GreedySupply.lean) proves this process can run forever. The minimum is over separating depths, with no minimization of word length.

Choose $a$ with $2p^{-a-1}<C$ and put $q=p^{2a+1}$. The return sets decrease along this process. If their common depth stays at $k$ for $q$ steps, the nested sets of genuine suffix codes at depth $k+2a+1$ must stabilize at some step. At that step the moving return acts on the stabilized set. Its orbit contradicts the omitted direction at the cut. Thus $d_{i+q}>d_i$.

[GreedyDepth](PadicLittlewood/GreedyDepth.lean) extracts exactly $N$ independent legal choices from every $qN$ steps. Selecting words at indices $i,i+q,\ldots,i+(N-1)q$ gives strict depth increases. Every ordered subconcatenation of the selected words is a genuine suffix. [GreedyEndpoint](PadicLittlewood/GreedyEndpoint.lean) gives the quantitative obstruction, uniformly in $i$ and in tie breaking, for constants $K>0$ and $0<\sigma<1$,
$$
N\le K(d_{i+qN}-d_i)^{1-\sigma}.
$$
In particular, for each fixed $B$ and all sufficiently large $N$ the increase exceeds $BN(1+\lfloor\log_2N\rfloor)$. This is a **necessary consequence** of positive $C$. To get a contradiction one still needs an independent upper estimate for some such windows.

**One arithmetic target.** Put $H=d_i+BN(1+\lfloor\log_2 N\rfloor)+1$. Use any returns to $s_{i+qN}$ in the class above. For each pair $u,v$ form $P(u)P(v)-P(v)P(u)$. Choose two columns from the integral span of all such columns and call the resulting matrix $U$. A primitive common fixed row modulo $p^H$ annihilates $U$ there. For every common divisor $c$ of its entries this gives $p^H c\mid\det U$, even when $p\mid c$. A **single failure** forces $d_{i+qN}<H$. The theorem `zero_of_greedy_tests` gives the precise quantifiers, allowing the initial level and process to vary. Noncommutation gives a nonzero determinant for a pair of positive words, but supplies no upper bound of the required order on its valuation.

There is also a two-word construction. Successive shifts $u$ and $vu$ give a past $uvu$. The next two words both end in this entire past. [TerminalSupply](PadicLittlewood/TerminalSupply.lean) proves existence of a system of such noncommuting pairs with nondecreasing common depths. [SystemDivisor](PadicLittlewood/SystemDivisor.lean) proves the corresponding single-endpoint test. Only terminal suffixes are prescribed. The stronger [tower construction](PadicLittlewood/TileTower.lean) assumes a decomposition of every higher word into lower words. [SplitExclusion](PadicLittlewood/SplitExclusion.lean) rules out the specified runs with an infinite-order split limit and controlled count updates. These extra hypotheses have not been deduced for every input.

[TowerRate](PadicLittlewood/TowerRate.lean) gives a power bound on the number of levels in a depth window under the tower and positivity hypotheses. The proof tracks the action of products modulo $p^2$ using up to $p^8$ terminal rows. [EscapeRate](PadicLittlewood/EscapeRate.lean) gives a different test without monotonicity of depths. At absolute depth $H=O(N\log N)$, a positive fraction of levels with two products of boundedly many tiles, both congruent to the identity modulo $p^2$ and failing the determinant test as a pair, suffices for vanishing. This test uses absolute depth, whereas the greedy estimate allows an arbitrary starting depth.

**Changing cuts at each branch.** [AdaptiveReturn](PadicLittlewood/AdaptiveReturn.lean) allows branches to choose unrelated genuine cuts. In any starting cylinder and for $N$ blocks of width $1\le D\le B(1+\lfloor\log_2N\rfloor)$, some path has only $o(N)$ blocks with multiple lifts. The path can depend on the window. If every path split at least $s$ times, there would be at least $2^s$ leaves, even when split levels differ among paths.

[FirstVisits](PadicLittlewood/FirstVisits.lean) characterizes a split by arbitrarily late **consecutive** visits to the coarse denominator label with distinct fine labels. [AdaptiveLoops](PadicLittlewood/AdaptiveLoops.lean) gives a common time cutoff for all the other blocks. Every later interval between visits preserves the fine code. [LoopMinors](PadicLittlewood/LoopMinors.lean) applies the mixed determinant test to these intervals. A positive fraction of splitting blocks along every late visit to one recurrent base label for arbitrarily large windows would suffice. Showing this lower bound is another open route.

### The exact first failed test

[GreedyWindow](PadicLittlewood/GreedyWindow.lean) removes the stride from the hypothesis. For a fixed natural $B$, set
$$
T=d_i+Bn(1+\lfloor\log_2 n\rfloor),\qquad W=\operatorname{shifts}(L,s_{i+n}).
$$
The theorem `zero_of_final_failure` gives vanishing of both the tail constant and the lower limit if `FailsAt` holds for $W$ at $T+1$ for arbitrarily large $n$. The cut, starting index and tie choices can vary with $n$. Indeed a failure gives $d_{i+n}\le T$. Under $C>0$, keeping $\lfloor n/q\rfloor$ choices still gives a positive fraction of $n$ for large $n$. The proof chooses $q$ after assuming positivity.

**Three words suffice.** For each pair of words in $W$ take the columns of its additive commutator. Choose a column $p^e(a,b)^t$ with the least common $p$-valuation $e$ among nonzero columns. Thus at least one of $a,b$ is a unit modulo $p$. By [MinorPivot](PadicLittlewood/MinorPivot.lean), failure at $H>0$ is equivalent to finding a second column $(X,Y)^t$ with $p^H\nmid aY-bX$. The two pairs can differ. The direct argument in [GreedyFinite](PadicLittlewood/GreedyFinite.lean) gives four words. [ReturnBasis](PadicLittlewood/ReturnBasis.lean) reduces the family modulo scalar matrices, using a common denominator prime to $p$. The theorem `three_words` in [GreedyTriple](PadicLittlewood/GreedyTriple.lean) therefore allows normalization within a subfamily of at most three words. A successful witness requires no check of the other shifts.

**The first failure is finite under positive $C$.** At each greedy suffix the power bound gives a noncommuting pair. [NullMotion](PadicLittlewood/NullMotion.lean) proves that a primitive row annihilating all commutators continues to annihilate them after multiplication by any generator. If the test passes at $H$, the normalized pivot $v=(a,b)^t$ therefore satisfies $p^{H-e}\mid\det(v,P(w)v)$ for every shift $w$ when $H\ge e$. A nonempty positive word has no rational eigenline. For the chosen shift $u_j$ at level $j$, [GreedyPivot](PadicLittlewood/GreedyPivot.lean) and [GreedyGain](PadicLittlewood/GreedyGain.lean) give a last passing depth $k_j$ with
$$
d_j+2\le k_j
=\min_{aY-bX\ne0} v_p(aY-bX)
\le e+v_p\!\left(\det(v,P(u_j)v)\right).
$$
The minimum runs over raw commutator columns. The extra two digits on the left follow by writing each shift matrix as $I+p^2 U$ before applying the row commutator identity. The first failure occurs at $k_j+1$.

**A direct determinant test.** For three arbitrary shifts let $\Delta$ be the determinant whose rows are $(G_{00}-G_{11},G_{01},G_{10})$ for their three product matrices $G$. For any nonzero common divisor $c$ of the first coordinates, [VolumeMinor](PadicLittlewood/VolumeMinor.lean) proves
$$
p^H c\nmid\Delta\quad\Longrightarrow\quad\operatorname{FailsAt}(p,H,W).
$$
The cyclic sum of the three commutators weighted by the opposite diagonal differences is $\Delta\,\mathrm{diag}(1,-1)$. Dividing the weights by $c$ gives the required mixed minor. In particular $c=p^2$ is always available for tagged shifts. For a full word basis at level $j$, positive $C$ implies $d_j+2\le k_j\le v_p(\Delta)-2$. The determinant test is sufficient and need not detect the first failure.

[ReturnRank](PadicLittlewood/ReturnRank.lean) shows that every **spanning** word basis at a greedy suffix has exactly three members under positive $C$. A witness to an individual failure need not span. [PairBasis](PadicLittlewood/PairBasis.lean) spans formal products using words of one or two tiles. [GreedyTransition](PadicLittlewood/GreedyTransition.lean) bounds the greedy depth increase by the valuation of the transition determinant less common $p$-content of the adjugate. A bound of order $n\log n$ on this cost for arbitrarily long windows would suffice for vanishing.

**Finite search at one cut.** [GreedyRadius](PadicLittlewood/GreedyRadius.lean) gives a recurrent cut with a common recurrence radius function $D$ under $C>0$. For a suffix of length $m$ at this cut, [VisitFold](PadicLittlewood/VisitFold.lean) and `finite_tests` reduce the entire calculation to actual shifts of length at most
$$
R(m)=D(m)+1+D(m+D(m)+1).
$$
By `Greedy.short_triple`, at most three words from this finite set determine the test simultaneously for every $H$. The same words detect the first movement of every primitive row, including the greedy movement at $d_i+1$. The compression preserves these tests without bounding the integer coefficients or the number of tiles in a literal decomposition. It gives no estimate of $k_{i+n}-d_i$ in terms of $n$ alone.

**Fixed-cut alternative.** [PastFixation](PadicLittlewood/PastFixation.lean) proves that for each fixed limit cut $L$ and depth $H$, positive $C$ forces all tagged shifts of every sufficiently long past suffix at $L$ to preserve the code through $H$. Thus failed visit-minor tests at a single fixed $H>0$ on arbitrarily long suffixes of the same cut would imply vanishing. Unequal folded parallel labels on such suffixes also suffice. Neither test requires a recurrence hypothesis. The length threshold can depend on $L$ and $H$.

For a full past with ordinary recurrence radius $B(m+1)$, [LabelRadius](PadicLittlewood/LabelRadius.lean) bounds the recurrence radius with the matrix label modulo $p^2$ by $(B+2)^{p^8}(m+1)$.

**Automatic towers.** Under $C>0$, [VisitTower](PadicLittlewood/VisitTower.lean) supplies a recurrent cut at which every starting suffix extends to a tower. The extra hypothesis of a linear recurrence radius gives uniform bounds on the number of tiles per level and the number of lower tiles in each transition. [PastModulus](PadicLittlewood/PastModulus.lean) also proves that for a linearly recurrent full past, a common past of length $b^n$ and equal matrix tags determine the earlier projective code through depths $k$ with $k-2\le(n/K)^\gamma$, for suitable $b>1$, $K>0$, $\gamma>1$.

[TowerMinorRate](PadicLittlewood/TowerMinorRate.lean) combines the automatic construction with [TowerUniform](PadicLittlewood/TowerUniform.lean) without a linear recurrence assumption. Write $z_s$ for the chosen suffix and $d_s$ for the exact tag depth of its level. A failure at depth $H$ among any shifts of $z_{s+n}$ implies
$$
H>d_{s+n}+2,\qquad n\le K(H-2-d_s)^{1-\sigma}.
$$
The constants $K>0$ and $0<\sigma<1$ work for every starting suffix at the supplied cut. These are lower bounds on the precision required for a failure. The tower suffixes need not follow the greedy choices.

If $D(m)\le B(m+1)$, [VisitPacking](PadicLittlewood/VisitPacking.lean) also bounds the number of generators independently of the suffix. Their lengths can still grow with $m$. [FoldEdges](PadicLittlewood/FoldEdges.lean) shows that a collision of distinct labels in the folded graph occurs at a prefix of an actual generator. [FoldCounts](PadicLittlewood/FoldCounts.lean) gives an obstruction to this strategy. If every generator contains a multiple of $r>1$ copies of a digit, then a folded collision between that digit and a different digit is impossible.

In particular, `zero_of_parallel_visits` requires only unequal parallel labels at arbitrarily large greedy indices. The visit length cutoff may vary and the test needs no valuation estimate. There is a symbolic obstruction even without assuming $C>0$. If the suffix ends in $c$ and each other digit has a divisor greater than one common to all its complete run lengths in the past, `Fold.visit_digit_eq` rules out unequal parallel labels at every cutoff.

**Other witnesses.** [FoldMinor](PadicLittlewood/FoldMinor.lean) transfers failures from inner loops without loss of depth. [VisitDigit](PadicLittlewood/VisitDigit.lean) tests single digit collisions at visit prefixes. [GreedyColumn](PadicLittlewood/GreedyColumn.lean) uses the real cut as well. At the final suffix, suppose a scalar multiple of a transported commutator column is congruent to $p^e(a,b)^t$ modulo $p^{T+n}$, where $e\le T$ and $(a,b)\ne(0,0)$. The column may mix contributions from several vertices. If its reduced representative satisfies $\operatorname{cutProduct}(\theta,\rho,a,b)\le p^{T-e}$ for arbitrarily large $n$ with fixed $B$, then `zero_of_small_column` gives vanishing. Indeed, if $d_{i+n}+2\ge T+n$, the lower bound forces the real product to be at least $C p^{T+n-e}$.

**Open estimate.** To apply `zero_of_finite_tests` it would suffice to force $0\ne aY-bX$ with $v_p(aY-bX)\le T$ infinitely often. Neither the finite radius nor noncommutation proves this. [Research draft, §§23–24](coordination/C/SLOPE-AUDIT.md#23-the-greedy-shift-test-on-this-same-example) proposes odd-prime examples with at least quadratic greedy depth growth. The construction has not been verified in Lean and does not establish a positive tail constant. It cautions against relying on symbolic recurrence alone.

## How this bears on power-free words

The [entropy argument](PROJECTIVE.md#3-what-a-counterexample-would-force) gives $P_x(n)=\exp(o(n))$. This leaves many bounded-power languages. Three draft results address different parts of that remaining case.

* [Complexity gap](COMPLEXITY-GAP.md) rules out $\liminf P_x(n)/n=1$ and proves a stronger bound when a power-free exponent is known. Its graph argument uses the full cut inequality and a finite congruence argument.
* [Nested returns](RETURNS.md) combines (2) with two-sided legal occurrences. It gives a necessary growth condition and obstructions for some changing substitution rules.
* [Stationary substitutions](STATIONARY.md) studies a fixed binary substitution built using multiplications, swaps and powers. It identifies a residual case involving a finite cyclic group fixing one line.

These deductions concern arbitrarily late occurrences and limit languages. They do not require the original expansion to have a recurrent tail. The general aperiodic, zero-entropy, bounded-power case remains unresolved.

# P-adic Littlewood research catalogue

**The conjecture remains open here.** For prime $p$ write $\|y\|$ for distance to the nearest integer and
$$
L_p(x)=\liminf_{n\to\infty}n|n|_p\|nx\|,\qquad
c(y)=\liminf_{d\to\infty}d\|dy\|,\qquad C_p(x)=\inf_{j\ge0} c(p^jx).
$$
[Basic](PadicLittlewood/Basic.lean) uses natural denominators at infinity. [Tail](PadicLittlewood/Tail.lean) proves $0\le L_p\le C_p$. Only the implication from $C_p=0$ to $L_p=0$ is used.

| Start here | Scope | Strongest evidence for this statement |
|---|---|---|
| [A · Direct bounds](#a-universal-bounds) | Every real $x$ satisfies $L_2(x)<1/27$. All 24 gaps closed. | Lean with 6,306 native decisions |
| [B · Ordinary Lai–Sprang digits](#b-the-base-5-lift) | One real $x_5$ satisfies $L_5(x_5)<1/231470270276$ and the stronger $L_5(x_5)<1/1244398355342$. | Lean for the first, exact integer checks plus a return argument for the second |
| [C · Dimension and returns](#c-dimension-and-returns) | Every fixed positive pair bound gives upper box dimension zero. An individual exception would force rapid algebra index growth. | Lean, with positivity a hypothesis of the growth theorem |
| [Reproduce and audit](#verification) | Small checks, large replay instructions, historical records | [Pinned project](lakefile.toml) and [verification files](checks/) |

Here **Lean** means the reported transitive dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. **Native** additionally trusts Lean's compiled evaluation. Integer checks establish the finite arithmetic they execute. The accompanying general arguments remain informal unless a Lean statement is identified. Unqualified local names below are relative to `PadicLittlewood`.

## A. Universal bounds

[`PadicLittlewood.Cover27.bound`](results/Combine27.lean) has type `(x : ℝ) → lowerLimit 2 x < 1 / 27`. [`Cover27.expanded`](results/Expanded27.lean) spells out the liminf. Neither needs another interval proof. Both are separate from the default library.

1. For $E\in\mathbb N_{>0}$, under $L_p(x)\ge1/E$, the orbit minimum $y=\liminf_j\|p^jx\|$ is irrational and lies in $(0,1/2)$. [`exists_bottom`](PadicLittlewood/Basic.lean) gives $y\le|p^ny-c|$ and $L_p(x)\le d|p^n d y-c|$ for $n,c\ge0$, $d\ge1$ integral. Rational endpoints are excluded, so a closed interval cover gives a **strict** bound.
2. For $p=2$, [one common predecessor residue](PadicLittlewood/Previous.lean) supports [four classes](PadicLittlewood/ForkProof.lean) or [a tree](PadicLittlewood/AntecedentProof.lean). With $D=2^{128}$ each verified piece takes $Dy<h$ to $Dy<l$. `Antecedent.bound` needs positive $E,D$, $D\le2\,\mathrm{top}$, a joined chain and verified pieces. The assembly supplies them from $D/2$ to zero.
3. [Endpoints](results/grid27-intervals.json) reduce in the kernel with **no axioms**. The [join](results/grid27-axioms.log) and [expanded report](results/grid27-expanded.log) each list the same 6,306 distinct native dependencies plus the three standard axioms. [BOUND27](BOUND27.md) records 17,576,214,025 steps and 95,995,686,672 regenerable bytes. The [later integer replay](results/grid27-replay.log) reports all 6,306 selected batches passed. It uses separate decoders and arithmetic with the same witness generators. It leaves the Lean dependencies unchanged. The [standalone source package](results/Proof27.zip) passed its internal hash checks. A fresh Lean regeneration from that package was still running at the latest status update on 1 January 2027. No fresh completion is claimed.

[Odd-prime manifest](results/covers.json) · [proof](RESULTS.md) · [native log](results/native-replay.log). In each column $L_p(x)<1/E$ for all real $x$. Each [`bound_of_check`](PadicLittlewood/Cover.lean) instance uses one native decision. The recorded Python replay covers 272,138,571 odd-prime intervals. [Two $1/8$ examples](PadicLittlewood/Example.lean) use only standard Lean dependencies.

| $p$ | 3 | 5 | 7 | 11 | 13 | 17 | 19 | 23 | 29 | 31 |
|---|---|---|---|---|---|---|---|---|---|---|
| $E$ | 20 | 17 | 16 | 14 | 13 | 13 | 13 | 12 | 11 | 11 |

**Separate graph results.** Let $B(y)=\limsup_i a_i(y)$ for regular continued fractions. [Tail bounds](TAIL-BOUND.md) give $B(2^jx)\ge18$ infinitely often for every irrational $x$. For nonquadratic irrationals [each window of 44 exponents](WINDOWS.md) contains a value $\ge17$ and a window of 43 can fail. [Frequency](FREQUENCY.md), [bursts](BURSTS.md) and [odd windows](ODD-TAIL.md) use external graph calculations, as does the separate [cap-17 computation](COMPACT.md) for the global binary threshold. Lean checks some finite witnesses and graph lemmas. Changing the central expansion in [the reduction](DIRECTION-SEARCH.md) loses control of prescribed windows.

## B. The base-5 lift

For $n\ge1$, let $a(n)$ be $2,3,0$ according as the odd part of $n$ is $1,5,$ or anything else modulo 8. Set $x_5=\sum a(n)5^{-n}$ and $X_s=\{5^s x_5\}$. This is [`LaiFive.X 0`](lifting/LaiFive.lean) at $s=0$.

* **Lean.** [`LaiFive.liminf87968`](lifting/LaiLower.lean) uses $2^{19}$ digits. For their integer value $W$, put $b=5^{2^{19}}$, $r=dW\bmod b$. The positive stored multiplier passes $231470270276\,d(r+d)<b$ by kernel reduction. The omitted tail costs at most $d$ in the numerator. The same block returns at shifts $87968+8(87968+2^{19})!\,j$, so the uniform strict margin passes to the liminf. [STREAM5](lifting/STREAM5.md) gives a shorter stride. The [corrected screen](lifting/stream5-audit.txt) has 15 hits, 12 distinct vectors and 8 distinct above 3,400,686,747. Both neighbour proofs share `point_bound_of_center` and `certificate_of_pack`.
* **Exact arithmetic and proof note.** [THREE-AGAIN5 section 1](lifting/THREE-AGAIN5.md) and [both replayed hits](lifting/stream5-audit-262144.txt) give $n_j=5^{455229+16777216j}d$ using convergent 1,235,648 (index 0 is $0/1$) at $(N,t_0)=(262144,69056)$. The inverse product floor is **1,244,398,355,342**. The reduced next digit is one less. Neither this fixed progression nor [the incomplete screen](lifting/SCREENS5.md) gives vanishing.

### What would give zero

At $B=2^b$ ($b\ge9$), use $u=B/2$, $g=6B$, $Y=5^B$, $L=146(Y^4-1)/g$. Take $J_2$ from [DESCENT5 (4)](lifting/DESCENT5.md#3-the-smaller-rational-and-exact-reconstruction). At this cut PARENT5 calls the following fraction $G_u$ and DOUBLING5 calls it $G_B$.
$$
c_B=5^{-u}(25J_2+50g)\bmod L,\qquad
\delta=\gcd(c_B,L),\qquad m=L/\delta,\qquad
G_B=\frac{(c_B/\delta)^{-1}\bmod m}{m}.
$$
Keep the cancellation factor, for example $\delta=13$ at $B=2048$. For a **nonfinal** convergent $P/Q$ of $G_B$ require
$$
5^{7B/4}\le\delta Q/146\le 5^{11B/4},\qquad h=\min(v_5(Q),B/2)>0.
$$

**Unbounded valuations in this window imply zero liminf.** [PARENT5 (10)–(11)](lifting/PARENT5.md#6-a-test-on-denominators-only) uses $e=m(G_BQ-P)$, $Q|e|\le m$ and the two size inequalities. Before scaling, the rational product is below $1+7/20$ and the tail costs at most $2\frac{Y^4+1}{Y^4-1}(1+51/(146Y))^2$. The sum is below 4. [Integral reconstruction](lifting/DESCENT5.md) and [the shifted center](lifting/WITNESS5.md#4-the-256-digit-rational-block) give a unit multiplier $d$ and $s=4B-u-h\ge3B$. For $n=5^s|d|$,
$$
n|n|_5\|nx_5\|=|d|\,\|dX_s\|<4\cdot5^{-h}.
$$
Each scale has finitely many convergents. Along $v_5(Q)\to\infty$ we therefore have $B,h,n\to\infty$, giving $L_5(x_5)=0$. With varying $u$ one needs unbounded **capped** depth. [MiddleCheck](checks/MiddleCheck.lean) verifies the liminf step given the score witnesses. The reconstruction and uniform estimate are informal. **It remains open whether the depths are unbounded.**

| What the later notes establish or test | Limitation |
|---|---|
| [DOUBLING5](lifting/DOUBLING5.md) and [phase check](lifting/doubling5.txt) give eventual period $288\cdot5^{k-1}$ for the penultimate-to-final ratio mod $5^k$, with 45 zero phases mod 5 lifting to every depth. | The penultimate denominator $v$ has $\delta v\asymp 5^{4B}/B$, above the window. At $2B$, [RELAY5 (1)](lifting/RELAY5.md) gives $v\Vert vG_{2B}\Vert\ge5^{27B/8-o(B)}$, excluding direct reuse. |
| [CONTINUANT5](lifting/CONTINUANT5.md) computes the whole endpoint matrix mod $5^k$ in time polynomial in $b+k$. [Collision](lifting/continuant5.txt) at $b=9,297$ gives different successors mod 5 despite the same phase, matrix residue and cancellation divisors. | This state does not determine the next matrix throughout $b\ge9$. For actual middle bases at the two half-shifts [CUTS5 (2)](lifting/CUTS5.md) gives $D\Vert W\Vert_\infty\gg5^{11B/16}$ for the common denominator of $Z'_j W Z_i^{-1}$ and nonzero integer $W$. Purely modular relations remain possible. |
| [VISITS5 sections 1–3](lifting/VISITS5.md) gives a sufficient return-group criterion. Assume a recurring middle seed covers all six lines mod 5. At depth $k\ge2$, suppose each recurring middle word containing a lift has return orbits mod 25 filling the fibers of their mod-5 projections. Then depth $k$ occurs arbitrarily late. | These are hypotheses. Words must agree mod $5^k$. [Two good returns at $B=512$](lifting/visits5-checks.txt) still miss a line mod 125. [Observed maxima](lifting/doubling5-windows.txt) drop from 9 to 8 at $b=18,19$. The depth-16 hit used $u=69043$, a different cut. |

**Next question.** For arbitrarily large $k$, does an actual middle suffix in [DOUBLING5 (8)](lifting/DOUBLING5.md#4-what-the-middle-product-has-to-do) have reversed column $(q,p)$ with $5\nmid q$ and $p/q\equiv v/m\pmod{5^k}$? One target suffices. Full projective coverage is stronger.

## C. Dimension and returns

**Continued-fraction cuts.** For irrational $x$ with regular digits bounded by $A$, take simultaneous cut limits $(\theta,\rho,a,b)$ of the two real tails and primitive denominator row. For $(s,t)\in\mathbb Z^2\setminus\{0\}$ put $H=\max(|s|,|t|)$ and $D=|s+t\rho|\,|s-t\theta|/(\theta+\rho)$. [`regular_cut_minimum`](PadicLittlewood/ReverseCut.lean) attains $p^jc(p^jx)$ as the minimum of $D$ subject to $p^j\mid sa+tb$. [`CutData.product_infimum` and `direction_comparison`](PadicLittlewood/CutComparison.lean) give
$$
C_p(x)=\inf D|sa+tb|_p,\qquad
d(K)/(A+2)^2\le C_p(x)\le2d(K),\qquad d(K)=\inf H^2|sa+tb|_p .
$$
The infima use all such limits and nonzero columns, without a divisibility restriction. [PROJECTIVE](PROJECTIVE.md) gives the proof map. Lean also gives $C_p=L_p=0$ if one such row satisfies a nonzero homogeneous integral quadratic, or a real endpoint is quadratic. [PeriodExclusion](PadicLittlewood/PeriodExclusion.lean) also handles every power of one fixed nonempty digit word occurring somewhere. For [varying nonempty words](PadicLittlewood/PowerBound.lean), arbitrarily late occurrences of $w^N$ with $N\ge p^2(p^2-1)(p^{2h+1}-1)$ give $C_p\le2p^{-h-1}$. [Standard blocks](PadicLittlewood/RecurrentMargins.lean) $w_{i+2}=w_{i+1}^{e_i}w_i$ with distinct initial single digits and $e_i\ge1$ give vanishing if each level occurs once or more.

**Unconditional fixed-bound theorem.** For every prime and every $\varepsilon>0$, [`TrackThree.uniformBBEK`](PadicLittlewood/TrackThree.lean) proves zero upper box dimension for the entire [pair set](PadicLittlewood/TrackThreeBase.lean)
$$
\{(\alpha,\beta)\in[0,1]\times\mathbb Z_p:
\max(a,b)|a\alpha-b|\,|a\beta-b|_p\ge\varepsilon
\text{ for all integers }a\ge1,\ b\ge0\}.
$$
This includes $b=0$. [Finite entropy](ENTROPY.md) controls real prefixes. [Balanced codes](PadicLittlewood/BalancedCount.lean) bound the second projection, giving the joint cover. [`fixedPairs_rate`](PadicLittlewood/PairRate.lean) gives $N(p^{-n})\le\exp(A n^{1-\sigma})$ for some $A>0$, $0<\sigma<1$ and all $n\ge1$ at fixed $(p,\varepsilon)$. This discharges the `UniformBBEK` premise in earlier notes for fixed bounds. [Shrinking thresholds](SLIDING.md) remain a draft.

**Individual obstruction.** If $C_p(x)>0$, [`regular_word_entropy_zero`](PadicLittlewood/TrackThree.lean) gives zero entropy of all digit factors, and [`exceptional_cantor`](PadicLittlewood/PerfectReturns.lean) embeds Cantor space continuously and injectively in the $p$-adic projection at $\varepsilon=C_p(x)/2$. Zero box dimension permits this. Countability for every fixed bound would suffice but is unproved.

**Finite return test.** For bounded-digit irrational $x$, a regular cut limit and a past suffix $s$, use returns $w$ with $sw$ ending the past and digit matrix $P(w)\equiv I\bmod p^2$. Let $D$ be a nondecreasing [labelled radius](PadicLittlewood/ReturnRadius.lean), $F(m)=m+D(m)+1+D(m+D(m)+1)$. Keep lengths $\le F(|s|)-|s|$. [OrderSpectrum](PadicLittlewood/OrderSpectrum.lean) preserves the generated algebra index $J_s$ under this cutoff. It is the least finite valuation of $\mathrm{tr}([X,Y]Z)$ on **products** when a nonsingular triple exists.

* [Three scans](RETURN-ALGEBRA.md#4-computing-the-index-with-one-pair) select a nonzero nonscalar coordinate of least valuation, then a nonzero commutator entry of least valuation with that word, then test triples with that pair. Include its commutator determinant for the algebra. [ScanBasis](PadicLittlewood/ScanBasis.lean) allows the product of the pair as third word only for the algebra. Equality of raw spans does not follow.
* Under $C_p(x)>0$, [`TrackThree.Returns.tested_order_rate`](PadicLittlewood/TestedOrder.lean) gives uniform $q\in\mathbb N_{>0},\gamma>1,K>0$ before choosing the limit, radius and past suffixes. For $n\ge1$, $|t|\ge F^{\circ nq}(|s|)$ forces $J_t-J_s\ge\lfloor(n/K)^\gamma\rfloor$.
* [`zero_of_short_pairs`](PadicLittlewood/OrderGrowth.lean) needs witnesses for arbitrarily large $n$ with $|t|\ge F^{\circ n}(|s|)$. A selected pair at $s$ must pass both tests modulo $p^k$. Some pair at $t$ must fail one modulo $p^{k+B n(1+\lfloor\log_2 n\rfloor)+1}$ for fixed $B\in\mathbb N$. This implies $C_p=L_p=0$. No argument yet forces these small index gains with valid radii.

## Verification

[Lean 4.37.1](lean-toolchain) (local commit `6be762c4573d467cf3159beda61a8e74cc269a36`), [mathlib](lake-manifest.json) `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. Use Python 3.10+ with assertions enabled. Start from a clean checkout. Install the pinned toolchain with elan and run `lake exe cache get` once to fetch the mathlib cache. The following block uses PowerShell.

~~~powershell
lake env lean --version
lake build PadicLittlewood PadicLittlewood.FillingResidues PadicLittlewood.FourthWords PadicLittlewood.RowCrossing PadicLittlewood.ScanBasis
lake env lean Verify.lean
lake env lean VerifyCoordinator.lean
lake env lean VerifyBoundary.lean
lake env lean VerifyTrackThree.lean
New-Item -ItemType Directory -Force .lake/build/lib/lean/lifting | Out-Null
lake env lean -DautoImplicit=false -o .lake/build/lib/lean/lifting/LaiFive.olean lifting/LaiFive.lean
lake env lean -DautoImplicit=false -o .lake/build/lib/lean/lifting/LaiLower.olean lifting/LaiLower.lean
lake env lean -DautoImplicit=false checks/LiftCheck.lean
lake env lean -DautoImplicit=false checks/MiddleCheck.lean
python -B lifting/parent5_check.py
python -B lifting/doubling5_check.py
python -B lifting/visits5.py --checks
python -B lifting/stream5.py --audit lifting/stream5-262144.txt --threshold 100000000000
~~~

**Consolidation checks, 1 January 2027.** Ran the pinned compiler serially in scratch space. Recompiled Basic and the two lift files, using installed libraries for the other entry points. Compared normalized output against [core](results/core-axioms.log) (340), [coordinator](results/coordinator-axioms.log) (111), [boundary](results/boundary-axioms.log) (3) and [original C](results/track3-axioms.log) (302). All matched. [VerifyTrackThree](VerifyTrackThree.lean) [prints 307](checks/VerifyTrackThree.log), preserving the 302 and adding five checks for ScanBasis. Counts overlap across files. The 19 public lift theorems retained identical `#check` and `#print axioms` output after factoring out two helpers. The [lift report](checks/LiftCheck.log) and [conditional liminf report](checks/MiddleCheck.log) use the standard three.

Run `python -B checks/cover27.py` from the project root. [This check](checks/cover27.py) reads only saved text. It recounts [the assembly](results/Combine27.lean) directly, matching every import to a proof step and to both native lists. It found 5,983 exact joins, 322 overlaps and no gaps. It also compares [every receipt](results/grid27-replay.jsonl) to the [final journal](results/grid27-all.jsonl) by batch identifier, kind, endpoints and step count. This does not execute the arithmetic replay. For separate reproduction use [BOUND27](BOUND27.md#reproduction) (`python -B search/finish27.py --audit` checks coverage only) and [odd replay](README.md#reproduce-the-numerical-bounds). Use Rust with overflow checks for regeneration. Full replays can take hours.

The [parent](lifting/parent5-checks.txt), [doubling](lifting/doubling5-checks.txt), [visits](lifting/visits5-checks.txt), [blocks](lifting/blocks5.txt), [phases](lifting/doubling5.txt), [relay](lifting/relay5.txt), [cuts](lifting/cuts5.txt) and [two-hit](lifting/stream5-audit-262144.txt) outputs matched. The parent checker now tests $A_{2B}+(Y^8-1)W(4B-t,t)\equiv-2\bmod 5^t$ for $2\le t\le B$ at each dyadic $4\le B\le128$. This corrects the missing preceding block in DOUBLING5 section 4. [Commands](lifting/DOUBLING5.md#reproduction) include optional full scans. The large window tables and graph searches were not regenerated.

Also checked [Paperfolding](lifting/Paperfolding.lean), [Comparison](lifting/Comparison.lean) and the [direct](lifting/SparseGrowth.lean) and [inverse](lifting/DualGrowth.lean) tree exclusions. Their [six axiom reports](checks/lifting/) use the standard three. Under the respective local tree laws, fewer than $6\cdot4^h$ nonzero nodes at depth $9+k+4h$ force none at $9+k$. The transfer from digits to those laws is separate.

## Reading earlier records

| Use now | Retained evidence and limits |
|---|---|
| [BOUND27](BOUND27.md) and [RESULTS](RESULTS.md) | [GRID](GRID.md) is the earlier $1/26$. [SURVEY](SURVEY.md) and [quadratic classification](QUADRATIC-REVIEW.md) are literature notes and proposed arguments. |
| [PARENT5](lifting/PARENT5.md) and [DOUBLING5](lifting/DOUBLING5.md) | [Screen summary](lifting/SCREENS5.md) predates these. [Least remainders](lifting/INVERSE5.md) fail on the true tail. [Sparse carry tests](lifting/SPARSE5.md) restrict particular constructions. [Paperfolding](lifting/Paperfolding.lean) proves zero for $\sum_i p^{2^i}/(p^{2^{i+1}}+1)$ at odd primes. [Substitution criteria](lifting/substitutions/README.md) concern continued fractions. No such continued-fraction structure is known here for $x_5$. |
| [TRACK3](TRACK3.md#formal-verification), [rate](TRACK3-RATE.md) and [RETURN-ALGEBRA](RETURN-ALGEBRA.md) | [Earlier return methods](RETURNS.md), [radii](PAST-RATE.md) and [shrinking-bound drafts](coordination/A/SHRINKING-STATUS.md) remain available. The [fourth-free classification](PadicLittlewood/FourthWords.lean) assumes a stage construction, no fourth power and low slope. |
| [Grid profile](results/grid-benchmark.md), [pulse elimination](coordination/A/speed/README.md), [packed comparison](coordination/B/speed/README.md), [Lean worker](coordination/C/speed/README.md) | The farthest selector cost 4.5 times as much for 2% fewer steps on one $E=26$ slice. Pulse survivor enumeration agreed through 625, with matrix checks only at 3125. Warm editing timings exclude cold setup. These are performance records. |

The original computation used local working directories. References to `.work/` denote scratch outputs or historical runs. The snapshot omits generated witnesses (about 96 GB for the binary proof and 840 MB for odd primes), compiled modules, internal notes, unfinished fragments and [one regenerable carry table](lifting/BALANCE5.md). The [standalone package](BOUND27.md#reproduction) includes its own instructions and hashes. Its small `Verify27.lean` examples and four generic axiom checks passed using existing compiled dependencies, as did the packaged Python self-tests. Relative paths in the earlier notes are preserved where possible.

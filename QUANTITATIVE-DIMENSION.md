# A power saving in the logarithm of the covering number

For the strongest current estimate with a **shrinking** lower bound, see the [sliding length argument](SLIDING.md). It uses a uniform finite cover at lower bound $\exp(-(\log\log(e^e Q))^\xi)$ for $0<\xi<1$. That argument is a mathematical draft. The [proof map](coordination/A/SHRINKING-STATUS.md) lists earlier steps.

For the dependence on a **decreasing** lower bound see [the finite-cut constants](EFFECTIVE-ENTROPY.md), [stopping at a continuant](SHRINKING.md), [three real samples](THREE-REAL-SAMPLES.md), [three projective samples](THREE-PADIC-SAMPLES.md) and [short equations](SHORT-EQUATIONS.md). The last note obtains an explicit contraction exponent of order at least $1/(q\log^2(2q))$, where $2/C<q\le 2p/C$ and $C$ is the finite cut lower bound. A subsequent [multiple-scale argument](MULTISCALE.md) with [adaptive recovery on both sides](ADAPTIVE.md#5-using-the-same-argument-for-the-real-basis) gives the shrinking finite cover through every power of $\log\log Q$ strictly below $18/11$. These are separate mathematical drafts. For the formalized fixed-constant result see [PairRate.lean](PadicLittlewood/PairRate.lean).

**Research draft.** This is a proposed quantitative strengthening of the zero upper box conclusion for the [BBEK pair set](TRACK3.md). It concerns finite tests, including tests for the original homogeneous conjecture. The proof uses the [finite information inequality](DIRECTION-SEARCH.md#12-a-quantitative-finite-block-entropy-lemma) and the [real matrix count](ELEMENTARY-DIMENSION.md#4-multiplicity-for-two-small-real-intervals). It does not use a dimension theorem. The proofs here are mathematical drafts and have not been checked in Lean.

## 1. Statements

Fix $p$, and fix $0<\delta,\eta\le1$. In the notation of [the sector condition](ELEMENTARY-DIMENSION.md#1-a-sector-of-tests) let $\mathcal S(Q)$ consist of pairs of rows $L,r$, real of maximum norm one and primitive $p$-adic respectively, satisfying
$$
 H(v)|Lv|\,|rv|_p\ge\delta
 \quad\text{if }v\in\mathbb Z^2,\quad 1\le H(v)\le Q,\quad |Lv|\le\eta H(v). \tag{1}
$$
Here $H$ is the maximum of the absolute coordinates. The rows are projective. No test beyond height $Q$ is assumed. Write $N(S,u)$ for the number of radius-$u$ balls needed to cover a set.

For some $\kappa=\kappa(p,\delta,\eta)\in(0,1)$, with constants uniform for $Q\ge2$, the claims are

$$
 \begin{split}
 \log(1+N(\pi_\infty\mathcal S(Q),Q^{-2})) &\ll (\log Q)^{1-\kappa},\\
 \log(1+N(\pi_p\mathcal S(Q),Q^{-c})) &\ll (\log Q)^{1-\kappa}
 \end{split} \tag{2}
$$
for a fixed $c=c(p,\delta,\eta)>0$. With the inequality on **all** columns of height through $Q$, the second exponent $c$ can be taken to be 2. The [thin-lattice argument](SECTOR-REVIEW.md) concerns improving the $p$-adic scale in the sector case.

In particular the **infinite** fixed-constant BBEK set has covering number at radius $u$ at most
$$
 \exp\big(O_{p,\delta}((\log(1/u))^{1-\kappa})\big)\qquad(0<u\le1/2). \tag{3}
$$
Indeed for $L=(-\alpha,1)$, $r=(-\beta,1)$ the BBEK tests give $\alpha\ge\delta$ and contain the sector $\eta=\delta/2$ by [this sign check](ELEMENTARY-DIMENSION.md#1-a-sector-of-tests). Choose $Q$ a suitable power of $1/u$ in (2) and multiply the projection covers.

**Homogeneous application.** For fixed $\delta>0$ and $Q\ge2$, the real $x\in[0,1]$ such that
$$
 q|q|_p\|qx\|\ge\delta\qquad(1\le q\le Q) \tag{4}
$$
lie in at most $\exp(O_{p,\delta}((\log Q)^{1-\kappa}))$ intervals of length $Q^{-2}$. Use $L=(-x,1)$ and $r=(1,0)$, with $\eta=1/2$. In this sector the first coordinate $a$ of $v=(a,b)$ is nonzero. Then $H(v)\ge|a|$ and $|Lv|\ge\|ax\|$. Changing the covering radius by a bounded factor on the line costs only a bounded factor.

Consequently a counterexample to the homogeneous conjecture has both base-$p$ block complexity and regular continued-fraction block complexity at most $\exp(O(n^{1-\kappa}))$ for a positive $\kappa$ depending on the point. This counts **all** factors, including transient ones, as explained in §6. These are upper bounds and leave open whether any such counterexample exists.

## 2. A family with finite tests at the cut

For reduced endpoints $\theta>1$ irrational and $-1<\beta<0$ (possibly rational) write
$$
 D_{\theta,\beta}(s,t)=\frac{|s-t\theta|\,|s-t\beta|}{\theta-\beta}.
$$
As usual $P(w)$ is the product of $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ for regular digits in order, with $H(v)$ reserved for height when the argument is a column. Moving one step to the right replaces the two endpoints by their images under $H(a)^{-1}$ and $r$ by $rH(a)$, where $a=\lfloor\theta\rfloor$. The new endpoints remain reduced. The normalized product at the new cut evaluated on $v$ is the old product evaluated on $H(a)v$.

Fix a constant $0<C\le1/2$, set $A=\lceil1/C\rceil$, $\lambda=\log(A+1)$ and $K_0=2\lambda$. A cut is good through logarithmic height $T\ge0$ if
$$
 D_{\theta,\beta}(v)|rv|_p\ge C
 \qquad(0\ne v\in\mathbb Z^2,\ H(v)\le e^T). \tag{5}
$$
Testing $(1,0)$ gives $\theta-\beta\le1/C$, so $a\le A$. A shift loses at most $\lambda$ in $T$ by the bound on the maximum row sum of $H(a)$. In particular the first $m$ digits of any cut good through $K_0m$ are bounded by $A$.

Let $\mathcal W_m$ be the set of all first $m$ digits of cuts good through $K_0m$ and put $d(m)=\log|\mathcal W_m|$ when nonempty. These sets allow the cut, endpoints and row to depend on $m$. A length-$(m+n)$ word splits into members of $\mathcal W_m$ and $\mathcal W_n$, so $d$ is subadditive. If some $\mathcal W_m$ is empty then all longer sets are empty, in which case use the trivial upper bound for the finitely many nonempty lengths. Our aim is
$$
 \log(1+|\mathcal W_m|)\ll_{p,C} m^{1-\kappa}. \tag{6}
$$
Unlike an invariant limit language, these sets count words without assuming any infinite extension satisfying the inequalities.

## 3. Counting residues at a finite cut

For constants $c_1,c_2,c_3$ depending only on $p,C$, for each $h\ge1$ and all cuts good through $c_1 h$, we claim that
$$
 \#\{[r]_h\}\le c_2(h+1)|\mathcal W_{\lceil c_3 h\rceil}|^2. \tag{7}
$$
More generally one can replace the word length on the right by any $b\ge c_3 h$ if the available logarithmic height is at least $K_0 b+c_4(h+1)$ for a fixed $c_4$.

Here are the details that ensure the constants do not deteriorate when (7) is used repeatedly.

1. Put $q=p^h$. The lattice $\Lambda_h(r)$ has no nonzero vector of height less than $\sqrt{Cq/2}$, by (5) and $D(v)\le2H(v)^2$, once $e^T\ge\sqrt q$. The latter inequality for $D$ follows from $(1-\beta)(1+\theta)\le 2(\theta-\beta)$. A positive basis $U$ of determinant $q$ can therefore be chosen with $\|U\|_\infty\ll_C\sqrt q$, as in [the short-basis argument](ELEMENTARY-DIMENSION.md#3-count-balanced-lattices-by-two-real-lines).
2. Apply $U^{-1}$ to the endpoints and use $r'=p^{-h}rU$, which is primitive. In homogeneous coordinates the transformed product equals $q^{-1}D(Uv)$. This follows by dividing the product of the absolute evaluations of the two real row forms by the absolute value of their determinant. The $p$-adic factor gains exactly $q$. Thus (5) holds at **the identical constant $C$** with logarithmic height at least $T-\frac12\log q-O_C(1)$, before reducing the endpoints.
3. A bounded unimodular change suffices to reduce the transformed endpoints once the remaining logarithmic height exceeds a fixed constant. To see this, the two lines before applying $U^{-1}$ stay separated on a compact real projective line, since $1<\theta\le1/C$ and $-1<\beta<0$. The matrices $U/\sqrt q$ and their inverses range in a fixed compact region. Any limit along remaining heights tending to infinity therefore has distinct lines. Its normalized product is at least $C$ on every fixed nonzero integer column, so neither endpoint is rational or infinite. Such a pair has a reducing matrix by the [convergent argument](DIRECTION-SEARCH.md#3-both-directions-of-transport). Strict reduction is open. If there were no uniform height threshold and bound on the reducing matrix, a sequence with both budgets tending to infinity would contradict this openness at a convergent subsequence. This works even when the second endpoint at each finite stage is rational.
4. Write $V$ for the resulting basis of determinant $\pm q$. The loss in logarithmic height is still at most $\frac12\log q+O_C(1)$. Both the original and final reduced endpoints have first $b$ digits in $\mathcal W_b$ under the stated height assumption. Group by determinant sign and those two digit blocks. For $c_3$ sufficiently large, each pair of real intervals has diameters at most $q^{-6}$ by the Fibonacci bound for regular cylinders.
5. Within one group use the [integer commutator and trace count](ELEMENTARY-DIMENSION.md#4-multiplicity-for-two-small-real-intervals), with $A_i=V_i V_0^{-1}$ of determinant one and $L=(1,-\theta_0)$ at a reference cut. The proof needs the real bound $H(z)|Lz|\ge C/2$ only for the integer columns of the commutators and repeated-root deviations. They have height at most $O_C(q^2)$, so this follows from (5) by increasing $c_4$, since $D(z)\le2H(z)|Lz|$ at the reference cut. The calculation gives $O_C(h+1)$ matrices per group. Each determines its lattice and hence the original projective residue. Small $h$ are covered by enlarging $c_2$.

This proves the general version and (7) follows by taking $b=\lceil c_3 h\rceil$. In particular the second real word comes from exactly the same finite-test family.

## 4. Entropy contraction without infinite extension

Apply [the quantitative finite-block lemma](DIRECTION-SEARCH.md#12-a-quantitative-finite-block-entropy-lemma) with its lower-bound parameter $\delta'=C/2$. There $N+D=O_{p,C}(m)$ and $\log R=O_{p,C}(m)$. Choose a fixed integer $J$ large enough that $b=Jm\ge c_3(N+D)$ for every $m$.

For every word in $\mathcal W_{Lm}$ attach one realizing cut and follow it through $Lm$ digits in $L$ blocks. The cut at every block boundary is good through at least $(K_0-\lambda)Lm$. When $L$ is sufficiently large this covers both $\log R$ and $K_0 Jm+c_4(N+D+1)$. The inequality $D(v)\le2H(v)^2$ gives the required finite column bound at each entrance. Equation (7) in its general form gives for the boundary rows at depth $N+D$
$$
 \log\#\{[r]_{N+D}\}
 \le O_{p,C}(\log(m+1))+2d(Jm)
 \le K_1\big(d(m)+\log(m+1)\big).
$$
The constant $K_1$ is independent of $L$. We can therefore take $L$ as large as the entropy lemma requires **after** fixing the height constants. That lemma gives
$$
 d(Lm)/L\le\theta_*d(m)+O_{p,C}(\log(m+1)),\qquad \theta_*<1.
$$
Iterating along powers of $L$ and using subadditivity gives (6), with $\kappa=-\log_L\theta_*$, decreasing it if necessary to put it strictly between 0 and 1. Only finite tests are used in this contraction.

## 5. Returning to the sector and its original coordinates

By finite signed permutations write $L=(-x,1)$ with $0\le x\le1$. For upper estimates we may first assume $x$ irrational. Indeed at a given finite $Q$ one may perturb the real row arbitrarily little to an irrational line while keeping the same $r$ and replacing $(\delta,\eta)$ by $(\delta/2,\eta/2)$. There are finitely many test columns, all tests in the smaller sector were in the original one for a sufficiently small perturbation, and the strict slack in the lower bound suffices. A cover by finitely many closed intervals at the weakened constants then covers its closure. Relabel the parameters after any such weakening.

Set $\delta_0=\min(\delta,\eta)$ and use the convergent matrices $P_i$ of [the real projection argument](ELEMENTARY-DIMENSION.md#2-the-real-projection-from-long-paths). We have $H(v)|Lv|\ge\delta_0$ for $1\le H(v)\le Q$. Stop at the first denominator $q_l\ge Q$. While $q_i<Q$, the convergent bound gives $q_{i+1}\le q_i/\delta_0$. Thus $l=O(\log Q)$ by the Fibonacci lower bound and $q_l\le Q/\delta_0$.

At an interior cut $2\le i<l$, put
$$
 \theta_i=[a_{i+1};\ldots],\qquad
 \beta_i=-q_{i-1}/q_i,\qquad r_i=rP_i.
$$
For $P_i v=(a,b)^{\mathsf T}$ the standard determinant identity is
$$
 D_{\theta_i,\beta_i}(v)=|a|\,|ax-b|. \tag{8}
$$
If $H(v)\le e^T$, then $H(P_i v)\le 2q_i e^T$ and $|ax-b|\le 2e^T/q_i$. In particular, whenever
$$
 2q_i e^T\le Q,\qquad 2e^T/q_i\le\eta/2, \tag{9}
$$
the original sector applies and $H(P_i v)=|a|$, since $0\le x\le1$ and $|ax-b|<1$. Thus (5) holds with $C=\min(\delta,1/2)$ **unchanged at every interior cut** satisfying (9).

**Real count.** There is a fixed integer $B$ such that a block of $m$ digits after position $i$ belongs to $\mathcal W_m$ whenever $\min(i,l-i)\ge Bm$. Indeed $q_i$ grows at least as fast as Fibonacci numbers, and $Q/q_i>q_{l-1}/q_i$ has the same lower growth in $l-1-i$. This gives (9) with $T=K_0m$ on increasing $B$. All $l$ digits are bounded in terms of $\delta_0$.

Partition the digit positions, except for boundedly many end positions, by dyadic distance to the nearer end. For indices $i$ with $2^j\le\min(i,l-i)<2^{j+1}$ there are at most two intervals of length at most $2^j$. Tile each by blocks of length $\lfloor2^j/B\rfloor$ and at most one shorter remainder. All these words are covered by (6). The number of blocks per distance scale is bounded in terms of $B$. Thus at fixed $l$ the log count of stopping prefixes is
$$
 O(1)+O\left(\sum_{2^j\le l}(2^j)^{1-\kappa}\right)
 =O(l^{1-\kappa}).
$$
Summing over $l=O(\log Q)$ does not change the asserted bound. Each stopping cylinder has length at most $q_l^{-2}\le Q^{-2}$. This proves the real part of (2), with no loss in the power of $Q$.

**Initial $p$-adic count.** Fix $h\ge1$. Take a common $i\asymp h+1$ so large that $2e^{c_1 h}/q_i\le\eta/2$ uniformly. For $Q\ge\exp(C_1(h+1))$ with $C_1$ sufficiently large, we have $q_i<Q$ and $2q_i e^{c_1 h}\le Q$ by the upper bound on consecutive ratios. Equations (9), (7) and (6) now give at most $\exp(O(h^{1-\kappa}))$ possible depth-$h$ residues for $r_i$.

The number of length-$i$ prefixes used here is also $\exp(O(h^{1-\kappa}))$, even for much larger $Q$. Indeed the previous dyadic argument applies with length $i$ in place of $l$ whenever $i\le l$, by using the same inequalities on the shorter interval. Since $P_i$ is invertible modulo $p^h$, we can recover $[r]_h$ from $P_i$ and $[r_i]_h$. This proves the second assertion in (2). In particular it proves the following uniform estimate, useful when iterating with other height bounds,
$$
 \log(1+\#\{[r]_h:(L,r)\in\mathcal S(Q)\})\ll h^{1-\kappa}
 \quad\text{if}\quad Q\ge\exp(C_1(h+1)). \tag{10}
$$

**Signed tests.** With all columns tested, every lattice at depth $k\le2\log_p Q$ is balanced at a fixed constant by the direct lower bound $2H(v)^2|rv|_p\ge\delta$ for $H(v)\le Q$. For a given parent at $k$ use a common short basis $U$ as in [the lattice transformation](ELEMENTARY-DIMENSION.md#3-count-balanced-lattices-by-two-real-lines). The transformed pair satisfies the signed tests at fixed positive constants up to $Q'=c_0 Qp^{-k/2}$ for a fixed $c_0>0$. The new projective row distance is exactly $p^k$ times the former one. Equation (10), applied to the transformed pair, bounds the number of descendants at relative depth $j$ by $\exp(O(j^{1-\kappa'}))$ whenever $\log Q'\ge C'_1(j+1)$, with constants independent of parent and depth. Take $j$ a sufficiently small fixed fraction of $2\log_p Q-k$, rounding down. The remaining lengths decrease geometrically until they are bounded, at which point use the trivial bound. Multiplying the counts gives $\exp(O((\log Q)^{1-\kappa'}))$ through depth $\lceil 2\log_p Q\rceil$. At every stage the transformation uses the **original** test and the current parent, so constants do not decay with the number of stages.

## 6. Uniform consequences for the homogeneous problem

Let $F_\delta$ consist of all $x\in[0,1]$ satisfying (4) for every $q\ge1$. The condition persists under $x\mapsto\{p^j x\}$ because the weight of $p^j q$ equals that of $q$. At resolution $p^{-n}$ the first conclusion in (2) therefore bounds the number of length-$n$ base-$p$ blocks anywhere in any point of $F_\delta$ by $\exp(O(n^{1-\kappa}))$. Each interval of that length meets at most a bounded number of base-$p$ cylinders.

For continued fractions take any $n$-block starting after at least $Bn$ digits. The second inequality of (9) holds with $T=K_0n$, and the first has no upper cutoff. Hence the word is in $\mathcal W_n$. The earlier positions are all inside prefixes of length $(B+1)n$. Their number over the whole family is bounded by the shorter-prefix version of the dyadic argument in §5, times the number of positions. Thus the same power saving in the logarithm holds for **all** length-$n$ regular blocks in $F_\delta$.

Any individual counterexample belongs, after an integer shift, to some $F_\delta$: a positive liminf bounds all sufficiently late terms below, and the finitely many remaining terms are positive for an irrational. This gives the two claimed complexity restrictions. When only $C_p(x)=\inf_k c(p^k x)>0$ is known, [the invariant version](DIRECTION-SEARCH.md#13-application-to-all-invariant-cuts-with-a-common-constant) gives the continued-fraction result for arbitrarily late factors. It does not control the transient part at a comparable quantitative rate.

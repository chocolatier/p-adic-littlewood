# Three matrix coordinates for arbitrary return families

This note gives a finite necessary condition for $C_p(x)>0$ in terms of two lists of continued-fraction words. [Section 5](#5-a-finite-obstruction-at-two-suffixes) states the test. There is no linear recurrence hypothesis. The [past recurrence function](PAST-RATE.md) still controls how far along the word the lists must be read.

The Lean results are in the namespace `PadicLittlewood.TrackThree.Returns`. Here $P(w)$ denotes the product of the matrices $\left(\begin{smallmatrix}d&1\\1&0\end{smallmatrix}\right)$ for the successive digits of $w$, and $[X,Y]=XY-YX$ is the additive commutator. Work over $\mathbb Z_{(p)}$, the rationals with denominators prime to $p$. Use $\nu=\nu_p$ and $\nu(0)=+\infty$ in formulas involving minima. The Lean definitions of the minima explicitly omit zero determinants.

## 1. Three words for all precisions

Define
$$
 \pi(X)=(X_{11}-X_{22},X_{12},X_{21}),\qquad
 \Delta(X,Y,Z)=\det\begin{pmatrix}\pi(X)\\\pi(Y)\\\pi(Z)\end{pmatrix}
               =\operatorname{tr}([X,Y]Z).
$$
We write $\Delta(u,v,w)$ for the same determinant applied to the word matrices. The scalar quotient uses no division by two.

For any family $W$, even infinite, choose at most three **members** $T\subset W$ and a single integer $d$ prime to $p$ such that every $w\in W$ satisfies
$$
 dP(w)=z_w I+\sum_{t\in T} a_{wt}P(t), \qquad z_w,a_{wt}\in\mathbb Z. \tag{1}
$$
To see this, pivot on an entry of least finite valuation in the first coordinate, clear it with a unit denominator common to the whole family, and continue with the remaining coordinates. An identically zero coordinate needs no pivot. This is [local_basis_uniform](PadicLittlewood/LocalBasis.lean) and [word_basis](PadicLittlewood/ReturnBasis.lean).

For any primitive $p$-adic row $r$, $[rP(w)]_H=[r]_H$ is exactly $p^H\mid f_r(P(w))$, where $f_r(X)=\det\binom{r}{rX}$. This linear functional vanishes on $I$. Equation (1) makes the test on $T$ equivalent to the test on all of $W$, simultaneously for all $r$ and $H\ge1$. Applying the same argument to both variables of $r[X,Y]$ preserves every common left kernel modulo $p^H$. By the [pivot criterion](PadicLittlewood/MinorPivot.lean), this also preserves the mixed-minor condition `FailsAt`. Arbitrary identities of words in the folded graph do not follow from (1).

Let $V(W)$ denote the least finite valuation of $\Delta$ on $W^3$ when such a triple exists. Any basis selected as above then has three members, and their determinant attains $V(W)$. Indeed every triple factors through their three coordinates up to a unit denominator. See [BasisRank](PadicLittlewood/BasisRank.lean) and [BasisVolumeMin](PadicLittlewood/BasisVolumeMin.lean). For a greedy sequence under positive $C$, every suffix has full rank. Take the chosen nonempty shift $u$ and a sufficiently long shift $v$ to the next suffix. All of $u,v,uv$ are shifts at the original suffix. Long recurrent $v$ cannot commute with $u$ by the [power cap](PadicLittlewood/PowerBound.lean), and [RowCommutator](PadicLittlewood/RowCommutator.lean) gives
$$
 \Delta(u,v,uv)=-\det[P(u),P(v)]\ne0.
$$
See [Greedy.full_rank](PadicLittlewood/ReturnRank.lean).

## 2. Products with and without a label

Write $W^*$ for all formal products, including the empty word, and $J(W)=V(W^*)$. The two indices serve different purposes. $V$ uses only the indicated words. $J$ uses the algebra they generate and is unchanged under replacing the generators by a family with the same folded loops at the root. More precisely, any finite congruence of root words produced by appending and cancelling suffixes can be represented by positive products in the other generators. Inverses are positive powers in the finite image. Working at depth $\nu(\Delta)+1$ preserves each finite valuation. See [OrderSpectrum](PadicLittlewood/OrderSpectrum.lean).

Every product of integral two by two matrices lies in the **integral** span of $I$, the individual factors and their ordered two-factor products. The key is the three-factor identity for each particular triple $X,Y,Z$. For each prime there is a relation
$$
 aX+bY+cZ+dXY=zI
$$
with at least one coefficient on the left prime to that prime. This follows from selection in the three scalar-quotient coordinates. If $d$ is a unit, multiply by $Z$ on the right. If $c$ is a unit and $d$ is not, multiply by $XY$ on the left. If the first unit is instead $a$ or $b$, multiply on the right by $YZ$, or on the left by $X$ and the right by $Z$, respectively. Cayley–Hamilton reduces squares and $XYX=\operatorname{tr}(XY)X-\det(X)\operatorname{adj}Y$. In the last two cases the coefficients of $XYZ$ become $a+d\operatorname{tr}Y$ or $b+d\operatorname{tr}X$. The ideal of integer multipliers clearing $XYZ$ into the claimed span therefore lies in no prime ideal $(p)$ and is the whole of $\mathbb Z$. See [PrimitiveTriple](PadicLittlewood/PrimitiveTriple.lean), [TripleReduction](PadicLittlewood/TripleReduction.lean) and [PairSpan](PadicLittlewood/PairSpan.lean).

It follows that three representatives, each of **one or two tiles**, suffice for $W^*$ by [PairBasis](PadicLittlewood/PairBasis.lean). These products need not occur in the continued fraction. For the [tagged tower test](TOWER-RATE.md) take instead
$$
 K(W)=\{w\in W^*:P(w)\equiv I\bmod p^2\}.
$$
It suffices to test that $r$ is projectively fixed by $K(W)$. Indeed, if two products have the same label, prefix both by one word with inverse label and use the fixed-row condition on the resulting two loops. Each attainable label has a representative and a return of length at most $p^8$ tiles by deleting repeated prefix labels. Passing from one short representative to the next gives loops of at most $2p^8+1$ tiles and an inverse of a short loop. The inverse of a unimodular matrix is an integral linear combination of that matrix and $I$. The product reduction then gives three representatives of at most $4p^8+2$ tiles each. See [TagBasis](PadicLittlewood/TagBasis.lean).

Under positive $C$, with a nonempty level-zero tile, [Tower.tag_compression](PadicLittlewood/TagRank.lean) proves rank exactly three and simultaneous preservation of the tagged tests. The bound counts tiles **at the representative's own level**. There is no bound here on how many smaller tiles a larger word contains.

## 3. The price of reversing a transition

Suppose $W'\subset W$ and both have rank three. Use (1) on the three representatives of $W'$. In nonscalar coordinates the two basis matrices satisfy $d B'=A B$, for an integral $3\times3$ matrix $A$ with nonzero determinant. Thus
$$
 V(W')-V(W)=\nu(\det A). \tag{2}
$$
If the first family's last common fixed depth at $r$ is $h$, and the new family fixes $r$ through $k$, apply (1) to $f_r$ instead. For the two three-component columns of movement values one has $d y=A x$. Choose $i$ with $\nu(x_i)=h$. Since $\operatorname{adj}(A)d y=\det(A)x$,
$$
 k-h\le \nu(\det A)-\min_j\nu(\operatorname{adj}(A)_{ij}).
 \tag{3}
$$
Using the minimum over all entries of the adjugate gives a basis-independent upper bound, the exponent of the largest elementary divisor of the inclusion. This follows by diagonalization over $\mathbb Z_p$, or by asking for the smallest $j$ such that $p^j A^{-1}$ is integral over $\mathbb Z_p$. See [BasisVolume](PadicLittlewood/BasisVolume.lean), [BasisTransition](PadicLittlewood/BasisTransition.lean) and [GreedyTransition](PadicLittlewood/GreedyTransition.lean).

For any two levels $s,s+N$ of a tower with a nonempty level-zero tile, use $W=K(W_s)$ and $W'=K(W_{s+N})$. The [uniform depth theorem](TOWER-RATE.md) and (3) show that if $C_p(x)>0$, then
$$
 N\le K_0(1+j)^{1-\sigma},\qquad
 N\le K_0(1+V(W')-V(W))^{1-\sigma}
$$
for the largest elementary exponent $j$, with $0<\sigma<1$. The constants work uniformly over all such cuts and all their towers. See [tower_cost_rate](PadicLittlewood/TagRank.lean) and [tower_index_rate](PadicLittlewood/ReturnIndex.lean). This rules out a uniform bound on the inverse costs of consecutive transitions under positive $C$. In particular, even for literal substitutions with a bounded number of letters per image, the matrix coefficients in (1) warrant a separate estimate.

## 4. Computing the index with one pair

Assume there is a noncommuting pair in $W$. Among all entries of all its additive commutators choose a nonzero entry $c=[X,Y]_{ij}$ of minimum valuation $e$, with $X=P(u)$ and $Y=P(v)$ for $u,v\in W$. Then
$$
 J(W)=\min\Big\{\nu(\det[X,Y]),\ \min_{w\in W}\nu\Delta(u,v,w)\Big\}.
 \tag{4}
$$
If every product triple is singular, $+\infty$ is a convention for (4) only. Lean takes the natural infimum of the finite valuations, which is zero on an empty set. Use a nonsingular witness before interpreting that infimum as a minimum. The theorem [PairTest.Selected.iff](PadicLittlewood/TripleClosure.lean) is stated as an equivalence of divisibility tests for every $k$, so it also handles this degenerate case.

Here is the proof. Put $a=[Z,Y]_{ij}$, $b=[X,Z]_{ij}$. There is a fixed signed matrix unit $E$, depending on the chosen entry, such that
$$
 c Z=a X+b Y+(c Z_{22}-a X_{22}-b Y_{22})I+\Delta(X,Y,Z)E .
$$
For entries $11,12,21,22$ respectively take $E_{11},E_{21},E_{12},-E_{11}$. This is a direct expansion. The commutations modulo $p^e$ persist for arbitrary products. Hence all three coefficients before the last term are divisible by $p^e$ for such $Z$. Let $f$ be an integral linear functional taking values in $p^e\mathbb Z$. If it vanishes modulo $p^k$ on $I,X,Y$ and $p^k\mid\Delta(X,Y,Z)$, the identity gives $p^{e+k}\mid c f(Z)$, so $p^k\mid f(Z)$.

Suppose the two tests in (4) pass at $k$. To prove that $p^k\mid \Delta(X,Y,AB)$ for arbitrary products $A,B$ already satisfying the plane test $\Delta(X,Y,\cdot)=0\bmod p^k$, apply the preceding implication to each variable. The checks on $I,X,Y$ reduce to zero or $\pm\det[X,Y]$, and every functional used has coefficients divisible by $p^e$. This closes the plane test under multiplication. Apply the same implication to the three arguments of $\Delta$ in turn, using cyclic symmetry and the common commutator divisibility. All triples of products pass at $k$. Conversely $u,v,w$ and $u,v,uv$ are allowed, so both original tests are necessary. See [AreaPivot](PadicLittlewood/AreaPivot.lean).

**Three scans of a finite list.** For a family with a noncommuting pair, the following suffices once the matrices have been formed.

1. Choose $u$ attaining the least valuation of a nonzero entry of $\pi(P(w))$ over $w\in W$.
2. With $u$ fixed, choose $v$ minimizing the valuation of a nonzero entry of $[P(u),P(w)]$. The minor identity in [PairScan](PadicLittlewood/PairScan.lean) transfers the common divisibility to every pair. This is `Scans.selected`.
3. Minimize $\nu\Delta(u,v,w)$ over $w\in W$ for the raw family. For the algebra include $\nu(\det[P(u),P(v)])$ as one extra candidate, represented by $w=uv$.

At a finite minimum $k$, all tested values are divisible by $p^k$ and the witness fails at $p^{k+1}$. [ScanBasis](PadicLittlewood/ScanBasis.lean) gives `Selected.raw_basis` with a third member of $W$, or `Selected.product_basis` allowing $uv$. The latter need not be a raw shift.

## 5. A finite obstruction at two suffixes

Let $\mathcal S_L(s)$ be the shifts defined in [PAST-RATE](PAST-RATE.md#1-visits-and-their-radii). Given a nondecreasing labelled recurrence radius $D$, define
$$
 F(m)=m+D(m)+1+D(m+D(m)+1),\qquad
 B_s=\{u\in\mathcal S_L(s): |u|\le F(|s|)-|s|\}.
$$
The set $B_s$ is finite, and
$$
 J(B_s)=J(\mathcal S_L(s)).
$$
This follows from [Radius.terminal_index](PadicLittlewood/OrderSpectrum.lean). Only the generated algebra is used here. The linear span of the original shifts is a separate object. Using intervals between visits instead of terminal shifts, the same index can be computed with the first radius alone. Under positive $C$, the requisite noncommuting pair exists by [suffix_index_test](PadicLittlewood/OrderTest.lean).

For irrational $x$ with bounded regular digits and $C_p(x)>0$, there are $q_0\ge1$, $\gamma>1$ and $K>0$, uniform over cuts and permitted radii, such that for all terminal suffixes $s,t$ with $|t|\ge F^{\circ(nq_0)}(|s|)$ and $n\ge1$,
$$
 J(B_t)\ge J(B_s)+\lfloor(n/K)^\gamma\rfloor .
$$
Indeed all products at the later suffix fix the row to the later depth. Equation (3) applies to the inclusion of product families. More generally [TripleDiv.raise](PadicLittlewood/OrderGrowth.lean) propagates the lower bound whenever the later generators are loops for the earlier family. See [suffix_order_rate](PadicLittlewood/OrderGrowth.lean) and [tested_order_rate](PadicLittlewood/TestedOrder.lean).

The contrapositive [zero_of_short_pairs](PadicLittlewood/OrderGrowth.lean) gives a direct test. For arbitrarily large $n$ choose a cut, a valid radius and $s,t$ with $|t|\ge F^{\circ n}(|s|)$. They may all vary with $n$.

1. At $B_s$, choose a pair of minimum commutator entry valuation and verify both tests of (4) modulo $p^k$.
2. At $B_t$, exhibit **any** pair failing the determinant test or a single triple failing the other test modulo $p^{k+B n(1+\lfloor\log_2 n\rfloor)+1}$, for one fixed constant $B$.

These witnesses imply $C_p(x)=L_p(x)=0$. Neither a specific starting depth nor a common bound on the letter lengths of the successive transitions is required. A radius certificate, or a proof of the relevant recurrence property in a given family, remains necessary. Whether sufficiently many such witnesses can be forced in general is open.

# An elementary obstruction for the alternating pair

Research draft. This addresses the final arithmetic step of [FOURTH-FREE §4](../../FOURTH-FREE.md#4-the-arithmetic-obstruction). The **arithmetic** needs no dimension theorem. The application to all fourth-power-free minimal languages below slope $3/2$ still uses the cited Creutz–Pavlov presentation. No formal verification is claimed here.

**Further results.** Sections 6–9 give elementary extensions to other nested returns. [Sections 10–11](#10-quantitative-depths-exclude-infinite-limits) use the separate quantitative entropy estimate to constrain bounded nonstationary two-generator hierarchies. [Section 12](#12-consequences-for-power-free-complexity-at-odd-primes) then extends the $3/2$ obstruction to every $E$-power-free minimal language with $5\le E\le 2p-1$, including every fifth-power-free such language at an odd prime.

[Sections 13–15](#13-the-exact-depth-law-in-the-residual-dyadic-case) give the exact quadratic depth law at $2$ and an integral fifth-power-free example realizing the split degeneration. Its complexity slope can be made arbitrarily close to $3-\sqrt3$. No positive Diophantine lower bound is asserted for the example.

[Sections 17–22](#17-positive-digit-matrices-with-sparse-returns-in-every-depth-window) give a different odd-prime example with bounded powers and positive digit matrices. It can be realized by [actual continued-fraction denominators](#21-realizing-the-graph-by-actual-denominators), with every limit row transcendental. There are at most $O(1+\sqrt J)$ possible last depths of agreement in every window of width $J$, including arbitrarily deep starting windows. No arithmetic lower bound is asserted.

[Sections 23–25](#23-the-greedy-shift-test-on-this-same-example) apply exactly the project's greedy shift test to this example. The depths grow at least quadratically on long intervals, uniformly over greedy policies. Shortest ties attain this order from a fixed start. Section 25 also removes two auxiliary conditions from the general test using folded digit edges.

[Sections 26–29](#26-an-arithmetic-test-on-one-normalized-cycle) give arithmetic restrictions on the odd example. There are at most two admissible directions at each real cut. A positive lower bound would force associated ordinary reduced periods with nonminimal limiting languages and at least $p^2+1$ directions at every pointed limit. [Section 30](#30-a-finite-depth-version-of-the-two-direction-bound) gives a finite-height test and an elementary proof of the upper bound of two.

[Sections 31–32](#31-a-sharp-length-scale-for-three-directions-after-a-change-of-lattice) quantify the cost of seeing three tracking rows after changing the underlying lattice. In the presence of (74) the required depth for a block of length $n$ is at least of order $(\log n)^2$. The proof uses only short columns and finite displacements. The general-index variant uses the relative entropy estimate.

## 1. Statement and inputs

Take two nonempty noncommuting positive digit words $V_0,U_0$. Iterate
$$
 V_{i+1}=V_i^2 U_i,\qquad U_{i+1}=U_i V_i^2 U_i.
 \tag{1}
$$
If the continued fraction of $x$ contains a tile of arbitrarily high level, then $C_p(x)=L_p(x)=0$ for every prime $p$. This applies to the $P,F$ tail of FOURTH-FREE. The proof below also covers the variant of (1) with an arbitrary odd exponent $m_i$ in the sense specified in §6.

Assume $C_p(x)>0$ for a fixed prime. Use [RETURNS §1](../../RETURNS.md#the-boundary-and-its-possible-rows) through (6) there, including the proof of finiteness and convergence of the preservation depths. We recall the facts needed.

* Each level has two noncommuting tiles. Indeed if the two outputs commute then $V_i^2 U_i$ and $U_i$ commute, forcing $V_i,U_i$ to commute by the common primitive root property. Both new tiles contain the common terminal list $V_i V_i U_i$ with both types in noninitial positions. Lengths tend to infinity.
* Write $V,U$ also for the projective transfers at the current level. In $\mathrm{PGL}_2(\mathbb Z_p)$ put $G_i=\overline{\langle V,U\rangle}$ and $H=\bigcap_i G_i$. The common terminal list yields a fixed limiting past and a nonempty finite transitive $H$-orbit $S$ of possible terminal rows. For every suffix $W$ of that past,
$$
 S P(W)^{-1}\subset K,
 \tag{2}
$$
where $K$ is the compact set of limiting rows. It contains no rational row by the cut inequality.
* Write $k_i$ for the largest depth at which both $V,U$ preserve $S$ as a set modulo $p^{k_i}$. These depths are finite, nondecreasing and tend to infinity. Indeed the reductions of $G_i$ at any fixed depth stabilize to those of $H$, by nested compactness. Infinite depth would give a finite orbit for two noncommuting positive words, impossible by the positive quadratic fixed-line argument in RETURNS.
* At the next step
$$
 G_{i+1}=\overline{\langle V^2,U\rangle}.
 \tag{3}
$$
Thus $V^2$ and $U$ both preserve $S$ to depth $k_{i+1}$.

We use no estimate on the rate of growth of $k_i$.

## 2. No quotient of order two

The count matrix of (1), in row convention, is
$$
 N=\begin{pmatrix}2&1\\2&2\end{pmatrix},\qquad N^2=0\bmod 2 .
$$
Consequently all actual transfers have determinant $1$ from the second level on. Every element of $H$ has a determinant-one lift since the image of the compact $\mathrm{SL}_2(\mathbb Z_p)$ is closed.

There is no continuous quotient of $H$ of order two. Such a quotient would factor through a fixed finite reduction. At this depth every sufficiently late pair generates exactly the reduction of $H$. Their images in the quotient give a nonzero column in $\mathbb F_2^2$ carried to the next one by $N$, a contradiction after two steps. This also applies to the image of $H$ in any fixed finite reduction.

Let $\bar S$ be the reduction of $S$ on $\mathbb P^1(\mathbb F_p)$. It cannot have size two, by transitivity and the absence of the quotient. If $|\bar S|\ge3$, then $H$ is finite since its action on $S$ is faithful. We use the following fact at such a prime. A matrix fixing each of three lines with distinct reductions modulo $p$ to depth $l\ge1$ is projectively the identity modulo $p^l$. Take two of the primitive lines as a basis. Both off-diagonal entries vanish at this precision, and the third line has both coordinates units, forcing equal diagonal entries.

For large $i$, each of $V,U$ agrees with some $T,R\in H$, respectively, to a precision tending to infinity. Choose once a depth $a_0\ge 2$ separating $S$ and, when $H$ is finite, also separating $H$. Whenever one of our matrices preserves $S$ at depth $l\ge a_0$ and agrees with its indicated limiting element modulo $p^{a_0}$, it takes each $s\in S$ to the image prescribed by that element modulo $p^l$. For $|\bar S|\ge3$ this gives **projective matrix agreement** to depth $l$ by the three-line fact.

## 3. Odd primes

If $|\bar S|=1$, the mod-$p$ image of $H$ is contained in the affine group over $\mathbb F_p$, after a change of basis. Its multiplicative image has odd order by §2. Its translation kernel has order dividing $p$, so the whole reduction has odd order. All further reduction kernels are $p$-groups. In particular for each late $V$ there is an odd $r$ such that $V^r$ is projectively the identity modulo $p^{a_0}$.

Let $L=k_{i+1}$. The matrix $V^{2r}$ preserves $S$ modulo $p^L$ by (3), and hence fixes it pointwise at that precision. For a row $s$ and any lift $A$ of $V^r$, Cayley–Hamilton gives
$$
 \det(s,sA^2)=\operatorname{tr}(A)\det(s,sA).
 \tag{4}
$$
The trace is a unit since $p$ is odd. Thus $V^r$ fixes the same lines modulo $p^L$. Bézout for $2,r$ shows that $V$ preserves $S$ there. So $k_i=L$.

Suppose $|\bar S|\ge3$. Reduction modulo $p$ is injective on the finite $H$. Indeed a projective matrix congruent to the identity modulo $p$ has a lift $I+pB$, and the binomial argument of [RETURNS (6)](../../RETURNS.md#the-boundary-and-its-possible-rows) works at initial depth one for odd $p$, using $j-1>v_p(j)$ for $j\ge2$. A nonidentity matrix moves some line, whose iterates then never return.

For all large $i$, the reduction of $V$ modulo $p$ cannot be a nonidentity involution. Otherwise (3) makes the common reduction of $H$ cyclic, generated by the image of $U$, with even order since it contains the involution. This contradicts §2. In particular $V$ has unit trace, as does its approximant $T$ in $H$.

By §2, $V^2$ agrees projectively with $T^2$ modulo $p^L$. Using determinant-one lifts, they agree **as matrices** at this depth. Their scalar ratio is a square root of $1$ modulo $p^L$, and is $1$ modulo $p$ since $V,T$ already agree up to sign there. Now
$$
 V^2+I=\operatorname{tr}(V)V,\qquad
 T^2+I=\operatorname{tr}(T)T.
$$
It follows that $V$ agrees projectively with $T$ modulo $p^L$ and again $k_i=L$. At either size of $\bar S$ there can be no further increase, contradicting $k_i\to\infty$.

## 4. The possible jumps at two

If $|\bar S|=1$, the mod-2 image fixes a point of the three-point projective line and is a $2$-group. Every further finite reduction is a $2$-group as well, so all are trivial by §2. Hence $H=1$ and $S$ is a singleton.

If $|\bar S|\ge3$, the finite $H$ injects into $\mathrm{PGL}_2(\mathbb F_2)=S_3$. Indeed a finite-order determinant-one lift congruent to $I$ modulo 2 has square congruent to $I$ modulo 4. The latter is projectively trivial by (6) of RETURNS. More explicitly the square itself is the identity, since its determinant is $1$ and $-I$ is excluded modulo 4. A determinant-one involution in characteristic zero is scalar. By §2 the only remaining nontrivial image is cyclic of order three. In this case $S$ is an orbit of three lines with distinct reductions.

In both cases let $k=k_i$, $L=k_{i+1}$, with $i$ large. Then
$$
 0\le L-k\le 1.
 \tag{5}
$$
Indeed $V^3$ is projectively the identity modulo $2^{a_0}$, so a lift of $V^3$ has trace of valuation one. Since $V^6$ fixes $S$ pointwise modulo $2^L$, (4) shows that $V^3$ fixes it modulo $2^{L-1}$. Combine with $V^2$ by Bézout. At a jump $L=k+1$, (3) forces $V$ to fail to preserve $S$ at the next depth.

Here are two details for $|S|=3$ at a jump with $T\ne 1$. Use lifts of $T,R$, and rescale the lifts of $V,U$ by units. By §2 and (3) they have the form
$$
 V=T(I+2^k X),\qquad U=R(I+2^{k+1}Y)
$$
for integral $2$-adic matrices, with $X$ nonscalar modulo 2. The agreement of $V^2,T^2$ projectively to depth $k+1$ makes $X+T^{-1}XT$ scalar modulo 2. Conjugate this relation by $T$ three times and add the three relations. The left sum vanishes in characteristic two, so the scalar is zero. Thus $X$ centralizes $T$ modulo 2. The centralizer there consists of $0,I,T,T^2$, since $T$ has irreducible quadratic minimal polynomial. Consequently

1. $X$ has trace one modulo 2 and moves **every** residue line. In particular $V$ disagrees with the prescribed image under $T$ at depth $k+1$ on each of the three lines.
2. **The next step cannot jump.** Write $V^2=T^2(I+2^{k+1}Z)$, possible by the exact vanishing of the sum above modulo 2. Taking determinants gives $\operatorname{tr} Z\equiv\operatorname{tr} X\equiv1\bmod2$, by expansion modulo $2^{k+2}$ for $k\ge2$. In $U'=UV^2U$, the perturbation relative to $RT^2R$ at depth $k+1$ has trace $2\operatorname{tr}Y+\operatorname{tr}Z\equiv1\bmod2$, since conjugation preserves trace. A scalar would have even trace. So $U'$ cannot agree projectively with $RT^2R$ at depth $k+2$. By §2 it cannot preserve $S$ to that depth.

When $|S|=3$ and $T=1$, the **preceding** phase had $T_-=R_-\ne1$. Indeed the pair in the cyclic group of order three satisfies $T=T_-^2R_-$ and generates the group. By 2 above that preceding step did not jump. This fact makes a spare level available in the next argument.

## 5. Filling a ball using actual suffixes

At each level $i$ the three suffix choices
$$
 \varnothing,\qquad U,\qquad VU
 \tag{6}
$$
are legal with a predecessor in the common terminal list $VVU$ of both next tiles. Choices at **adjacent** levels are allowed. For any finite collection of levels, concatenate the chosen words in increasing order of level. This is a suffix of the limiting past, by working from high to low as in [RETURNS §1](../../RETURNS.md#independent-choices-of-suffixes). On rows its inverse acts from high to low as well. Thus every resulting row from $S$ belongs to $K$ by (2).

At a jump from $k$ to $k+1$, consider the depth-$k$ balls about $S$ and the two children of each. The distinguished child of a ball is the one containing its member of $S$. The empty suffix realizes that child on the reductions of $S$. Using $(VU)^{-1}$ instead realizes the other child in every ball where the inverse of $V$ fails to follow the prescribed permutation at depth $k+1$, since $U^{-1}$ preserves $S$ at that depth. This gives both children in at least one ball. For a singleton it suffices. For $|S|=3$ and $T\ne1$ we obtain both children in **all** three balls by §4.

The remaining case has $|S|=3$, $T=1$. Use the spare preceding level from §4 as part of this jump. Its three choices in (6) act on $S$ modulo $2^k$ by all three elements of the cyclic group, since $T_-=R_-\ne1$. Apply one such choice after the jump to send a ball with both children to any requested depth-$k$ ball. The map is an isometry, so both children remain available. These spare levels are distinct and none is a jump.

For precision, let $B_j$ be the union of the depth-$j$ balls about $S$. At each jump, including its spare level if needed, the images of $B_{k+1}$ under the available inverse suffix products cover $B_k$. This follows from the child calculation because an isometry maps a whole depth-$(k+1)$ ball onto another. Unused levels may take the empty suffix. Start at an arbitrarily high depth $J$ and work down to a fixed sufficiently large depth $k_0$ by (5). The composition covers $B_{k_0}$ from $B_J$. Reducing modulo $2^J$, inputs in $B_J$ may be replaced by their representatives in $S$. All resulting rows belong to $K$ by (2). Thus $K$ contains all depth-$J$ classes in $B_{k_0}$ for arbitrarily large $J$. Closedness would put a rational row in $K$, impossible.

This proves (1) excludes a survivor without BBEK, either for the global or the local dimension statement. The eventually $F$ alternative in FOURTH-FREE already follows from the finite plateau argument.

## 6. A variable family

The same proof applies for arbitrary integers $a_i\ge0$, $b_i\ge1$ with $m_i=a_i+b_i$ odd, using
$$
 V_{i+1}=V_i^2 U_i,\qquad
 U_{i+1}=V_{i+1}^{\,a_i} U_i V_{i+1}^{\,b_i}.
$$
The exponents need no uniform bound. Cancelling powers of $V_{i+1}$ in groups proves (3) and again gives noncommutation. Both tiles end in $VVU$. The count matrix
$$
 \begin{pmatrix}2&1\\2m_i&1+m_i\end{pmatrix}
$$
has the same reduction modulo 2 as before. In §4 the perturbation of $V_{i+1}$ relative to $T^2R$ at depth $k+1$ has trace $\operatorname{tr} Z+\operatorname{tr}Y$ modulo 2. For $U_{i+1}$ the corresponding trace is
$$
 m_i(\operatorname{tr}Z+\operatorname{tr}Y)+\operatorname{tr}Y
 \equiv 1\bmod 2 .
$$
This preserves the no-consecutive-jump assertion. The argument for the spare level only uses the unchanged first image. The rest of the proof is identical.

## 7. Even exponents in nested returns

The concrete family in [RETURNS (1)](../../RETURNS.md#a-concrete-consequence) with $d_i=2$ also admits an elementary argument. Let $m_i\ge2$ be arbitrary even integers. The recursion is
$$
 B_i=V_i^{m_i-1}U_i,\qquad V_{i+1}=B_i,\qquad U_{i+1}=V_i^2 B_i .
 \tag{7}
$$
Again no upper bound on $m_i$ is needed. The basic hierarchy hypotheses of RETURNS hold after grouping levels for the common suffix. We keep the ungrouped levels for the depth calculation. The count matrices
$$
 N_i=\begin{pmatrix}m_i-1&1\\ m_i+1&1\end{pmatrix}
$$
are all the same modulo 2, with any two consecutive counts giving the zero matrix there. The present proof covers every prime.

Here $G_{i+1}=\overline{\langle V_i^2,B_i\rangle}$ and $G_i=\overline{\langle V_i,B_i\rangle}$. Thus §§2–3 apply with $B_i$ playing the role of the unchanged generator in (3). In particular all odd primes are settled. At $2$ we again have either a singleton with trivial $H$ or three lines with $H=C_3$, and jumps have size one. At a jump $V_i$ fails at the next depth and $B_i$ preserves $S$ there. The two suffixes
$$
 \varnothing,\qquad V_i^{m_i-2}U_i
$$
are available with a predecessor in every next tile. The second equals $V_i^{-1}B_i$ on matrices. It gives the other child in at least one ball, as in §5. This suffices for a singleton.

### The three-line case

Write $T_i,R_i\in H$ for the approximants to $V_i,U_i$. They follow (7) exactly in $H$ from some level on, by finite reduction separating $H$. Call $i$ an identity index if $T_i=1$. At such an index $T_{i+1}=R_{i+1}=R_i\ne1$, so identity indices are never consecutive. At a jump with $T_i\ne1$ the first part of §4 again gives both children in every ball. Its no-consecutive-jump assertion holds as well. In fact use
$$
 V_i=T_i(I+2^k X),\quad B_i=T_{i+1}(I+2^{k+1}Y),\quad
 V_i^2=T_i^2(I+2^{k+1}Z)
$$
up to choice of lifts as there. In $B_{i+1}=B_i^{m_{i+1}-1}V_i^2 B_i$, the perturbation at depth $k+1$ has trace
$m_{i+1}\operatorname{tr}Y+\operatorname{tr}Z\equiv1\bmod 2$. Thus $B_{i+1}$ cannot preserve $S$ one digit more. Every jump at an identity index has a spare preceding level.

At a jump with $T_i=1$, write $m=m_{i-1}$ and $T=T_{i-1},R=R_{i-1}$. We have $T\ne1$ and $T^{m-1}R=1$. If $m\ge4$, the spare level gives all three phases by the suffixes $U_{i-1},V_{i-1}U_{i-1},V_{i-1}^2 U_{i-1}$, each with a predecessor. If $m=2$, the empty suffix and $U_{i-1}$ give two different phases since $R=T^{-1}$. In that case we need to know that at least two balls can branch.

If eventually every pair of successive identity indices has distance two, then at each late identity index also $T=R\ne1$. The relation $T^{m-1}R=1$ gives $3\mid m$, hence $m\ge6$ and all three phases are available. To finish we treat the remaining possibility.

### A trace estimate when identity indices have larger gaps

Define $t_i$ to be the minimum entry valuation of the additive commutator $V_iU_i-U_iV_i$ of the actual integral matrices. It is finite, since the transfer is injective on positive digit words. The group $H$ is abelian, so $t_i\ge k_i$ eventually by §2. Cayley–Hamilton gives
$$
 V_{i+1}U_{i+1}-U_{i+1}V_{i+1}
 =-\operatorname{tr}(V_i)\,V_i^{m_i-1}(V_iU_i-U_iV_i)B_i.
$$
All outside matrix factors are integral and invertible at 2. Thus
$$
 t_{i+1}-t_i=
 \begin{cases}1&T_i=1,\\0&T_i\ne1.\end{cases}
 \tag{8}
$$
In particular identity indices occur infinitely often since $k_i\to\infty$. We may now assume infinitely many gaps between them exceed two. It follows that $t_{i+2}-t_i\le1$ and $i/2-t_i\to\infty$.

Let $\widetilde H$ denote the six determinant-one lifts of $H$ and let $D$ lift a generator. These lifts commute. Every generator $V_i,U_i$ commutes with $D$ modulo $2^{t_i}$. Indeed $H\subseteq G_i$, so $D$ modulo $2^{t_i}$ is a unit multiple of a word in $V_i,U_i$ and their inverses by definition of the closed projective subgroup. The generators commute at this depth as matrices.

Choose the actual determinant-one approximants $\widetilde T_i,\widetilde R_i\in\widetilde H$ to the integral matrices. Existence with precision tending to infinity follows from compactness. Uniqueness at a fixed separating depth gives the exact recursion (7) on these lifts from some level on. Write
$$
 V_i=\widetilde T_i(I+E_i),\qquad
 U_i=\widetilde R_i(I+F_i),\qquad
 \Pi(A)=\frac{A+D^{-1}AD+D^{-2}AD^2}{3}.
$$
Let $z_i$ be the minimum entry valuation in $\Pi(E_i),\Pi(F_i)$, allowing $+\infty$. This average is integral and unchanged by conjugation by any lift of $H$. Both errors equal their averages modulo $2^{t_i}$ by the commutation just proved. Hence each error has entry valuation at least $\min(z_i,t_i)$.

In the expansion of the next two levels, terms of degree at least two in $E_i,F_i$ are divisible by $2^{2\min(z_i,t_i)}$. Averaging kills the conjugations in the linear terms, so those terms after averaging are given by $N_{i+1}N_i$ on the column of averaged errors, with the same count at each entry. This two-step count is even. The argument is uniform for long words since all coefficients and conjugating matrices are integral. As $z_i\to\infty$ we obtain
$$
 z_{i+2}\ \ge\ \min(z_i+1,2t_i).
 \tag{9}
$$
Subtract $t_{i+2}$. Along each parity the difference increases by at least $1-(t_{i+2}-t_i)$, subject to a lower-bound cutoff $2t_i-t_{i+2}\to\infty$. The nonnegative increments in that lower bound sum to infinity on either parity because $i/2-t_i\to\infty$. For any fixed target, start when the cutoff is always larger than the target and iterate. Thus $z_i-t_i\to\infty$.

Eventually both errors vanish modulo $2^{t_i}$, and therefore $k_i=t_i$. At level $k_i+1$ their leading matrices $2^{-t_i}E_i,2^{-t_i}F_i$ have zero trace modulo 2, for example by expanding the determinant-one identities. A nonscalar trace-zero matrix over $\mathbb F_2$ fixes at most one projective line, because fixing two would make it diagonal with equal entries. Thus at each late jump $V_i$ moves at least two of the three lines away from their prescribed children. Even the two distinct phases of a spare level with $m=2$ can transport those two choices to cover all three balls, since the acting group is cyclic of order three.

We have covered every sufficiently late jump, each with at most one unused preceding level. The covering argument in §5 applies unchanged. This proves the claim for (7).

## 8. Prime-to-$p$ powers in general

This part concerns the arbitrary two-generator hierarchies of [RETURNS §2](../../RETURNS.md#2-a-test-involving-only-two-by-two-integer-counts). Insert the elementary intermediate pairs. They preserve the nesting and have the same intersection $H$. At any fixed residue depth all late intermediate groups have the same reduction as $H$. The same finite orbit $S$ works and its preservation depths are still nondecreasing, finite, and tend to infinity. None of these facts require a dimension theorem. A swap or a multiplication leaves the group unchanged. A power step takes $(A,B)$ to $(A^d,B)$.

**Claim.** Suppose $p$ divides none of the late powering exponents, and after discarding an initial segment there is no continuous quotient of $H$ of prime order $\ell$ dividing any of these exponents. Then the hierarchy is impossible. In particular the nilpotence hypothesis (7) of RETURNS suffices at these primes without using a dimension theorem. Indeed a quotient of order $\ell$ would factor through a fixed finite reduction as in §2. The nonzero columns of images of the original pairs could never be killed by a product of the count matrices.

Let $A,B$ denote the input matrices at a late power step and let $L$ be the new depth. We prove that $A$ already preserves $S$ at depth $L$. The argument for $\bar S$ of size one in §3 extends directly. The reduction of $H$ has order coprime to $d$, since it is an extension of a cyclic multiplicative image by a $p$-group. Hence $A$ has order coprime to $d$ at every finite depth by the $p$-group property of the successive kernels. Thus $A$ is in the cyclic group generated by $A^d$ at the required depth.

If $|\bar S|=2$, the quotient by the permutation action forces $d$ odd. A matrix preserving the two residue lines either fixes them both, acting as a rotation in a diagonal cyclic group, or swaps them by an involution which inverts the rotations. If the reduction of $A$ swaps the lines it has order coprime to $d$. Otherwise the reduction of $B$ must swap them by transitivity. The pairs $A,B$ and $A^d,B$ generate the same group modulo $p$. Their diagonal parts are generated respectively by $A$ and $A^d$, since a swapping element squares to the identity projectively. Again the reduced order of $A$ is coprime to $d$, giving the claim as above.

If $|\bar S|\ge3$, take $T\in H$ agreeing with $A$ at a fixed separating depth. Then $A^d$ agrees projectively with $T^d$ modulo $p^L$ by §2. Write
$$
 T^d=c_d(T)T+b_d(T)I
$$
by Cayley–Hamilton. Here $c_d(T)$ is a unit. For a scalar reduction $\lambda I$ it reduces to $d\lambda^{d-1}$, for example by the recurrence for the coefficient. For a nonscalar reduction its vanishing would imply that the reduction of $T^d$ is scalar, so the common reduced group would be cyclic generated by $B$ and would contain a nonidentity element of order dividing $d$. This would give a forbidden prime quotient.

Now $A$ commutes as a matrix with $T^d$ modulo $p^L$, since $T^d$ agrees with $A^d$ up to a unit. Hence $A$ commutes with $T$ modulo $p^L$ since $c_d(T)$ is a unit. The class $AT^{-1}$ has $d$-th power equal to the identity at that depth and is trivial modulo $p$, so itself is trivial modulo $p^L$. This proves the claim. The argument handles all sufficiently late steps, contradicting divergence of the preservation depths.

## 9. A finite cyclic limit cannot persist at good primes

For any hierarchy in §8 with all late powering exponents prime to $p$, the limiting group $H$ cannot be finite, **even if the quotient test fails**. This extends the determinant-unit part of [STATIONARY §4](../../STATIONARY.md#4-the-finite-cyclic-case) to nonstationary positive operations. We supply details, since norm estimates through arbitrarily long words require care.

First suppose a nonidentity $T\in H$ with $T^d=1$ occurs as a limiting powered generator at infinitely many late power steps with fixed exponent $d$. Here and below an occurrence as a limit means that the powers are applied to matrices tending projectively to $T$. Passing to a subsequence, the other generator tends to $R\in H$. Finite reduction at each depth shows that $H$ is generated by $T^d,R$, and thus is cyclic generated by $R$. In particular $R$ is nonscalar.

Choose actual lifts with determinant $\pm1$, passing to a subsequence fixing both determinants. The preimage $\widetilde H$ of $H$ among these determinant classes is finite and abelian. Every lift is a scalar times a power of a single one. Right after the power step the actual pair $X_i=A_i^d,Y_i=B_i$ tends as matrices to $X_*=T^d$ scalar and $Y_*=R$ nonscalar, with lifts understood. All later pairs approach $\widetilde H$ in both entries by compactness.

Take a traceless $Z$ of maximum entry norm one proportional to the traceless part of $R$. Its square is a nonzero scalar since a nonscalar finite projective order matrix has distinct eigenvalues. Conjugate by a matrix tending to $I$ so the traceless part of $Y_i$ is proportional to $Z$. Indeed the traceless parts of $Y_i$ have scalar squares approaching the nonzero square of the traceless part of $R$. Divide by square roots of the ratios tending to one. Such square roots exist sufficiently close to one, also at $2$. The resulting matrices have the same square, and taking bases consisting of a fixed vector and its image yields a conjugation tending to $I$, by choosing that vector off the eigenlines. All these conjugations are integral with integral inverse for large $i$.

In this basis put $X_i=X_*(I+E_i)$ and $Y_i=Y_*(I+F_i)$ and set $\eta_i=\max(\|E_i\|_p,\|F_i\|_p)$ in maximum entry norm. Then $\eta_i>0$ since a positive word matrix is never scalar. It tends to zero. As in STATIONARY,
$$
 E_i=x_i Z+o(\eta_i),\qquad F_i=y_i Z+o(\eta_i),\qquad
 \max(|x_i|_p,|y_i|_p)=\eta_i .
$$
Indeed the determinants give traces $O(\eta_i^2)$ of both errors. The second error belongs to the algebra spanned by $I,Z$. For the first error use $A_i^d=c_d(A_i)A_i+b_d(A_i)I$. Its traceless part is proportional to that of the conjugated $A_i$, whose limit is a nonzero multiple of $Z$ by cyclicity and nonidentity of $T$. The fixed loss in division by $2$ does not affect these little-oh bounds.

Fix one sufficiently late $i$ and use this **same conjugation** for every later pair. For any positive word in $X_i,Y_i$ of counts $u,v$, the value in this basis is
$$
 X_*^u Y_*^v\Big(I+(u x_i+v y_i)Z+O_i\Big),\qquad
 \sup_{\text{all such words}}\|O_i\|_p=o(\eta_i).
$$
The limiting lifts commute with $Z$, so collecting the terms of degree one gives the displayed coefficient. Conjugations by the lifts preserve maximum entry norm. Every higher-degree term has norm at most $\eta_i^2$, with the same bound for their sum by the ultrametric inequality regardless of length. The errors in the linear terms are uniformly smaller than $\eta_i$ for the same reason.

Every subsequent pair consists of two such words. Its count matrix relative to the marked pair has determinant a $p$-adic unit, so one of the two new linear coefficients has norm exactly $\eta_i$. Choose $M$ killing every lift in $\widetilde H$. Apply the uniform expansion directly to the $M$-th power of that word. Its predicted lift is $I$, and its linear coefficient has norm $|M|_p\eta_i$. For sufficiently large $i$ the remainder is strictly smaller. The actual $M$-th power therefore has distance exactly $|M|_p\eta_i$ from $I$, unchanged under the fixed integral conjugation. But both $M$-th powers must tend to $I$ along later pairs. This contradiction rules out the hypothesized limiting powered generator.

It remains to see why some such generator would be necessary if $H$ were finite. For odd $p$, reduction modulo $p$ is injective on $H$ by §3. For $p=2$, if a finite-order element of $H$ is nonidentity modulo $2$ and becomes the identity there under an odd power, its reduction has order $3$ in $S_3$. Its cube is in the projective kernel modulo $2$, hence has order at most two by squaring a representative congruent to $I$ and using the torsion-free kernel modulo $4$. If this cube were a nonidentity projective involution, for a determinant-$\pm1$ lift $T$ we would have
$$
 0=\operatorname{tr}(T^3)=\operatorname{tr}(T)
 \big(\operatorname{tr}(T)^2-3\det T\big).
$$
The trace is odd by reduction modulo $2$ and its square is $1$ modulo $8$, excluding both signs. Thus in every case a nonidentity reduction killed by a late power gives a killed nonidentity limiting generator, by taking a subsequence and using finiteness of the list of exponents.

For a singleton $S$, formula (4) with $c_d(A)$ in place of the trace now proves exact preservation depth through the power step. Its vanishing modulo $p$ would give precisely the excluded nonidentity reduction. If $S$ has more than one element and all reductions coincide, enlarge the common residue ball first. More explicitly, let $r$ be the largest depth for which $S$ is in one ball. In a common affine chart place a member at zero, so the ball is $p^r\mathbb Z_p$. Every sufficiently late group preserves this ball. In the coordinate $z/p^r$ the action is still by integral invertible matrices, since in a fractional-linear expression $(az+b)/(cz+d)$ the denominator at zero is a unit and $p^r\mid b$. Determinants are unchanged. Distances within the ball are multiplied by $p^r$ and the depth to which a late group preserves $S$ is reduced by exactly $r$. This conjugation gives at least two distinct reductions. The preceding finite-order argument applies also in these coordinates.

With at least three distinct reductions, use the last argument of §8 since the only possible obstruction there was a killed nonidentity reduction. With exactly two, the same dihedral argument works. A swapping $A$ with $d$ even would be a killed nonidentity reduction, and a swapping $A$ with $d$ odd already has reduced order coprime to $d$. Thus all sufficiently late power steps preserve depth unchanged. This contradicts divergence and rules out finite $H$.

## 10. Quantitative depths exclude infinite limits

The following strengthening uses the [power saving in the entropy audit, §§9–13](ENTROPY-AUDIT.md#9-a-stronger-rate-by-keeping-the-same-parameters). It applies to the **nonstationary** two-generator setting of [RETURNS §2](../../RETURNS.md#2-a-test-involving-only-two-by-two-integer-counts) when the list of elementary operations per level has uniformly bounded length and the exponents come from a finite set. In particular the number of elementary multiplications per transition is bounded here. We continue to require the fixed common-suffix and mixing condition of RETURNS §1.

**Claim.** If $C_p(x)>0$ then the limiting group $H$ is finite cyclic and the terminal orbit $S$ is a singleton. The prime $p$ must divide a powering exponent used infinitely often. The cyclic order divides $p-1$ when $p$ is odd and divides two when $p=2$. There must be a prime $\ell$ dividing both that order and some exponent used infinitely often for which the count products on some tail are never zero modulo $\ell$.

First we give the quantitative depth bound. The all-column cut product bound yields for some $\sigma>0$, uniformly over the depth $h\ge1$ and the parent residue meeting $K$,
$$
 \#\{r\bmod p^{h+J}: r\in K\text{ in the parent residue}\}
 \le \exp\big(O(J^{1-\sigma})\big).
 \tag{10}
$$
Indeed the common parent determines a lattice of index $p^h$ balanced to a fixed constant by the all-column bound. The lattice operation of [ENTROPY-AUDIT §10](ENTROPY-AUDIT.md#10-exact-closure-under-two-operations) uses a common $U$ and sends $r$ to $p^{-h}rU$, multiplying projective distances by $p^h$. The bounded list of unimodular normalizations $V$ gives only a fixed number of isometries. Now use (23) there. No initial shift is needed for this all-column application.

Combine (10) with the [independent suffix choices](../../RETURNS.md#independent-choices-of-suffixes) and the [finite plateau estimate](../../RETURNS.md#a-finite-bound-on-time-spent-at-one-depth). Each sufficiently late string of $L+1$ levels visits at least $(L+1)/(bB)$ distinct depths for constants $b,B$ of that note. Selecting every $b$-th distinct depth allows at least $(L+1)/(b^2B)$ independent bits. If $t=|S|$, they give at least $2^{(L+1)/(tb^2B)}$ distinct residues at depth $k_{i+L}+1$ in the union of $t$ depth-$k_i$ balls. Hence for some $c>0$ and $\gamma=1/(1-\sigma)>1$,
$$
 k_{i+L}-k_i+1\ge c L^\gamma
 \tag{11}
$$
uniformly for large $i,L$. A window beginning at an intermediate operation and containing $L$ full levels has the same lower bound, by nesting.

Choose power steps with increases tending to infinity. This is possible by (11) and the uniform bound on the number of operations per level. After taking a subsequence, the same exponent $d$ is applied to pairs
$$
 (A_i,B_i)\longrightarrow (A,B).
$$
By [RETURNS §2, through the proof after (8)](../../RETURNS.md#2-a-test-involving-only-two-by-two-integer-counts), $A\ne1$, $A^d=1$, and $H=\overline{\langle B\rangle}$. Use the phase just after this operation, with limiting pair $(1,B)$. Every subsequent intermediate limiting pair still generates $H$, by nested compactness at each fixed depth.

### The infinite procyclic case

Suppose $H$ is infinite. Then $B$ has infinite order, fixes its finite orbit pointwise, and $S=\{q\}$. In fact any nonscalar power of an infinite-order projective matrix has the same fixed lines. Also $H$ has a quotient of order $p$ sending $B$ to a generator. Its cyclic finite reductions have unbounded orders and all successive reduction kernels are $p$-groups.

Fix a large $J$. Pass to a further subsequence on which the remaining operations of the current level and the following $J$ full levels are identical across our marked phases. There are finitely many possible lists at fixed $J$, with uniform bounds in the estimates below. At every intermediate limit the generators have the form $(B^u,B^v)$ with a column of nonnegative integer exponents obtained by the corresponding count matrices from $(0,1)^{\mathsf T}$. This column is **primitive modulo $p$** at every phase, because its images still generate the order-$p$ quotient. We do not require the count matrices to be invertible modulo $p$.

For a power step on $B^u$ of exponent $e$, with a swap of notation if needed, there is a constant $C_1$ independent of $u,J,e$ such that
$$
 v_p(c_e(B^u))\le C_1+
 \begin{cases}
 v_p(u)&u>0,\\
 0&u=0 .
 \end{cases}
 \tag{12}
$$
Here $c_e$ is the coefficient in §8. Its valuation is unaffected by a change of lift by a unit. Since $B$ fixes a row over $\mathbb Q_p$, its two eigenvalues lie there and are units. With repeated eigenvalues the valuation is $v_p(e)$, also valid for $u=0$. Otherwise the eigenvalue ratio $\lambda$ has infinite order. For $u>0$ the coefficient is nonzero and its valuation is at most $v_p(\lambda^{eu}-1)$. Choose $m$ with $\lambda^m\equiv1\bmod p^2$. The last valuation is at most $v_p(\lambda^{meu}-1)=v_p(\lambda^m-1)+v_p(eu)$ by the binomial expansion. This proves (12).

Because $q$ is a singleton, a power step on an actual generator $X$ increases depth by at most $v_p(c_e(X))$, by taking determinants with $q$ in the Cayley–Hamilton identity. For any fixed $J$, every coefficient in (12) is nonzero and continuity gives exactly the same valuations along sufficiently late approximating windows. The remaining operations preserve the group and its depth.

We bound the sum of the positive-exponent valuations on this fixed window. Write $u_i$ for the exponent of the generator being powered at each power operation. Each nonzero $u_i$ is at most $\exp(C_2(J+1))$ since individual operations and the number per level are bounded. Suppose $p^h$ divides two such exponents. At the first position the other coordinate is a unit. In the intervening count product, the entry in that other column and the row of the second powered coordinate must be divisible by $p^h$. If the two operations are separated by at least $b+2$ levels this entry is strictly positive. Indeed the product contains a complete run of $b$ levels with every original type in both outputs by the common-suffix hypothesis, and all intermediate counts have no zero row or column. With $s$ the distance in levels, this positive entry is at most $\exp(C_3(s+1))$. Hence $s+1\ge c_1 h$.

For each $h$ select qualifying positions greedily, skipping the next $b+2$ levels after each selection. Each selection accounts for a bounded number of positions. Consecutive selected positions are separated by at least $c_1 h-1$ levels, giving $O(1+J/h)$ qualifying positions in total, using the trivial bound for small $h$. Summing over $h\le C_4(J+1)$ gives
$$
 \sum_{i:\,u_i>0} v_p(u_i)=O(J\log(\mathrm e J)).
 \tag{13}
$$
All constants are independent of the chosen window. By (12) the same upper bound holds for the total increase in depth on arbitrarily late approximating windows of length $J$ full levels. This contradicts (11) for large $J$. The order of quantifiers matters here. First fix $J$, then take a subsequence and approximate the entire window.

## 11. A finite orbit of size greater than one

It remains to exclude $|S|>1$ for the finite cyclic $H$ just obtained. At each marked phase use the conjugation in §9, which did not require any restriction on $p$ for the leading expansion. Write $a_i=-\log_p\eta_i$. At depth $a_i$ the group just after the power step is conjugate on reduction to a group generated by the scalar $X_*$ and the lift $Y_*=B$. Its projective order is at most $|H|$. It contains the reduction of $H$ in the original basis, of order $|H|$ for large $i$. The two reductions are therefore identical in that original basis. The depth just after the step is at least $a_i$.

During the remaining operations of this level and any fixed next $J$ full levels, the count product $M$ is an integral matrix with nonzero determinant and $v_p(\det M)\le C_5(J+1)$. The adjugate bound gives
$$
 \|M (x_i,y_i)^{\mathsf T}\|_p\ge
 p^{-C_5(J+1)}\eta_i .
$$
Use the uniform expansion of §9 on the later generator with the larger linear coefficient, raised to the fixed power $M_0$ killing the finite lift group. Its leading displacement matrix is $\xi_i Z$ with
$|\xi_i|_p\ge |M_0|_p p^{-C_5(J+1)}\eta_i$, and error $o(\eta_i)$. Since $|S|>1$, the generator $B$ does not fix $q$. Hence $\det(q,qZ)\ne0$. Undoing the near-identity conjugation leaves this determinant bounded away from zero. For each fixed $J$, at all sufficiently late marked steps the resulting projective distance of $q$ from its image under this power is at least a fixed positive multiple of $p^{-C_5(J+1)}\eta_i$. At the same time that power tends to the identity and must fix $q$ modulo the final preservation depth, by separation of $S$. The final depth is at most $a_i+C_5(J+1)+O(1)$. This contradicts (11).

Thus $H$ is finite cyclic fixing a single row. Its eigenvalue ratio embeds it into the roots of unity in $\mathbb Q_p^\times$ since it has a rational line over $\mathbb Q_p$. The order divides $p-1$ for odd $p$ or two for $p=2$, by reduction modulo $p$ or $4$ and torsion-freeness of the corresponding principal units. If $p$ divides no late exponent, §9 already excludes finite $H$. Finally any prime divisor of the order of the nonidentity $A$ killed at the marked power step divides both $d$ and $|H|$. The cyclic quotient argument in §2 gives the claimed surviving count column.

In particular every such two-generator nonstationary hierarchy is excluded at all primes if all nontrivial late power exponents are powers of a **single odd prime**. If all nontrivial exponents are powers of two only $p=2$ remains, and that case requires a split involution and a nonvanishing mod-2 count column. These conclusions require the bounded operation lengths in §10.

## 12. Consequences for power-free complexity at odd primes

Let $E\ge5$, suppose $C=C_p(x)>0$, and let $X$ be an $E$-power-free minimal subsystem of the two-sided limits with factor complexity $P$. The following argument uses the Creutz–Pavlov presentation exactly as in [FOURTH-FREE §1](../../FOURTH-FREE.md#1-two-words-at-each-level). Keep the notation $m,n,r,a,b,S,h,d=n-m$ of [POWER-SLOPE](../../POWER-SLOPE.md), and put
$$
 \lambda=\frac{\sqrt{(E-3)^2+4(E-3)}-(E-3)}2,\qquad
 B=p^4(p^2-1)p^{2\lfloor\log_p(2/C)\rfloor+1}.
$$
The following bound holds at every prime, with the new gains for odd primes:
$$
 \boxed{\displaystyle
 \limsup_{q\to\infty}\frac{P(q)}q\ \ge\
 1+\max\left\{
 \min\left(\frac12,\frac{p-1}{E-1}\right),
 \min\left(\frac13,\frac{p-1+E^{-3B}}{E-2+\lambda}\right)
 \right\}.}
 \tag{14}
$$
In particular a **fifth-power-free** minimal language of slope below $3/2$ is excluded at **every odd prime**. The same holds when $E\le 2p-1$. For the original continued fraction a lower bound on this subsystem's complexity is also a lower bound on the complexity of the whole expansion.

To prove (14) it suffices to consider slope below $3/2$. All rules of the presentation factor into the allowed positive operations. In the pure case $r=0$, replace $U$ by $V^{m-1}U$, power $V$ by $d$ if necessary, then multiply and swap. For $r>0$ write $B_0=V^{r-1}U$. The images are
$$
 V'=V^{m-r}B_0^2,\qquad U'=V^d V'.
$$
Thus the only extra powering exponent is two. The transition lengths are bounded, since $s v^{n-1}t$ has period $a$ and gives $S+(n-1)a<Ea$, so $n\le E-1$. Both images end in $U$, and the new long tile contains both old letters. Three levels suffice for the common terminal list with both types in noninitial positions, and noncommutation follows from aperiodicity. The tiling hypotheses of RETURNS hold. By §11, **for odd $p$ there are infinitely many levels with $p\mid d$**. At $p=2$ either $r>0$ infinitely often or there are infinitely many even $d$.

At any level with $d\ge2$, including $r>0$, the word $s v^{n-2}t$ is right-special by reading in the $v^{n-1}u$ part of the long tile starting before the first or second $v$. Its common suffix with the nested right-special word $s't'=s v'v^{m-1}t$ has length exactly $S+(m-1)a$. Before the final $v^{m-1}t$ one ends in $v$, the other in $u$. This uses the same strict suffix argument as in FOURTH-FREE. The nested word is long enough by taking a later level if necessary, since all later words end in $s't'$ and $|s't'|>S+(m-1)a$. The resulting $(d-1)a$ extra complexity increments end at
$$
 Q=S+(n-2)a=na+b-h<(E-1)a .
$$
Infinitely many $d\ge p$ give the first minimum in (14). Infinitely many $r>0$ give slope at least $4/3$ by [POWER-SLOPE §1](../../POWER-SLOPE.md#1-the-two-kinds-of-extra-factors), which suffices for the first minimum at $p=2$.

For the second minimum suppose the slope is below $4/3$. We can discard all $r>0$ and work with a pure tail containing infinitely many $d\ge p$. At all sufficiently late $d\ge2$ the strict slope margin and the single extra interval give
$$
 3(d-1)a<Q,\qquad
 ma+b-h>(2d-3)a\ge(d-1)a.
 \tag{15}
$$
The recursions are
$$
 a'=ma+b,\quad b'=da,\quad h'=h+(d-1)a,\quad S'=S+(m-1)a+a'.
$$
Consequently $a'>h'$ and $S'>Q$ at each such step. Also $b'/a'<2$. At a $d=1$ step $h<a$ is preserved, $b'/a'<1$, and $S$ increases. Thus $h<a$ eventually, and $h'-b'=h-a<0$ gives $h<b$ eventually. Since $n=E-1$ would require $h>b$ by the period inequality, one has $n\le E-2$ on the late tail.

The extra intervals now lie strictly between successive values of $S$, so they accumulate without overlap. Their lengths are exactly the increments of $h$. Hence
$$
 P(Q+1)-(Q+1)\ge h+(d-1)a-O(1).
 \tag{16}
$$
The group-preserving $d=1$ transitions cannot occur $3B$ times consecutively by the finite plateau argument, as in POWER-SLOPE. As $a'/a=m+b/a<E$, this gives $h/a\ge E^{-3B}$ eventually.

For completeness, write $x_i=b_i/a_i$, $z_i=h_i/a_i$. Starting at any late $i_0$, put $y_{i_0}=x_{i_0}$ and $y_{i+1}=1/(m_i+y_i)$. Then
$$
 |x_{i+1}-y_{i+1}|
 \le\frac{d_i-1+y_{i+1}|x_i-y_i|}{m_i+x_i}
 \le z_{i+1}
$$
by induction, with no restriction $d_i\le2$. As $1\le m_i\le E-3$, the invariant interval and two-step contraction of [POWER-SLOPE §3](../../POWER-SLOPE.md#3-a-comparison-continued-fraction) give $y_i\le\lambda+o(1)$. This bounds $Q/a=n+x_i-z_i\le E-2+\lambda+o(1)$. Applying (16) at the infinitely many $d\ge p$ proves the second minimum of (14).

## 13. The exact depth law in the residual dyadic case

Continue under §§10–11 with $p=2$ and a positive lower bound. Use the intermediate pairs of elementary operations. Denote an actual pair of integral matrices by $A,B$ and write $\nu$ for the minimum 2-adic entry valuation of a matrix, or the usual valuation on a scalar. Set
$$
 k=k_i,\qquad K=AB-BA,\qquad t=\nu(K),\qquad
 b(D)=\nu(D^2-I),\qquad b_*=\min(b(A),b(B)).
$$
The symbol $b_*$ in this section has no connection with the word lengths in §12. Both $K$ and the two square errors are nonzero for noncommuting positive word matrices. Write $w(D)=0$ for determinant $+1$ and $w(D)=1$ for determinant $-1$.

By §11, $H$ is a nontrivial split projective involution group fixing the terminal row $q$. In fact its lifts of determinant $\pm1$ are $I,-I,T,-T$, with $T^2=I$, $\operatorname{tr}T=0$, $\det T=-1$. A nonscalar split projective involution has opposite eigenvalues, and $-1$ is not a square in $\mathbb Q_2$. Compactness shows that all late pairs approach this finite set of lifts in both coordinates. In particular $t,b_*,k\to\infty$. Every late pair has at least one negative determinant, since its limiting pair generates $H$.

**Depth law.** At all sufficiently late steps, swaps and elementary multiplications leave $k,t,b_*$ unchanged. For $A\mapsto A^d$ put $e=\nu(d)$. Then
$$
 \boxed{\begin{aligned}
 b_*'&=b_*+e,\\
 k'-k=t'-t&=e+\mathbf 1_{\{e>0,\ w(A)=1\}}(b_*-1).
 \end{aligned}}
 \tag{17}
$$
At every sufficiently late even power we also have
$$
 b(A)=b_*,\qquad b(B)\ge b_*+e,\qquad w(B)=1 .
 \tag{18}
$$
In particular the depth $k$ grows **quadratically** in the number of full levels, with upper and lower bounds of that order. The word “quadratically” refers to growth up to multiplicative constants, without a claim of a limiting coefficient.

### Commutator and row depths

A single elementary operation gives $K'=\pm c L K R$, where $L,R$ are words in the pair or identity and $c=1$ except for powers, where $c=c_d(A)$ in the Cayley–Hamilton notation of §8. Hence $t'-t=\nu(c)$. For powers, with $A$ sufficiently close to one of the four lifts,
$$
 \nu(c_d(A))=
 \begin{cases}
 0 & d\text{ odd},\\
 e & d\text{ even and }w(A)=0,\\
 b(A)+e-1 & d\text{ even and }w(A)=1 .
 \end{cases}
 \tag{19}
$$
Use continuity at $\pm I$ and, for a negative determinant, the identities $A^2-I=(\operatorname{tr} A)A$ and $c_{2r}(A)=(\operatorname{tr} A)c_r(A^2)$. At $\pm T$ the odd coefficient is one. There are only finitely many exponents.

Put $q=(1,0)$ by an integral 2-adic change of basis. Then $T$ has top-right entry zero and diagonal entries $\lambda,-\lambda$ with $\lambda=\pm1$. The generators and their group have top-right entries divisible by $2^k$. At least one generator $D$ has $\nu(D_{12})=k$, and the diagonal entries of every group element are units for $k\ge1$. The identity
$$
 K_{12}=(A_{11}-A_{22})B_{12}-(B_{11}-B_{22})A_{12}
$$
gives $\nu(K_{12})\ge k+1$. Equality holds eventually. Indeed $[D,T]_{12}=-2\lambda D_{12}$, where the bracket denotes the additive commutator. Since $T$ belongs projectively to the closed group of the pair, approximate it, up to a unit scalar, by a word in $A,B$ and their inverses. Its additive commutator with $D$ is a sum of terms $\pm L K R$ with $L,R$ words allowing inverses. This follows by the product rule and $[D,X^{-1}]=-X^{-1}[D,X]X^{-1}$. Their top-right entries have valuation at least $\min(\nu(K_{12}),t+k)$. Since $t>1$ eventually, equality $\nu(K_{12})=k+1$ follows.

In $LKR$ the term $L_{11} K_{12} R_{22}$ therefore has strictly smaller valuation than the other terms in that entry. This proves $k'-k=t'-t$ exactly. This computation uses only the split limit group and its inclusion in every earlier group. It also applies to the examples below without assuming the arithmetic lower bound.

### Square errors and a finite obstruction

Consider any phase with $t>b_*\ge1$. Set
$$
 E_A=(A^2-I)/2^{b_*}\bmod2,\qquad E_B=(B^2-I)/2^{b_*}\bmod2.
$$
The pair commutes modulo $2^{b_*+1}$. For any positive word $W$ in the pair with counts $u,v$ one has
$$
 (W^2-I)/2^{b_*}\equiv u E_A+v E_B\pmod 2.
 \tag{20}
$$
If these two matrices are independent over $\mathbb F_2$, or if $(E_A,E_B)=(w(A)E,w(B)E)$ for one nonzero matrix $E$, a split involution limit is impossible. Every later negative-determinant word then has nonzero square error at this precision, contrary to convergence of both squares to $I$. This test at a **single** phase requires no lower bound on $k$. In applying it to a putative split limit, at least one determinant is negative in every pair since only a negative determinant can produce one at later levels.

By (19) and (11), even powers of negative-determinant generators must occur with bounded gaps measured in full levels. Indeed the other steps give only bounded gains in depth, and there are boundedly many steps per level. For any power at late stages, $b(A^d)=b(A)+e$ by the binomial expansion near $I$ for $A^2$. Just after an even power of a negative-determinant generator we have $t'-b_*'\ge t-1$. Thus eventually $t>b_*$. This inequality persists. Swaps and elementary multiplications then preserve $b_*$ by (20) and invertibility of their counts modulo two. Powers can increase $b_*$ by at most $e$, while $t$ increases by at least $e$.

At an even power the new parity column is $(0,1)^{\mathsf T}$ since it must be nonzero. If $b(B)<b(A)+e$ the new normalized square errors would be $(0,E)$ with $E\ne0$, precisely the obstruction from (20). This proves (18). It gives $b_*'=b_*+e$. At odd powers the same equality with $e=0$ follows directly from the binomial formula. This proves (17) by (19). Special even powers in the second line of (17) have bounded gaps, so $b_*$ grows linearly and their cumulative contribution to $k$ grows quadratically. The upper estimate follows from bounded exponents and boundedly many steps per level.

For the consequences of §§10–11, a single failure of (20)'s necessary condition at a phase with $t>b_*\ge1$ therefore rules out the residual case. The next two sections show the limits of this test and of the quadratic growth restriction.

## 14. An integral hierarchy realizing the residual case

Here is an example showing that the local split degeneration in §13 occurs for actual positive digit matrices. It persists under the fifth-power and complexity restrictions of §15 below. **No lower bound on $C_2$ or $d(K)$ is claimed.**

Fix $a\ge4$ and an integer $s\ge1$. Start with the one-digit words $V=2^a$ and $U=2^{a+1}$, also writing $V,U$ for their digit matrices. Use three of the rules of [FOURTH-FREE](../../FOURTH-FREE.md),
$$
 F:(V,U)\longmapsto (U,VU),\quad
 T:(V,U)\longmapsto (VU,V^2U),\quad
 P:(V,U)\longmapsto (U,V^2U).
$$
For this section $T$ denotes the **rule**, and $J=\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$ is the swap matrix. Rule lists are chronological, so $TF$ means $T$ followed by $F$.

At each cycle use the following list, where $\epsilon$ can be chosen freely as zero or one,
$$
 P,\quad \text{either the empty list or } TF,\quad
 T^{2\epsilon},\quad (TF)^{2s}.
 \tag{21}
$$
The first choice following $P$ will be determined by the traces. At the start of cycle $j\ge0$, the matrices satisfy
$$
 V,U\equiv J\bmod 2^a,\qquad
 \det V=\det U=-1,\qquad
 \nu(\operatorname{tr}V)=a+j=:b,\quad
 \nu(\operatorname{tr}U)\ge b+1.
 \tag{22}
$$
At that time the additive commutator has entry valuation
$$
 t_j=a+\sum_{l=0}^{j-1}(a+l).
 \tag{23}
$$
These assertions hold at $j=0$ by direct calculation. At $P$ the new traces differ by
$$
 \operatorname{tr}(V^2U)-\operatorname{tr}U
       =(\operatorname{tr}V)\operatorname{tr}(VU)
$$
of valuation $b+1$ since $VU\equiv I\bmod4$. Exactly one new trace has that valuation and the other has valuation at least $b+2$. Both new determinants are negative. This step increases $t$ by $b$ by Cayley–Hamilton, and the remaining steps preserve it. In particular the pair after $P$ commutes modulo $2^{b+2}$.

Use the empty list if the first new trace has valuation $b+1$, and $TF$ otherwise. The count of $TF$ modulo two swaps the two coordinates. The counts of $T^2$ and $(TF)^{2s}$ are the identity modulo two. Hence by (20) the normalized square errors at precision $b+1$ finish in the order nonzero, zero. The two outputs again have negative determinant and are congruent to $J$ modulo $2^a$ by the parity of the counts. For these output determinants the square-error valuation equals the trace valuation. This proves (22)–(23) by induction.

After $P$ the two matrices agree with the previous $U$ modulo $2^b$, since $V^2\equiv I\bmod 2^b$. As $U^2\equiv I$ there and the remaining list makes two words of odd length in that pair, both outputs still agree with this $U$ modulo $2^b$. Thus the cycle-start matrices converge to the **same** involution $D\equiv J\bmod 2^a$ of determinant $-1$. At all fixed moduli the generated groups stabilize projectively to $\{I,D\}$. The intersection $H$ is this order-two group and each of its two eigenrows $q$ has singleton orbit.

All pairs are noncommuting. The initial additive commutator is nonzero, the Nielsen operations preserve this fact, and at $P$ the scalar $\operatorname{tr}V$ is nonzero. No pair can share a projective eigenrow over $\mathbb Q_2$ since the initial commutator has nonzero determinant and this persists under all operations. In particular for either $q$ the depths $k_i$ are finite and tend to infinity. The commutator calculation of §13 and (23) give
$$
 k_{\text{start of cycle }j}=j^2/2+O(j).
 \tag{24}
$$
The implicit constant may depend on the chosen sequence. The common-suffix and mixing conditions follow from the rules, as in FOURTH-FREE. The hierarchy has a bounded number of intervening levels per cycle for each fixed $s$.

### The limiting rows need not be quadratic

In fact the free choices of $\epsilon$ give continuum many distinct eigenrows on **each** branch. We give details since a nontrivial split group fixing only rational rows would not illustrate this aspect of the residual case.

At a choice in (21), just after the prescribed empty list or $TF$, call the pair $A,B$. Both are congruent to $J$ modulo $2^a$, both have negative determinant, and their traces are divisible by $2^a$. The eigenrows of $B$ have the form $(1,y_\pm)$ with $y_\pm\equiv\pm1\bmod4$. Indeed its eigenvalues are
$$
 \tfrac12\operatorname{tr}B\ \pm\sqrt{1+(\tfrac12\operatorname{tr}B)^2}
$$
where the square root is chosen congruent to one modulo four. A unit $1\bmod8$ has such a root by lifting successive binary digits. The lower-left entry of $B$ is a unit, giving the row assertion. Choose either row $r=(1,y_\pm)$ and let $l=\nu\det(r,rA)$. This is finite by the nonsingular commutator, and $l\ge a$ since $A\equiv B\bmod 2^a$.

In an integral basis with $r=(1,0)$ we may write
$$
 A=\begin{pmatrix}u&v\\ w&z\end{pmatrix},\qquad
 B=\begin{pmatrix}\lambda&0\\ c&\mu\end{pmatrix},\qquad
 \nu(v)=l.
$$
Here $u,\lambda$ are units, $z\equiv-u,\ \mu\equiv-\lambda\bmod 2^a$. Every word has top-right entry divisible by $2^l$. To compute this entry modulo $2^{l+a}$ one can formally erase every adjacent $AA$ or $BB$. In fact replacing $A^2$ by $I$ inside any word changes it by $(\operatorname{tr}A)$ times another word, and similarly for $B^2$.

For two formal involutions $A,B$, the rule $TF$ sends the pair to $(B,A)$ and $T^2$ sends it to $(A,ABA)$. Thus immediately before the next $P$ the second word in (21) reduces to $B$ when $\epsilon=0$ and $ABA$ when $\epsilon=1$. This distinction persists to the limit. The next $P$ sends the formal pair to two copies of its second member, since its first member is a formal involution. All subsequent complete cycles use odd counts in those identical involutions. Therefore every sufficiently late cycle-start word reduces to the same respective member. Consequently the limiting matrix $D$ for the zero choice has top-right entry divisible by $2^{l+a}$ in the chosen basis. For the one choice that entry has valuation exactly $l+1$, since
$$
 (ABA)_{12}=v(\lambda u+c v+\mu z),\qquad
 \lambda u+c v+\mu z\equiv2\lambda u\bmod4.
$$

Return to the original coordinates. The absolute determinant $\det(r,rD)$ in the 2-adic norm is unchanged by the integral basis change up to a unit factor. As a polynomial in the original $y_\pm$ it factors into the two linear factors at the eigenrows of $D$ with unit leading coefficient $-D_{21}$. The root of the other sign differs from $y_\pm$ at valuation one. The root of the chosen sign is therefore within depth at least $l+a-1$ in the zero choice and exactly $l$ in the one choice. Two sequences differing for the first time at this choice must have different limiting eigenrows, independently of all later choices.

Only countably many rows are rational or quadratic over $\mathbb Q$. We may thus choose both eigenrows to avoid these classes simultaneously. This establishes no uniform Diophantine bound on them.

## 15. Fifth powers and the exact complexity of those examples

The examples of §14 have minimal, fifth-power-free languages of zero entropy. Given any $\delta>0$ we can arrange
$$
 \limsup_{n\to\infty}\frac{P_X(n)}n<3-\sqrt3+\delta .
 \tag{25}
$$
This example is **not** a claim of optimality of the lower bound of [POWER-SLOPE](../../POWER-SLOPE.md) for the Diophantine problem. It shows how close one can get while retaining the split group, the depth law, nonquadratic terminal rows and the global sparse residue estimate below.

Identify the two initial digits with $0,1$ as symbols. Each of the three rules has the form
$$
 \tau_i(0)=0^{m_i-1}1,\qquad
 \tau_i(1)=0^{m_i+d_i-1}1,\qquad
 (m_i,d_i)\in\{(1,1),(2,1),(1,2)\}
$$
in the order $F,T,P$. Put $\Phi_i=\tau_0\cdots\tau_{i-1}$ with composition from right to left. Let $X_i$ be the two-sided subshift of all factors of arbitrarily high tiles using the directive starting at $i$. In particular $X=X_0$. Each image ends in $1$ and the image of $1$ contains both letters. Two steps give both letters in every image and the shortest tile lengths grow at least geometrically over pairs of levels. Hence each finite tile embeds arbitrarily far from either end in higher tiles, and all factors occur with bounded gaps. This gives nonempty minimal subshifts with the stated languages.

Each $1$ terminates a tile and the number of zeros before it since the previous $1$ determines that tile uniquely. All points have a tiling by compactness, with desubstituted type sequence in $X_{i+1}$. Conversely the expansion of any point of $X_{i+1}$ belongs to $X_i$. A periodic point would desubstitute to a periodic point of strictly smaller positive period, since every period contains both symbols and the new period is at most the number of ones in the old period. The infinite descent proves aperiodicity.

### Bispecial factors

A bispecial word has both left and right extensions by both symbols. Include the empty word. At a level with parameters $m,d$, a bispecial word containing a $1$ must have the form
$$
 0^{m-1}1\,\tau_i(W)\,0^{m-1}, \tag{26}
$$
where $W$ is bispecial in $X_{i+1}$. Indeed the initial zero run must be the shorter of the two possible gap lengths so that either preceding symbol is possible. The same holds at the end. The complete interior gaps encode $W$, and the left and right extension symbols of (26) specify the two adjacent gap types, with short type giving symbol $1$ and long type giving symbol $0$. Thus the extension graph is preserved up to exchange of labels on each side. This works also for empty $W$, and proves the converse. In particular all occurrences of (26) correspond to occurrences of $W$ at the desubstituted level, with the initial cut of $W$ just after the first $1$ of (26).

The bispecial words with no $1$ are given by the following table, which records the number of extension pairs minus three.

| Rule | Empty word | Single zero |
|---|---:|---:|
| $F$ | $0$ | not bispecial |
| $T$ | $0$ | $0$ |
| $P$ | $+1$ | $-1$ |

There are no longer ones since a run has length at most two. For $F,T,P$ respectively the gap lengths are $\{0,1\},\{1,2\},\{0,2\}$. These give three, three and four adjacent pairs respectively. A single zero in the two latter languages has three or two extension pairs according as the isolated zero occurs or does not. This proves the table.

Write
$$
 a_i=|\Phi_i(0)|,\qquad b_i=|\Phi_i(1)|-a_i,\qquad S_0=0.
$$
Here $a_i,b_i$ are symbolic lengths. If $S_i$ is the length obtained from the empty word at level $i$ by the preceding $i$ operations (26), a general level-$i$ word $W$ gives length $S_i+|\Phi_i(W)|$. Consequently
$$
 a'=ma+b,\qquad b'=da,\qquad S'=S+(m-1)a+a',\qquad
 h=2a+b-S,\qquad h'=h+(d-1)a
 \tag{27}
$$
with $a_0=1,b_0=0,h_0=2$.

Every bispecial factor of $X$ arises by this descent, since the step inward to $W$ decreases length. Each has length at most $S_i+a_i$ for its stopping level $i$. Distinct occurrences of such a factor have starting positions separated by at least $a_i$. In fact (26) identifies a cut at the next level a fixed number of symbols from the start, regardless of whether the first $1$ ends a short or long tile. Iterating gives a level-$i$ boundary at a fixed digit offset from the start. The offset is the sum of the lengths of the fixed initial pieces expanded through the preceding substitutions. Different starts give different boundaries. Consecutive such boundaries have distance at least $a_i$.

From (27) we have $b_i-a_i<h_i$. Under a step with $d=1$ the new difference is nonpositive. At $P$ it is $a-b<h+a=h'$. Thus
$$
 S_i+a_i=3a_i+b_i-h_i<4a_i.
$$
If a fifth power of period $r$ occurred, extend its periodic interval maximally on both sides. This gives a finite interval of length $L\ge5r$, since a periodic half-line would yield a periodic point by taking shifts. Its first and last length-$(L-r)$ blocks are equal and their preceding symbols differ, as do their following symbols, by maximality. This is a bispecial word of length at least $4r$ with occurrences distance $r$ apart, contradicting the two preceding bounds. This proves fifth-power-freeness for every directive in these three rules.

### Complexity peaks

The second-difference formula of [COMPLEXITY-GAP §3](../../COMPLEXITY-GAP.md#3-the-numerical-gap) counts exactly the entries of the table transported via (26). Since $P_X(1)-P_X(0)=1$, it gives
$$
 P_X(n+1)-P_X(n)=1+
 \#\{i:\tau_i=P,\ S_i<n\le S_i+a_i\}. \tag{28}
$$
The intervals do not overlap since $S_{i+1}\ge S_i+a_i$ at each $P$. The excess $P_X(n)-n$ starts at one and increases by one on these intervals. In particular $P_X(n)\le 2n+1$ and entropy vanishes. At a $P$ step the ratio at its final peak, writing $Q=S_i+a_i$, is exactly
$$
 \frac{P_X(Q+1)}{Q+1}
 =1+\frac{h_i+a_i-1}{3a_i+b_i-h_i+1}.
 \tag{29}
$$
Indeed the completed earlier increments total $h_i-2$. The ratio is nonincreasing on a stretch of unit differences. On a stretch of differences two the ratio lies between the ratios at the two ends, giving the peak formula for the limsup.

To estimate (29) set $x=b/a,\ z=h/a$. Always $0\le x\le2$. The successive rules $T,F$ together send
$$
 (x,z)\longmapsto\left(\frac{2+x}{3+x},\frac{z}{3+x}\right).
$$
The first function contracts by at least a factor $1/9$ on the nonnegative axis, with fixed point $\lambda=\sqrt3-1$. The second coordinate cannot increase in any single $T$ or $F$ step. At $P$ it becomes $(z+1)/(1+x)$. Starting at $z_0=2$, the bound $z\le3$ therefore holds throughout (21), since the $2s$ final pairs reduce this coordinate by at least $3^{2s}$ before another $P$. Hence at each $P$ after the first,
$$
 |x-\lambda|\le 2\cdot9^{-2s},\qquad z\le 3\cdot3^{-2s}.
$$
As $s\to\infty$, the peak bounds approach $1+1/(3+\lambda)=3-\sqrt3$ uniformly in the choices. This proves (25). In particular $s$ can be fixed large enough that the slope is below $4/3$.

### Continuous rows with sparse global covering

For either nonquadratic eigenrow $q$ of §14, construct a projective row over every point of $X$ as follows. At depth $h$ take any level $i$ with $k_i\ge h$. Give every level-$i$ boundary the residue of $q$ at depth $h$, then propagate across that tile by the digit matrices. Each tile fixes this residue, and the result is independent of moving up a level since the tilings are compatible. Thus the rules define a continuous equivariant projective row on $X$. At a fixed depth the required tiling boundaries are locally detectable by the delimiter argument. Dependence on either side separately follows by first moving far enough into that side to determine a boundary there, then transporting to the given cut.

The total number of row residues at depth $h$ is at most $2a_i+b_i$ by the two possible tile types and their offsets. By (24) one can take $i=O_s(1+\sqrt h)$, and the tile lengths grow at most exponentially in $i$. Thus the global count is
$$
 \#\{\text{rows modulo }2^h\}\le\exp(O_s(1+\sqrt h)).
 \tag{30}
$$
Conversely (24), the common suffix and independent choices of [RETURNS §1](../../RETURNS.md#independent-choices-of-suffixes) give $\exp(\Omega_s(\sqrt h))$ residues. One can use the actual limiting past ending at the common boundaries and one step per cycle spaced to leave room for the common suffix. Its terminal row is $q$ by construction. At the first differing suffix choice the two rows separate at the corresponding next depth.

This is a **global** count. It does not prove a uniform local estimate over all deeper parent balls, absence of every quadratic row in the graph, or any positive Diophantine constant. The construction leaves room for those stronger arithmetic conditions to rule out such hierarchies.

## 16. A shorter plateau bound from a common real past

This section applies to actual two-sided cuts with the full real product lower bound. It improves the plateau constant used in (14), and in [CUMULATIVE](CUMULATIVE.md) under the same arithmetic hypotheses. The argument is related to the [short future in EFFECTIVE-ENTROPY §3](../../EFFECTIVE-ENTROPY.md#3-a-uniform-entropy-contraction). The preceding real digits will be the useful ones at common terminal boundaries.

Take $0<C\le 1/2$, lowering a larger input constant to $1/2$ if necessary. At each cut use
$$
 f=\frac{(\alpha,-1)}{1+\alpha\rho},\qquad g=(1,\rho),\qquad
 D(z)=|fz|\,|gz|,\qquad 0\le\alpha,\rho\le1 .
$$
These have determinant one. The lower bound is $D(z)|rz|_p\ge C$ for every nonzero integral column $z$, with primitive row $r$. At true simultaneous limits it holds with the original $C_p$ by the cut comparison.

**Claim.** Suppose the cuts in a family have a common projective row residue modulo $N=p^h$, $h\ge1$, and all $\rho$ belong to an interval of length at most $\Delta$. Put
$$
 M=256/C^2,\qquad \Delta=C^2/(512M^2),\qquad
 a_*=\max\left(1,\left\lceil\log_p\frac1{2C}\right\rceil\right).
$$
One integral column $z$ primitive at $p$ annihilates that residue modulo $N$ and satisfies
$$
 H(z)\le M\sqrt N,\qquad D(z)<N/2
 \tag{31}
$$
for every real pair in the family. Thus the family misses a descendant of relative depth $a_*$. The hypothesis on $\rho$ may instead be imposed on $\alpha$. Tests only through height $M\sqrt N$ suffice.

### A short primitive column

Fix one cut in the family. Work in the determinant-one lattice
$$
 \mathcal L=N^{-1/2}\{z\in\mathbb Z^2:rz=0\bmod N\}.
$$
Each nonzero $w\in\mathcal L$ of height at most $M$ has $D(w)\ge C$. We have $H(w)\le|fw|+|gw|$. Set $\epsilon=C/32$ and choose nonzero $u$ in this lattice minimizing $U=|fu|$ among those with $X=|gu|\le\epsilon$. Then $U\le1/\epsilon$. This is the rectangle bound for determinant one. In the coordinates $f,g$ a centered rectangle of area greater than four contains a nonzero lattice vector by overlaying its half-size rectangle on a fundamental domain of area one and taking the difference of overlapping points. Passing to the closed rectangle gives equality of areas as well. In particular $X>0$ and $X\ge C\epsilon$.

We first find a primitive lattice vector $w$ with
$$
 |gw|\le\epsilon,\qquad |fw|\le 3/\epsilon,\qquad
 C\le D(w)\le 1/2-C^2/16. \tag{32}
$$
If $u$ already works, take $w=u$. Minimality makes it lattice-primitive. Otherwise $X>\epsilon/3$ and in fact $X\ge (1/2-C^2/16)\epsilon$. Take $v$ minimizing $V=|fv|$ subject to $Y=|gv|<X$. The same area argument gives $V\le1/X$ by using widths tending to $X$ from below and discreteness inside bounded rectangles. Hence $V\le3/\epsilon$. All vectors used in this argument, including sums and differences, have height less than $M$.

Choose signs with $fu,fv>0$. Necessarily $V>U$ since equality would give $f(v-u)=0$. The two are independent since $Y<X$ and $V>U$. Their absolute determinant is an integer at most $UY+VX<2$ and hence equals one. The $g$ values have opposite signs since $VX-UY<1$, giving
$$
 UY+VX=1,\qquad (V-U)(X+Y)=D(v-u)\ge C.
$$
Thus $VX-UY\ge C/2$ and
$$
 \min(D(u),D(v))\le\sqrt{(UY)(VX)}
 \le\tfrac12\sqrt{1-C^2/4}\le \tfrac12-C^2/16 .
$$
This proves (32). Both vectors are lattice-primitive since they form a basis.

If $\sqrt N w$ is primitive at $p$, it supplies the desired column at this cut. Otherwise complete $w$ to a lattice basis $w,v_0$. Every $\sqrt N(v_0+n w)$ is primitive at $p$, since the original kernel lattice contains an integral vector primitive at $p$. Choose the sign of $v_0$ so that for $z_0=v_0+n w$ we have
$$
 (fz_0)(gz_0)=r+D(w)r^2
$$
up to an overall sign, with $r=gz_0/gw$. Indeed the coefficient of $r$ before this sign change is a determinant of absolute value one. Two adjacent choices of $n$ give $r=\theta,\theta-1$ with $0\le\theta<1$. Write $d=D(w)$. The two products in absolute value are
$$
 \theta+d\theta^2,\qquad 1-\theta-d(1-\theta)^2 .
$$
Their minimum is at most $1/2-C^2/8$. When $\theta\le1/2-C/8$ this follows by averaging. Otherwise put $x=1-\theta\le1/2+C/8$. The second expression is $x-dx^2$, increasing on $[0,1]$ since $d\le1/2$, and is at most $1/2+C/8-C/4$.

Use this better choice of $z_0$, or $z_0=w$ if initially primitive at $p$. We have
$$
 |gz_0|\le\epsilon,\qquad
 |fz_0|\le 1/|gw|+|fw|\le(1+1/C)\,3/\epsilon .
$$
In particular $H(z_0)\le M$ and $D(z_0)\le1/2-C^2/16$.

### One column throughout the family

At fixed $\rho$, changing $\alpha$ changes $f$ by a multiple of $g$ with coefficient of absolute value at most one. Thus $D(z_0)$ increases by at most $\epsilon^2$. Subsequently changing $\rho$ by at most $\Delta$ increases the product by at most $6M^2\Delta$ since the entries of both rows and their first derivatives in this parameter have absolute value at most one. This total is strictly smaller than $C^2/16$. The column $z=\sqrt N z_0$ now proves (31). Interchanging the roles of the two forms and using the normalization $(\alpha,-1),(1,\rho)/(1+\alpha\rho)$ proves the version with a short $\alpha$ interval. The annihilator class of $z$ at depth $h+a_*$ lies in the parent and would give product strictly below $p^{-a_*}/2\le C$.

### Plateau consequence

For the hierarchies of §§10–12 take the limiting past from RETURNS. A survivor would have a singleton terminal orbit by §11. At every sufficiently high level $i$ all actual boundary rows lie in the single ball of depth $k_i$ about the terminal row. All these boundaries have pasts with a common final block of length tending to infinity, by the common terminal list applied a fixed number of levels earlier. Consequently all their $\rho$ lie in one interval of length at most $\Delta$ for large $i$. The claim bounds the number of actual boundary residues at depth $k_i+a_*$ by
$$
 B_* = p^{a_*}-1.
$$
For sufficiently late $i$, a matrix of the generated group congruent to identity modulo $p^2$ moves the terminal row at exactly depth $k_i$ by the eventual identity $\kappa_i=k_i$ of [RETURNS §1](../../RETURNS.md#a-finite-bound-on-time-spent-at-one-depth). Its orbit fills the parent ball at this finite precision by the same binomial argument. In particular it contains the missing class. The nested boundary sets must strictly decrease after the common-suffix number of levels as long as the depth stays fixed. Thus with that number equal to three, **at most $3B_*$ consecutive levels** have a common depth.

Accordingly one may replace $B$ in (14) by $B_*$, and make the same replacement in the cumulative bound under its hypotheses. This argument concerns sufficiently late levels of the infinite hierarchy and uses the full cut product bound. It does not replace the finite-chain result under the weaker height-squared hypothesis of RETURNS.

## 17. Positive digit matrices with sparse returns in every depth window

Here is an independent obstruction to a purely symbolic route to an $O(N\log N)$ window for $N$ legal choices. This section and §18 first construct **two-sided limit words equipped with an equivariant projective row**. Sections 20–22 select a graph avoiding all algebraic directions and realize it by actual denominators. These examples do not establish a uniform arithmetic lower bound or construct a counterexample to the mixed Littlewood conjecture.

For every **odd** prime $p$ there is a minimal aperiodic language of bounded powers and linear complexity on two positive digits, with a continuous equivariant row over every point. The row at a prescribed nested boundary can be chosen nonquadratic. For the entire row set $\mathcal R$ one has, uniformly over $h,J\ge1$ and arbitrary projective centers $r$,
$$
 \#\bigl\{z\bmod p^{h+J}: z\in\mathcal R,\ z=r\bmod p^h\bigr\}
 \le \exp(O_p(1+\sqrt J)).
 \tag{33}
$$
Consequently in **any** such window the length of a legal chain in the sense of [ReturnDepths](../../PadicLittlewood/ReturnDepths.lean), on a tuple of $t$ cuts in this system, is $O_p(t(1+\sqrt J))$. This includes arbitrary word lengths and arbitrarily deep starting levels. The bound also applies to first returns obtained by restricting the offers in the chain. It strengthens the global sparsity feature of the other example in §15.

### The substitutions

Fix $a\ge3$ and start with the one-digit words $V_0=p^{a+1}$ and $U_0=p^a$. As before also write $V_i,U_i$ for the two positive digit matrices. Independently at each level choose $e_i=0$ or $1$. Set
$$
 d_i=2p^{e_i},\qquad s_i=p^{e_i+2},\qquad
 V_{i+1}=U_i^{s_i},\qquad U_{i+1}=V_i^{d_i}U_i^{s_i}.
 \tag{34}
$$
Thus on symbols $0,1$ the two images are $1^{s_i}$ and $0^{d_i}1^{s_i}$. Write $X_i$ for the two-sided language system built from level $i$ onwards as in §15. In particular $X_0$ uses the two initial digits.

Both symbols occur in every image after two steps. Every adjacent pair occurs in the image of a $1$ or across an internal junction immediately before the image of a $1$. More explicitly, the image of the run $11$ contains all four pairs. Every image two steps later therefore contains every adjacent pair. The shortest lengths grow at least geometrically, so the system is nonempty and minimal by the same interior embedding and bounded gap argument as in §15. Every point admits compatible tilings by compactness. They are unique since every zero run has length $d_i$ and starts a long image, and the ones following it divide into exact runs of length $s_i$, the first belonging to that long image. There is a uniformly bounded distance to a zero run since at the next level a run of zeros has length exactly $d_{i+1}$. Thus each fixed depth of tiling is locally detectable.

If a point had period $l$, translation by $l$ would preserve its tiling. Desubstitution gives a periodic point with a strictly smaller positive period since each image has length at least two. This proves aperiodicity. The two tile lengths at one level have ratio at most $1+d_{i-1}/s_{i-1}=1+2/p^2$ for $i>0$, as the short tile never exceeds the long one. Taking the first level of shortest length at least $n$ gives tile lengths $O_p(n)$. Any factor of length $n$ fits in two adjacent tiles and occurs in every tile two levels higher. Thus some fixed $K=K(p)$ makes every interval of length $Kn$ contain every length-$n$ factor. This gives linear complexity and excludes $K$-th powers since such a power of period $n$ would give at most $n$ factors of length $n$, forcing periodicity.

### Matrix valuations

Put $\nu=v_p$ on scalars, and use minimum entry valuation on matrices. Write $J_0$ for the coordinate swap and $b_i=a+\sum_{j<i}(e_j+1)$. Then
$$
 V_i,U_i\equiv J_0\bmod p^a,\quad \det V_i=\det U_i=-1,\qquad
 \nu(\operatorname{tr}U_i)=b_i,\quad
 \nu(\operatorname{tr}V_i)=b_i+1.                     \tag{35}
$$
Indeed the initial equalities hold by construction. For either matrix $A$ with $b=\nu(\operatorname{tr}A)\ge1$,
$$
 A^2=I+(\operatorname{tr}A)A,\qquad
 A^{2n}=I+n(\operatorname{tr}A)A\bmod p^{b+\nu(n)+1},\quad n\ge1 .
 \tag{36}
$$
This is the binomial formula since $\nu\binom{n}{j}\ge\nu(n)-\nu(j)$ and $(j-1)b-\nu(j)\ge1$ for $j\ge2$ at an odd prime. For odd $n$ the valuation of the trace of $A^n$ is therefore $b+\nu(n)$ by squaring it, since $\det A^n=-1$. This proves the next value for $V_{i+1}$. For the other trace, (36) gives
$$
 \operatorname{tr}(V_i^{d_i}U_i^{s_i})-\operatorname{tr}(U_i^{s_i})
 \equiv p^{e_i}\operatorname{tr}(V_i)\operatorname{tr}(V_i U_i^{s_i})
           \bmod p^{b_i+e_i+2}.
$$
The last trace is $2\bmod p$. Since the subtracted trace has valuation $b_i+e_i+2$, this proves (35) by induction. The parity and congruence statements follow directly from (34).

Both new matrices agree with the old $U_i$ modulo $p^{b_i}$, so the two sequences converge to a common involution $D\equiv J_0\bmod p^a$ with determinant $-1$. It has two eigenrows in $\mathbb Q_p$, distinguished already modulo $p$ by their signs. Fix either projective eigenrow $q$. For any matrix $A$ over $\mathbb Z_p$ with unit determinant in the sense of being invertible, use
$$
 \delta(A)=\nu\det(q,qA)
$$
with primitive representatives, allowing infinity. In particular $\delta(V_i),\delta(U_i)\to\infty$. For the matrices $A$ of (35) and any nonzero integer $n$ one has
$$
 \delta(A^n)=
 \begin{cases}
 \delta(A) & n\text{ odd},\\
 \delta(A)+\nu(\operatorname{tr} A)+\nu(n)& n\text{ even}.
 \end{cases}                                                 \tag{37}
$$
To see this write $A^n=c_n A+f_n I$ by Cayley–Hamilton. For positive odd $n$ the coefficient $c_n$ is a unit by reduction modulo $p$ since $A\equiv J_0$. For positive even $n$ its valuation is $\nu(\operatorname{tr} A)+\nu(n)$ by (36) and the unit upper-right entry. For negative powers use projective isometry under $A$. This proves (37). In particular these power operations preserve the eigendirections of each generator. A common eigenrow of a level pair would thus be a common eigenrow at every previous level by (34), impossible for the initial two digit matrices whose additive commutator is nonsingular.

It follows in fact that all displacements below are finite and
$$
 k_i=\delta(V_i),\qquad
 \delta(U_i)=k_{i+1}=k_i+b_i+1+e_i=k_i+b_{i+1}.
 \tag{38}
$$
For the proof put $x=\delta(V_i),y=\delta(U_i)$, so the next first displacement is $y$. The two new image rows $qV_{i+1},qU_{i+1}$ have mutual depth $x+b_i+1+e_i$ by (34), (37) and isometry under $U_i^{s_i}$. If $y\le x$ the other new displacement is $y$ too. Such a finite tie would persist forever, contradicting convergence to $q$. The absence of a common eigenrow rules out an infinite tie. Therefore $y>x$ at every level, and at the next level the second displacement is strictly greater than $y$. The ultrametric identity then forces the displayed mutual depth to equal $y$, proving (38).

This also proves that the chosen boundary row can avoid all rational and quadratic rows. If two directives first differ at index $i$, the ordered pair $(V_i,U_i)$ is the same, whereas (38) requires two different values of $\delta(U_i)-\delta(V_i)$ on the respective rows. Thus continuum many distinct rows arise on either sign branch. One can choose a directive avoiding the countable excluded set on both branches at once.

### The equivariant row

At depth $h$ assign $q\bmod p^h$ to every boundary of a level $i$ with $k_i\ge h$, and propagate by the digit matrices. Each tile fixes this residue. The assignments are consistent with higher levels by (34) and across precisions by (38). They define a projective row on every point of $X_0$, depending continuously on the point by local detection of the tilings. In fact either side separately suffices by moving into that side to locate a boundary and transporting its row. The shift acts by right multiplication by the digit matrix. There is a nested boundary at all levels by compactness, so the chosen $q$ occurs. At each level $i$, every actual row on a level-$i$ boundary equals $q$ to depth $k_i$.

## 18. A digit expansion controlling all legal return depths

Continue with the system of §17. Set $s_{-1}=1$, $B_0=V_0$ and $B_i=U_{i-1}$ for $i\ge1$. Thus $V_i=B_i^{s_{i-1}}$. Each row $r\in\mathcal R$ has an expansion
$$
 r=\lim_{n\to\infty} q B_{n-1}^{z_{n-1}}\cdots B_1^{z_1}B_0^{z_0},
 \qquad
 -s_{i-1}\le z_i\le s_{i-1}(d_i-1)-1 .
 \tag{39}
$$
Moreover distinct digits at the first place of disagreement $i$ separate the rows at some depth in **exactly the interval** $[k_i,k_{i+1})$. The depth here is the last depth of agreement, consistent with [ReturnDepths](../../PadicLittlewood/ReturnDepths.lean).

### The carry at a tile junction

Take an actual cut $x_0$ and let $r_i$ denote the row at a successively chosen level-$i$ boundary $x_i$. Start $c_{-1}=0$. At each stage we have $0\le c_{i-1}\le s_{i-1}$, including both endpoints. Choose a new boundary $x_{i+1}$, a new $0\le c_i\le s_i$ and a digit in (39) such that
$$
 r_i B_i^{-c_{i-1}}
 =r_{i+1} U_i^{-c_i}B_i^{z_i}.
 \tag{40}
$$

* At an exact parent boundary use that boundary again, put $c_i=0$ and $z_i=-c_{i-1}$.
* In the final $U_i$ run of the parent, advance to its end, let $c_i$ be the number remaining and put $z_i=-c_{i-1}$. This includes the exact join after all $d_i$ copies of $V_i$ in a long tile, when $c_i=s_i$.
* At an interior cut after $u$ copies of $V_i$, $1\le u<d_i$, go to the start of the long parent. Set $c_i=0$ and $z_i=s_{i-1}u-c_{i-1}$, except in the next case.
* If $u=d_i-1$ and $c_{i-1}=0$, advance to the parent **end**, take $c_i=s_i$ and $z_i=-s_{i-1}$. Indeed the remaining suffix $V_iU_i^{s_i}$ is undone by $U_i^{-s_i}V_i^{-1}$. This handles the otherwise overflowing digit.

Each case gives (40) by the actual path identity. In particular no illegal concatenation has been used to get the expansion. Iterate (40), using $B_{i+1}=U_i$. The last remaining factor $r_n B_n^{-c_{n-1}}$ equals $q$ to depth $k_n$ by (38) and isometry. This proves (39).

### Exact detection of the first differing digit

From (38), $\delta(B_i)=k_i$ for all $i$. Two different allowed digits have nonzero difference $m$ with $|m|<s_{i-1}d_i$. If $m$ is odd, (37) gives $\delta(B_i^m)=k_i$. If even, then
$$
 \nu(m)<\nu(s_{i-1})+e_i,\qquad
 \delta(B_i^m)
  = k_i+\nu(\operatorname{tr}B_i)+\nu(m)
  < k_i+\nu(\operatorname{tr}V_i)+e_i=k_{i+1}.
$$
Here $\nu(\operatorname{tr}V_i)=\nu(\operatorname{tr}B_i)+\nu(s_{i-1})$ because $s_{i-1}$ is odd. The estimate also holds for $i=0$. Thus the displacement lies in $[k_i,k_{i+1})$. All higher factors fix $q$ at depth $k_{i+1}$, and all common factors on the right act isometrically. Consequently this is exactly the last depth of agreement of two rows whose first differing digit is $i$. This proves uniqueness of their digit expansions, even though only a subset of the digit sequences need be legal.

The permitted depths are in fact contained in the smaller union
$$
 \mathcal D_p=
 \bigcup_{i\ge0}
 \left(\{k_i\}\ \cup\
 \{k_{i+1}-j:1\le j\le \nu(s_{i-1})+e_i\}\right).
 \tag{41}
$$
There are at most five candidates per level. By (38) the successive gaps of $k_i$ are at least $a+i+1$, so every interval of length $J$ meets at most $O(1+\sqrt J)$ of the successive intervals $[k_i,k_{i+1})$, uniformly in its position. The number of different choices per digit in (39) is at most $2p^4$. Two rows agreeing to depth $h$ must have identical digits at all levels ending at or before $h$. The digits starting at or past $h+J$ cannot affect the residue there. This proves (33).

### Consequence for simultaneous legal histories

For any two distinct rows in $\mathcal R$, the last depth of agreement belongs to (41). Pulling any terminal row back along an actual legal suffix gives a member of $\mathcal R$ by equivariance. This remains true under limits by compactness. Thus if any step on a tuple, even after permuting its components, preserves the codes to depth $l\ge1$ and changes some component at the next digit, then $l\in\mathcal D_p$. This yields the stronger estimate
$$
 \#\{\text{distinct marked depths in }[h,h+J)\}
 \ll 1+\sqrt J,                                             \tag{42}
$$
independent even of the tuple size. It only uses individual legality of the suffix involved in each step. Full legal chains satisfy that condition.

In particular this word and row graph cannot realize $N$ such choices in width $O(N\log N)$ no matter how deep the starting ball. This example is compatible with the conclusion of the relative row count and has bounded powers, linear complexity and positive digit matrices. No arithmetic lower bound has been established on its rows. Excluding it as a model of true limit cuts, or producing the desired general depth bound, may require further use of that arithmetic.

## 19. No row repeats on an orbit in this model

At a cut with digit coordinate $x_0$ use the construction (40). Write $x_i$ for the integer coordinate of the chosen level-$i$ boundary in the same point and $|B_i|$ for the digit length of its word. The same cases as in (40), using signed lengths in place of products, give
$$
 x_0=x_n-c_{n-1}|B_n|+\sum_{i=0}^{n-1} z_i|B_i|.
$$
Consequently two cuts on this point having equal row residues modulo $p^{k_n}$, $n\ge1$, are either the same cut or are at distance at least
$$
 \min\bigl\{|U_{n-1}|,\ d_{n-1}|V_{n-1}|\bigr\}.                  \tag{43}
$$
Indeed their first $n$ digits in (39) coincide. The difference of the two terms $c_{n-1}|B_n|$ is a multiple of $|U_{n-1}|$ of absolute value at most $|V_n|$. The two boundaries have distance zero, exactly $|V_n|$, or at least $|V_n|+d_{n-1}|V_{n-1}|$ if separated by one long tile. For two or more tiles their distance is at least $2|V_n|$. In all cases the nonzero difference satisfies (43).

The right side of (43) grows at least geometrically in $n$, whereas $k_n=O_a((n+1)^2)$. Thus any two distinct positions with equal row codes through depth $h$ have separation at least $\exp(c\sqrt h)$ for all sufficiently large $h$, with $c>0$ depending only on $p,a$. In particular the projective row never repeats exactly on a single orbit. For any invariant probability the mass of a depth-$h$ ball of rows is at most $\exp(-c\sqrt h)$, decreasing $c$ if necessary. Indeed sufficiently many successive translates of its preimage are pairwise disjoint by the separation. This is stronger than the polynomial return sparsity restriction alone.

Finite consistency checks in [odd.py](odd.py) used $p=3,5,7$, all binary directives of length eight and both signs. Across those tests and the shorter expansions there were 12,336 matrix steps. The complete three-level expansions at $p=3$ checked (39) on 160,128 digit cuts, including 6,976 uses of the overflow carry, and (43) on 452,928 repeated codes. These checks are supplementary to the proofs above.

**Scope.** The example shows that the general legal-window argument would need more than bounded powers, positivity of digit matrices, linear recurrence, nonquadraticity of the nested boundary row, absence of exact row repeats, and the indicated local covering and return sparsity bounds. Section 20 strengthens the nonquadraticity to every row. The height-squared lower bound of a true exceptional input remains unproved here.

## 20. Choosing one graph with no algebraic rows at all

The example of §§17–19 admits a stronger choice of directive. At every odd prime $p$ there are continuum many of those directives for which the **entire** row set $\mathcal R$ avoids every projective direction algebraic over $\mathbb Q$. Both choices of eigenrow in §17 can be treated at once. The proof uses the gaps between the groups of branching depths in (41). In particular an obstruction based on the presence of a rational or quadratic row anywhere in this graph does not suffice to extract a dense depth window.

All congruences below are $p$-adic. Write $a$ for the initial exponent in (34) and $b=b_i$ from (35). We first record two normalizations. The initial depth $k_0$ is exactly $a$ on either sign branch. In fact $\delta(U_0)>\delta(V_0)$ by (38), and
$$
 \nu\det(qV_0,qU_0)=\nu\det\big((p^{a+1}+y,1),(p^a+y,1)\big)=a
$$
for $q=(1,y)$, $y$ a unit. Thus $k_i$ depends only on the choices **before** $i$. In particular $\kappa=k_i>3b$ for all sufficiently large $i$, uniformly over the choices.

Fix a sign $\omega=\pm1$. Each matrix $T$ among $V_i,U_i$ has a unique eigenvalue $\lambda_T\equiv\omega\bmod p$ and another congruent to $-\omega$, since it reduces to the swap matrix and $p$ is odd. The simple roots lift successively by solving a linear equation at each digit. The eigenrows are distinct modulo $p$, so they form an integral basis over $\mathbb Z_p$. Put
$$
 A=1+X=\lambda_{V_i}^{-2},\quad B=1+Y=\lambda_{U_i}^{-2},
 \qquad R_i=\frac{X}{pY}.
 \tag{44}
$$
The identity $\lambda_T^{-2}-1=-(\operatorname{tr}T)/\lambda_T$ gives $\nu(X)=b+1$, $\nu(Y)=b$, so $R_i$ is a unit. In this section $X,Y$ denote scalars.

### The common coordinate at one split

Fix the directive before $i$ and consider all future continuations. Let $V=V_i$, $U=U_i$. Use the basis of the two eigenrows of $U$, with the chosen sign first, and write a nearby projective row as $(1,w)$ in this basis. The coordinate preserves last agreement depths since the basis is unimodular and the first coordinates are units. The action of $U$ is exactly $w\mapsto-Bw$. Thus any terminal $q$ of this sign satisfies
$$
 \nu(w(q))=\delta(U)=\kappa+b+1+e_i.
 \tag{45}
$$
Since $\delta(V)=\kappa$, the image of $w=0$ under $V$ has valuation $\kappa$. Write the matrix of $V$ in this basis as $(v_{lm})$. Its upper-right entry has valuation $\kappa$, and both diagonal entries are units. Modulo $p^\kappa$ those diagonal entries are the two respective eigenvalues of $V$, by triangularity and uniqueness of the lifted simple roots. In particular $v_{11}\equiv\lambda_V\bmod p^\kappa$ since the basis has the prescribed sign order modulo $p$.

Set $\tau=(v_{12}/v_{11})/(1+A)$ of valuation $\kappa$ and use the coordinate $x=w/\tau$ on $w\in p^\kappa\mathbb Z_p$. The normalized actions on $\mathbb Z_p$ satisfy
$$
 V(x)\equiv 1+A-Ax,\qquad U(x)=-Bx\pmod {p^\kappa}.            \tag{46}
$$
Indeed before rescaling, the denominator in $(v_{12}+w v_{22})/(v_{11}+w v_{21})$ can be replaced by $v_{11}$ with error $O(p^{2\kappa})$ in the sense of divisibility. The ratio $v_{22}/v_{11}$ is $-\lambda_V^{-2}$ modulo $p^\kappa$. These formulas are valid for powers, inverses and compositions since the maps and their reductions are bijective isometries on the indicated ball. We write the maps as functions and apply them in reading order as for rows.

### Two levels of the expansion

Here fix one of the continuations and abbreviate
$$
 e=e_i,\quad l=p^e,\quad s=p^{e+2},\qquad
 l'=p^{e_{i+1}},\quad s'=p^{e_{i+1}+2}.
$$
In (46) the next matrices $V',U'$ act respectively by
$$
 N(x)=-B^s x,\qquad
 M(x)=-B^s A^{2l}x+B^s(A^{2l}-1)
     =F+m(x-F),
$$
where
$$
 m=-B^s A^{2l},\qquad
 F=\frac{B^s(A^{2l}-1)}{1+B^s A^{2l}} .
$$
Write $Q=x(q)$ for the normalized coordinate of the boundary row belonging to this continuation. The matrix $U''=(V')^{2l'}(U')^{s'}$ moves $q$ at depth $k_{i+3}$, and $k_{i+3}-\kappa>3b$ by (38). Therefore $Q$ is fixed modulo $p^{3b}$ by $x\mapsto M^{s'}(B^{2s l'}x)$. Solving this linear equation gives
$$
 Q\equiv F\frac{1-m^{s'}}{1-m^{s'}B^{2s l'}}
      \pmod {p^{3b}}.                                         \tag{47}
$$
Both denominators in the formulas for $F,Q$ are units since $p$ and $s'$ are odd.

Expanding around $X=Y=0$, with all terms of degree at least three vanishing modulo $p^{3b}$, gives
$$
 F\equiv l(X-X^2/2+sXY/2),\qquad
 Q\equiv F(1-s l'Y)\pmod {p^{3b}} .
$$
For the second congruence the ratio in (47) equals
$1+m^{s'}(B^{2s l'}-1)/(1-m^{s'}B^{2s l'})$ and we use it only to first order. These calculations are valid also at $p=3$ by the integral binomial expansions and the unit denominators.

Let $z=z_{i+1}$ and $u=z_{i+2}$ be digits of any actual expansion (39) in this continuation. The row **before** applying $B_i^{z_i}$ has normalized coordinate, modulo $p^{3b}$,
$$
 P_e=(-B)^z M^u(Q)
 \equiv \sigma_e l\bigl(X-X^2/2+C_eXY\bigr),
 \qquad
 \sigma_e=(-1)^z,\quad
 C_e=z+s\bigl(1/2-(-1)^u l'\bigr).                            \tag{48}
$$
Indeed all factors with indices $i+3$ and higher fix $q$ through depth $k_{i+3}$, and $B_{i+2}=U'$, $B_{i+1}=U$. Use $M^u(Q)=F+m^u(Q-F)$ and $m^u\equiv(-1)^u\bmod p^b$. Negative exponents cause no change to this computation since the bases are units. The possibilities for $C_e$ lie in a finite subset of $\tfrac12\mathbb Z$ depending only on $p$, by the digit bounds in (39).

### What equality of one row in the two continuations entails

Suppose two directives first split here, with $e_i=0,1$ respectively, and their graphs for this sign share a row. The boundary rows agree to depth $\kappa+b+1$ by (45). Thus the digits through $i-1$ in their expansions for the shared row must coincide by §18. More explicitly, the matrices and digit ranges below $i$ are the same. The two inputs at level $i$ agree through depth $\kappa$, and any first differing digit below $i$ would give a last agreement strictly below $\kappa$ by (37)–(39). Cancel those common factors on the right.

Both pre-digit rows in (48) as projective rows are congruent to the depth-$(\kappa+b+1)$ residue in (45). The difference between the two digits at $i$ must therefore be a multiple of $2s_{i-1}$, by (37) and $\nu(\operatorname{tr}B_i)=b+1-\nu(s_{i-1})$. The two ranges in (39) give
$$
 z_i^{(1)}-z_i^{(0)}=2s_{i-1}t,\qquad 0\le t<p .
$$
Since $B_i^{s_{i-1}}=V_i$, equality of the two rows now implies
$$
 P_0\equiv 1-A^{2t}+A^{2t}P_1\bmod p^{3b}.
$$
Use (48) and compare the linear terms first. After dividing by $X$, all other terms are zero modulo $p^b$, so
$$
 \sigma_0=p\sigma_1-2t .
$$
Here the congruence is equality of integers since the absolute difference is at most $3p$ and $b\ge3$. Hence $\sigma_1=1$ and $2t=p-\sigma_0$. Subtracting the left side from the right at degree two gives
$$
 2t(p-t)X^2+(pC_1-\sigma_0 C_0)XY\equiv0\bmod p^{3b}.
$$
Since $2t(p-t)=(p^2-1)/2$ is a unit, division by $pXY$ yields the necessary condition
$$
 R_i\equiv\frac{2(\sigma_0 C_0-pC_1)}{p(p^2-1)}
                  \pmod {p^{b-2}} .                           \tag{49}
$$
Consequently there is a **fixed finite set** $S_p$ of rational $p$-adic units on the right of (49) that covers every possible intersection. One may take all values allowed by (48) and (39), dropping nonunits. This is a condition on the shared past of a directive, independent of how the two continuations are eventually completed.

### Boundedly spaced choices with disjoint graphs

Define the fractional linear map $f(R)=1/(2R+p)$, an isometry of the $p$-adic units onto themselves. We claim
$$
 R_{i+1}\equiv f(R_i)\pmod {p^{b_i-3}}
 \quad\text{for every sufficiently large }i.                 \tag{50}
$$
In the eigenbasis used in (46), the triangular reductions of $V,U$ hold modulo $p^\kappa$. Their first eigenvalues on the chosen sign multiply at this precision for the two words in (34), whose determinants are negative and whose diagonal entries are distinct modulo $p$. Equivalently the eigenvalue ratios multiply on these words. Thus
$$
 X_{i+1}=B^s-1\equiv sY\bmod p^{2b},\qquad
 Y_{i+1}\equiv A^{2l}B^s-1\equiv 2lX+sY\bmod p^{2b}.
$$
Both $sY$ and $p(2lX+sY)$ have valuation $b+2+e_i$, so the quotient in (44) agrees modulo $p^{b-3}$ with
$$
 \frac{sY}{p(2lX+sY)}=\frac{1}{2R_i+p},
$$
proving (50).

At every level including the first, $R_0\equiv1\bmod p$ and $R_{i+1}\equiv1/(2R_i)\bmod p$. To see the latter without requiring a large $\kappa$, use the leading trace calculation of (35)–(36). For odd $s$ the trace of $U_i^s$ agrees to its leading digit with $s\operatorname{tr}U_i$ by (36) and $U_i^s\equiv U_i\bmod p$. The leading digit of $\operatorname{tr}U_{i+1}$ is that of $2p^{e_i}\operatorname{tr}V_i$. The same sign choices agree modulo $p$ in the identity following (44). Thus the two residue classes of $R_i$ alternate between $1$ and $1/2$.

The orbit of any unit in these two residue classes under $f$ has no exact repetition. In fact the matrix
$$
 T=\begin{pmatrix}0&1\\2&p\end{pmatrix}
$$
has real eigenvalues of different absolute values. Thus $T^n$ is nonscalar for every $n\ge1$. Write $T^n=u_nT+v_nI$ with integers $u_n,v_n$ by Cayley–Hamilton. Then $u_n\ne0$ and $f^n(R)-R$ has numerator $u_n(1-pR-2R^2)$ and unit denominator on the indicated classes. The last factor in parentheses is a unit on both classes. The denominator is a unit by iteration of the unit denominators in $f$.

Choose $N>|S_p|$ and $m> \max_{1\le n\le N}\nu(u_n)$. Then in every $N+1$ successive levels sufficiently far out, the $R_i$ are distinct modulo $p^m$ by (50) and this calculation. Thus some such level avoids every class of $S_p$ modulo $p^m$. Take these levels late enough also that $b_i-2\ge m$. At each of them (49) is impossible, and the entire row sets in the two possible continuations are disjoint, **regardless of all later choices**. This conclusion applies simultaneously to both signs. Indeed replacing $\lambda_T$ by the other eigenvalue replaces $X,Y$ by $-X/(1+X),-Y/(1+Y)$, so the two ratios $R_i$ agree modulo $p^{b_i}$. Moreover opposite signs give disjoint rows even modulo $p$, since every digit reduces to the swap and fixes both sign classes.

Starting with any sufficiently long prefix, extend it to such a level by using zeros for at most $N$ further choices if necessary. Split into both values of $e_i$ and repeat this procedure after each split. The resulting binary tree has continuum many infinite directives. For each directive take the union of its two row graphs projected to the row coordinate. These **sets of rows** are pairwise disjoint by the first split. Only countably many of these sets can meet the countable set of projective directions algebraic over $\mathbb Q$. Select a single other directive and either one of its two signs. Every row in that graph is transcendental over $\mathbb Q$, as claimed.

The choice of a graph here can even be made to avoid any prescribed countable set of projective directions. There is no measure assertion about a union of different graphs, and no uniform lower bound on their distances from rational directions. For this reason the example does not supply a positive Diophantine constant.

## 21. Realizing the graph by actual denominators

In fact the entire graph in §20 can occur as the joint limit graph of a single bounded, power-free, nonrecurrent continued fraction. This removes a possible objection to an abstract example about return depths. The construction still makes **no assertion** that the mixed product is bounded below.

Choose one directive from §20 and the plus sign. Let $q$ be its nested boundary row and use the same positive digit words $V_i,U_i$ as in (34). The continued fraction will begin $[0;1,\ldots]$. Its primitive denominator row, initially $(1,0)$, is $(1,1)$ after the first digit. This equals $q$ projectively through depth $k_0=a$ since $D\equiv J_0\bmod p^a$ and the sign is plus.

### Aligning each new boundary

Suppose the current row equals $q$ modulo $p^{k_i}$. Let
$$
 L=k_{i+1}-k_i=b_i+1+e_i,\qquad T=V_iU_i.
$$
Then $T\equiv I\bmod p^a$ and $\delta(T)=k_i$ by (38). Its powers act transitively at depth $k_{i+1}$ on the depth-$k_i$ ball about $q$. Indeed
$$
 \delta(T^n)=k_i+\nu(n)\quad(n\ge1).                          \tag{51}
$$
In a unimodular basis with $q=(1,0)$, write $T=I+Z$. The upper-right entry of $Z$ has valuation $k_i$, and every product contributing to the upper-right entry of $Z^j$ uses that entry at least once. Its valuation is at least $k_i+(j-1)a$. The binomial proof of (36) now gives (51). Thus the first $p^L$ orbit points at the specified precision are distinct, giving all $p^L$ residues, and the action there is a single cycle. In particular there exists $p^L\le n_i<2p^L$ carrying the current residue to that of $q$ at depth $k_{i+1}$.

One can use **either** of the two words
$$
 V_iU_i,\qquad V_iU_i^{1+2p^2}                              \tag{52}
$$
in place of a single $T$ on this finite ball. In fact $E=U_i^{2p^2}\equiv I\bmod p^{b_i+2}$ by (36) and $\delta(E)\ge k_{i+1}$ by (37). For any $r$ in the ball choose representatives congruent through $k_i$. In $\det(r,r(E-I))$ substitution of $q$ changes the value by a multiple of $p^{k_i+b_i+2}$, and $L\le b_i+2$. Thus $E$ fixes every residue of the ball through the required depth. All letters in (52), viewed as level-$i$ tiles, preserve the ball.

Let $\mathbf t$ be the binary Thue–Morse word with $\mathbf t_{2j}=\mathbf t_j$, $\mathbf t_{2j+1}=1-\mathbf t_j$, $\mathbf t_0=0$. Define the finite connector $C_i$ on the two level-$i$ symbols by substituting
$$
 0\mapsto 01,\qquad 1\mapsto 01^{1+2p^2}
$$
in its prefix of length $n_i$. Reading $0,1$ as $V_i,U_i$ in $C_i$ gives the block $W_i$ to append. Equation (52) proves the induction hypothesis at the next boundary. This defines the irrational
$$
 x=[0;1,W_0,W_1,W_2,\ldots].                                 \tag{53}
$$
No negative word is inserted in (53).

### Identifying all simultaneous limits

Write $\tau_i$ for the substitution in §17. For every fixed $j$, the tail starting with $W_j$ is a concatenation of level-$j$ tiles, and every such boundary has actual row $q$ modulo $p^{k_j}$. Every finite word appearing arbitrarily late in (53) belongs to $X_0$. Indeed use $j$ with shortest tile longer than the word, so it lies in two adjacent tiles, and every pair of level-$j$ types occurs in $X_j$. Conversely every factor of $X_0$ occurs in all sufficiently high tiles by minimality and the two-step mixing already proved. Thus it occurs arbitrarily late in (53).

Consider a two-sided limit of the shifted words in (53) together with the primitive projective denominator row at the cut. At any fixed level one may pass to a subsequence with a limiting tiling and a specified position in the current tile, taking all levels compatibly by diagonal extraction. The limiting word is in $X_0$ and its tilings are those of §17. The congruences at the boundaries and transport through the tile give exactly the assigned row to depth $k_j$ for each $j$. Hence the joint limit belongs to the one graph chosen above. Conversely each point of $X_0$ is the limit of such shifts by the language statement, and all possible row limits above it equal this assigned row. Bounded positive digits give irrational limits for both continued-fraction endpoints, so this is the full graph of simultaneous limit cuts, including the real endpoints read on the two sides.

The digit word of (53) has no recurrent tail. Otherwise its recurrent suffix would have every factor in $X_0$ and hence extend to a two-sided point there. Its actual starting denominator row is rational, whereas the row of the graph at that point is transcendental by §20. Their positive projective distance stays constant when both move along the suffix. Taking any convergent subsequence of the joint shifts, continuity gives the assigned graph row from the chosen two-sided point and the preceding limit argument gives that same row from the actual denominators. This contradicts the constant positive distance.

## 22. Checking bounded powers and zero entropy of the entire input

This step is necessary since a bound for the two-sided language alone does not bound powers appearing only once at each of an increasing sequence of lengths in the original input.

### Uniform properties of the connectors

The word $\mathbf t$ used in §21 has no cube. Every equal adjacent pair starts at an odd position, indexing from zero. A cube of odd period would have an equal pair in its first two periods, since an alternating word of two periods cannot have odd period. Repeating the pair a period later contradicts the parity property. For a cube of even period take every second letter. The result is a cube of half that period in $\mathbf t$ or its complement, giving descent. Also $\mathbf t$ has $O(n)$ factors of length $n$. Use the two complementary dyadic blocks of length $2^j\in[n,2n)$, so a factor is specified by an adjacent pair of these blocks and an offset.

It follows that the common infinite coded word of which the $C_i$ are prefixes also has linear complexity. Every length-$n$ factor is specified by $n+1$ original letters and a bounded offset. Its zero runs are isolated. Its one runs have lengths $1$ and $1+2p^2$. In a fourth power whose period word contains a zero, corresponding zeros in the four copies enclose three equal nonempty strings of complete codewords. These parse uniquely from the initial zero, giving a cube in $\mathbf t$. Hence for $K_p=4+2p^2$ every connector avoids $K_p$-th powers.

### Complexity of all finite factors

Put $\Phi_i=\tau_0\cdots\tau_{i-1}$, so that $W_i=\Phi_i(C_i)$, reading the two initial letters as the two digits. Write $m_i=|V_i|$, $M_i=|U_i|$. We have
$$
 m_i\le M_i\le 2m_i,\qquad m_{i+1}=s_iM_i\ge p^2m_i.
 \tag{54}
$$
For a length $n$ choose the first $j$ with $m_j\ge n$, so $j=O_p(\log(2+n))$ and $M_j=O_p(n)$. All factors in the tail from $W_j$ onwards lie in two adjacent level-$j$ tiles, giving $O_p(n)$ possibilities. In each earlier $W_i$ they are specified by a factor of length at most $\lceil n/m_i\rceil+2$ of the common infinite coded word and one of at most $M_i$ initial offsets. Use the **fixed** indicated length by extending into that infinite word, so the count at each $i$ is $O_p(n)$ by linear complexity. Those crossing any of the first $j+1$ joins cost $O(n(j+1))$ more. Thus
$$
 P_x(n)=O_p(n\log(2+n)),
$$
in particular the whole word has entropy zero.

### Bounded powers by desubstituting a periodic interval

Let $T_i$ be the infinite word on level-$i$ letters beginning at the corresponding connector, so
$$
 T_i=C_i\,\tau_i(T_{i+1}).
$$
The digit word after the first digit of (53) is $T_0$ in the two-digit alphabet. All zero runs in $T_i$ have length one in $C_i$ and exactly $d_i\ge2$ in the substituted part. They cannot merge across the join since $C_i$ ends in a one. The runs of ones in the substituted part have length at most $s_i(1+d_{i+1})$ by the zero-run description at the next level. The join can add at most $1+2p^2$ ones. All these lengths are bounded uniformly in $i$.

Fix a sufficiently large integer $B$ depending only on $p$, for instance $B=100p^4$. Inside $C_i$ every interval of length $B$ contains $101$ and none contains $00$. In the substituted part every such interval contains $00$ and none contains $101$. Furthermore whether a cut in the substituted part is a tile boundary is determined by the letters at distance at most $B$, whenever this whole neighborhood is inside that part. Indeed the nearest preceding complete zero run specifies the start of a long tile, and the subsequent tokens of $s_i$ ones are parsed from there until the next zero run. Each tile has length at most $B$.

Consider a finite interval of period $r$ and length $L$ in $T_i$, with $L>10(B+K_p)r$. It cannot meet both parts in $B$ or more letters. Otherwise take $B$ letters immediately adjacent to the join on the shorter side, and shift by the smallest multiple of $r$ at least $B$ into the longer side. This fits since the latter has length at least $L/2>B+r$, and the two identical factors would have incompatible zero runs. The longer part cannot be in the connector by its power bound. Thus one loses at most $B$ letters to retain a periodic interval entirely in the substituted part. This also covers an interval contained in one part.

Trim further to the first and last tile boundaries at distance at least $B$ from the ends of the retained interval. The total loss so far is at most $5B$ letters. Inside this trimmed interval the indicator of tile boundaries is $r$-periodic, including comparisons at its endpoints, by the local determination and the extra margins. Thus the first period consists of an integer number $r'\ge1$ of tiles. Every tile start whose translate by $r$ remains in the interval is carried to a tile start $r'$ tiles later, since each length-$r$ stretch of the boundary indicator has exactly $r'$ starts. Tile types match at these two positions whenever both are starts of tiles in the interval, since the initial letter gives the type. Hence the retained interval is the $\tau_i$-image of an interval of period $r'$ in $T_{i+1}$. Also $r'\le r/p^2$.

To control the **total** loss of length, measure it in original digits. Start with a period of length $l$ in $T_0$. At any level reached by this descent, the digit length under $\Phi_i$ of one full current period is exactly $l$. This holds by induction, since any full period inside a periodic interval has the same letter counts as its first period and the trimmed one consists of whole tiles. In particular $m_i\le l$. Each descent trims at most $5B M_i$ original digits. The sum of these losses is at most $20B l$ by (54). Descent terminates by the strict decrease of the positive integer period. At termination the length in current symbols is at most $10(B+K_p)$ times the current period, so the original digit length remaining is at most $20(B+K_p)l$ by (54). Thus the original length divided by $l$ is at most $40B+20K_p$, uniformly. The single leading digit $1$ in (53) never occurs again and cannot be in a repeated word. This proves bounded powers on the entire expansion.

### What remains open

Together §§17–22 produce a bounded-power, zero-entropy, aperiodic irrational input with no recurrent tail, a minimal linearly recurrent limit language, only transcendental limit rows, and at most $O(1+\sqrt J)$ eligible depths in any window of width $J$, even for arbitrary simultaneous tuples. They exclude a derivation of $N$ legal returns in $O(N\log N)$ **from these properties alone**. The full mixed-product lower bound at all limit cuts remains an additional hypothesis in the actual conjecture. The construction neither verifies that hypothesis nor refutes the conjecture.

## 23. The greedy shift test on this same example

Here we use exactly the shifts in [GreedySupply](../../PadicLittlewood/GreedySupply.lean). For (53) there are constants $c_p>0$ and $n_p$ such that **every** greedy sequence at **every** simultaneous limit, starting at any past word and with arbitrary tie choices, satisfies
$$
 \boxed{\displaystyle
 d(i+n)-d(i)\ge c_p n\bigl(n+\sqrt{d(i)}\bigr)
 \qquad(i\ge0,\ n\ge n_p).}                                  \tag{55}
$$
The proof uses no lower bound on the mixed product. In particular the full hypothesis of the sufficient criterion [zero_of_greedy_tests](../../PadicLittlewood/GreedyEndpoint.lean) is false for this example. The same obstacle applies after [folding the shifts](../../PadicLittlewood/GreedyTransforms.lean).

### Matching the definitions and the matrix tag

A limit $L$ in Lean retains a primitive row **representative**. The graph in §21 is the set of simultaneous limits projected to the two-sided word and the projective primitive row. All the row tests below are unchanged by multiplying the representative by a unit. Write $r$ for its projective class. At a limit cut, $\operatorname{Past}(L,w)$ in [TerminalSupply](../../PadicLittlewood/TerminalSupply.lean) means $w$ is a suffix of the past at that cut. Indeed each fixed backward block stabilizes along the defining sequence since the limiting backward continued fraction is irrational, as also used in [FirstReturn](../../PadicLittlewood/FirstReturn.lean).

Let $s$ be such a suffix. The set of shifts $w$ at $s$ consists precisely of words with $sw$ a suffix of the past and $|w|$ even. To see this, every digit in the limit word is a multiple of $p^a$, $a\ge3$. Thus its digit matrix reduces to $J_0$ modulo $p^2$. The actual matrix tag of $w$ is $J_0^{|w|}$, so it equals the identity exactly for even length. There is no quotient by scalar matrices in this tag. Overlap between the occurrence of $s$ just before $w$ and the final occurrence of $s$ is permitted. The empty shift always belongs and cannot witness a move.

The predicate $\operatorname{Stays}(r,k,w)$ compares $rP(w)$ with $r$ modulo $p^k$. This is equivalent to comparing $rP(w)^{-1}$ with $r$, by isometry. The latter is the actual row at the earlier cut before $w$. Thus each nonempty shift has a finite last agreement depth in the set (41), by (43). A greedy step minimizes this depth over **all** such shifts. Denote the successive past words by $s_i$, chosen shifts by $u_i$, and depths by $d(i)$, so $s_{i+1}=s_i u_i$. Here $s_i$ denotes a word in the greedy argument, distinct from the exponents $s_j$ in (34). Past words are nested by suffix since all end at the same cut and their lengths increase. The sets of permitted shifts decrease, giving nondecreasing $d(i)$. The supply of nonempty shifts at every stage is established in §24.

For comparison with [TileLabel](../../PadicLittlewood/TileLabel.lean), the full tag set generated by the tiles $\{V_j,U_j\}$ is $\{I,J_0\}$. Both lengths are odd by induction in (34). At the nested cut $q$, all tile products fix the same code to depth $k_j$. At the next depth the single copies $V_j,U_j$ have the **same** tag and their inverse images of $q$ differ, by (38). Thus the exact largest depth of its predicate $\operatorname{Tagged}$ is $k_j$, even though that predicate allows arbitrary products of tiles.

### A short bound for repeats at one depth

In (41), each group consists of $k_j$ and at most four preceding consecutive integers. These groups are separated by at least one missing integer. Indeed the group up to $k_{j+1}$ extends back by at most $\nu(s_{j-1})+e_j$, which is at most $2+e_{j-1}+e_j$ for $j\ge1$ and $e_0$ for $j=0$. Its distance from $k_j$ before that extension is $b_{j+1}=a+\sum_{u\le j}(1+e_u)$. Therefore every string of six consecutive depths includes a forbidden last agreement depth. Inside any depth-$d$ ball, $d\ge1$, at most $p^5$ descendants at depth $d+6$ occur in the graph. At the missing position no occupied node can branch, and each of the other five positions allows at most $p$ children.

Suppose $d(i)=d$ along a sequence of consecutive greedy steps. Use the following sets for those steps and their last endpoint, in the notation of [TileBoundary](../../PadicLittlewood/TileBoundary.lean):
$$
 S_i=\operatorname{boundary}(L,\{s_i\},d,d+6)
   =\bigl\{[rP(w)^{-1}]_{d+6}:
       \operatorname{Past}(L,s_iw),\
       \operatorname{Stays}(r,d,w)\bigr\}.
$$
Here brackets mean reduction of the projective class. **No matrix tag condition on $w$** is imposed in $S_i$. These sets are nested by the suffix inclusion, contain the code of $r$ by the empty word, and have cardinality at most $p^5$ since every member is an actual earlier row in the graph.

If $S_{i+1}=S_i$, right multiplication by $P(u_i)^{-1}$ sends $S_i$ into itself. In fact use a representative from $S_{i+1}$ and replace $w$ by $u_iw$. The suffix condition follows from $s_{i+1}=s_i u_i$ and the coarse-depth condition from the two separate stays. The chosen matrix $P(u_i)^{-1}$ is the identity modulo $p^2$ and moves $r$ at exactly depth $d$. The proof of (51), here with $a=2$, shows that its first $p^6$ iterates of $r$ give distinct codes modulo $p^{d+6}$. This contradicts $|S_i|\le p^5$. Each greedy step on the segment therefore gives strict inclusion. There are at most $p^5-1$ successive steps at one depth.

### Growth and the endpoint test

Let $j(i)$ be determined by $k_{j(i)}\le d(i)<k_{j(i)+1}$. The candidate set (41) contains at most five depths in any one interval $[k_j,k_{j+1})$. By monotonicity and the preceding bound, at most $D=5p^5$ indices have the same $j(i)$. Consequently $j(i+n)\ge j(i)+\lfloor n/D\rfloor$. Set $j=j(i)$ and $l=\lfloor n/D\rfloor$. For $l\ge2$,
$$
 d(i+n)-d(i)
   \ge 1+k_{j+l}-k_{j+1}
   =1+\sum_{v=j+2}^{j+l} b_v
   \ge 1+\tfrac12(l-1)(2a+2j+l+2).
$$
Since $d(i)<k_{j+1}\le (a+j+2)^2$, this proves (55). In particular the bound is uniform even when the initial suffix and starting index vary with $n$.

For any fixed natural $B$ and all sufficiently large $n$, replace $n$ on the left of (55) by $n p^{2a'+1}$ for any natural $a'$. By monotonicity the resulting difference is greater than $Bn(1+\lfloor\log_2 n\rfloor)$. Thus with
$$
 H=d(i)+Bn(1+\lfloor\log_2 n\rfloor)+1
$$
**every** shift of the final suffix $s_{i+n p^{2a'+1}}$ fixes $r$ projectively to depth $H$. In [TerminalDivisor](../../PadicLittlewood/TerminalDivisor.lean), $\operatorname{FailsAt}$ allows a matrix assembled from columns of several loop expressions. Its implication $\operatorname{FailsAt.moves}$ still requires that some shift move any proposed primitive row at that depth. The present $r$ rules this out. Hence the desired failures in $\operatorname{zero\_of\_greedy\_tests}$ cannot arise for (53), even for a single fixed $a'$ and arbitrarily chosen starting cuts. This is a failure of the sufficient hypothesis, with no conclusion either way about the tail constant.

The same argument applies to every folded inner-loop set based at any auxiliary word $v$. Appending a right context preserves equality of codes and cancelling that context preserves it by invertibility. Thus every folded loop fixes the translated row $rP(v)$ at depth $H$, exactly as in $\operatorname{Fold.sound}$ and $\operatorname{stays\_inner}$ of GreedyTransforms. This also rules out the folded version of the test.

## 24. Exact tag collapse and a matching upper bound for shortest ties

Write $S$ for a finite suffix of the terminal past in $X_0$, and $m=\max(1,|S|)$. The following two observations give the shift supply and a quantitative understanding of the greedy minimum.

**Recurrence at either parity.** Every length-$m$ factor in $X_0$ occurs at both parities inside every digit interval of length $O_p(m)$, with a common implied constant. Indeed choose $j$ least such that $m_j\ge m$ in (54). The factor fits in two adjacent level-$j$ tiles at a fixed offset. Every level-$(j+2)$ tile contains at least three consecutive copies of $U_{j+1}=V_j^{d_j}U_j^{s_j}$. In that run each of the four adjacent level-$j$ pairs occurs at two offsets differing by $|U_{j+1}|$, an odd number. For the pair $10$ use the two joins. Since $M_{j+2}=O_p(m)$ this proves the assertion.

**Quantitative determination by the past.** For some $C_p$ depending only on $p$, any past of length at least $C_p m_j$ determines the row through depth $k_j$. Here $C_p$ denotes a memory constant, distinct from the arithmetic quantity $C_p(x)$. To check the bound, in each $X_i$ the single substitution is recognized using at most $B=100p^4$ neighboring symbols on either side, by the marker and run rule in §22. Given two equal digit intervals, at level zero the letters and boundaries match. If the lists of level-$i$ tiles match on an interior portion, then the level-$(i+1)$ boundaries and types match after discarding at most $(B+3)M_i+2M_{i+1}$ original digits at each end. This leaves a full recognition neighborhood and allows discarding the two partial tiles. The total discarded at either end through level $j$ is $O_p(m_j)$ by (54). Thus $C_p$ can be chosen so a shared past interval leaves a level-$j$ boundary at the same offset in both copies. The row there is $q$ through depth $k_j$. Transport through the known suffix gives the required row.

### Equality of code sets with and without the parity condition

For either tag $\gamma\in\{I,J_0\}$, any depth $H\ge1$, and any fixed terminal row $r$ at a cut with past suffix $S$, one has
$$
 \begin{aligned}
 &\bigl\{[rP(w)^{-1}]_H:\ \operatorname{Past}(L,Sw),
       \ P(w)\equiv\gamma\bmod p^2,\ |w|>0\bigr\}\\
 &\qquad=\bigl\{[r(y)]_H:\ y\in X_0,\ 
                  S\text{ ends the past of }y\bigr\}.
 \end{aligned}                                               \tag{56}
$$
On the right $r(y)$ is the unique projective row assigned to $y$. For inclusion to the right take the earlier cut. Conversely choose a long enough past of $y$ to include $S$ and determine its depth-$H$ row by the preceding memory estimate. This factor occurs arbitrarily far back in the chosen terminal past at **both** parities. Select an occurrence with its end a positive shift away in the correct parity. The intervening word $w$ realizes the desired row and tag. In particular there are unboundedly long shifts with the given code, and all the requirements of $\operatorname{RepeatsPast}$ hold by choosing the original terminal code and a sufficiently distant occurrence.

It follows that the greedy depth $D(S)$ is the largest depth at which the row set of that suffix cylinder is a singleton. It is independent of the chosen terminal point in that cylinder, and the same minimum results if the tag condition is omitted or replaced by the other tag. This statement concerns the set of depths of agreement with the terminal row. It does not identify the two sets of actual words. Finiteness of the minimum follows from recurrence and (43), and positivity follows from the common depth $k_0$. A minimizing word exists by well-ordering. Recursively selecting such words gives a greedy process starting at any $S$ without a hypothesis on $C_p(x)$.

### Size of the minimum and a shortest realizing word

With $j$ least such that $m_j\ge m$, there is a fixed integer $c=c(p)$ with
$$
 k_{\max(0,j-c)}\le D(S)<k_{j+c}.                         \tag{57}
$$
The lower bound follows by using the memory estimate at level $j-c$: for sufficiently large fixed $c$ and $j>c$, $m>m_{j-1}\ge (p^2)^{c-1}m_{j-c}$. For $j\le c$ use $k_0$ directly. For the upper bound, even-parity recurrence gives a nonempty shift of length at most $C'_p m$, using any terminal letter if $S$ is empty. By (43) such a shift cannot preserve the row through $k_{j+c}$ once $(p^2)^{c-1}>C'_p$.

Moreover some minimizing shift has length $O_p(m)$. Pick a witness to disagreement at $D(S)+1$ on the right of (56). To repeat its code one needs a past of length at most $\lceil C_p m_{j+c}\rceil+|S|=O_p(m)$ by (57) and (54). The two-parity recurrence therefore gives a witness within distance $O_p(m)$ to the terminal cut. The shift can be chosen strictly positive by looking in an interval ending before that cut.

Choose a shortest shift among the minimizers at every step. The quantities $\max(1,|s_i|)$ then grow by at most a fixed factor per step. Since the tile lengths grow at least geometrically, the corresponding index $j$ increases by at most $O_p(1)$ per step. Summing the gaps $k_v-k_{v-1}=b_v\le a+2v$ in (57) gives for all $n\ge1$
$$
 d(i+n)-d(i)\ll_p n(n+a+j)
              \ll_{p,a} n\bigl(n+\sqrt{d(i)}\bigr).          \tag{58}
$$
The last bound follows from $k_t\ge t(t+1)/2$ and the lower half of (57). Thus (55) has matching order for this tie rule. Without a length restriction, (56) allows arbitrarily long minimizing words and hence arbitrarily large next jumps by (57). The lower bound (55) holds for every such choice.

### Sharpness for independent legal chains

At the nested boundary with terminal row $q$, put
$$
 T_j=V_jU_j^{s_j}.
$$
It is a suffix of $U_{j+1}$ preceded there by at least one $V_j$, and moves $q$ at exactly depth $k_j$ by (38). Its matrix tag is the identity since $s_j$ and both tile lengths are odd. For indices $j_1<\cdots<j_n$ with successive differences at least two, every nonempty ordered subconcatenation of the $T_{j_l}$ is a suffix of $U_{j_*+1}$ for its largest chosen index $j_*$. Indeed the earlier subconcatenation is a suffix of the $V_{j_*}$ immediately preceding $T_{j_*}$, because that tile ends in $U_{j_* -1}$ and hence every lower $U_v$. Each $U_v$ ends the nested past. This proves exactly the required simultaneous legality, including the empty choice. With indices $0,2,\ldots,2n-2$ it gives $n$ choices in depth width $O_a(n^2)$. By (42) this quadratic order cannot be improved in this example.

## 25. Further symbolic tests and folded edges

### All finite fillings and the additive potentials

In this particular limit language there is **at most one** finite filling of given infinite margins, even allowing two candidate lengths. Indeed the row depends on either side separately, so if $LUR$ and $LVR$ are both legal the projective start row is fixed by $P(U)P(V)^{-1}$. It is transcendental by §20. An integral nonscalar projective map has only algebraic fixed lines, by the quadratic equation for the wedge. Thus the two matrices are projectively equal and the two words coincide. For the latter implication the action on the real interval $(1,\infty)$ first determines the first digit by taking the integer part. One then cancels that digit, and only the empty product has unbounded image there. The same argument makes every closed-walk matrix in [DISJOINT](DISJOINT.md) projectively trivial.

For the [finite additive potentials](../../SHEAR-WALKS.md), write $A=p^{a+1}$, $B=p^a$ for digits $0,1$ and $d=d_0$ in (34). For any margin length $m\ge d$ let $u$ be the length of the trailing zero run on the left truncated at $d$ and $v$ the leading zero run on the right truncated at $d$. Put
$$
 f_m=(A-B)\,\mathbf 1_{1\le u<d},\qquad
 g_m=B+(A-B)\,\mathbf 1_{v=d-1}.
$$
If the center is zero, then $u+v=d-1$ and exactly one indicator is one. If it is one, then $u,v\in\{0,d\}$ since ones occur in runs of length at least two and zero runs have length $d$. Thus the central digit is $f_m+g_m$ and all alternating walks have bounded displacement.

### Two elementary simplifications of the general folded-edge test

These observations hold for an arbitrary set $W$ of integer words and the relation $\operatorname{Fold}$ of [GreedyTransforms](../../PadicLittlewood/GreedyTransforms.lean). Suppose
$$
 \operatorname{Fold}(W,t[e],t[f]),\qquad e\ne f.
 \tag{59}
$$
Here $[e]$ denotes the one-letter word.

1. Both $e$ and $f$ occur in words of $W$. For any letter $c$ absent from $W$, the number of occurrences of $c$ agrees on any pair related by $\operatorname{Fold}$. This follows immediately from its six rules, using additivity and cancellation of integer counts. Apply the assertion to (59).
2. There exists a prefix $t'$ of some word of $W$ with $\operatorname{Fold}(W,t,t')$. Thus (59) also holds at an actual prefix by the append, symmetry and transitivity rules. In particular its existence does not require a separate search over an unbounded set of auxiliary words $t$ outside those prefixes.

Here are details for the second assertion. Say a word is anchored if it is related by $\operatorname{Fold}$ to the empty word or to an actual prefix of a member of $W$. Call it good when **all its prefixes** are anchored. Anchoring is closed under equivalence. We claim that any related pair $(x,y)$ admits a decomposition
$$
 x=a z,\qquad y=b z,\qquad
 \operatorname{Fold}(W,a,b),\qquad a,b\text{ good}.           \tag{60}
$$
Induct on the derivation. Reflexivity uses empty $a,b$, and the generating shift rule uses its word and the empty word. Symmetry is immediate. Appending a common suffix extends $z$. In cancellation, if the cancelled suffix is no longer than $z$, remove it from $z$. Otherwise remove all of $z$ and cancel the additional common suffix from $a,b$ using the cancellation rule. Their remaining prefixes are still good.

For transitivity suppose $x=a z$, $y=b z=c w$, $y'=d w$ are the two decompositions. If $|z|\ge|w|$, write $z=h w$, $c=b h$. Then $a h$ is good. Indeed the extra prefixes $a g$, for $g$ a prefix of $h$, are related to $b g$ by right translation and are anchored since $b g$ is a prefix of $c$. Also $a h$ is related to $d$ by the same right translation followed by transitivity. This proves (60) for $x,y'$ with suffix $w$. Interchange the decompositions and reverse them for the other length order. This finishes the induction.

In (59) the common suffix $z$ must be empty since the final letters differ. Thus $t$ is anchored by (60). The first assertion implies $W$ is nonempty, so the empty word itself is an actual prefix. This proves both simplifications.

Consequently in [zero_of_folded_edges](../../PadicLittlewood/GreedyDigit.lean), existence of unequal folded edges alone at the prescribed stages supplies both the vertex and the needed valuation bound. The actual shifts have letters between $1$ and the fixed digit cap, so $\nu(e-f)$ is bounded independently of the words. For every fixed auxiliary threshold $a'$ this bounded cost plus $2a'$ fits the criterion for all large $n$ with $B=1$. This deduction concerns the mathematical hypotheses of the criterion. A new Lean version is not needed for the example here.

**On (53)**, every actual limit row has first coordinate a unit since it reduces to the plus row modulo $p$. For an anchored vertex, $\operatorname{Greedy.vertex\_collision}$ gives an actual row $r$ with $rH(e)$ and $rH(f)$ agreeing to depth $d(i)$ in (59). Their wedge is $(e-f)r_1^2$ with $r_1$ the first coordinate. Thus $p^{d(i)}\mid e-f$. The two possible actual letters differ with valuation exactly $a$, so there is no such collision once $d(i)>a$. By (55) this excludes the sufficient folded-edge hypothesis on the example. The conclusion includes vertices originally given with no actual-prefix tag, by (60).

### Supplementary checks

The independent numerical calculations in [oddSplit.py](oddSplit.py) cover 540 root expansions in (47), 2,160 signed digit probes in (48), and 948 recurrence checks for (50) using $p=3,5,7$. For the first three levels of every binary directive of length three at $p=3$, the script propagated 49,881 explicit choices of (52) over 23 connectors. One longer connector was tested by powering the orbit matrix and checking equality of the two choices on sample ball residues. As in §19 these finite calculations only check consistency.

## 26. An arithmetic test on one normalized cycle

We now use the arithmetic hypothesis absent in §§17–25. This section gives a finite test for the odd example. Section 27 transfers it to ordinary reduced continued-fraction periods, so no choice of basis along a cycle is required. We have **not** proved that the test succeeds for arbitrarily small positive bounds.

Assume that one of the two continuous sections of §17 satisfies at every cut of $X_0$
$$
 D(z)|rz|_p\ge C>0\qquad(0\ne z\in\mathbb Z^2),\qquad
 D(z)=\frac{|(\alpha,-1)z|\,|(1,\rho)z|}{1+\alpha\rho}.
 \tag{61}
$$
Here $\alpha,\rho$ are the forward and backward continued fractions starting with zero. In particular (61) would hold for the plus section of (53) if $C_p(x)>0$, by [PROJECTIVE §2](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). Reduce $C$ if necessary to assume $C\le1/2$. Put $c=C/2$. Then $H(z)^2|rz|_p\ge c$, where $H$ is the maximum norm.

### Three rows on a common window

Fix $i$, write $M=|U_i|$ for word length, and use
$$
 W=U_i^2,\qquad L=2M,\qquad
 h=k_{i+1}+b_i,\qquad N=p^h,\qquad r_m=qW^{-m}\quad(m=2,3,4).
 \tag{62}
$$
Use matrices in matrix expressions, words in word expressions. Let $P_t$ be the prefix matrices of the two-sided repetition of $W$, with $P_0=I$ and $P_{t+L}=WP_t$ for all integers $t$. The past at the nested boundary ends in $U_i^{s_i}$ with $s_i\ge9$. Thus $r_mP_t$ are actual rows along that repetition for **all three** $m$ and all $-M\le t\le L+M$. Indeed the starting positions lie $4,6,8$ copies before the boundary. By (37)–(38),
$$
 \delta(W)=h,\qquad
 [r_m]_h=[q]_h,\qquad
 \nu\det(r_m,r_n)=h\quad(m\ne n).
 \tag{63}
$$
In the last assertion the possible differences of the indices are units at every odd prime. All representatives are primitive.

Take an oriented short integral basis $L_t$ of the kernel of $qP_t$ modulo $N$, for each phase, and repeat it periodically in $t$. This is possible by (63). By [EFFECTIVE-ENTROPY §1](../../EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction) we can use
$$
 \det L_t=N,\qquad H(L_t/\sqrt N)\le K_0=2/\sqrt c
$$
with $H$ also denoting maximum entry. The only lower input for this basis estimate is that no nonzero kernel vector has height below $\sqrt{cN}$. Define
$$
 S_t=L_t^{-1}H(a_{t+1})L_{t+1},\qquad
 A_t=L_0^{-1}P_tL_t,\qquad G=A_L=L_0^{-1}WL_0 ,
 \tag{64}
$$
where $H(a)$ denotes the digit matrix and $a_{t+1}$ is the next periodic digit. The digit matrix maps the next kernel bijectively onto the current kernel. Thus the $S_t$ are integral unimodular matrices of bounded size depending only on $p,a,C$, and $A_{t+1}=A_t S_t$.

For $-M\le t\le L+M$ put
$$
 y_{m,t}=N^{-1}r_m P_t L_t=y_{m,0}A_t .
$$
These are primitive since the kernel contains $Ne_j$ for a coordinate $j$ where $r_mP_t$ is a unit. They are pairwise distinct modulo $p$ since the wedge valuations in (63) lose exactly $h$. For all nonzero integral $z$,
$$
 H(z)^2 |y_{m,t}z|_p\ge c_*=\frac{c}{4K_0^2}.
 \tag{65}
$$
Indeed $H(L_t z)\le 2K_0\sqrt N H(z)$ and $|y_{m,t}z|_p=N|r_mP_tL_tz|_p$. Conversely any small test in the scaled coordinates pulls back to an actual cut with original mixed score at most $8K_0^2 H(z)^2|y_{m,t}z|_p$.

A further consequence is a bound on the **matrices** in (64). For constants $E,\sigma>0$ independent of $i,u,J$ and the projective matrix residue $\gamma$,
$$
 \log\bigl(1+\#\{[A_t]_{u+J}:[A_t]_u=\gamma,\ 0\le t<L\}\bigr)
 \le E J^{1-\sigma}\qquad(u,J\ge1).
 \tag{66}
$$
Indeed every $y_{m,t}$ belongs to a fixed finite union of integral unimodular translates of the full cut row family $K_C$ of [TRACK3](../../TRACK3.md#a-stronger-local-bound-for-limiting-rows). The explicit reduction cited above applies to the actual real forms at that position with the same short basis $L_t$. Its bounded extra unimodular change of basis gives a reduced cut at the same lower bound $C$. Use the [relative rate](../../PadicLittlewood/RelativeRate.lean) separately on these finitely many translates, which act isometrically. The three input rows $y_{m,0}$ are separated modulo $p$. Their three images determine the projective matrix at **exactly** the output depth. Indeed a quotient fixing two lines is diagonal in their basis, and the third line has both coordinates units, forcing equal diagonal entries. Condition on $[A_t]_u$ and multiply the three relative counts. This proves (66), with no loss depending on $i$.

### A fixed-depth test for every cyclic word

The following argument applies to any finite cyclic word of unimodular matrices $S_t$ of period $L$, with product $G$ of determinant one satisfying
$$
 \operatorname{tr}G\equiv2\bmod p^2,\qquad G\not\equiv I\bmod p .
 \tag{67}
$$
These hold in (64). Indeed $\operatorname{tr}(U_i^2)=2+(\operatorname{tr}U_i)^2$ and (35) applies. Also $N^{-1}q L_0$ and its image under $G$ differ modulo $p$ by the wedge calculation using $\delta(W)=h$.

Assume at least two rows distinct modulo $p$ track the path through $[-R_*,L+R_*]$ and satisfy (65) there for some $c_*>0$. Here tracking means the next row is the current row multiplied by $S_t$. In (64) take $R_*=M$. Choose an integer $H_0\ge2$ with $p^{2-H_0}<c_*$ and write $B=(p+1)p^{H_0-1}$. Let $\mathcal B$ be the set of primitive projective codes modulo $p^{H_0}$ that annihilate **no** nonzero integral column of height at most $p$ modulo $p^{H_0}$. By (65) the tracking rows at every indicated position lie in $\mathcal B$. In every depth-one ball $\mathcal B$ misses at least one descendant. Indeed take integral representatives of the two residue coordinates between $0$ and $p-1$ and use their signed perpendicular as the test column.

The action of $G$ modulo $p$ is unipotent with one fixed line. For any row $v$ outside that line modulo $p$, the powers of $G^p$ take $v$ through **every** code of its depth-one ball. In fact $X=G-I$ satisfies $X^2=(\operatorname{tr}G-2)G\equiv0\bmod p^2$, so $G^p\equiv I+pX\bmod p^2$. Write $G^p=I+pY$. The wedge of $v$ and $vY$ is a unit. As in (36), for $n\ge1$,
$$
 (G^p)^n=I+npY\bmod p^{2+\nu(n)}.
$$
Hence the last agreement depth for this move is $1+\nu(n)$. Comparing pairs of iterates now proves the asserted coverage, including $p=3$.

At phase $t$ define $F_t(R)$ to consist of the projective codes modulo $p^{H_0}$ whose images stay in $\mathcal B$ at every offset from $-R$ to $R$, using inverses for negative offsets. This is determined by the centered word $S_{t-R},\ldots,S_{t+R-1}$. For $R\le R_*$ it has at least two elements distinct modulo $p$ at **every** phase. Write
$$
 \mu(R)=\min_t |F_t(R)|,\qquad
 D(R)=\max_{t,u}\min\{n\ge0:\text{the radius-}R
 \text{ words at }t+n\text{ and }u\text{ agree}\}.
$$
Then
$$
 \boxed{\ \mu(R+D(R)+1)<\mu(R)
      \quad\text{if }1\le R,\ R+D(R)+1\le R_*.\ }          \tag{68}
$$
Indeed put $T=R+D(R)$. From any phase, advance at most $D(R)$ to a copy of a word realizing the minimum at radius $R$. Transport embeds $F_t(T)$ into the set of size $\mu(R)$ there. If $\mu(T+1)=\mu(R)$, all $F_t(T+1)\subseteq F_t(T)$ coincide at their respective phases and have size $\mu(R)$. One step then maps $F_t(T+1)$ into $F_{t+1}(T)$ bijectively. Going around the cycle, $G$ permutes $F_0(T)$. This set contains a row off the unique fixed line modulo $p$, so the orbit calculation contradicts $F_0(T)\subseteq\mathcal B$.

For $R_*\ge1$ start at $R_0=1$ and put $R_{n+1}=R_n+D(R_n)+1$. Necessarily $R_B>R_*$ by (68). In particular
$$
 \max_{1\le R\le R_*}\frac{R+D(R)+1}{R}>R_*^{1/B}.
 \tag{69}
$$
More strongly, along **no** subsequence with $R_*\to\infty$ can $D(R)$ stay bounded for every fixed $R$. Otherwise all $R_n$ through $R_B$ would be bounded by induction. Equivalently, every Hausdorff limit of these whole cyclic shift orbits on a common finite alphabet is nonminimal. Indeed convergence gives eventual equality of the languages at each fixed length. In a minimal limit every centered radius-$R$ word would occur in every sufficiently long interval, transferring the same bound to the approximating cycles. This concerns the whole cyclic languages. Pointed limits along selected phases may still be uniformly recurrent.

All tests in (68)–(69) use finite windows at a single residue depth. A failure of the required two distinct tracking codes can also be tested directly by propagating all $B$ initial codes. For (64), if the basis size condition holds, such a failure supplies a witness of height at most $2K_0 p\sqrt N$ at some actual cut, since one of the actual tracked rows then annihilates a test column modulo $p^{H_0}$. A short kernel vector below $\sqrt{cN}$ already contradicts (61) in the original coordinates.

## 27. The same obstruction on ordinary continued-fraction periods

Here is a way to use (68) requiring one initial change of lattice. Keep the hypotheses (61)–(63), and let $A=p^{a+1}$ be the original digit cap. For all sufficiently large $i$ there is a word $Q_i$ of even length $J_i\asymp_{p,a,C}|U_i|$ with the following properties.

* Its ordinary digit product is integrally conjugate to $L_0^{-1}U_i^2 L_0$. Every digit of $Q_i$ is at most $A'=\lceil 2/C\rceil$.
* Its cyclic digit word satisfies (66) for the prefix matrices and (68)–(69) for centered **digit** intervals with $R_*\gg_{p,a,C} J_i$ and $c_*=C/2$. Thus every Hausdorff limit of these full cyclic languages is nonminimal.

The period word here records one turn of the specified matrix, whether or not it is a primitive period.

### Reduction at one phase

Use the genuinely periodic word $W^\infty$ in both directions. Write $R_t$ for its determinant-one matrix of real rows at phase $t$,
$$
 R_t=\begin{pmatrix}
 \alpha_t/(1+\alpha_t\rho_t)&-1/(1+\alpha_t\rho_t)\\
 1&\rho_t
 \end{pmatrix}.
$$
Both $R_t$ and its inverse have entries bounded by one. The real shift identity gives
$$
 R_0 P_t=\operatorname{diag}((-1)^t/\lambda_t,\lambda_t)R_t,
 \qquad
 \lambda_0=1,\quad\lambda_{t+1}=(a_{t+1}+\rho_t)\lambda_t.
 \tag{70}
$$
This holds also for negative $t$. Put $\lambda=\lambda_L>1$. The periodic cut at $0$ has both real coordinates exponentially close in $M$ to those at the actual cut starting at $r_2$, by the common margins in §26 and the convergent interval estimate.

The finite reduction in [EFFECTIVE-ENTROPY §1](../../EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction) gives a bounded unimodular $T$ and a real $w$ with $1<w\ll_C1$ such that
$$
 R_0 L_0 T/\sqrt N
   =\operatorname{diag}(\pm1/w,w)\widehat R_0,                 \tag{71}
$$
where $\widehat R_0$ is of the same reduced form as $R_0$. To justify this use of a periodic pair, the two entries of $R_0 L_0 z/\sqrt N$ have absolute product at least $C/2$ on each nonzero integral column up to the **fixed** reduction cutoff for $C/2$. Indeed the actual forms there give at least $C$ by (61) and $r_2L_0z\equiv0\bmod N$. Replacing them by the periodic forms costs $o(1)$ uniformly on those finitely many columns since $L_0/\sqrt N$ is bounded. This is precisely the finite real input for the reduction. Boundedness of $w$ follows directly from (71).

Put $\widehat G=T^{-1}GT$. By (70)–(71),
$$
 \widehat G=\widehat R_0^{-1}
  \operatorname{diag}(\lambda^{-1},\lambda)\widehat R_0.
$$
This is an integral determinant-one matrix with strictly positive entries and top left entry strictly larger than the other entry in its row and the other entry in its column. Indeed for reduced coordinates $u,v\in(0,1)$ of $\widehat R_0$ its entries are
$$
 \frac{1}{1+uv}
 \begin{pmatrix}
 \lambda+uv/\lambda&v(\lambda-1/\lambda)\\
 u(\lambda-1/\lambda)&uv\lambda+1/\lambda
 \end{pmatrix}.
$$
It equals $P(Q_i)$ for a positive digit word of even length. To see this, take the even-length finite expansion of the ratio of the first column entries, which are coprime. Its product has the correct first column. Determinant one and the second top entry strictly between zero and the first top entry determine the second column uniquely. The reduced endpoints in (71) are the periodic endpoints of this word. For instance the positive expanding column has ratio $1/u$ and is fixed projectively by $P(Q_i)$, giving $1/u=[\overline{Q_i}]$. Apply the same argument to the transpose for $1/v$.

Write $J=J_i$, and use hats for the periodic data of $Q_i$, with $\widehat\lambda_J=\lambda$. Write $\tau_t=\log\lambda_t$ and $\widehat\tau_j=\log\widehat\lambda_j$. We have
$$
 \log(p^a)\le\tau_{t+1}-\tau_t\le\log(A+1).
$$
Any two consecutive steps for the hatted data gain at least $\log2$ in total, since $(a+\rho)(b+1/(a+\rho))\ge2$ for positive digits. Thus $J\le 2\tau_L/\log2=O_{p,a}(M)$.

### Comparison at every phase

For any integer $j$ choose $t=t(j)$ by
$$
 \tau_t\le \log w+\widehat\tau_j<\tau_{t+1}.
$$
The matrix
$$
 B_j=P_t^{-1}L_0 T\widehat P_j/\sqrt N
$$
is bounded entrywise by $2(A+1)$. In fact (70)–(71) imply
$$
 R_t B_j=\operatorname{diag}(\pm 1/w_j,w_j)\widehat R_j,\qquad
 w_j=w\widehat\lambda_j/\lambda_t\in[1,A+1).
 \tag{72}
$$
Also $\sqrt N B_j$ is integral and its columns lie in the kernel of $r_mP_t$ modulo $N$ for all three $m$.

For $0\le j\le J$ we have $0\le t\le L+O_{p,a,C}(1)$. In particular these phases are inside $[-M/2,L+M/2]$ for large $i$. Throughout this latter interval the actual real forms $R^{(m)}_t$ at the cuts with row $r_mP_t$ differ from $R_t$ by $o(1)$ uniformly, because there are still at least $\lfloor M/2\rfloor$ common digits on both sides. As above, apply (61) on $\sqrt N B_j(1,0)^{\mathsf T}$, then use (72) and the boundedness of $B_j$. The product of the entries in the first column of $\widehat R_j$ is at least $C-o(1)\ge C/2$. It equals $1/(1/\widehat\alpha_j+\widehat\rho_j)$, giving the asserted digit cap $A'$. Thus $J\ge\tau_L/\log(A'+1)\gg_{p,a,C}M$ as well.

Now take
$$
 R_*=\left\lfloor \frac{M\log(p^a)}{4\log(A'+1)}\right\rfloor .
$$
The bound on every hatted step implies $-M/2\le t(j)\le L+M/2$ for all $-R_*\le j\le J+R_*$ once $i$ is large. The two hatted reduced coordinates are uniformly bounded away from both $0$ and $1$ by the periodic digit cap. Hence $R^{(m)}_t B_j$ still has reduced row directions by (72) and the uniform $o(1)$ comparison. Its determinant has absolute value one. Its row product, in absolute value, is exactly a reduced real product with irrational first endpoint since the change of coordinates is projectively rational. The corresponding primitive row is
$$
 \widehat y_{m,j}=N^{-1}r_mP_t(\sqrt N B_j)
                = y_{m,0} T\widehat P_j .
$$
For every nonzero integral $z$ the transformed real product is the actual product at $\sqrt N B_j z$ divided by $N$, and the transformed $p$-adic norm is multiplied by $N$. Consequently the transformed cut satisfies (61) with **exactly the same $C$**. The periodic pair itself was used only to choose the coordinates and check reduction.

This supplies three tracking rows distinct modulo $p$ throughout the enlarged window, all in $K_C$, with (65) at $c_*=C/2$. The product $\widehat G$ satisfies (67) by conjugacy. The arguments for (66), (68) and (69) now apply directly with the ordinary digit matrices. The digit-to-matrix map is injective, so these are the usual centered words of the periodic continued fraction.

## 28. The admissible directions before and after taking limits

For a fixed reduced real cut call a projective row **admissible** if (61) holds for some $C>0$, allowing the constant to depend on the row. There is a dichotomy on the odd system of §17.

1. No cut of $X_0$ has an admissible row, or
2. every cut of $X_0$ has **exactly two**, the two sections of §17, and if a bound $C$ holds once it holds on both entire sections.

No existence assumption is needed for the upper bound of two. Everything that follows about the normalized cycles under (61) concerns the second alternative.

### At most two

Here is the short entropy argument. [Section 30](#30-a-finite-depth-version-of-the-two-direction-bound) proves a stronger finite version by an elementary argument.

At the nested boundary let $u$ be admissible with some bound $C>0$. If $u$ is not an eigenrow of the involution $D$ of §17, then $\nu\det(u,uU_j)=b$ is finite and constant for all sufficiently large $j$, since $U_j\to D$. Thus $U_j^2$ moves $u$ at exactly depth $b+b_j$ by (36).

Every ordered subconcatenation of $U_j^2$ at increasing indices is a suffix of this nested past. Indeed the current square lies at the end of $U_j^{s_j}$ with a preceding $U_j$ available, and that preceding tile ends in the appropriate lower run. This proves the assertion inductively including skipped indices. Applying the inverse suffixes to $u$ gives actual earlier cuts with the same lower bound $C$ by the unimodular shift identity. For $n$ consecutive sufficiently late indices the $2^n$ resulting rows are distinct modulo $p^{1+b+b_{j+n-1}}$, where $j$ is the first index. Cancel common actions from the smallest index upwards and use the first differing displacement, since the depths strictly increase. The output depth is $O_j(n)$, contradicting the zero upper box dimension of $K_C$ in [TRACK3](../../TRACK3.md#a-stronger-local-bound-for-limiting-rows). Hence $u$ is one of the two eigenrows.

For any other point of $X_0$, shift towards the nested point by minimality and extract a convergent subsequence of the transported row. The bound $C$ passes to the limit by testing each fixed column. The projective distances to each of the two continuous sections are preserved under all shifts. The preceding paragraph forces one of the two distances to have been zero. Moreover any bound at one point of one section holds on that whole section by minimality and continuity.

### Reversal gives the second section if the first exists

Let $\tau_i$ be the substitution of §17, and $\bar\tau_i$ the substitution with each image reversed. With $P=1^{s_i}$ we have $P\tau_i(w)=\bar\tau_i(w)P$ for every finite word $w$. Consequently the two images of any two-sided sequence agree up to translation. The same is true for the composed substitutions $\Phi_j=\tau_0\cdots\tau_{j-1}$ and $\bar\Phi_j=\bar\tau_0\cdots\bar\tau_{j-1}$ by successively replacing the factors, since a shift of an input gives a shift of its image. For any finite factor in $X_0$, take $j$ with $m_j$ larger than its length. The factor lies in $\Phi_j(uv)$ for some pair of letters. Its reversal lies in $\bar\Phi_j(vu)$, which is legal since all four pairs occur in $X_j$ and the two compositions have the same images up to translation. Thus $X_0$ is closed under reversal.

At the reversed cut the real coordinates are $\rho,\alpha$ instead of $\alpha,\rho$. For
$$
 J_-=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$
one has $D_{\rho,\alpha}(z)=D_{\alpha,\rho}(J_-z)$. Therefore a row $r$ admissible with bound $C$ gives $rJ_-$ at the reversed cut with the same bound. This exchanges the two signs modulo $p$ since every digit is zero modulo $p$. This proves the dichotomy.

### Changing lattice preserves the two directions

Under alternative 2 let $r^+,r^-$ be the two sections at one cut, using $+$ here for whichever section is chosen for rescaling. Then
$$
 D(z)|r^+ z|_p\,|r^-z|_p\ge C \qquad(0\ne z\in\mathbb Z^2).
 \tag{73}
$$
For a column primitive at $p$ at least one of the two norms is one, because the rows are independent modulo $p$. Removing a common $p$-power does not change the product. This proves (73).

For any integral basis $B$ of the kernel of $r^+$ modulo $N=p^h$, $|\det B|=N$, use the transformed real product $D(Bz)/N$. The two transformed rows
$$
 N^{-1} r^+ B,\qquad r^- B
$$
are primitive and independent modulo $p$. Indeed both are integral over $\mathbb Z_p$ and their wedge is a unit. They satisfy (73) with the same $C$ by substitution. Hence each separately satisfies (61) in these coordinates. There cannot be any third admissible row, even at a smaller positive bound. A transformed admissible row $v$ with bound $\eta>0$ would give the original direction $v\operatorname{adj}(B)$, normalized to be primitive, with bound at least $\eta/N$ by applying its inequality to $\operatorname{adj}(B)z$. The projective map is injective. This argument includes the unimodular post-compositions used for reduction in §27.

## 29. Many directions in every pointed limit of the new periods

Under (61), every two-sided limit of **arbitrary phases** of $Q_i^\infty$ for $i\to\infty$ has at least $p^2+1$ admissible directions with the **same** bound $C$. More precisely all $p+1$ lines modulo $p$ occur, and with at most one exception each such line has all its $p$ children modulo $p^2$. This jump occurs in the limit. By §28 each individual real cut obtained by transporting an actual $X_0$ cut still has exactly two admissible directions.

### A longer legal run

Choose an occurrence of two consecutive $U_{i+2}$ in $X_0$. At the end of the first, the row on either section agrees with the corresponding $q$ through $k_{i+2}$. Advance through $V_{i+1}^{d_{i+1}}$ at the start of the second. This preserves both residues since by (37)–(38)
$$
 \delta(V_{i+1}^{d_{i+1}})
 =k_{i+1}+b_{i+1}+1+e_{i+1}=k_{i+2}.
$$
At the resulting cut the past ends in at least
$$
 U_i^{D_i},\qquad D_i=s_i(1+d_{i+1})\ge3p^2.
$$
Indeed the preceding $U_{i+1}$ ends in $U_i^{s_i}$ and $V_{i+1}=U_i^{s_i}$. Let $q_*^+,q_*^-$ be the two rows there. Their agreement with the corresponding eigenrows extends past $h=k_{i+1}+b_i$, because $k_{i+2}>h$.

Use the same lattice $L_0$, change $T$ and periodic word $Q_i$ as in §27. For the new starting rows take
$$
 r_{*,m}^\pm=q_*^\pm W^{-m},
 \qquad m=2,\ldots,(D_i-1)/2.
$$
This is an interval of at least $p^2$ successive integers. For every $m$ the actual window $-M\le t\le L+M$ is still available. All plus rows agree with $q$ from (62) modulo $N$. Since $\nu\det(q_*^+,q_*^+U_i)=k_{i+1}$, the proof of (37) gives
$$
 \nu\det(r_{*,m}^+,r_{*,n}^+)=h+\nu(m-n)\qquad(m\ne n).
$$
At any chosen phase $0\le j<J_i$ put
$$
 v_{m,j}=N^{-1}r_{*,m}^+ L_0 T\widehat P_j,\qquad
 u_{m,j}=r_{*,m}^- L_0 T\widehat P_j.
$$
By (72)–(73) both rows satisfy (61) at the transformed actual cut for $m,j$. Its reduced real coordinates differ by $o(1)$ from the periodic coordinates at $j$, uniformly in $m,j$. The change of lattice in (72) has determinant of absolute value $N$ before division by $\sqrt N$, and is exactly a basis of the appropriate kernel since both columns lie in it.

All $u_{m,j}$ agree with one another modulo $p$ since their common right factor has determinant of valuation $h$. Every $v_{n,j}$ differs from that common line modulo $p$, since their mixed wedge is a unit by the original opposite signs. Also
$$
 \nu\det(v_{m,j},v_{n,j})=\nu(m-n).
$$
Thus $p^2$ consecutive choices realize every child of the other $p$ lines. Along a convergent sequence of pointed periodic words take a further subsequence making these $p^2$ rows and one opposite row converge. The limiting real cut is common to them all. The estimates pass to the limit on every fixed integral column and the stated separations persist.

### Two intrinsic consequences

First, at any such limit cut, $D(z)\ge p C$ for every nonzero integral column, by testing a row in its annihilator modulo $p$. For a column primitive at $p$, the stronger $D(z)\ge p^2 C$ holds unless its annihilator modulo $p$ is the exceptional line. Thus every digit is strictly below $1/(pC)$, and in any adjacent pair at least one is strictly below $1/(p^2 C)$. Use the two coordinate columns, whose real products are $1/(1/\alpha+\rho)$ and $1/(1/\rho+\alpha)$. All these digit restrictions hold eventually on the whole periods by compactness. Also, any minimal subsystem in any limit of the cyclic languages carries three distinct admissible rows on the same entire word, so the matrix bound (66) applies to its prefixes of **all** lengths.

Second, fix any integer $D_0\ge1$. For all sufficiently large $i$ the cyclic words $Q_i^\infty$ have a uniform bound on the length of a common factor with **any** reduced continued fraction obtained from **any** $X_0$ as in §17 for these $p,a$, allowing all binary directives, by changing its lattice with an integral matrix of absolute determinant in $[1,D_0]$. This includes arbitrary shifts and the original family itself.

Here are details of the uniformity. The union of the $X_0$ over all directives is compact. For a sequence of directives, pass to a coordinatewise convergent subsequence. Each fixed finite factor lies in an image of two letters at a sufficiently large fixed level by (54). The initial substitutions eventually agree through that level, and every pair occurs in the limiting system. This proves closedness.

Consider a transformed real product $D(Bz)/n$, where $n=|\det B|\le D_0$, in reduced coordinates. Writing $R$ for the original pair of rows and $R'$ for the reduced pair, the change takes the form
$$
 R B/\sqrt n=\operatorname{diag}(\pm1/w,w)R'
$$
up to row signs, with $w>0$. This uses the ordered pair of endpoints, as in §27. Shifting the transformed cut absorbs a unimodular factor on the right of $B$. To control even unbounded such factors, shift the original cut by an integer $t$ with $\lambda_t\le w<\lambda_{t+1}$, using (70) on its two-sided word. Then $P_t^{-1}B$ has entries at most $2(A+1)\sqrt{D_0}$, exactly as in (72). There are finitely many such integral matrices. Consequently any convergent sequence of these reduced cuts, with irrational limiting endpoints in the reduced ranges, has a limiting presentation of the same type by taking subsequences in the original compact family and the bounded matrices.

If common lengths were unbounded, center the shared blocks and take subsequences. The periodic digit cap in §27 gives a limiting two-sided word and the same limiting reduced pair on both sides, by the convergent interval estimate. The first part of this section gives at least $p^2+1$ admissible directions there. Pulling them back through the limiting matrix by the adjugate argument of §28 gives that many distinct admissible directions at an original $X_0$ cut, contradicting the unconditional upper bound of two. This proves the uniform common-factor restriction.

The result rules out bounded-index returns of the normalized periods to this entire class of real languages, even at one growing shared block. It does not prove that such a return must occur. The matrices used to produce $Q_i$ themselves have determinant of absolute value $p^{h_i}\to\infty$, so their construction alone supplies no bounded-index return.

## 30. A finite-depth version of the two-direction bound

This also gives an elementary proof of the upper bound of two in §28. Fix $0<C\le1/2$. For an arbitrary primitive row $u$ at any cut of $X_0$ and a nonnegative integer $s$, consider
$$
 D(z)\max\{|uz|_p,p^{-s}\}\ge C\qquad(0\ne z\in\mathbb Z^2).
 \tag{74}
$$
Equivalently, for every $0\le t\le s$, the minimum real product on the nonzero columns of the kernel of $u$ modulo $p^t$ is at least $Cp^t$ (using infimum if needed). Thus (74) tests all intermediate lattices. It is preserved under every digit shift, in either direction, since their matrices are unimodular. Write
$$
 \ell=\max_\pm\nu\det(u,r^\pm),\qquad
 j(y)=\min\{v\ge0:k_{v+1}>y\}\quad(y\text{ a finite integer}).
$$
The sections $r^\pm$ are available symbolically from §17 without assuming (61). For finite $\ell$ we claim
$$
 \boxed{\ s<\ell+b_{j(\ell)}+D_1\ },                         \tag{75}
$$
where $D_1$ is any positive integer with $2K_0^2p^{-D_1}<C$ and $K_0=2/\sqrt{C/2}$. In particular $u$ must agree with one of the two sections to depth at least $s-O_{p,a,C}(1+\sqrt s)$.

### One missing descendant from a short primitive column

If the rows over any family of cuts satisfy (74), every occupied depth-$h$ ball misses at least one descendant at depth $h+D_1\le s$. Its common kernel modulo $p^h$ has a short basis as in §26. The required lower height bound on its nonzero columns follows from (74). At least one basis column $z$ is primitive at $p$ since the kernel contains a column primitive at $p$, by lifting a signed perpendicular to the row modulo $p^h$. This $z$ has $H(z)\le K_0 p^{h/2}$. Its projective annihilator lies in the parent ball and determines a missing descendant, since any row realizing it gives score at most $2K_0^2p^{-D_1}<C$ in (74). We only need $h\ge1$.

The same argument works with a weak lower bound $H(z)^2|uz|_p\ge c'$ alone. Use $K'=2/\sqrt{c'}$ for $0<c'\le1$, and any integer $D'$ with $(K')^2p^{-D'}<c'$. The number of occupied descendants at relative depth $J$ in one parent of positive depth is then at most
$$
 p^J(1-p^{-D'})^{\lfloor J/D'\rfloor}.                       \tag{76}
$$

### Consecutive choices fill every descendant off the two sections

By minimality, compactness and preservation of distances to the two sections we may move to the nested cut of §17, with the same $\ell$ and (74). Write $j=j(\ell)$. For every $v\ge j$ one has
$$
 \nu\det(u,uU_v)=\ell.
$$
Indeed in the row basis of the two eigenrows of $D$, the matrix of $U_v$ is diagonal through depth $\ell+1$ by (38), with diagonal residues $1,-1$ in some order. The two coordinates of $u$ have minimum valuation zero and maximum $\ell$, so the wedge has valuation $\ell$. By the proof of (37), $U_v^{2d}$ moves $u$ at depth $\ell+b_v+\nu(d)$ for $d\ne0$.

For $r>j$ choose all suffixes
$$
 T=\prod_{v=j}^{r-1} U_v^{2c_v},\qquad
 0\le c_v<p^{1+e_v},                                         \tag{77}
$$
in increasing order. These are genuine suffixes of $U_r$ and hence of the nested past. Each power uses strictly fewer than the $s_v$ copies at the end of $U_{v+1}$, leaving the preceding $U_v$ for the shorter suffix. If two choices first differ at $v$, the rows obtained by applying the inverse suffixes to $u$ have last agreement depth
$$
 \ell+b_v+\nu(c_v-c'_v)<\ell+b_{v+1}.
$$
Indeed after cancellation of the common right actions, all the larger-index moves fix $u$ to the depth on the right. There are exactly $p^{b_r-b_j}$ choices. They fill **all** descendants of the depth-$(\ell+b_j)$ parent through depth $\ell+b_r$. If $s\ge\ell+b_j+D_1$, take $r$ with $b_r-b_j\ge D_1$. Project to depth $\ell+b_j+D_1$ and contradict the missing descendant. This proves (75). Since $b_v\le a+2v$ and $k_v\ge v(v+1)/2$, the stated square-root error follows. Letting $s$ tend to infinity gives the unconditional at-most-two assertion of §28 without using any dimension theorem.

The argument also gives an explicit finite witness for an excluded $\ell$. One may use a preceding cut inside the selected $U_r$ with the short column above. For a cut away from the nested point, take an occurrence of a sufficiently high tile in its own orbit. At a level-$r$ boundary the two sections agree with the nested ones through $k_r$, so the same wedge computation applies once $k_r>\ell$ and the boundary ends in $U_r$. Such an occurrence is supplied by any level-$(r+2)$ tile. The resulting test is at this earlier or later actual position, or can be taken back to the original cut by the intervening unimodular transport.

If the common kernel already contains a nonzero column of height below $\sqrt{(C/2)p^h}$, that column is itself a witness. Otherwise the short-basis construction is available without any hypothesis on the other test columns.

## 31. A sharp length scale for three directions after a change of lattice

Here is a quantitative strengthening of the common-factor restriction in §29. It applies to finite paths and uses only the elementary missing-descendant bound. Let an original cut of an odd system of §17 and $u,s$ satisfy (74). Take a basis $B$ of the kernel of $u$ modulo $p^s$. Suppose the ordered real forms after the change $B/\sqrt{p^s}$ are reduced up to reciprocal scaling and row signs, as in (71). A further unimodular change for reduction can always be absorbed into $B$.

Suppose a block of $n$ successive digits of this transformed word, bounded by $A'$, admits three projective rows distinct modulo $p$ tracking the whole block, including both endpoints, with weak bound $H(z)^2|yz|_p\ge c'>0$. These tracking rows need not come from the original system. Then, with $j(s)$ from §30,
$$
 \boxed{\ n\ll_{p,a,C,c',A'} M_{j(s)},\qquad M_v=|U_v|. \ }   \tag{78}
$$
The same conclusion holds without (74) if $u$ agrees with a section through $s$, in which case the implied constant can omit $C$. In particular any such test over lengths tending to infinity needs
$$
 s\gg (\log n)^2 .
$$
Indeed $M_v\le (p^3+2p)^v$ and $j(s)=O(1+\sqrt s)$. For the conditional construction of §§26–27, $s=h_i=k_{i+1}+b_i$ has $j(s)=i+1$, and the common blocks with three tracking directions have length comparable to $M_i\asymp_p M_{i+1}$. Thus (78) has the correct length scale for that construction **if** (61) holds. It does not exclude that terminal scale.

### Matching the two real clocks

Move the initial cut of the transformed system to the start of the specified block. This replaces $B$ by its product with a unimodular matrix on the right. Shift the original cut as in §29 so that
$$
 R_0 B/\sqrt{p^s}=\operatorname{diag}(\pm1/w,w)\widehat R_0,
 \qquad 1\le w\le A+1,\quad A=p^{a+1},
$$
allowing row signs. In doing so replace $u$ by its actual transport and $B$ by the corresponding basis. The notation $R_t,P_t,\tau_t$ of (70) now refers to the original two-sided word, and hats to the transformed word. For every original time $t$ with
$$
 \log w\le\tau_t\le\log w+\widehat\tau_n
$$
let $l(t)$ be the last $l\le n$ with $\log w+\widehat\tau_l\le\tau_t$. By (70) the matrices
$$
 B(t)=P_t^{-1} B\widehat P_{l(t)}
$$
are integral bases of the kernels of $uP_t$ modulo $p^s$ and satisfy $H(B(t))\le 2(A'+1)p^{s/2}$. Indeed the two clock times differ by at most $\log(A'+1)$, and each reduced real matrix and its inverse have entries bounded by one.

These original times form an integer interval of length $\gg_{p,a} n$ for all large $n$, since $\widehat\tau_n\ge\lfloor n/2\rfloor\log2$. Inside it choose a full level-$r$ tile $U_r$ with $M_r\asymp_{p,a} n$. To do this choose $r$ largest with $M_r\le c_0 n$ for a sufficiently small fixed $c_0$. Then the interval contains a full level-$(r+2)$ tile since adjacent growth ratios are bounded. Such a tile contains $U_r$ in the specified tiling. Denote the time at its end by $t_*$.

### The matrix after passing to the kernel

Let
$$
 j_0=j(s)+D_1+2.
$$
We may assume $r>j_0$, since otherwise (78) follows at once from the bounded growth ratios. In the version with $u$ already aligned to depth $s$, take $j_0=j(s)+2$. At $t_*$ put $u_*=uP_{t_*}$. The original sections there equal the two nested eigenrows $q^\pm$ through $k_r>s$. Define
$$
 d=\min\{s,\max_\pm\nu\det(u_*,q^\pm)\},\qquad \Delta=s-d.
$$
If $\Delta>0$, (75) gives $\Delta\le b_{j(s)}+D_1$. In all cases $b_{j_0}-\Delta\ge1$.

Let $B_*$ be any basis of the kernel of $u_*$ modulo $p^s$. For every $v\ge j_0$ the matrices
$$
 p^\Delta B_*^{-1}U_v B_*
$$
are $p$-integral and have the **same nonscalar reduction** $X$ modulo $p$. To verify this, take the row basis $R$ of the two nested eigenrows, ordered so that $u_*R^{-1}=(a_0,b_0)$ has $a_0$ a unit. In this basis $U_v$ is diagonal modulo $p^{s+1}$ by (38) with diagonal entries reducing to opposite signs independent of $v$. The error after conjugation by $R B_*$ is divisible by $p$ since its determinant has valuation $s$. Write $E=\operatorname{diag}(1,0)$. Over $\mathbb Z_p$, $R B_*$ equals
$$
 \begin{pmatrix} p^s&-b_0/a_0\\0&1\end{pmatrix} Z,\qquad
 Z\in\mathrm{GL}_2(\mathbb Z_p),
$$
by the kernel condition. Conjugating $E$ by the displayed triangular basis gives first row $(1,-b_0/(a_0p^s))$ and second row zero. For $\Delta=0$ its reduction is a rank-one projector. For $\Delta>0$ multiplication by $p^\Delta$ gives nonzero nilpotent reduction. The diagonal coefficients of $U_v$ differ by a unit, giving exactly the asserted common nonscalar reduction after the fixed conjugation by $Z$.

By $U_v^2=I+\operatorname{tr}(U_v)U_v$ it follows that
$$
 B_*^{-1} U_v^2 B_*=I+p^{b_v-\Delta} X_v,\qquad
 X_v\bmod p\in\mathbb F_p^\times X.                          \tag{79}
$$
In particular $U_v^2$ preserves the kernel. For a nonzero power $c$ the corresponding leading depth in (79) is $b_v-\Delta+\nu(c)$, and its leading matrix is again a nonzero scalar multiple of $X$ modulo $p$, by (36) or its binomial proof. This applies also to negative powers by inversion.

### Too few short bases to hide the displacements

Use all the suffixes $T$ in (77) with $j=j_0$, and let $t$ be the starting time of each suffix ending at $t_*$. Then $P_t=P_{t_*}T^{-1}$. All $B(t)$ are bases of the **same** lattice by (79). They take only a bounded number $F=F(A')$ of values. In fact the change between two such bases is integral, and the entry bounds on both normalized bases and their inverses give an entry bound of $8(A'+1)^2$ on that change.

Keep the most common value of $B(t)$ and use this as $B_*$ in (79). For two selected suffixes $T,T'$ starting at $t,t'$ respectively,
$$
 \widehat P_{l(t)}^{-1}\widehat P_{l(t')}
 =B_*^{-1} P_t^{-1} P_{t'} B_*
 =B_*^{-1}T(T')^{-1}B_* .
 \tag{80}
$$
For choices first differing at $v$, the last matrix has the form
$$
 I+p^{b_v-\Delta+\nu(c_v-c'_v)} X',\qquad
 X'\bmod p\in\mathbb F_p^\times X.
$$
Indeed the later factors are the identity through depth $b_{v+1}-\Delta$, while earlier common factors conjugate by a matrix that is the identity modulo $p$. This also verifies that distinct choices in (77) have distinct starting times, by applying (79) before the selection.

At the selected times all three tracking rows have constant individual residues modulo $p$ by (80). At least one of them is off the at most two eigenlines of $X$. The images of this one row at any two selected times therefore have last agreement depth exactly $b_v-\Delta+\nu(c_v-c'_v)$. Put $J=b_r-b_{j_0}$. There are at least $p^J/F$ distinct descendants in the depth-$(b_{j_0}-\Delta)$ parent at relative depth $J$. By (76),
$$
 1/F\le (1-p^{-D'})^{\lfloor J/D'\rfloor}.
$$
This bounds $J$, and hence $r-j_0$, by a constant depending only on the displayed parameters of (78). Bounded growth ratios and $M_r\asymp n$ prove (78).

The bound applies in particular to all finite factors of a two-sided word carrying three rows separated modulo $p$ and satisfying the weak bound at all shifts. For the periodic words of §27 it applies to each cyclic factor of length at most $R_*$, since the three rows there track the path over the extra margins. This last use makes no assumption that those rows can follow the period indefinitely.

## 32. A quantitative bound for general indices

If the changing matrix $B$ has arbitrary nonzero determinant of absolute value $D_0$, drop the alignment and intermediate-lattice conditions. Suppose the transformed real word shares a block of length $n$ with a path over a bounded digit alphabet on which (66) holds for all prefixes of the block, with uniform constants $E,\sigma$. This holds for any path tracked by three rows separated modulo $p$ whose images at all phases lie in $K_C$, by the proof of (66). Write
$$
 \gamma=2+\log_p(1+2/p^2).
$$
Then
$$
 n\le D_0^\gamma
 \exp\!\big(O_{p,a,A',E,\sigma}((\log(2D_0))^{1-\sigma})\big).
 \tag{81}
$$
The proof uses (66) rather than the elementary hole argument of §31. This version includes changes whose index is prime to $p$.

As in §31 align the clocks and select $U_r$ with $M_r\asymp n$ in the original interval. This time $H(B(t))\le 2(A'+1)\sqrt{D_0}$ and the number of possible integral matrices $B(t)$ of absolute determinant $D_0$ is $O_{A'}(D_0\log(2D_0))$. Indeed put $K=2(A'+1)\sqrt{D_0}$ and write the first column as $g v$ with $v$ primitive of height $l$. There are $O(l)$ choices of $v$ and $O(1+K/l)$ choices of the second column for each sign of the determinant, since the latter solutions differ by integral multiples of $v$. Sum over $l\le K/g$ and $g\le K$.

Use (77) with $j=0$. For choices first differing at $v$, the matrix $T(T')^{-1}-I$ is divisible by $p^d$, $d=b_v+\nu(c_v-c'_v)<b_r$, and after division its reduction is a nonzero multiple of $J_0$ by (35)–(36). Thus
$$
 \nu\det\!\left(T(T')^{-1}-I\right)=2d .
$$
This identity also gives distinct starting times. If $B(t)=B(t')$, the equality (80) holds over the rationals without any unit condition on $D_0$. Determinant of the difference from identity is preserved **exactly** under conjugation. The transformed quotient has determinant one and trace congruent to $2$ modulo $p$. If it were projectively trivial modulo $p^{b_r}$, it would be the identity at that precision, since $p$ is odd and the trace selects the positive square root of one. This would contradict the displayed valuation. Consequently, within each fixed $B(t)$ class, the projective prefix residues through depth $b_r$ are distinct, with no loss for $p\mid D_0$.

Use (66) with initial depth one, summing over the finitely many matrix residues at that depth. This gives
$$
 p^{b_r-a}\ll D_0\log(2D_0)\exp(O(b_r^{1-\sigma})).
$$
In particular $b_r=O(\log(2D_0))$ by absorbing the lower-order term. Substitution back gives $b_r-a\le\log_p D_0+O((\log(2D_0))^{1-\sigma})$. Finally $M_{v+1}/M_v\le p^{2+e_v}(1+2/p^2)$ by (34). Hence $M_r\le p^{\gamma(b_r-a)}$, proving (81).

For the cyclic periods of §27, (81) bounds the smaller of the common length and $R_*$ by clipping to a tracked arc. For completeness, the whole common length is at most
$$
 D_0^{\gamma+1}\exp\!\big(O((\log(2D_0))^{1-\sigma})\big)
$$
for all sufficiently large $i$. If the length exceeds $R_*$, the period length $J_i\ll R_*$ already obeys (81) up to a fixed factor. Sample every full lap starting at the common block's first phase, using the original time $t$ just before each corresponding transformed clock time as in §27. The original times increase strictly for large $i$ because a full lap gains at least $\lfloor J_i/2\rfloor\log2$. There are again $O(D_0\log(2D_0))$ possible matrices $B(t)$ by the same count, now with normalized entry bound $2(A+1)$. Between successive occurrences of the same such matrix the original word products are conjugates by that one matrix of positive powers of one fixed cyclic phase product. They commute, so the corresponding nonempty words are powers of a common primitive word by injectivity of positive digit products and the commuting-word lemma. Concatenating across all successive occurrences of that matrix gives a power with exponent at least the number of those occurrences minus one. The uniform bounded powers of §17 bound this multiplicity independently of $D_0$. This bounds the number of laps and proves the claim.

### Finite checks of the arithmetic

[oddPeriod.py](oddPeriod.py) checks (67) and the power expansion in 1,536 cycles for $p=3,5,7$ and binary directives of length six. It also checks 774,144 normalized pairwise wedge valuations from §29, 30,720 conjugation depths from §31, and 5,472 descendants in complete local fillings from §30 at $p=3$. These are consistency tests of the finite identities. They give no evidence of a positive uniform mixed lower bound.

# The other projection by real intervals

**Research draft for independent audit.** This is the real-interval counterpart to [the forward entropy argument](../ENTROPY-AUDIT.md). It gives the missing projection for the two-sided-height version of the uniform box bound used in [ZOOM](substitutions/ZOOM.md). It uses the reduced-lattice transitions from [FRAMES5 §2](FRAMES5.md#2-exact-integral-transitions) for arbitrary $p$ and arbitrary rows. The forward entropy argument inspired §3. On real intervals an exact affine map on finite child residues is unavailable. Instead compare the **same two conditional distributions at both ends** of a word. A small nonzero relative translation would propagate positive mass across a gap.

For a prime $p$ and $\gamma>0$, consider the set of projective pairs with representatives $r\in\mathbb R^2$ of Euclidean length one and $u\in\mathbb Z_p^2$ primitive such that
$$
 H(z)|rz|\,|uz|_p\ge\gamma
 \qquad(0\ne z\in\mathbb Z^2),\qquad H(z)=\max_i|z_i|.
\tag{1}
$$
**Claim.** The projection to $u$ has upper box dimension zero. The projection to $r$ has the same property by the forward argument, so the product bound gives this for the pairs. This is the bound actually needed here, a special case of the smallness phenomenon of [Badziahin, Bugeaud, Einsiedler and Kleinbock, Theorem 4.2](https://arxiv.org/pdf/1405.5545#page=9). No proof for a broader domain of one-sided tests is intended.

Here are the three checks most important to the proof.

* The information of a block of steps about **either** endpoint, at arbitrary finite precision, is sublinear. The reason is uniform distortion for products of every length, including past products.
* Conditioning both at a large interval scale and measuring mass at a much finer scale avoids an assumption that a real interval maps exactly into another grid interval. The change in conditional mass between the two large intervals is controlled outside a set of small probability.
* A product matrix alone could encode many words if reduced bases were chosen arbitrarily at ties. A fixed generic quadratic form and projective signs give polynomial multiplicity even when the starting lattice of a block varies.

The [independent audit](substitutions/DUAL-AUDIT.md) includes the relative estimates on both projections. The parallel [sector proof](../ELEMENTARY-DIMENSION.md) gives another route via the forward entropy estimate and two real points. It covers a wider sector of tests and uses essentially the same real endpoint multiplicity argument as §4. Here §§1–4 also prove a bound on the language of reduced basis changes.

## 1. A finite alphabet of real maps

Let $\Lambda_i=\{z\in\mathbb Z^2:uz=0\bmod p^i\}$. The group $\mathbb Z^2/\Lambda_i$ is cyclic of order $p^i$. Every nonzero $z\in\Lambda_i$ has $H(z)^2\gg_\gamma p^i$ by (1). Fix once and for all the quadratic form
$$
 Q(a,b)=a^2+\tau ab+\tau^2 b^2,\qquad \tau=\sqrt[3]{2}.
$$
It is positive definite. Equality of $Q$ on two integer vectors implies that the vectors agree up to sign, by linear independence of $1,\tau,\tau^2$.

For $U_i$ use a shortest vector in $\Lambda_i$ for $Q$ followed by a shortest one independent of it, oriented so $\det U_i=p^i$. These vectors are a basis and unique up to the simultaneous change of both signs. Indeed in Euclidean coordinates for $Q$, complete the primitive shortest vector to a basis and subtract a nearest multiple from its companion. The latter has parallel component at most half the first length, so perpendicular component at least $\sqrt3/2$ times the first length. Any vector with companion coefficient of magnitude at least two is longer than this reduced companion. The lower bound above and the covolume now give
$$
 g_i=p^{-i/2}U_i,\qquad
 \|g_i\|+\|g_i^{-1}\|\le C .
$$
All signs can be read projectively. At $i=0$ the basis is fixed. The letters
$$
 V_i=U_i^{-1}U_{i+1}\quad\bmod\{\pm1\}
$$
are integral of determinant $p$ and uniformly bounded, so form a finite alphabet. Every consecutive product of length $n$, divided by $p^{n/2}$, is $g_i^{-1}g_{i+n}$ up to sign. Thus every such normalized product and its inverse are uniformly bounded.

For each path the real lines $R_i=[rg_i]$ obey
$$
 R_{i+1}=R_i V_i,\qquad H(z)|R_i z|\ge c>0\quad(z\ne0),
\tag{2}
$$
where the last expression takes a unit representative. In fact $p^{-i}uU_i$ is integral, so applying (1) on $U_i z$ gives $C H(z)|rg_i z|\ge\gamma$. All constants are uniform in the pair and the starting point. The action of every word product on the projective circle and its inverse has uniformly bounded first and second derivatives in angular coordinates. This follows from compactness in $\mathrm{PSL}_2(\mathbb R)$.

The lines satisfying (2) are uniformly porous. In a slope chart with bounded slope $x$ they satisfy $|qx-a|\ge c'/q$ for every nearby rational $a/q$ with $q>0$. For every large integer $T$, pigeonholing gives $1\le q\le T$ with $|qx-a|\le 1/T$. Hence $q\ge c'T$ and $|x-a/q|\le1/(c'T^2)$. An interval of radius $c''/T^2$ about $a/q$ contains no permissible slope. Taking $T$ a sufficiently large constant times the inverse square root of the interval length gives a fixed relative hole in any sufficiently small interval whose middle half contains a permissible point. Otherwise the middle half itself is a hole. Finitely many bounded charts suffice, with uniform metric comparisons on the projective circle.

A prefix of length $n$ determines $\Lambda_n$ via $U_0$ and the product. This determines $[u]\bmod p^n$ since two primitive rows with the same kernel over $\mathbb Z/p^n\mathbb Z$ differ by a unit. Thus it suffices to prove subexponential growth of the number of words of length $n$, allowing all starting positions in these paths.

## 2. Stationary reduction and information at both ends

Take the closure of the shifted paths of letters and lines. It is compact, with shift into itself, and (2) continues to hold. No new finite letter blocks appear. Write $N(n)$ for the number of length-$n$ words. There is a stationary law on this closure with letter entropy rate
$$
 h=\lim_{n\to\infty}\frac{\log N(n)}n .
$$
For completeness use a measure uniform on one representative path per $n$-word, average its first $n$ shifts, and pass to a weak limit on the compact metric path space. The averages are asymptotically invariant. At fixed block length $l$, splitting the original $n$ letters into $l$-blocks at each of the $l$ offsets and bounding the two ends by $2l\log|\mathcal A|$ gives
$$
 l\log N(n)\le\sum_{j=0}^{n-1}H_{\rm ent}(V_j,\ldots,V_{j+l-1})+2l^2\log|\mathcal A|.
$$
Concavity gives entropy at least $lh$ for each $l$ in the limiting process. Subadditivity gives the reverse rate bound. Below $H$ on random variables denotes Shannon entropy and $I$ mutual information.

Under this law put $W=V_0\cdots V_{n-1}$ as a word, $X=R_0$, $Y=R_n=f_W(X)$ and $\mu=\mathcal L(X)=\mathcal L(Y)$. Identify the projective circle with $\mathbb R/\mathbb Z$ by angle divided by $\pi$. Use a translated nested dyadic grid, with cells of length $2^{-k}$ and the same origin at every level. Subscripts $k$ mean cell indices.

For every $k$ and every grid origin we have
$$
 I(W;X_k),\ I(W;Y_k)\le H(W)-nh+C_0=o(n).
\tag{3}
$$
To see the first assertion, split $mn$ letters into $m$ blocks and first provide the initial cell at cost at most $k\log2$. Given this cell and the preceding blocks, the cell at the next block entrance has at most $B$ possibilities, by the uniform Lipschitz bound on the **entire** preceding product. Hence
$$
 mn h\le k\log2+m(\log B+H(W\mid X_k)).
$$
Let $m\to\infty$ with $k,n$ fixed. For the second assertion start with the last cell and use inverse products and blocks in reverse order. The additive constant is independent of $n,k$. In particular this argument does not require independence of the two endpoint lines.

## 3. The interval argument

We prove, for any $N=O(n)$ tending to infinity, that
$$
 H(Y_N\mid X_N)=o(n).
\tag{4}
$$
The needed constants may be extremely poor. Only a fixed finite set of scales around each tested scale will be used.

Let $K\ge2$ be a common Lipschitz bound for every $f_w$ and $f_w^{-1}$. A cell of any one scale maps into at most $B=\lceil K\rceil+2$ cells of that scale in either direction. For a word $w$ of positive probability, let $\mu_w,\nu_w$ be the laws of $X,Y$ given $W=w$. We have the exact pushforward relation $\nu_w=(f_w)_*\mu_w$. Let $\sigma>0$ be the relative hole size in §1 for the support of $\mu$.

Fix a small probability budget $\epsilon>0$. At level $k$ write $\rho=2^{-k}$. Use a large parent scale $2^s\rho$ and a fine scale $h_0=2^{-t}\rho$ with fixed positive integers $s,t$. We will consider $k$ above a fixed minimum and $k\le N-t$. The parameters can be chosen in the following order.

1. Take $0<\tau_0<1/10$ small enough that $4\tau_0<\epsilon$. Use a fixed $L_0>100K/\sigma$. Take $s$ large enough that the two margins of width $10K^2L_0\rho$ at the edges of a parent have total relative size below $\epsilon$.
2. Take $t$ large enough that $(K^2+2K+2)h_0\le\tau_0\rho/(10K)$. Partition the compact family of normalized products into finitely many pieces $\mathcal B$ so that two maps $f,f'$ in the same piece satisfy
$$
 \|(f'^{-1}f)'-1\|_\infty\le \tau_0/(4KL_0).
$$
Here the prime outside parentheses is the angular derivative. This is possible by continuity and compactness. Use $b(W)$ for the piece label. Take the minimum $k$ large enough that all the intervals below are in small circle charts and the hole bound applies.
3. Choose $\kappa>0$ with $2B\kappa<\epsilon$, and $\beta>0$ with $2^{s+t}\beta<\epsilon$. Finally choose a fixed sufficiently small $\delta>0$ as specified below.

For a sample $(x,y,w)$ let $P,J$ be the parents of $x,y$, and $I$ the fine cell of $x$. Call the sample good if all of the following hold.

* Both points are at least $10K^2L_0\rho$ from their parent boundaries and $y$ is at least $\tau_0\rho$ from a boundary at level $k+1$.
* The ratios $\mu_w(P)/\nu_w(J)$ and $\nu_w(J)/\mu_w(P)$ are at least $\kappa$. Also $\mu(I)/\mu(P)\ge\beta$.
* On the fine cells inside $P$, the distributions $\mu_w(\cdot\mid P)$ and $\mu(\cdot\mid P)$ differ in total variation by at most $\delta$. On the fine cells inside $J$, the same holds for $\nu_w(\cdot\mid J)$ and $\mu(\cdot\mid J)$.

We ignore null events throughout, including samples outside the support. Averaging the grid origin uniformly over the circle costs at most $3\epsilon$ for the first bullet. For the first ratio in the second bullet, at fixed $w,J$ there are at most $B$ possible $P$. Those with $\mu_w(P)<\kappa\nu_w(J)$ have combined joint mass at most $B\kappa\nu_w(J)$. Use the inverse comparison for the second ratio. There are only $2^{s+t}$ fine cells per parent. Hence the second bullet fails with probability at most $2\epsilon$.

For the last bullet the mean conditional relative entropy for the input is
$$
 I(W;X_{k+t}\mid X_{k-s})
   = I(W;X_{k+t})-I(W;X_{k-s}).
$$
Summing over $k$ gives at most $(s+t)\sup_j I(W;X_j)=o(n)$ by (3). This uses the nested grid and nonnegativity of each one-step information increment. The same statement holds for $Y$. At fixed $\delta$ a total variation discrepancy above $\delta$ costs a positive amount of relative entropy, by the finite-alphabet entropy inequality or compactness. Thus the sum of the probabilities of failure of the last bullet is $o(n)$ uniformly in the grid origin.

### Why a good sample determines the next cell

For good samples the data
$$
 (X_N,Y_k,b(W))
\tag{5}
$$
determine $Y_{k+1}$. Suppose instead two such samples $(x,y,w)$ and $(\tilde x,\tilde y,\tilde w)$ have different children. Their parents $P,J$ coincide. We have $|x-\tilde x|\le h_0$ and $2\tau_0\rho\le|y-\tilde y|\le\rho$. Thus for $T=f_{\tilde w}^{-1}f_w$ the displacement at $x$ has magnitude between $\tau_0\rho/K$ and $2K\rho$. By the derivative bound this displacement has a fixed sign and magnitude between $3\tau_0\rho/(4K)$ and $3K\rho$ throughout distance $L_0\rho$ of $x$, in a local lift to the line.

We can follow this displacement by points in $\operatorname{supp}\mu$ up to distance $L_0\rho/2$ from $x$. Here are the mass details. Start at $x_0=x$ with fine cell $I_0$ of conditional $\mu$-mass $a_0\ge\beta$ inside $P$. At $x_i$ with cell $I_i$ of conditional mass $a_i$ the distribution given $w,P$ assigns the cell at least $a_i-\delta$. Its image meets at most $B$ fine cells, all in $J$ by the margin at $y$. One of these, $J_i$, has conditional $\mu$-mass inside $J$ at least
$$
 b_i\ge (\kappa/B)(a_i-\delta)-\delta.
$$
Indeed its $\nu_w$-mass is at least $(a_i-\delta)\mu_w(P)/B$ before normalization. Now the distribution given $\tilde w,J$ gives $J_i$ conditional mass at least $b_i-\delta$. Pull it back under $f_{\tilde w}$, using the margin at $\tilde x$ and the distance of $J_i$ from $\tilde y$. Every resulting cell is inside $P$, and at most $B$ are needed. One such cell $I_{i+1}$ has
$$
 a_{i+1}\ge(\kappa/B)(b_i-\delta)-\delta .
$$
Use a support point $x_{i+1}$ there. In particular $|x_{i+1}-T(x_i)|\le(K^2+K+1)h_0$, by the two Lipschitz bounds and the three cell diameters. All containment statements hold until we reach distance $L_0\rho/2$, since $f_w(x_i)$ is within $KL_0\rho$ of $y$ and $|\tilde y-y|\le\rho$.

It suffices to take at most $\lceil 2KL_0/\tau_0\rceil+2$ steps. Choose $\delta$ so small that the two displayed lower recursions begun at $\beta$ stay positive for that fixed number of steps, including the intermediate subtractions of $\delta$. This is possible by continuity at zero. Each step now moves in the same direction by between $\tau_0\rho/(2K)$ and $4K\rho$. The resulting segment between support points has length at least $L_0\rho/2$ and contains a gap of length at least $\sigma L_0\rho/2>4K\rho$. Such a chain cannot cross the gap. This proves the determination claim (5).

### Summation

Choose an origin with the sum of bad probabilities $p_k$ at most $5\epsilon N+o(n)$ over the tested levels. For good samples the next binary choice is determined. Its conditional entropy given (5) is at most $h_2(p_k)+p_k\log2$, where $h_2$ denotes binary entropy. Reveal $b(W)$ once and use the chain rule on $Y_N$, bounding the finitely many omitted levels trivially. By concavity and then letting $\epsilon\downarrow0$ this gives (4). Changing grid origin costs at most two additional binary choices for the comparison of conditional entropies, since an interval meets at most two in the other grid at the same scale. Equivalently one may use the chosen origin throughout the remaining fixed-$n$ estimate.

## 4. How many words can have two fixed endpoint cells?

Take $N=\lceil 6n\log_2 p\rceil$. Fix $X_N,Y_N$. We count all possible $W$ of length $n$ in this event.

### Products

Let $M_w=p^{-n/2}A_w$ be the normalized products, with either choice of integral sign for $A_w$. Fix one product $M_0$ and one unit input row $r$ for it. Every $B_w=M_w M_0^{-1}$ is uniformly bounded with inverse, has determinant one, and has entries in $p^{-n}\mathbb Z$. We have
$$
 rB_w=\lambda_w r+O(2^{-N})
$$
with bounded real $\lambda_w$ by the common endpoints and uniform Lipschitz bound. Thus the integer matrix $p^{2n}(B_vB_w-B_wB_v)$ has entries $O(p^{2n})$ and each column has real value under $r$ at most $O(p^{2n}2^{-N})$. By (2) this matrix vanishes for all large $n$. The $B_w$ commute.

There is no nonscalar $B_w$ with trace $2e$ for $e=\pm1$. Otherwise $D=B_w-eI$ has $D^2=0$. The approximate eigenvector identity gives $|\lambda_w-e|^2\ll2^{-N}$ and hence $\|rD\|\ll2^{-N/2}$. Applying (2) to the columns of $p^n D$ again forces them to vanish.

If all $B_w$ are scalar the product count is trivial. Otherwise diagonalize a fixed nonscalar member over an algebraic closure. All members are diagonal in this basis and a specified trace allows at most two determinant-one matrices. To bound their number, partition the family into at most $2n+1$ classes in which **quotients have $p$-integral trace**. If all members have $p$-integral trace, their eigenvalues are $p$-adic units by the characteristic polynomials and determinant one, so one class suffices. Otherwise some member has trace $t$ with $|t|_p>1$. Its two eigenvalues are distinct and in $\mathbb Q_p$, since $z\mapsto t-z^{-1}$ contracts the ball $|z-t|_p\le1$. All members are therefore diagonal in one $\mathbb Q_p$ basis. Classify by the valuation on the first eigenline. The entry bounds for $B_w$ and its inverse put this integer between $-n$ and $n$.

Within one class take quotients by its fixed representative. Their traces lie in $\mathbb Z[1/p]\cap\mathbb Z_p=\mathbb Z$ and are bounded over $\mathbb R$. There are $O(1)$ choices. The same diagonal basis applies to these quotients. This proves an $O(n)$ bound for distinct products.

### Words per product

Fix the integral product $A=A_w$ modulo sign. Any prefix product $A_i$ of this block determines the sublattice $A_i\mathbb Z^2$ of index $p^i$ containing $A\mathbb Z^2$. The quotient $\mathbb Z^2/A\mathbb Z^2$ is cyclic: for an actual starting position $j$ it is isomorphic to $\Lambda_j/\Lambda_{j+n}$, a subgroup of a cyclic quotient. Thus **all intermediate sublattices are uniquely determined by $A$**.

For each $i$, their nonzero vectors have length $\gg p^{i/2}$ since $(p^{-i/2}A_i)^{-1}$ is uniformly bounded. Their candidate columns have length $\ll p^{i/2}$ by the direct bound. By packing there are only $O(1)$ candidates up to sign at each $i$. The actual columns are the shortest and the shortest independent vectors of this sublattice for the positive definite form
$$
 z\longmapsto Q(g_j z).
$$
The **same form** works at all $i$ in the block. At actual starts distinct candidates up to sign never tie, since $g_j$ is a scalar times an integral invertible matrix and $Q$ is generic on integer vectors. Comparing each pair of candidates at each level gives a total of $O(n)$ linear inequalities on the coefficients of a real binary quadratic form. Normalize its trace to one. The resulting lines cut a plane into $O(n^2)$ regions, by adding one line at a time. In each region the ordered pair of columns at every level is determined up to simultaneous sign, since the actual minima are among the candidates. Thus so are all projective letters $A_i^{-1}A_{i+1}$. This proves $O(n^2)$ words per product.

Together these bounds give $H(W\mid X_N,Y_N)=O(\log n)$. From (3) and (4) we conclude
$$
 nh\le H(W)
 \le I(W;X_N)+H(Y_N\mid X_N)+H(W\mid X_N,Y_N)
 =o(n).
$$
This proves the claim for the $p$-adic projection by §1.

## 5. The scope of the conclusion

For the real projection of (1) use signed coordinate permutations to write the real row projectively as $(-x,1)$ with $0\le x\le1$. Then $x$ has uniformly bounded partial quotients by (1) with the $p$-adic norm omitted. Its convergent products $P_i$ in [ZOOM](substitutions/ZOOM.md) have $H(P_i z)\ll q_i H(z)$ and $|rP_i z|\ll H(z)/q_i$. Hence $H(z)^2|uP_i z|_p\gg\gamma$ at every step. Apply [the forward entropy argument](../ENTROPY-AUDIT.md) to the closure of all such paths, using the stationary reduction of §2. Distinct words give distinct products at fixed length by the regular continued fraction algorithm. The number of length-$n$ prefixes grows subexponentially. Since a length-$n$ cylinder has diameter exponentially small uniformly in $n$ by the Fibonacci lower bound on denominators, the real projection has upper box dimension zero as claimed.

Only §1 through §4 are needed for the $p$-adic projection. In particular the proof of that projection has no dependence on the forward entropy argument, on any substitution assumption, or on the original Lai–Sprang digit word. One may then use the lattice rescaling in [ZOOM](substitutions/ZOOM.md#uniformity-after-rescaling) directly on its inequality (3), retaining the full all-integer-column test (1) here. This gives the uniform local version for the $p$-adic projection. It does not by itself prove that any of the exceptional sets are empty.

# Three directions above one real continued fraction

A conditional bridge for the original Lai–Sprang real number $x$ in [WITNESS5](WITNESS5.md), and a separate test for substitution **limit** words. This is a research draft. The conclusions below use the uniform box-dimension theorem of [Badziahin, Bugeaud, Einsiedler and Kleinbock, Theorem 4.2](https://arxiv.org/pdf/1405.5545#page=9) and the arguments in [the rescaling lemma](substitutions/ZOOM.md), [the return lemma](substitutions/RETURNS.md) and [the binary return reduction](substitutions/JACOBIAN.md#2-passing-between-binary-letters-and-returns). No assumption about a morphism for the continued fraction of $x$ is established here.

## 1. An exact two-sided formula

Extend $a$ to negative indices by the same odd-part rule. Assign the hole at 0 any one of $A=0,2,3$. Every finite interval in this two-sided word occurs arbitrarily far out in the original word. Shift by $2^k v$ with $v=3,1,5$ respectively and $k$ large enough to preserve all other odd-part residues. Conversely any given finite positive-index block can be placed arbitrarily far to the left of 0 by translating by a sufficiently large negative multiple of its return period. The period of a block divides eight times the largest 2-part of the indices in the block.

Use $b_0=A$, $b_i=a(i)$ otherwise. Put
$$
 \alpha_A=\sum_{j\ge0} b_{-j}5^j\in\mathbb Z_5.
$$
For each of the three choices one has the exact identity
$$
 \boxed{\quad L_5(x)=
 \inf_{\substack{d\in\mathbb Z_{>0}\\ c\in\mathbb Z}}d\,|dx-c|\,|c+\alpha_A d|_5 .\quad}
\tag{1}
$$
To prove it, by recurrence and continuity the liminf on the left equals the infimum of $d\|dX\|$ over the tails starting $t\ge0$ places before the hole and $d$ prime to 5. Here a tail has the form
$$
 X=(P_t+x)/5^t,\qquad
 P_t=\sum_{0\le j<t}b_{-j}5^j.
$$
In one direction approximate a fixed such tail by shifts tending to infinity. In the other direction approximate each original shift by one of these earlier tails, allowing the approximation accuracy to depend on its multiplier. Allowing all positive $d$ does not lower this infimum, since one can move the power of 5 into a forward shift in the full orbit closure, which has the same infimum by continuity. For any center $e$ set $c=5^t e-dP_t$. This gives $5^t\mid c+\alpha_A d$ and a product $d|dx-c|/5^t$. Conversely every such congruence gives this center, and one takes the largest possible $t$ or lets $t$ increase without bound for exact equality in $\mathbb Z_5$. This proves (1).

There is a useful common source for the two numbers. Put
$$
 H(T)=\frac{T^3(2T^4+3)}{T^8-1}.
$$
The same rational summands $\sum_{j\ge0}H(5^{2^j})$ converge to $x$ in the reals and to $A-\alpha_A$ in $\mathbb Q_5$. At infinity expand in negative powers and at 0 expand in positive powers. At 0 the first terms are $-3T^3-2T^7$, the two reflected nonzero odd classes. One cannot identify the sums across the two completions.

## 2. A consequence for every limit of the continued fraction

Suppose $L_5(x)=\eta>0$. The real continued fraction has bounded digits, say by $B$, since the ordinary products are bounded below. Write
$$
 P_n=H(a_1)\cdots H(a_n)=
 \begin{pmatrix}q_n&q_{n-1}\\p_n&p_{n-1}\end{pmatrix},
 \qquad H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},
$$
where $a_i$ here are partial quotients of $x$, not the base-5 letters. Write $u_A=(\alpha_A,1)$. For every $z\ne0$ in $\mathbb Z^2$, $H(z)=\max(|z_1|,|z_2|)$, and $n\ge0$,
$$
 H(z)^2|u_A P_n z|_5\ \ge\ \eta/4 .
\tag{2}
$$
In fact $(d,c)^t=P_n z$ has $|d|\le2q_n H(z)$ and $|dx-c|\le 2H(z)/q_n$. Apply (1), changing signs if necessary. When $d=0$, $c\ne0$, and $|c|=|dx-c|\le2H(z)$ implies $|c|_5\ge1/(2H(z))$. The initial cut also satisfies these bounds.

The three rows are pairwise distinct even modulo 5, and $P_n$ is an isometry there. Every subsequential limit of continued-fraction tails therefore has **three separated admissible rows over the very same real word**. Take a joint limit of the rows, then shift any fixed number of steps. In particular the projective prefix products of any such word must have upper box dimension zero by [the three-line argument](substitutions/ZOOM.md). At 5 it is an isometry onto the image for this triple. Three unit-separated points determine a projectivity modulo every $5^j$, as is immediate by placing two at the coordinate axes and the third at $(1,1)$.

One can test (1) just with the convergents of $x$ as a sufficient condition. If the valuations $v_5(p_n+\alpha_A q_n)$ are unbounded for just one choice of $A$, then $L_5(x)=0$. This sufficient condition uses the actual predecessors in (1). Statement (2) is used here only as a necessary condition for a counterexample.

## 3. An exclusion that tolerates singular letter-count matrices

**Claim.** Let $\sigma$ be a primitive binary substitution with a one-sided fixed point, coded by nonempty blocks of continued-fraction digits. Let $M$ be its two-by-two incidence matrix, with rows giving the counts in each substituted word. Suppose some power of $M$ is zero modulo 6. If the real continued fraction of the Lai–Sprang $x$ shares arbitrarily long factors with the coded word, then $L_5(x)=0$.

For example this includes arbitrary primitive binary substitutions of constant length a multiple of 6 with equal letter counts **between the two images**, with any order of the letters. Their incidence matrix has rank one. It also includes nonsingular count matrices. The result concerns three admissible rows. In the one-row problem an infinite group may act on a singleton by fixing it, and the deduction below would have a gap.

If the coded word is eventually periodic, unbounded powers suffice by [the finite power argument](substitutions/POWERS.md). Otherwise its uniform recurrence gives a limit equal to the coded fixed point. To see this, find each prefix with arbitrarily long left and right margins in long common blocks. Uniform recurrence follows by putting that prefix inside a fixed high image of the initial letter and using primitivity. Suppose $\eta>0$. Work with the resulting three rows and the same sequence of prefix products $P_j$.

### Why the limiting group must be trivial

Use the substitution on return words to the initial symbol, as in [the return lemma](substitutions/RETURNS.md). Work in the projective group over $\mathbb Z_5$. The limiting return group $R$ sits in the closure of the projective prefix products. This group is finite. Indeed any element in the identity congruence subgroup modulo $5^2$ distinct from the identity moves one of the three points. If its displacement depth there is $e$, its $j$th power moves the point by depth $e+v_5(j)$ by the binomial calculation in the return lemma. Its powers would give $5^k$ classes at depth $e+k$, impossible by (2) and the zero-box estimate. The kernel at this fixed finite modulus is therefore trivial.

By [the binary reduction](substitutions/JACOBIAN.md#2-passing-between-binary-letters-and-returns), every limit pair of the original letter matrices $X_n=P(\sigma^n(a))$, $Y_n=P(\sigma^n(b))$, with the coding understood, lies in and generates $R$. This is true also of its image by any fixed number of further substitution steps. A quotient of $R$ of order 2 or 3 is impossible. The pair of images in that quotient generates it, whereas multiplication by a power of $M$ would make both zero.

Here are elementary details specific to 5. The kernel of reduction modulo 5 is torsion-free in the projective group. Indeed for a nonscalar representative $I+5^l B$ with $l\ge1$ maximal up to units, $B$ is nonscalar modulo 5. Raising to a unit exponent preserves that depth and raising to the fifth power increases it exactly by one. Reduction therefore embeds $R$ in $\mathrm{PGL}_2(\mathbb F_5)$. Its determinants are squares modulo 5 because $-1$ is a square. The subgroup of square determinants has order $5(5^2-1)/2=60$. No element of projective order 5 exists over $\mathbb Q_5$. A nonscalar Jordan block has infinite projective order, and a primitive fifth root of unity as eigenvalue ratio would need degree 4 by Eisenstein after translating the cyclotomic polynomial. The eigenvalues lie in a field of degree at most two. Thus $|R|$ divides 12 by Cauchy's theorem. Any nontrivial group of such order has a quotient of order 2 or 3. For order 12, either the order-three Sylow subgroup is normal, or the four such subgroups use eight nonidentity elements, leaving a unique normal Sylow subgroup of order four. The smaller orders follow immediately from the Sylow theorems or commutativity. This proves $R=1$. In particular $(X_n,Y_n)\to(1,1)$ projectively.

### Why approach to the identity cannot be too fast

Let $h_n$ be the minimum depth of projective agreement with identity of the two matrices. It tends to infinity, is nondecreasing, and is finite since positive continued-fraction words are nonscalar. We claim $h_{n+1}\le h_n+O(1)$.

Near identity use coordinates given by the two off-diagonal entries and the difference of the diagonal entries after dividing by the upper left entry. Multiplication has linearization addition. Thus the substitution map $F$ on the six coordinates has derivative $D=M\otimes I_3$ at zero. For $M$ nonsingular, $D$ is bounded below in the 5-adic maximum norm, and the quadratic remainder is smaller, as required.

For singular $M$ the eigenvalues are 0 and a nonzero integer $\lambda$ by primitivity. Write $V=\ker D$ and $W=\operatorname{im}D$, complementary over $\mathbb Q_5$. The restriction of $D$ to $W$ is invertible. Choose an integral generator $(v_1,v_2)^t$ of the rational kernel of $M$. For **every** matrix $A$ near identity,
$$
 F(A^{v_1},A^{v_2})=(1,1).
$$
Negative exponents are permitted in the coordinates. The derivatives of these commuting pairs span exactly $V$. They give a local graph $K(z)=z+O(\|z\|^2)$ over $z\in V$, with projection onto $V$ exactly $z$. Indeed the projected derivative from the three coordinates of $A$ is invertible. One can solve for those coordinates by subtracting the quadratic remainder and applying the inverse linear part, a contraction on a sufficiently small closed ball.

Now write any sufficiently small coordinate vector $x_0$ as $K(z)+w$, $w\in W$. Subtract the exact zero $F(K(z))$ to obtain, in coordinates,
$$
 F(x_0)=D w+O\big((\|K(z)\|+\|w\|)\|w\|\big).
$$
Every nonzero output sufficiently close along this orbit has a $W$ component comparable to its norm. In fact the leading vector $Dw$ is in $W$ with norm at least a fixed multiple of $\|w\|$, and the other terms are relatively small. Consequently $\|D F(x_0)\|\gg\|F(x_0)\|$, where $D$ denotes the linear map at zero. Applying $F$ once more gives $\|F(F(x_0))\|\gg\|F(x_0)\|$. The actual orbit never hits zero. This proves the bounded-jump assertion even at a singular derivative.

### The contradiction

For the return alphabet let $k_n$ denote the minimum projective identity depth of its level-$n$ transfers. As in the binary reduction, $h_n\le k_n\le h_{n+l}$ for a fixed $l$, so the $k_n$ tend to infinity with bounded jumps. At each level one of the return letters realizes $k_n$. Two prefixes ending just before and just after an occurrence of that letter, within a fixed bounded number of return letters, have products equal to identity at depth $k_n$ and different at $k_n+1$. Such a bound exists since the induced word is fixed and there are finitely many return types.

Choose levels with strictly increasing depths and separated sufficiently for these prefix choices to concatenate in descending order, as in [the branching argument](substitutions/RETURNS.md#4-what-growth-is-necessary). Each sufficiently high return image starts with the required finite prefix of lower-level return letters, including its following letter. The first $j$ chosen levels need only reach depth $O(j)$, by bounded jumps. Their $2^j$ legal combinations are distinct modulo $5^{k_{n_j}+1}$ by looking at the smallest differing level and cancelling the common suffix. This contradicts zero upper box dimension for the prefix matrices. It proves the claim.

## 4. A test for a single direction when the incidence matrix has rank one

This part concerns an arbitrary prime $p$ and the **one-row** continued-fraction problem. Adopt the notation of [the binary return argument](substitutions/JACOBIAN.md). Assume $\sigma$ primitive, its coded fixed point not eventually periodic, and the incidence matrix singular. Suppose the finite limiting orbit $E$ consists of one line. We show that **every limiting derivative character on that line has finite order**. This leaves a genuine exception for unipotent limits.

Write the two substituted words as $A,B$ and
$$
 M=\binom{a}{b}(c,d),\quad a,b,c,d>0,\quad \gcd(a,b)=1,\quad \lambda=ac+bd .
$$
Rank one and primitivity give positive entries and $\lambda>1$. If the derivative multipliers on the common fixed line of a limiting pair are $x,y$, then those at the next pair are $(z^a,z^b)$ with $z=x^c y^d$. These are $p$-adic units. From then on $z$ is replaced at each step by $z^\lambda$. Every limit has predecessors to arbitrary finite depth, by compactness along the actual sequence. Thus if $p\mid\lambda$, only torsion is possible. Indeed powering by $\lambda^k$ brings all units uniformly close to the finite roots of unity, by the binomial formula on principal units. Otherwise assume for contradiction a limiting pair with multipliers $(z^a,z^b)$ for a nontorsion unit $z$.

Give the two letters weights $a,b$. For a word $W$, define a two-entry row $F_W(T)$ by putting in column $j$ the sum of $T^{\mathrm{weight}(S)}$ over suffixes $S$ after each occurrence of letter $j$. The twisted derivative matrix in [the local test](substitutions/JACOBIAN.md#1-matrices-acting-on-small-balls) has rows $F_A(z),F_B(z)$. Its determinant polynomial $D(T)$ is nonzero. Indeed
$$
 F_W(T)(T^a-1,T^b-1)^t=T^{\mathrm{weight}(W)}-1 .
$$
If the rows were dependent over $\mathbb Q(T)$, then $F_{A^b}$ and $F_{B^a}$ would be dependent as well. They have the same nonzero pairing because the two words have the same weight. Thus they would be equal. Positive weights let us read off the successive letters from the smallest exponent upward, from right to left. This would imply $A^b=B^a$, so both images are powers of a common word and the fixed point is periodic.

We give the valuation detail since merely avoiding exact roots would be insufficient. After skipping a finite initial part, the finite-order component of $z$ is periodic under powering by $\lambda$. Choose $q$ preserving it with $\lambda^q\equiv1\bmod p^2$. For every $i\in\{0,\ldots,q-1\}$ the values
$$
 z^{\lambda^{qj+i}},\quad j\ge0
$$
run densely through a ball of units with uniform residue frequencies. Indeed the valuation of the difference at distinct indices $j,j'$ is a fixed constant plus $v_p(j-j')$. To verify this, write the difference as a unit times $z^{\lambda^{q\min(j,j')+i}(\lambda^{q|j-j'|}-1)}-1$, remove the finite-order component and apply the ordinary binomial valuation formula twice. At 2 take the principal part in $1+4\mathbb Z_2$. At odd primes one can equally raise $z$ first to the prime-to-$p$ order of its residue. Distinct classes at every depth fill the indicated ball.

Consequently the forward orbit closure carries an invariant probability measure, the average of the uniform measures on these $q$ balls. The mean of $v_p(D)$ is finite. Each root in a ball contributes a finite mean by the geometric tail for its distance, and after removing those factors the remaining polynomial is bounded away from zero on that compact ball. It follows by averaging that for every $h$ there is a starting parameter in this orbit closure for which the first $h$ valuations have sum at most $C h$ for a fixed $C$. All $h$ values are finite. The parameter occurs at a limiting pair, by taking a subsequence of limiting pairs and using continuity. Hence these same finite determinant valuations occur on arbitrarily late stretches of $h$ actual steps, with the derivatives evaluated at the chosen line in the local charts.

Let $\epsilon_j$ be the minimum depth of agreement on the line for the two original letters. The linear estimate with the adjugate matrix in [the local test](substitutions/JACOBIAN.md) gives
$$
 \epsilon_{j+1}\le \epsilon_j+v_p(\det T_j)
$$
when $\epsilon_j>v_p(\det T_j)$. Here $T_j$ denotes the actual two-by-two linear part. The quadratic error is strictly smaller than the lower bound on the linear term. Start far enough out that the displayed condition holds throughout the chosen finite stretch. We obtain arbitrarily long stretches with $\epsilon_{j+h}-\epsilon_j\le Ch$. The return depths $\delta_j$ satisfy $\epsilon_j\le\delta_j\le\epsilon_{j+l}$ for a fixed $l$. They therefore have stretches of length $h-l$ and growth at most $Ch$, contradicting the [uniform superlinear growth for a stationary substitution](substitutions/RETURNS.md#4-what-growth-is-necessary).

The test does not assume that a nonzero polynomial stays a unit. Its conclusion is a restriction on the derivatives in the one-row case. In particular, an infinite triangular group whose diagonal ratios are all torsion has not been excluded by this step.

# Integer codings on the stable trace curve

Research draft supporting [RUNS, (2)](RUNS.md#1-results). Fix unequal positive $u,v$, $m=u+v$ and a prime $p\nmid m$. All words here are codings in continued-fraction digits. The two traceless squares $z,j$ are the integer coordinates of [RUNS, (4)](RUNS.md#2-words-and-limits). Write $T=t^2=4+z+j$, and write $G_k(T)=F_k(t)^2\in\mathbb Z[T]$. Thus $G_k$ is monic of degree $|k|-1$ for $k\ne0$ and $G_k(4)=k^2$. We study the polynomial map of degree $m$
$$
 {\cal F}(z,j)=(P(z,j),Q(z,j))
  =\big(G_m(T)z+G_{u-v}(T)j,\ -G_u(T)G_v(T)zj\big).               \tag{1}
$$

**Claim.** Among points arising from noncommuting positive coding blocks and belonging to $(p\mathbb Z_p)^2$, at most $O_{u,v,p}((1+\log H)^4)$ distinct pairs of ordinary integers $(z,j)$ of absolute value at most $H$ tend to zero under (1). The bound counts pairs at any starting level after the first substitution, without a bound on the coding lengths. Section 5 transfers the count back to fixed lengths and individual digits.

The proof uses the archimedean growth of the *same* trace orbit. If the analytic curve below were algebraic and contained any such point, its induced self-map would be totally ramified at two points at infinity and also ramified at the origin. This is impossible. In the transcendental case an elementary determinant argument bounds the number of integral points. No assertion is made that the necessary curve has any noncommuting examples on it.

## 1. The necessary curve

Write $P=m^2z+(u-v)^2j+R$ where $R,Q$ have order at least two at the origin. There is a unique formal solution $\phi(j)=\sum_{k\ge1} c_k j^k$ to
$$
 m^2\phi(j)=\phi\big(Q(\phi(j),j)\big)-(u-v)^2j-R(\phi(j),j).       \tag{2}
$$
The coefficient of order $k$ on the right depends only on earlier ones. In particular $c_1=-(u-v)^2/m^2\ne0$. All coefficients are in $\mathbb Z[1/m]\subset\mathbb Z_p$. For $z,j\in p\mathbb Z_p$,
$$
 |P(z,j)-\phi(Q(z,j))|_p=|z-\phi(j)|_p.                            \tag{3}
$$
Subtract (2) evaluated at the same $j$. The linear term has unit coefficient and every correction to the difference has at least one more factor of $p$. Thus convergence to the origin requires $z=\phi(j)$, and this suffices since $Q$ then at least doubles the valuation of $j$. On the curve the map on the parameter has order exactly two, with leading coefficient $-u^2v^2 c_1\ne0$.

Convergence from level one requires a visit to $(0,0)\bmod p$ within $p^2$ steps by determinism on $p^2$ states. From that visit onward the points stay in $(p\mathbb Z_p)^2$. For a test at depth $k$, after $\lceil\log_2 k\rceil$ more steps the second coordinate vanishes modulo $p^k$ if one started on the curve. In fact checking that **both** coordinates vanish by then is equivalent by (3) to agreement with the graph modulo $p^k$. For the reverse direction, two starting pairs equal modulo $p^k$ have identical forward residues. The finite test needs no series coefficients.

Here are height estimates for later use. For $n\ge1$,
$$
              m^{6n-4}c_n\in\mathbb Z,\qquad |c_n|_\infty\le C^n.    \tag{4}
$$
For the first, use induction. Each factor $\phi$ or $j$ contributing order $l$ costs at most $6l-4$ in the denominator exponent. A monomial of $R$ thus costs at most $6n-8$. For $c_i Q^i$ there are at least $2i$ factors and the outer coefficient costs at most $6i-4$, in total at most $6n-2i-4$. Division by $m^2$ proves the assertion, including $n=1$ directly.

For the archimedean estimate, take $K>(u-v)^2/m^2$ and a sufficiently small fixed $r>0$. At $(Kr,r)$, replacing coefficients by absolute values, both $R,Q$ are at most $C_K r^2<r$. If the sum $\sum_{i<n}|c_i|r^i$ is at most $Kr$, substitution in the right side of (2) up to degree $n$ costs at most $(u-v)^2r+C_Kr^2+K C_Kr^2$. Indeed the outer series with no constant term at $C_Kr^2$ costs at most $K C_K r^2$. This gives the induction after dividing by $m^2$ and taking $r$ small, since only the earlier coefficients enter. It proves (4).

## 2. The algebraic case excludes every positive coding

Suppose $\phi$ is algebraic over $\mathbb Q_p(j)$. It has a polynomial relation over $\mathbb Q$ because for a fixed finite list of monomials the coefficient equations have rational entries and the same rank over both fields. The kernel of substitution $z=\phi(j)$ in $\mathbb Q[z,j]$ defines a geometrically irreducible curve $C$. Indeed the same rational linear algebra in each degree gives its full ideal over $\mathbb C$, where substitution into $\mathbb C[[j]]$ still has prime kernel. Equation (2) maps this curve into itself, nonconstantly.

Take the smooth projective model $\widetilde C$ over $\mathbb C$, with its induced self-map $f$ of degree $d$, as in [Stacks Project, §53.2](https://stacks.math.columbia.edu/tag/0BXX). At the branch given by the series at the origin, $j$ is a local parameter and the map has local degree 2 by (2). Equivalently the series gives a discrete valuation with $j$ of order 1 and substitution by $Q$ doubles the order. Let $b(x)$ be the maximum of 0 and the pole orders of $z,j$ at $x\in\widetilde C$. For local degrees $e_x$,
$$
      e_x b(f(x))\le m b(x),\qquad
      d\sum_x b(x)\le m\sum_x b(x).
$$
The first inequality follows from the total degrees in (1), the second by summing over fibers. In particular $d\le m$.

We now show that a genuine coding on the curve gives two distinct directions at infinity. The level matrices $X,Y$ of [RUNS](RUNS.md) have equal trace $t$ and are the same scalar of absolute value one times positive integral matrices. Their leading entries dominate all their entries. Since each leading entry is at least half the absolute trace, we have
$$
        1/4\ \le\ \operatorname{tr}(XY)/T\ \le\ 4.                 \tag{5}
$$
Both the numerator and denominator have the same sign. The absolute values $|T_n|$ grow at least exponentially in tile length by the continuant recurrence, so $\sum |T_n|^{-1}<\infty$.

Also $j_n\ne0$ at every level. The two words remain noncommuting. Indeed if the two new concatenations of the powers commute, their equal lengths make them identical, forcing the old words to commute by the common primitive root property. Positive digit products distinguish words, by recovering the first digit from their action on $(1,\infty)$ and cancelling. If $j=0$, then $\operatorname{tr}(XY)=t^2-2$. In an eigenbasis of $X$ this equality and $\operatorname{tr}Y=t$ force the diagonal of $Y$ to be that of $X$. Its determinant then gives a common eigenline. The underlying integral matrices have irreducible quadratic characteristic polynomials, since their unimodular eigenvalues have different absolute values and rational eigenvalues would be $\pm1$. Conjugating over $\mathbb Q$ gives a second common eigenline, contradicting noncommutation.

Put $\rho=j/T$. Thus $1-\rho$ stays in a compact subinterval of $(0,\infty)$ at large levels by (5). From the leading terms of (1), with $T'=4+z'+j'$,
$$
 T'=T^m(1-\rho)^2(1+O(1/|T|)),\qquad
 \rho'=\frac{-\rho}{1-\rho}(1+O(1/|T|)).                            \tag{6}
$$
The relative error in the second equation is uniform even near $\rho=0$, because $j'$ is divisible by $j$. The fractional linear transformation in (6) is an involution. Applying (6) twice gives $\rho_{n+2}/\rho_n=1+O(1/|T_n|+1/|T_{n+1}|)$. The sum of these errors converges, so the two parity limits are nonzero and interchanged by the involution. They are distinct, since its fixed points are 0 and 2 and the limits are strictly below 1.

If an initial point of this orbit were on $C$, both limiting directions $[1-\rho:\rho:0]$ would occur in its projective closure. Each has a nonempty finite fiber in the normalization $\widetilde C$. The leading homogeneous parts are $z(z+j)^{m-1}$ and $-zj(z+j)^{m-2}$ for $P,Q$ respectively. At any point above either direction, $T$ has pole order $b(x)>0$ and their sum has leading value $(1-\rho)^2\ne0$ after scaling. Thus $e_x b(f(x))=m b(x)$ exactly. The image is above the other direction. These two nonempty finite sets of points at infinity therefore contain a cycle of length at least two. Multiplying around the cycle gives geometric mean $m$ for its local degrees, which are all at most $d\le m$. Every one equals $m=d$.

For a degree-$d$ self-map in characteristic zero [Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B) gives $\sum_x(e_x-1)=(d-1)(2-2g)\le2(d-1)$. Two points of local degree $d$ already exhaust this bound. The branch at the origin of local degree two gives a contradiction. This proves the assertion for algebraic $\phi$.

## 3. The transcendental case has a uniform zero estimate

Now suppose $\phi$ transcendental. For every nonzero polynomial $D(z,j)$ of total degree $l\ge1$ over $\mathbb Q_p$ we claim
$$
 \operatorname{ord}_{j=0}D(\phi(j),j)\le 2m l^2.                    \tag{7}
$$
By additivity it suffices to take $D$ irreducible. A polynomial in $j$ alone is immediate. Otherwise the resultant in $z$ of $D$ and $D\circ{\cal F}$ has degree in $j$ at most $2m l^2$, by the Sylvester determinant. If it is nonzero, it is a polynomial combination of the two polynomials, so substitution gives (7). Indeed the second term on the curve has twice the order of the first by (2).

If the resultant is zero, irreducibility and primitivity in $\mathbb Q_p[j][z]$ give $D\circ{\cal F}=D E$ for a polynomial $E$. Here $D\circ{\cal F}$ is nonzero by transcendence and (2). Restrict to $j=0$. Then $D(z,0)$ is nonzero as a polynomial since $D$ is not associated to $j$. The map there is $z\mapsto m^2 z+O(z^2)$ with $j'=0$. Comparing leading coefficients gives $E(0,0)=(m^2)^a\ne0$ where $a=\operatorname{ord}_{z=0}D(z,0)$. On the curve this would leave the order of $D$ unchanged, while it doubles. It must be zero, proving (7).

On the whole ball this gives the following quantitative estimate.
$$
 \#\{j\in p\mathbb Z_p:D(\phi(j),j)=0\}=O_{u,v,p}(l^4).             \tag{8}
$$
Scale $D$ to have integral $p$-adic coefficients, at least one a unit. Set $r=(l+1)(l+2)/2$. Take the first $2m l^2+1$ coefficient rows of all $r$ monomials evaluated at $(\phi(j),j)$. By (7) these columns are independent. Clear denominators prime to $p$ by multiplying row $k$ by $m^{6k}$ using (4). Each entry now has archimedean absolute value at most $\exp(O(l^2))$, since there are at most exponentially many compositions of order $k$ in products of the series. An invertible $r$-row minor has nonzero integer determinant of absolute value at most $\exp(O(l^4))$. Its valuation is $O(l^4)$. Applying its adjugate to the coefficient list for $D$ shows that some coefficient of $D(\phi(j),j)$ through order $2m l^2$ has valuation $O(l^4)$.

After $j=py$ all coefficients at index $k$ have valuation at least $k$, and the minimum is at most $O(l^4)$. The last index attaining maximum norm therefore has size $O(l^4)$, proving (8) by the power-series zero bound. To recall the proof, for a series $\sum a_i y^i$ with coefficients tending to zero and a root $b\in\mathbb Z_p$, division by $y-b$ gives coefficients $\sum_{i>k} a_i b^{i-k-1}$ at index $k$. The last maximum drops by one. Induct on this index.

## 4. Integer points

For $r$ points on the graph with $j\in p\mathbb Z_p$ and both coordinates integral of archimedean absolute value at most $H$, form the square evaluation matrix of the same $r$ monomials. Its determinant is an integer of absolute value at most $r!\max(1,H)^{lr}$. Its valuation is at least $r(r-1)/2$. Indeed expand each column in powers of the parameter. Only tuples of distinct nonnegative powers survive in a determinant, and the column for power $k$ is divisible by $p^k$. Truncate first and pass to the limit.

Taking $l=\lceil C(1+\log H)\rceil$ with fixed sufficiently large $C$ makes this lower bound on divisibility exceed the archimedean upper bound. Thus all $r$-row minors vanish, and a single nonzero polynomial of degree at most $l$ vanishes on the entire finite set. Bound (8) and uniqueness of $z$ for each $j$ prove the claim. This argument gives a polylogarithmic estimate even though no effective upper bound on the first missing $p$-adic digit for an individual nonzero discrepancy is asserted.

## 5. Returning to coding digits

For digits through $N$, at the first visit modulo $p$ the height is $N^{O(1)}$ for $N\ge2$, since that visit occurs by level $1+p^2$ and all lengths and parameters are fixed. Thus at most $O((1+\log N)^4)$ distinct trace pairs occur there under the convergence hypothesis.

Pull them back to level one. Given $(z',j')$, there are at most two choices for $t'$ since $t'^2=4+z'+j'$, and $w_0'=z'+2$. From
$$
  w_0'=T_u(t)T_v(t)t'-T_u(t)^2-T_v(t)^2+2
$$
there are only boundedly many choices for $t$, since $u\ne v$ makes the leading term of degree $2\max(u,v)$ nonzero. The formula for $t'$ in RUNS (4) recovers $j$ since $F_u(t)F_v(t)\ne0$ at a positive word matrix, whose two eigenvalues have distinct absolute values. Hence $z$ is recovered as well. There are at most $p^2$ reverse steps and we need only count genuine preimages.

Fix the differences of all digits in $U$ from its first digit $x$ and all in $V$ from its first digit $y$. There are $O(N^{s-2})$ choices. With differences fixed, the first two powers of the coded matrices, $A=M(U)^u,B=M(V)^v$, are polynomials in $x$ and $y$ respectively. Normalize them separately by fixed scalars in $\{1,i\}$ to determinant one and write $a(x),b(y)$ for their traces and $t_1(x,y)=\operatorname{tr}(AB)$ for the trace after this normalization. The possible common sign change at level one is harmless. These are polynomials of respective degrees $u|U|,v|V|$ and bidegree $(u|U|,v|V|)$, the last with nonzero coefficient at its upper corner by the leading entry of every digit product.

Fix level-one coordinates $t_1=t_0$ (two possible signs) and $j_1=j_0$. Then
$$
 t_1(x,y)=t_0,\qquad a(x)^2+b(y)^2-t_0 a(x)b(y)=j_0+4-t_0^2.
$$
These equations have only boundedly many common solutions over $\mathbb C$, uniformly in their coefficients at the given degrees. Indeed there is no unbounded sequence of such solutions. If both variables tend to infinity in modulus, the upper corner term dominates the first equation. If just one tends to infinity and the other stays bounded, the corresponding square dominates the second. Any unbounded sequence has a subsequence in one of these cases. A common polynomial factor would have unbounded zeros, by projecting to one coordinate and solving in the other outside finitely many values. In its absence the nonzero resultant bounds the number of possible first coordinates by a degree bound, and for each the second equation has fixed positive degree in the other variable. This proves the required bounded multiplicity and hence [RUNS, (2)](RUNS.md#1-results).

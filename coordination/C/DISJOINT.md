# A common position for all finite changes

This uses the cut and fiber arguments of [COMPLEXITY-GAP §§1, 5–6](../../COMPLEXITY-GAP.md). The Lean proof of the disjoint-change obstruction uses an invariant integral quadratic form, an alternative to the upper-half-plane proof here. See [FiberFillings](../../PadicLittlewood/FiberFillings.lean), [FillingCount](../../PadicLittlewood/FillingCount.lean) and [FiberRepeated](../../PadicLittlewood/FiberRepeated.lean).

Let $X$ be an aperiodic minimal subshift in the two-sided continued-fraction limits under the hypothesis $C_p(x)>0$. For bounded digits this means $d(K)>0$ by [PROJECTIVE §2](../../PROJECTIVE.md). Say a nonempty finite interval of a word $w\in X$ is **replaceable** if its block can be changed to a different finite word, possibly of another length, while keeping the same infinite past and future and remaining in $X$. Align the past before the change and the future after it.

**Consequences.**

1. All replaceable intervals of a fixed $w$ have a common digit position, if there are any. Two disjoint changes, even at adjacent intervals and even if they are possible only separately, exclude a survivor at every prime.
2. For fixed infinite past and future there are at most six distinct fillings, at most three of either length parity. In particular the class of two-sided words obtained from one by finite changes, allowing shifts, has at most six shift orbits.
3. If one and the same nontrivial replacement is possible twice along $w$, its two start positions must be adjacent, with the intervening digit 1, and it must change length parity. For a parity-preserving replacement even two overlapping occurrences are impossible.
4. For each fixed length, **all** fillings between common margins agree outside one interval of at most three digits. Here one may even ask only for common margins of arbitrarily large lengths. The interval can depend on the length. [FiberSpan](../../PadicLittlewood/FiberSpan.lean) proves this as `CutFibers.Common.uniform_window` by bounding the trace after deleting common ends.

These restrictions concern *exact* infinite margins in $X$. Merely seeing a given finite block at many places does not make those places replaceable.

## The stabilizer is finite

Write $P(W)$ for the product of $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ in reading order. At any cut let $F$ be the full nonempty compact fiber of projective denominator rows over the two-sided word, and put
$$
\Gamma_F=\{G\in\mathrm{PGL}_2(\mathbb Z):FG=F\}.
$$
Here integral matrices have determinant $\pm1$ and we identify signs. The infinite-order argument in COMPLEXITY-GAP §6 applies to every member of this group. Indeed a power congruent to the identity modulo $p^2$ cannot move a row of $F$, since its orbit closure would put a ball in $F$ by [RETURNS (6)](../../RETURNS.md). A nonscalar integral matrix fixing a row would make it rational or quadratic, both excluded over $X$ by §5. Hence every element has finite order.

Reduction modulo 3 is injective on this subgroup. A class in the kernel has a lift $I+3B$ of determinant 1, so $\operatorname{tr} B=-3\det B$ and the trace of the lift is 2 modulo 9. A finite projective order lift of determinant 1 has trace in $\{-2,-1,0,1,2\}$ and is semisimple, forcing the identity. This proves finiteness.

The determinant-one part of a finite projective group is cyclic. Its full inverse image of signed lifts preserves a positive definite form obtained by averaging the Euclidean form. A real change of basis makes its determinant-one lifts rotations, and a finite subgroup of the circle is cyclic. The integral trace restriction gives projective orders only $1,2,3$. Thus the positive determinant part has size at most three and the whole group at most six.

The same change of basis gives a common fixed point of $\Gamma_F$ in the upper half-plane. Use $z\mapsto(az+b)/(cz+d)$ for determinant 1 and substitute $\bar z$ for $z$ for determinant $-1$. Orthogonal matrices fix $i$. This real action on **columns** is a way to study the matrix group, independent of the original right action on $p$-adic rows.

## The side of a fixed point

**Lemma.** If a nontrivial finite-order class $M=P(U)P(V)^{-1}$ occurs, every upper-half-plane fixed point of $M$ has strictly positive real part.

Products of digit matrices map the real interval $(1,\infty)$ into itself. Thus $M$ takes some $t>1$ to a number $>1$ by taking $t=P(V)z$ for $z>1$. Distinct words give distinct projective matrices, since the first digit is recovered by the floor on this interval, and one can cancel it and repeat. The identity has unbounded image there while a nonempty product has bounded image.

Write $M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$. If its determinant is $1$, the element is elliptic, $c\ne0$, and its fixed point is $h+i r$ with $r>0$. The fixed-point equation gives $h=(a-d)/(2c)$. If $h\le0$, then both $a/c$ and $-d/c$ are at most $1/2$, since $|\operatorname{tr} M|\le1$. This gives $M(t)=a/c-1/(c^2(t+d/c))\le1/2$ for $t>1$, impossible.

If the determinant is $-1$, then $d=-a$. When $c=0$ the fixed line is vertical at the midpoint of $t$ and $M(t)$, which is positive. Otherwise the fixed locus is the open upper semicircle of center $h=a/c$ and radius $1/|c|$. On the boundary $M(t)=h+1/(c^2(t-h))$. A nonpositive $h$ would imply $M(t)<1$ for $t>1$. Thus $h>0$, and integrality gives $h\ge1/|c|$. All points on the open semicircle have positive real part. This proves the lemma.

**End of a replacement.** Every fixed point of a nontrivial torsion $E=P(U)^{-1}P(V)$ has strictly **negative** real part. Conjugating $E$ by $J=\left(\begin{smallmatrix}0&-1\\1&0\end{smallmatrix}\right)$ gives $E^{-{\mathsf T}}$ projectively. This is $P(U^{\rm rev})P(V^{\rm rev})^{-1}$ by symmetry of each digit matrix. The map $z\mapsto-1/z$ reverses the sign of the real part.

## Applying the lemma

The fiber evolves by right multiplication and is determined by either infinite side separately, by COMPLEXITY-GAP §1. If $LUR$ and $LVR$ occur, their starting fibers agree and their ending fibers agree. Therefore the start difference $P(U)P(V)^{-1}$ preserves the starting fiber, while the end difference $P(U)^{-1}P(V)$ preserves the ending fiber.

Suppose $w$ has two disjoint changes $U\to V$ and $W\to Y$ in that order, separated by a possibly empty word $Z$. At the cut just after $U$, the stabilizer contains
$$
P(U)^{-1}P(V),\qquad P(Z)\big(P(W)P(Y)^{-1}\big)P(Z)^{-1}.
$$
The first requires a fixed point of negative real part. The second requires positive real part, since every $H(a)$ acts by $z\mapsto a+1/\bar z$ and sends the positive half of the upper half-plane into itself. Finiteness gives a common fixed point, a contradiction. Pairwise intersecting finite intervals of integers have a common position, by intersecting with any one of them and taking the largest lower endpoint and smallest upper endpoint. This proves 1.

For 2, divide all filling matrices on the right by one fixed filling matrix. The resulting classes are distinct in the same stabilizer and determinant sign records relative length parity. Any finite list of representatives of distinct shift orbits with common past and future up to shifts can be aligned on the left and truncated sufficiently far out on the right to put a single list of fillings between fixed tails. This proves both counts.

For 3, let $A$ be the common start difference, and let $g$ be the product of the nonempty intervening word from one start to the next. Both $A$ and $gAg^{-1}$ belong to the stabilizer at the first start. If $\det A=1$ its unique interior fixed point must also be fixed by $g$, impossible for a nonempty positive digit product with two real eigenlines. If $\det A=-1$, then $A^2=I$. The product $A g A g^{-1}$ cannot be scalar. Commutation would force $g$ to preserve the two rational eigenlines of $A$, whereas a nonempty positive digit product has irrational eigenlines. Anticommutation would force $\operatorname{tr}g=0$. The trace identity
$$
\operatorname{tr}(A g A g^{-1})=
\frac{(\operatorname{tr}g)^2-(\operatorname{tr}(Ag))^2}{\det g}-2
$$
follows by diagonalizing $A$ to $\operatorname{diag}(1,-1)$. The left side must be $-1,0$ or $1$. For $\det g=1$ the trace of $g$ is at least 3, so the gap to the next smaller square is at least 5. For $\det g=-1$ a trace of at least 2 likewise gives a gap to the next larger square of at least 5. Only $g=H(1)$ survives, as claimed.

## An obstruction without two fillings of a single gap

Make a bipartite graph with left vertices infinite pasts $L$ and right vertices infinite futures $R$. Put an edge labeled $a$ whenever $LaR\in X$ with the single central digit $a$. Every finite cycle has **alternating label sum zero**. In particular, on each connected component the central digit can be written as
$$
a=f(L)+g(R)
$$
for integer-valued functions on the vertices. The closed-walk proof below gives no continuity by itself. The [finite-margin argument](../../SHEAR-WALKS.md) strengthens it to continuous potentials depending on fixed finite windows, by controlling open walks as well.

Indeed let the edges of a closed walk be
$$
L_i a_i R_i,\quad L_{i+1} b_i R_i,\qquad
1\le i\le m,\qquad L_{m+1}=L_1 .
$$
Their endpoint fibers agree at each shared vertex, even when the left and right vertices are all distinct on their respective sides. The product of $H(a_i)H(b_i)^{-1}$ in increasing order preserves the starting fiber. It is the upper unipotent shear with entry $\sum_i(a_i-b_i)$, so finiteness forces the sum to vanish. Fix one vertex value on the component and propagate the equation along finite paths. The closed-walk condition gives path independence. Thus a rectangle of four allowed left and right pairings with unequal diagonal label sums suffices to rule out a survivor, even if every individual pairing has a unique label.

For edges labeled by arbitrary finite words the same argument puts **all** closed-walk products at one vertex in its single finite stabilizer. This permits products of different cycles to be tested jointly. These tests require actual infinite margins or a sequence of simultaneous realizations with corresponding equal finite margins of lengths tending to infinity. The latter give the former by compactness.

## Limits of this matrix test

The six words $23,412,3112,52,322,111$ on single-digit symbols give a full six-element group after right division by the matrix of $111$. Three are even and three odd in length. The three words $111,412,322$ realize the three-element subgroup. Also $111,21,12$ illustrate the adjacent case of 3 via the replacement $11\to2$. The accompanying [exact check](disjoint_check.py) verifies closure of the first group and finiteness in the last example. These examples show limitations of the single-fiber group argument. They do not assert existence of a surviving language.

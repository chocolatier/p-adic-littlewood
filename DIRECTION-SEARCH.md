# Three simultaneous directions at a continued-fraction cut

Research draft. The three-direction argument is separate from the Lean proofs. It uses the cut formula of [PROJECTIVE](PROJECTIVE.md) and the reduced-basis criterion and realization argument of [RIGIDITY](RIGIDITY.md). Sections 12–14 give a finite entropy proof of the dimension estimates needed at invariant cuts. The general real single-form estimate in §8 can alternatively use BBEK. The complexity lower bounds at slope $3/2$ also use the structure theorem specified in §6.

| Question | Sections |
|---|---|
| How can one rule out a cap without retaining periodic cases? | §§1–5 give the three-arm test and the central digit filter. Section 11 gives exact column and finite digit-window tests. |
| Does moving the center preserve branching? | Section 7 proves loss of uniform recurrence and gives a second-branch alternative. The old branches can merge. |
| Which hierarchies are impossible? | Section 6 treats changing binary rules in the central language. Sections 8–10 give the corresponding result for the sequence of lattice changes along an arm. |
| How sparse are all cuts with a common positive constant? | [Section 12](#12-a-quantitative-finite-block-entropy-lemma) gives the quantitative entropy lemma. [Section 13](#13-application-to-all-invariant-cuts-with-a-common-constant) gives the uniform upper bounds. Section 14 treats basis choice. |
| How far can three finite arms survive? | Sections 16–18 give the algorithm and the equal-arm cutoffs through cap 15 at the prime 2. |
| What happens at a stationary split involution? | Section 19 derives an eventual quadratic law for the two fixed lines. |
| Can a signed word survive cyclic reduction at every level? | Sections 20–22 give the reflection, the cyclic reduction test and the all-prime substitution family. |
| Which steps give the global bounds for doubling? | [Section 23](#23-audit-of-the-global-cap-16-exclusion) audits cap 16. [Section 32](#32-excluding-cap-17-at-every-exponent) excludes cap 17, giving 18. |
| What follows if adjacent trivalent vertices are excluded? | Sections 24–27 give the extra finite test, the restriction on successive splitting depths, a lower bound of four types for marked returns and a complexity bound. |
| How can a small first difference survive without phase marks? | Section 28 reduces infinitely many differences of one to a specific three-state graph and the full permutation group. |
| Does an exclusion also constrain a single row? | Section 29 bounds the lengths of periodic factors of any aperiodic allowed trajectory, even without a transverse triple over that trajectory. |
| Can every minimal center transitively permute the arms? | Section 30 shows this forces exactly three allowed rows at any trivalent center and unbounded separation of nearby splitting levels. |

## 1. A test with no periodic exception

Fix a prime $p$ and a positive integer $B$. Use the ordered endpoints and digit matrices
$$
 \theta=[w_0;w_1,\ldots]>1,\qquad
 \eta=-[0;w_{-1},w_{-2},\ldots]\in(-1,0),\qquad
 H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix}
$$
of a bi-infinite string on $\{1,\ldots,B\}$. Matrices act on endpoint columns by fractional linear transformations. For a primitive $p$-adic row $r$ let
$$
 \Lambda_j(r)=\{z\in\mathbb Z^2:rz=0\bmod p^j\}.
$$
Call the row **allowed through depth $N$** if at each $0\le j\le N$ no integral basis matrix $V$ of $\Lambda_j(r)$ has
$$
 V^{-1}\theta>B+1,\qquad -1<V^{-1}\eta<0. \tag{1}
$$
This is the test from [RIGIDITY §1](RIGIDITY.md#1-a-closed-test-on-two-sided-words). The endpoints are irrational, so strict inequalities suffice. All tests are preserved under moving a cut by one digit and multiplying the row on the right by its digit matrix.

**Claim.** The following are equivalent.

1. Some irrational $x$ satisfies $B(p^k x)\le B$ at every exponent $k\ge0$, where $B(y)$ denotes the limsup of its regular partial quotients.
2. Some bi-infinite word has three rows allowed at every depth and **pairwise distinct in $\mathbb P^1(\mathbb F_p)$**.
3. At every finite depth $N$ some bi-infinite word has three rows allowed through $N$ and pairwise distinct modulo $p$. Both word and rows may depend on $N$.

In item 2 one may require the word to be uniformly recurrent and aperiodic. For the implication from item 1, the three rows can all be made to satisfy, with the *original* constant $C=C_p(x)$,
$$
 D(z)|rz|_p\ge C\quad(0\ne z=(s,t)^{\mathsf T}\in\mathbb Z^2),
 \qquad D(z)=\frac{|s-t\theta|\,|s-t\eta|}{\theta-\eta}. \tag{2}
$$
This lower bound also persists at every shift. In particular the claim upgrades a single surviving direction to three, for a possibly different word. It does not produce three directions above each word in the original language.

The geometric picture uses the tree of index-$p$ lattice steps up to homothety. A row specifies a ray via $\Lambda_0,\Lambda_1,\ldots$. The test in item 3 is a tree with three arms of length $N$, meeting at one central vertex. The proof below needs just the sublattices.

## 2. Two close cuts and one common basis

Suppose item 1 holds. Take simultaneous two-sided cut limits as in PROJECTIVE and RIGIDITY. The set is compact, shift invariant, and all points satisfy (1) in the sense of having no forbidden basis, as well as (2), with $C\ge1/(B+2)>0$. There are infinitely many distinct limiting rows. For clarity, an eventually periodic input has a rational limit row by recurrence of its period product in every finite quotient, impossible by (2). Otherwise the set of limit words contains a nonperiodic word by [RIGIDITY §3](RIGIDITY.md#3-compactness-and-periodicity), and its two-sided trajectory has infinitely many distinct rows by [§4](RIGIDITY.md#4-the-row-orbit-is-infinite).

Take any convergent sequence of these cuts with pairwise distinct rows. Pair successive terms, writing them as $(\theta_i,\eta_i,r_i)$ for $i=1,2$, suppressing the index of the pair. Thus both endpoint pairs converge to the same ordered pair. The depth
$$
 h=v_p\det\begin{pmatrix}r_1\\r_2\end{pmatrix}
$$
is finite and tends to infinity. Assume $h\ge1$. Both rows give the same lattice $\Lambda=\Lambda_h(r_i)$, of index $p^h$.

Choose an integral basis matrix $U$ of $\Lambda$ with
$$
 \det U=p^h,\qquad \|U\|_\infty\ll_C p^{h/2}.
$$
Indeed $D(z)\le2\|z\|_\infty^2$, so (2) gives $\|z\|_\infty\ge\sqrt{Cp^h/2}$ on nonzero lattice vectors. A shortest Euclidean vector also has length $O(p^{h/2})$ by pigeonholing a square in the $p^h$ cosets. Extend it to a basis and subtract an integral multiple from the second column to bound the parallel component by half that length. The perpendicular component is $p^h$ divided by the length of the first column. This proves the assertion. After passing to a subsequence $p^{-h/2}U$ converges to an invertible real matrix.

Set
$$
 f_i=p^{-h}r_iU,\qquad b=\text{a row of }U\text{ primitive at }p.
$$
Such a row of $U$ exists since $\Lambda$ contains a vector primitive at $p$, for example by prescribing its residue modulo $p^h$ in the kernel of $r_1$. Both $f_i$ are integral, and
$$
 v_p\det\begin{pmatrix} f_1\\f_2\end{pmatrix}=0.
$$
In particular both are primitive. If $b$ is the first row of $U$, the second row is a multiple of $b$ modulo $p^h$, since $b$ is primitive and $p^h\mid\det U$. Thus the second coordinate of each $r_i$ is a unit, by $r_iU\equiv0\bmod p$ and primitivity. The determinant of $b,f_i$ is precisely that coordinate. The second-row choice of $b$ works with the coordinates reversed and a sign. This proves pairwise transversality modulo $p$ of $f_1,f_2,b$.

## 3. Both directions of transport

For the two endpoint pairs use the same transformation $U^{-1}$, and put $D'_i(z)=p^{-h}D_i(Uz)$. This is the normalized product for the transformed endpoints. In homogeneous terms the normalized product for two independent row forms $L,M$ is
$$
 \frac{|Lz|\,|Mz|}{|\det(L,M)|}.
$$
This expression is unchanged by independent rescalings of the forms and explains the determinant normalization even outside the reduced chart.

For all $j\ge0$ and $0\le j\le h$ respectively one has
$$
 U\Lambda_j(f_i)=\Lambda_{h+j}(r_i),\qquad
 U\Lambda_j(b)=p^j\Lambda_{h-j}(r_i). \tag{3}
$$
The first follows by substitution and the fact that $U$ maps $\mathbb Z^2$ onto $\Lambda_h$. For the second, $bz\equiv0\bmod p^j$ is equivalent to $Uz\in p^j\mathbb Z^2$ because the other row is a multiple of $b$ at that depth. Intersect with $\Lambda_h$ and divide by $p^j$. A basis of either lattice on the left, multiplied by $U$ and with the indicated scalar removed, gives a basis of the original test lattice. Scalar factors leave endpoint maps unchanged. Hence the new forward rays satisfy the exact cap with their respective transformed endpoints, and the backward ray satisfies it through depth $h$ with either pair.

There is also a direct lower bound. For any nonzero integral $z$, put $d=\min(h,v_p(bz))$, so $Uz/p^d$ is integral. Applying (2) to this column gives
$$
 C\le D'_i(z)\,|f_i z|_p\,\max\{|bz|_p,p^{-h}\}. \tag{4}
$$
The two factors of $p^{-d}$ in the real product and the factor $p^{-(h-d)}$ in the $p$-adic evaluation give exactly (4).

Pass to a joint limit of the three rows. Their pairwise distinct reductions persist. The transformed real pairs converge to one common pair of distinct projective endpoints, since the normalized matrices converge to an invertible matrix. There is no requirement comparing the rate of agreement of real digits with $h$. By (4) the limiting normalized product is nonzero on every nonzero integer column. Thus neither endpoint is rational, including infinity. Dropping either of the two $p$-adic factors in the limiting (4) proves (2) for each of the three rows in the transformed coordinates.

No forbidden basis can occur in the limit for any ray. At each fixed depth the lattices eventually agree with their limiting lattices and the inequalities of (1) are open at irrational endpoints. For $b$ use $h\to\infty$. If necessary now apply one unimodular basis change to reduce the common endpoints to $\theta>1$ and $-1<\eta<0$. Explicitly, for the first endpoint $\alpha$ use its $n$th regular convergent matrix $G_n$ as basis. Then $G_n^{-1}\alpha>1$ and for the other endpoint $\beta$,
$$
 G_n^{-1}\beta=-\frac{q_{n-1}\beta-a_{n-1}}{q_n\beta-a_n}\in(-1,0)
$$
for all large $n$, with $a_n/q_n$ the convergents. Indeed $q_n-q_{n-1}\to\infty$ and the errors $q_n\alpha-a_n$ tend to zero. Right multiply all three rows by this same basis. Equations (1) and (2) are unchanged under this operation with the corresponding endpoint change.

Moving the reduced cut in either direction keeps it reduced, by the usual continued-fraction shift. The depth-zero test at each position bounds its digit by $B$. This proves item 2 with (2).

## 4. Compactness and realization

Item 2 implies item 3. For the reverse direction use the compact product of the full digit shift with three projective lines. Transversality modulo $p$ is closed and each allowed-through-$N$ condition is closed, by the openness of each single basis witness and local constancy of each fixed residue lattice. Nested compactness proves item 2.

A word in item 2 cannot be periodic. Indeed no row allowed at all depths is rational by the elementary rational-kernel argument in [RIGIDITY §6](RIGIDITY.md#6-abundance-at-the-same-cap). For a period product $P$, each row's whole orbit under $P$ is allowed for the same word. Unless fixed by $P$, a suitable power has a full residue ball in its orbit closure by [local motion](STEERING.md#2-three-preliminary-facts), giving a rational allowed row. But $P$ is nonscalar and fixes at most two lines. This argument also applies to every joint shift limit of the three rows and the word. Taking a minimal subsystem therefore gives a uniformly recurrent, aperiodic word. In the construction from item 1, inequality (2) is closed and shift invariant, so it persists in this subsystem.

Finally any one of the three rows now gives a pair in $Z_\infty$ of RIGIDITY with a nonperiodic word. The construction of [RIGIDITY §§4–5](RIGIDITY.md#4-the-row-orbit-is-infinite) produces an actual irrational at the same cap. This proves item 1.

## 5. Consequences at the center

At $p=2$ the three reductions exhaust the projective line. At every central cut some row annihilates $e_1$ modulo $2$. Its level-one lattice has basis $\operatorname{diag}(1,2)$. With $\rho=-\eta$, the endpoints for this basis are $2\theta,-2\rho$. Translating both by $\lfloor2\rho\rfloor$ is an allowed further unimodular change, and reduces the backward endpoint. Thus
$$
 \boxed{\lfloor 2\theta\rfloor+\lfloor 2\rho\rfloor\le B,\qquad
 w_0\le\lfloor B/2\rfloor.} \tag{5}
$$
Equivalently $2w_0+\mathbf1_{w_1=1}+\mathbf1_{w_{-1}=1}\le B$. This works already in item 3 for $N\ge1$. With (2) the same column gives $C\le1/(2(\theta+\rho))$. At any prime the corresponding floor sum with $p$ replacing $2$ holds at cuts where some row annihilates $e_1$ modulo $p$. At $p=3$ it cannot fail at two consecutive cuts, since the single missing projective residue would have to be $[0:1]$ twice, whereas $[0:1]H(a)=[1:0]$.

For an infinite triple all prefix matrices have zero Assouad dimension under the uniform BBEK input of [TRACK3](TRACK3.md) and [ZOOM](lifting/substitutions/ZOOM.md). Here the matrix reading loses no digits. For each $k\ge1$, the images of the three rows determine the projective matrix modulo $p^k$, since two transverse rows can be placed on the axes and the third has both coordinates units. This upgrade to three directions concerns a necessary witness to the universal problem, not a particular prescribed substitution.

## 6. An obstruction for changing binary rules

This part uses [RETURNS §1](RETURNS.md#1-a-test-for-a-hierarchy-of-blocks), with its local dimension input supplied either by §13 below or by the uniform BBEK estimate. It extends the leading-error argument in [STATIONARY §4](STATIONARY.md#4-the-finite-cyclic-case) to changing rules in the presence of three directions.

Suppose a bi-infinite word admits three rows satisfying (2) with a common $C>0$ at every cut. For this section the rows need only be distinct over $\mathbb Q_p$. Assume it contains tiles of arbitrarily high levels of a binary hierarchy as in RETURNS §1. In particular, the minimum length tends to infinity, the two tiles do not commute, and after some fixed number of levels each image ends with a common list of tiles containing both types with predecessors.

**Exclusion.** The transitions cannot be compositions of a bounded number of the following operations, with the powers taken from a fixed finite set.

* Interchange the two tiles.
* Concatenate one tile with the other on either side, replacing only the first of the two chosen tiles.
* Raise either tile to an integer power $d\ge2$.

In particular the conclusion does not require a periodic directive sequence or a hypothesis on the primes dividing $d$.

### Matrix depths

In $\mathrm{PGL}_2(\mathbb Z_p)$ let $G_n$ be the closed group generated by the level-$n$ pair and $H=\bigcap_n G_n$. At the terminal cut of the limiting past in RETURNS §1 take a simultaneous limit of all three rows $q_1,q_2,q_3$. They stay distinct since every shift acts isometrically. The proof there applies separately to each row. Indeed it only uses occurrences of the tiles, the admissible rows along the limiting past, and the same smallness estimate for their union. In particular each $S_j=q_jH$ is finite, so $H$ itself is finite since the action on three distinct lines is faithful.

Let $h_n$ be the largest depth at which $G_n$ and $H$ have the same projective reduction. This tends to infinity by nested compactness and is finite since a nonempty positive digit product has infinite order. For each $j$ let $k_{n,j}$ be the depth to which $G_n$ preserves $S_j$ as a set. For large $n$,
$$
 h_n\le \min_j k_{n,j}\le h_n+O(1).
$$
Indeed fix a depth separating each $S_j$. At that depth every $g\in G_n$ agrees with some $t\in H$. Thus up to depth $\min_j k_{n,j}$ the element $g$ must send each $q_j$ to $q_jt$, since reduction at the fixed depth has identified the target. Agreement on three lines gives agreement of projectivities up to a fixed depth loss. This follows by evaluating the binary quadratic $\det(q,qgt^{-1})$ at the three distinct points. The inverse of this linear evaluation map has bounded norm. For transverse reductions the loss is zero.

By (4a) of RETURNS, applied to all three rows, we have
$$
 \lim_{J\to\infty}\inf_{n\ge n_0}
 \frac{h_{n+J}-h_n}{J}=+\infty. \tag{6}
$$
In taking the minimum, each $k_{n+J,j}$ gains at least the minimum of the three gains over $k_{n,j}$. The fixed depth loss does not affect (6).

### A large jump

Insert the intermediate operations. The groups remain nested with intersection $H$. Multiplications and swaps preserve the group. Thus some fixed power step has arbitrarily large jumps in the depth. Along these steps write the actual matrix lifts
$$
 (A_i,B_i)\longmapsto(X_i,Y_i)=(A_i^d,B_i),\qquad
 (A_i,B_i)\longrightarrow(A,B).
$$
Here the index $i$ runs over the chosen subsequence. The lifts have determinant $\pm1$ and their determinants agree eventually with the limiting ones. The projective images of each limiting pair generate $H$, by stabilization at every fixed depth.

Necessarily $A$ is projectively nontrivial and $A^d$ is scalar. Indeed, otherwise the power map has invertible differential at $A$ over $\mathbb Q_p$. For a finite-order projectivity the lift is semisimple. In translated tangent coordinates the differential sums $d$ successive powers of conjugation. At a scalar it multiplies by $d$. Otherwise its eigenvalues over a splitting field are $d$ and $\sum_{j=0}^{d-1}\lambda^{\pm j}$ with $\lambda$ the eigenvalue ratio. They are nonzero if $\lambda^d\ne1$. In a local chart the quadratic remainder is dominated by the invertible linear term for sufficiently small input. Thus closeness of $A_i^d$ to $A^d$ implies closeness of $A_i$ to $A$ with only bounded depth loss. Since $H$ is finite, agreement of the pair with $H$ at high depth must be agreement with its fixed limits there. This contradicts an unbounded jump.

It follows that $H$ is cyclic of order $r>1$, generated by the class of $B$. The nonscalar $A$ is a scalar multiple of a power of $B$. Put $X_*=A^d$, $Y_*=B$. Define $e_i$ by
$$
 p^{-e_i}=\max\{\|X_*^{-1}X_i-I\|_p,\|Y_*^{-1}Y_i-I\|_p\},
$$
with the maximum entry norm. This is positive since $X_i$ is a nonscalar positive word product. The post-step group depth lies between $e_i$ and $e_i+v_p(2)$ for all large $i$. To see the upper bound, a relative lift $T\to I$ of determinant one, scalar modulo $p^k$, has $T\equiv t I$ with $t^2\equiv1\bmod p^k$ and $t\to1$. Thus $v_p(t-1)\ge k-v_p(2)$ for large $i,k$. For the lower bound, ordinary agreement of the two generators with their lifts implies projective agreement of the groups.

### A central component survives

Pass to limits
$$
 E=\lim_i p^{-e_i}(X_*^{-1}X_i-I),\qquad
 F=\lim_i p^{-e_i}(Y_*^{-1}Y_i-I).
$$
Both are traceless by equality of determinants. Let $\Pi$ on traceless matrices be the average of conjugation by $1,B,\ldots,B^{r-1}$. This is a bounded projection over $\mathbb Q_p$, including when $p\mid r$. Its image is the traceless centralizer of $B$. Since $X_i$ commutes with $A_i$ and $X_*$ is scalar, $E$ commutes with $A$. The nonscalar semisimple matrices $A,B$ have the same two eigenlines over a splitting field, so $\Pi E=E$.

Crucially,
$$
 (E,\Pi F)\ne(0,0). \tag{7}
$$
If both vanished, then after division by $p^{e_i}$ the errors in $X_i$ and $Y_i^r$ relative to $X_*$ and $Y_*^r$ would tend to zero. The second statement follows by the power differential $r\Pi$. Both targets are scalar. Hence at depths $e_i+t_i$, with $t_i\to\infty$, the projective group after the power operation would be cyclic of order at most $r$. It contains the reduction of $H$, of size exactly $r$ there. This contradicts the post-step depth bound.

Fix $J$. If the power step was in transition $n_i\to n_i+1$, retain the rest of that transition and the next $J$ complete ones. On a further subsequence this finite list of operations is fixed. Let $N$ be its integer count matrix with the outputs as rows. It has nonzero determinant and
$$
 v_p(\det N)\le c_1(J+1)
$$
for a constant $c_1$ independent of $J$, since only the bounded power operations can increase the valuation. The two target lifts at the end of the list are products of $X_*,Y_*$. For the actual outputs, form their relative errors, divide by $p^{e_i}$ and take limits. Applying $\Pi$ to these two limiting errors gives exactly
$$
 N(E,\Pi F)^{\mathsf T}. \tag{8}
$$
Indeed in multiplying lifts each relative error in the linear part is conjugated by a product of target lifts. All these conjugations are powers of conjugation by $B$, so disappear under $\Pi$. The higher order terms vanish after division for each fixed $J$.

The norm in (8) is at least $p^{-c_1(J+1)}\max(\|E\|_p,\|\Pi F\|_p)$, by the adjugate of $N$. Thus the output group depth is at most $e_i+c_1(J+1)+O(1)$ along sufficiently late members of the subsequence. The constant uses only (7), the fixed norm of $\Pi$ and the determinant-one lift comparison, so it is independent of $J$. Since $h_{n_i+1}\ge e_i$, this gives arbitrarily late windows with gain at most $c_1(J+1)+O(1)$ for each $J$. This contradicts (6) and proves the exclusion.

### Consequence for word complexity

With the structure theorem as stated in [FOURTH-FREE §1](FOURTH-FREE.md#1-two-words-at-each-level), the uniformly recurrent central word obtained in §4 must have
$$
 \boxed{\displaystyle \limsup_{n\to\infty}P(n)/n\ge3/2.} \tag{9}
$$
Here $P$ counts its factors. This deduction uses the structure input and the uniform dimension theorem. It does not assume the word avoids fourth powers.

First there is a uniform finite power bound. In any occurrence of $W^E$, at least one of the three initial rows is moved by the transfer of $W$, a nonscalar positive digit product. Take $M=|\mathrm{PGL}_2(\mathbb Z/p^2\mathbb Z)|$. The $M$th power has the same fixed lines since the two real eigenvalues have distinct absolute values. Sampling the moved row every $M$ copies would eventually exhaust the subballs of a fixed relative depth in a ball, by [RETURNS (6)](RETURNS.md#the-boundary-and-its-possible-rows). This contradicts its [uniform missing-class estimate](RETURNS.md#a-finite-bound-on-time-spent-at-one-depth) with $c=C/2$. Thus a single $E$ works.

If the limsup were below $3/2$, the stated presentation gives old tiles $v,u$ and new ones
$$
 v'=v^{m-1}u Z,\qquad u'=v^{n-m}v',\qquad
 Z=\varnothing\ \text{or}\ v^{r-1}u,\qquad 0\le r<m<n
$$
where $Z$ is empty for $r=0$. Since $v^{n-1}$ occurs we have $n\le E$. These rules have the required bounded factorization. For $r>0$ replace $u$ by $v^{r-1}u$, square it and prepend $v^{m-r}$, obtaining $v'$ while keeping $v$. For $r=0$ simply prepend $v^{m-1}$ to $u$. Power the retained $v$ to $n-m$ if necessary, multiply it by $v'$ and swap. The shortest lengths tend to infinity, and a common terminal list containing each old tile with a predecessor is available after three levels as in FOURTH-FREE §4. The exclusion applies. This proves (9) for the central word. No comparison between its complexity and that of the original input $x$ is asserted.

## 7. Recentered languages must lose uniform recurrence

This section is independent of the dimension theorem. Start with the triple from §4, with the cap and (2). The first shift of the center in §§2–3 creates three rays. Moving far out on one of these rays need not retain three *separated* rays. The two old rays in the other directions agree for the whole distance back toward the old center. The following restriction describes what must happen when new branching appears by taking limits.

Take an arm with infinitely many distinct rows along the positive shifts. At least one exists since a return fixing an ordered triple would be scalar. In fact each arm works. A repeated row would be quadratic, and the [quadratic endpoint test](QUADRATIC-ROWS.md) applied to (2) would force a quadratic forward endpoint, contrary to the aperiodic minimal language.

Write $P_n$ for the prefix matrix to the $n$th cut. Choose positive cuts tending to infinity, separated by gaps tending to infinity, with the chosen rows distinct and with both the endpoint pair and $P_n\in\mathrm{GL}_2(\mathbb Z_p)$ converging. Pair successive cuts $c_i<d_i$. Write
$$
 W_i=P_{c_i}^{-1}P_{d_i}\longrightarrow I\quad\text{over }\mathbb Z_p.
$$
For these two cuts use the depth $h_i\to\infty$ and common basis $U_i$ of §2 for the chosen rows. Include the fixed final reduction of §3 in the basis, writing $V_i=U_i S$ with $S$ unimodular, after passage to a subsequence. For sufficiently large $i$ both transformed pairs are reduced, and define words $y_i,z_i$ converging to the same word $y$. They satisfy the cap since their forward rays do. Put $Y_i=\overline{\{T^n y_i:n\in\mathbb Z\}}$ with $T$ the shift. After another subsequence let $Y$ be a limit of these closed subshifts, meaning that their finite factor lists stabilize to those of $Y$ at each fixed length. Such a subsequence exists by diagonal extraction.

Let $F_j(w)$ be the set of row residues modulo $p^j$ above $w$ admitting a row with **all** the cap tests and (2). This definition is made in the full digit shift. The sets are finite, with closed support for each residue, and transform bijectively under shifts.

**Conclusion.** For every $j\ge1$ with $p^{-j}< C$, the function $F_j$ restricted to $Y$ is not continuous everywhere. Thus its cardinality is not constant on $Y$, and $Y$ is not minimal. In particular, the levels along this arm cannot all obey a single uniform recurrence bound, even one depending arbitrarily on the length of the test word.

### A real return and its $p$-adic limit

Use the integral unimodular matrices
$$
 L_i=V_i^{-1}W_i V_i.
$$
Indeed $W_i$ takes the common index-$p^{h_i}$ lattice onto itself, by transport of the chosen row from the first cut to the second. These matrices take the endpoint pair of $z_i$ to that of $y_i$. They are, up to sign, actual positive digit prefixes between these recentered cuts for all sufficiently large $i$.

Here are details for the last assertion. If the common limiting endpoints before the basis change are $\alpha,\beta$, respectively, the real matrices $W_i$ divided by their bottom-left entry converge to
$$
 \begin{pmatrix}\alpha\\1\end{pmatrix}(1,-\beta).
$$
The bottom-left entry tends to infinity by positivity and increasing word lengths. The left column has first-to-second ratio tending to $\alpha$ by convergence of continued-fraction prefixes. The bottom row has second-to-first ratio tending to $-\beta$ by applying the same argument to the reversed digits at the second cut. The determinant gives the remaining entry. Conjugating by the convergent normalized $p^{-h_i/2}V_i$ shows that the bottom-row ratio of $L_i$ tends to minus the transformed backward endpoint in $(0,1)$. Indeed the conjugated rank-one matrix has image the transformed forward line and kernel the transformed backward line, both finite. Thus the bottom row is $(c,d)$ up to sign with $c>d>0$. The [unimodular prefix argument](REPETITIONS.md#1-a-criterion-for-a-word-at-a-fixed-exponent) gives a regular prefix, and its integer part is positive since the transformed first endpoint is $>1$. Reading it from $y_i$ leaves precisely $z_i$, since the endpoint pair is transported and is reduced at both ends.

Take $L_i\to L$ over $\mathbb Z_p$. Let $f,f'$ be the two limits of the new forward rows and $b$ the backward one. Then $fL=f'$ projectively, with the two distinct modulo $p$. Also $bL=b$ as rows if $b$ is taken as the limit of a fixed primitive row of $V_i$. In fact $V_iL_i=W_iV_i$ and $W_i\to I$. The determinant and trace of $L$ are $1,2$ since conjugation preserves them. In the row basis $b,f$ this gives
$$
 f L^n=f+n\lambda b,\qquad n\ge0,\quad \lambda\in\mathbb Z_p^\times. \tag{10}
$$
Here $f$ is any fixed primitive representative of that limit line. The unit condition follows from separation of $f,f'$ modulo $p$.

### Why a minimal limit is impossible

Every word in $Y$ admits at least two rows, distinct modulo $p$. The transformed forward row and the backward row through depth $h_i$ work before taking the limit. For (2) in the backward direction use (4) with its forward factor dropped. At any shift, including a shift depending on $i$, the same estimate holds because the unimodular change of cut bijects the integer columns. Thus both rows work fully after taking limits. The point $y$ itself has the three rows from §3.

Suppose $F_j$ were continuous on $Y$. By compactness there would be a fixed radius $m$ whose centered blocks determine its values. Hence the finite table of these values transports correctly across every length-$(2m+2)$ block of $Y$. All such blocks of $Y_i$ belong to $Y$ for large $i$. Transporting the table along the actual prefix $L_i$ is therefore justified. Its endpoint blocks in $y_i,z_i$ both agree with that in $y$, so
$$
 F_j(y)L=F_j(y)\pmod {p^j}.
$$
This set contains $f\bmod p^j$. By (10) it must contain every residue transverse to $b$ modulo $p$. In particular it contains the reduction modulo $p^j$ of at least one of $(1,0),(0,1)$. Testing on the corresponding kernel vector $e_2$ or $e_1$ contradicts $p^{-j}<C$ since $D(e_1),D(e_2)<1$ at reduced endpoints.

Constant cardinality and closed residue supports would imply continuity. Minimality would imply constant cardinality by invariance and upper semicontinuity, as in [COMPLEXITY-GAP §1](COMPLEXITY-GAP.md#1-the-finite-information-at-a-cut). Finally a common recurrence bound for $Y_i$ passes to $Y$ by stabilization of the finite lists and forces minimality. This proves the conclusion.

### A second branch or an excursion

Fix one such $j$. Either some word in $Y$ has at least four admissible residue classes modulo $p^j$, or some word in $Y$ has exactly two. Indeed there are at least two everywhere, at least three at $y$, and the number varies. Four classes give four infinite rays at the same word, with all their splits visible by depth $j$. At $p=2$ this includes two trivalent vertices at distance at most $2(j-1)$, since the degree of the tree is three. At other primes a single vertex of degree four is also possible.

In the second case one fixed finite block of $Y$ cannot occur in **any** word admitting a transverse triple at the given cap and constant. This follows from closedness of the triple condition and shift invariance. The recentered words $y_i$ contain this block while also having arbitrarily long blocks in common with the central word $y$. This is the alternative that obstructs a direct iteration of the argument. The proof does not force bounded gaps between successive trivalent vertices.

## 8. Three marked directions at both places

There is a real counterpart to the full projective matrix bound of §5. Under the hypothesis of item 1 in §1 one can arrange all the following at the same cut.

* There are three projective $p$-adic rows $r_1,r_2,r_3$ pairwise distinct modulo $p$.
* There are three distinct real endpoints $\alpha_1,\alpha_2,\beta$, the first two positive and the last one negative. Both pairs $(\alpha_1,\beta)$ and $(\alpha_2,\beta)$ satisfy the original cap and (2) along **all three** rays.
* For any fixed $D_0<\infty$, take all integral bases $U$ of $\Lambda_h(r_j)$, $h\ge0$, $1\le j\le3$, with determinant $p^h$ and $\|U\|_\infty\le D_0 p^{h/2}$. Under the uniform BBEK input, the set of all the real matrices $p^{-h/2}U$ has Assouad dimension zero. For sufficiently large $D_0$ this gives a nonempty set at every depth of every ray.

### The common past

Take the minimal central language from §4. Above a word record the finite set of reductions modulo $p^k$ of **ordered transverse triples** satisfying all the tests. It has closed residue supports. Hence its cardinality is constant by minimality and the sets are locally constant as in §7. In fact the preceding digits alone determine the set at each fixed $k$. If a radius $m$ suffices, use the preceding $2m+1$ digits to determine it $m+1$ positions earlier and transport forward.

Some infinite past admits two different next digits. Otherwise the next digit would be a continuous function of the past, by compactness, hence determined by a fixed finite suffix. The finite-state shift would then be periodic. Choose the two continuations. Their sets of ordered triples agree at every depth, hence agree exactly by closedness. This gives the first two assertions. In particular the two positive endpoints are separated by a constant depending only on $B$, since they have different integer parts and bounded partial quotients.

For comparison the pair of positive endpoints also satisfies (2) with $C/2$ after using the absolute endpoint difference for normalization. Indeed for $t\ne0$ the reciprocal normalized product for two real endpoints is
$$
 \frac{1}{|t|}\left|\frac1{s-t\alpha}-\frac1{s-t\beta}\right|.
$$
The triangle inequality through $\beta$ gives the assertion. At $t=0$ use the triangle inequality on endpoint differences. This last observation only concerns (2).

### A uniform local bound in the real chart

For a real row $L$ of maximum norm one suppose
$$
 \|z\|_\infty |Lz|\,|rz|_p\ge\gamma>0\qquad(0\ne z\in\mathbb Z^2) \tag{11}
$$
for some primitive $p$-adic row $r$. For fixed $\gamma$, the real kernel lines of all such $L$ have Assouad dimension zero.

First use signed permutations of coordinates to put the kernel in the chart $(1,x)^{\mathsf T}$ with $0\le x\le1$. This only needs finitely many isometries. The upper box bound at fixed $\gamma$ follows by the finite chart changes of [ZOOM](lifting/substitutions/ZOOM.md#uniformity-after-rescaling). The real chart changes there and their inverses on projective lines are bi-Lipschitz, since there are finitely many fixed invertible matrices. The $p$-adic row is allowed to depend on $x$.

For the relative bound, write $L=(-x,1)$ and use the convergent matrix $P_n$ with first row $(q_n,q_{n-1})$ and second row the corresponding numerators. Its letters are the first $n$ digits of $[0;a_1,a_2,\ldots]=x$. Then $\|P_n z\|_\infty\le2q_n\|z\|_\infty$ and $\|LP_n\|_\infty\le1/q_n$ by the convergent inequalities. Applying (11) to $P_n z$ shows that the real tail $x_n=[0;a_{n+1},\ldots]$, with kernel row $LP_n/\|LP_n\|_\infty$, satisfies (11) with $\gamma/2$ and row $rP_n$. Also $q_{n+1}/q_n\le1/\gamma$ using the $n$th convergent column in (11).

Given $0<R<1$, stop at the first $n$ with $q_n\ge R^{-1/2}$. These stopping cylinders have disjoint interiors and lengths between $\gamma^2 R/2$ and $R$. An interval of length $R$ thus meets only $O_\gamma(1)$ relevant interiors. The map from tail to $x$ on each cylinder has derivative of absolute value at most $q_n^{-2}\le R$. Applying the common upper box bound for $\gamma/2$ to the tails at relative radius $r_0/R$ covers the part in the interval at radius $r_0<R$ with at most $O_{\gamma,\varepsilon}((R/r_0)^\varepsilon)$ sets for every $\varepsilon>0$. This proves the local statement.

### The full real basis matrix

Write $M=p^{-h/2}U$. The matrices with the specified bound lie in a fixed compact subset of $\mathrm{SL}_2(\mathbb R)$. For each of the three original real lines the image by $M^{-1}$ satisfies (11) uniformly. Indeed the transformed normalized product still satisfies (2) by §3 with the new primitive forward row. Express the product by two row forms of norm one. Their determinant stays bounded away from zero because the original lines are distinct and $M$ lies in the fixed compact set. Bounding the unused form by $2\|z\|_\infty$ gives (11).

Consequently the triples of transformed lines lie in a product of three real sets of Assouad dimension zero. On our compact set the three images recover $M$ up to sign with a uniform Lipschitz bound in projective matrix coordinates. One way to see this is to compare two inverse matrices by taking their quotient. If its action moves the original three lines by at most $\delta$, the evaluations of the quadratic determinant form on the three fixed representatives are $O(\delta)$. Inverting the evaluation matrix gives off-diagonal entries and diagonal difference $O(\delta)$. Determinant one then gives distance $O(\delta)$ to $I$ or $-I$ for small $\delta$. Work in finitely many local sign charts to get the assertion for the matrices themselves.

In particular one can choose a bounded sequence $M_h$ on any arm, with all its terms distinct and with
$$
 M_{h+1}=M_h\,p^{-1/2}T_h,\qquad
 T_h\in\operatorname{Mat}_2(\mathbb Z),\quad \det T_h=p,
$$
from a fixed finite list of steps $T_h$. Integrality follows from the nested lattices and the entry bound follows from boundedness of the matrices and their inverses. Equality up to sign between different $M_h$ would require the deeper integral basis to be a scalar multiple of the earlier one by a positive power of $\sqrt p$. Odd depth differences give an irrational scalar and even ones would make every lattice vector divisible by $p$. Both are impossible. This yields a second sparse trajectory, now in a real matrix group. It does not by itself give a contradiction.

## 9. The sequence of lattice changes

Still assuming the uniform BBEK estimate, fix any one of the three rays and any uniformly bounded choice of normalized bases in §8. Use the integral matrices $T_h$ there as letters of a finite alphabet, and $p^{-1/2}T_h$ as their transfer matrices. The following are necessary properties of this word.

1. It avoids $W^E$ for all nonempty words $W$ for some finite $E$.
2. It cannot contain arbitrarily high tiles of a changing binary hierarchy satisfying the hypotheses and operation list in §6.
3. Each minimal two-sided limit language has complexity $\limsup P(n)/n\ge3/2$ under the structure input in §6. This follows from 1 and 2 by precisely the factorization there. The structure result only needs a finite alphabet, which can be relabeled by distinct positive integers.

These conclusions concern a coding of the nested congruence lattices by actual basis changes. There is no assumption of periodicity of that coding. We prove 1 and 2 in §§9–10.

### Uniformly short chains

Let $K$ be the closure of the normalized real matrices in §8, a compact set of Assouad dimension zero. In any such set, an $\varepsilon$-chain (a finite list with successive distances $\le\varepsilon$) has diameter at most $C_0\varepsilon$ for a fixed $C_0$. Indeed from a point of the chain to another point at distance $R$ one crosses the radii $4j\varepsilon$ up to $R$, with overshoot at most $\varepsilon$. This gives $\gg R/\varepsilon$ separated points in a ball of radius $R+\varepsilon$, whereas the covering bound with exponent $1/2$ is $O((1+R/\varepsilon)^{1/2})$. The same conclusion holds uniformly for unions of a bounded number of uniformly bi-Lipschitz images of $K$. Cover the pieces separately, recentering in each piece at cost at most a factor two in radius. We use matrix norms on fixed compact subsets of $\mathrm{SL}_2(\mathbb R)$, where inversion and left and right multiplication by bounded matrices with bounded inverses have uniform bi-Lipschitz constants.

No such compact set contains an infinite compact subgroup of $\mathrm{SL}_2(\mathbb R)$. For if it did, choose distinct elements tending to $I$ by taking quotients, and write them as $I+R_i$ with $\varepsilon_i=\|R_i\|\to0$. All powers remain in the compact subgroup, with consecutive distances $O(\varepsilon_i)$. Yet for every fixed $m$ the $m$th power differs from $I$ by at least $m\varepsilon_i/2$ for large $i$. This contradicts the chain bound.

For assertion 1, if $W_i^{E_i}$ occur with $E_i\to\infty$, take their starting matrices $x_i\in K$ and transfers $P_i$ for one copy of $W_i$. These transfers lie in the compact set $K^{-1}K$. Pass to $x_i\to x$, $P_i\to P$. For every $m\ge0$, $xP^m\in K$. The closure of these nonnegative powers in $x^{-1}K$ is a compact subgroup. Indeed positive powers get arbitrarily close to identity by taking quotients of two close powers in increasing order, so inverses are in the closure. Thus $P$ has finite order $r$. For large $i$, $P_i^r\ne I$ since the actual basis trajectory has no repeated states. The consecutive points $x_i(P_i^r)^j$ for $0\le rj\le E_i$ have gaps $O(\|P_i^r-I\|)$. The same fixed-$m$ contradiction to the chain bound proves 1.

### Legal products near a finite group

Suppose a hierarchy of the indicated kind occurs. By diagonal extraction at terminal cuts of high tiles, take a limiting left-infinite path, with all matrices in $K$, ending at a boundary of every level. Keep the decompositions to the left as in [RETURNS §1](RETURNS.md#the-boundary-and-its-possible-rows). For level $n$ let $F_n$ be the closure of the transfers of all suffixes from a level-$n$ boundary to the terminal cut, including the empty suffix. If the terminal matrix is $x_*$, these sets lie in $K^{-1}x_*$, a fixed compact set of Assouad dimension zero. They decrease with $n$.

The intersection $H=\bigcap_n F_n$ is a compact group. To approximate a product $gh$ in $F_n$, choose a suffix approximating $g$ there. Its entire tile list occurs at the end of every sufficiently high tile by the common-suffix condition. Thus it can be placed just before a sufficiently deep suffix approximating $h$. As above, compactness supplies inverses. Consequently $H$ is finite. Average an inner product over $H$ and use a fixed change of coordinates to put $H$ in $\mathrm{SO}(2)$. In particular it is cyclic.

Write $A_n$ for the two level-$n$ transfers and set
$$
 D_n=\max_{f\in F_n}\operatorname{dist}(f,H),\qquad
 \epsilon_n=\max_{a\in A_n}\operatorname{dist}(a,H).
$$
The $D_n$ decrease to zero by nested compactness. They are positive since otherwise all suffix products would lie in a finite group and a repeated matrix would give a nonempty legal block with scalar transfer. No such block exists even in the limiting past, since each occurs in the original trajectory. Each level-$n$ tile is the quotient of two legal suffixes by occurrence in the prescribed common final list. Hence $\epsilon_n\ll D_n$.

For the reverse comparison use the following observation, also with a moving finite group $H'=C H C^{-1}$ for $C$ in a fixed compact neighborhood of identity in $\mathrm{GL}_2(\mathbb R)$. If each tile $a$ is within $\varepsilon$ of a selected $h(a)\in H'$, then every legal suffix product is within $O(\varepsilon)$ of the corresponding product in $H'$, **independently of its length**. Build the suffix by prepending letters. For the actual and selected partial products $f_j,k_j$ the list $k_j^{-1}f_j$ starts at $I$, has steps $O(\varepsilon)$ and lies in the union of at most $|H|$ translates of $K^{-1}x_*$. The uniform chain bound proves the observation. In particular
$$
 D_n\asymp\epsilon_n, \tag{12}
$$
and for large $n$ the nearest elements of $H$ to the two generators generate all of $H$, since $F_n$ contains $H$ and its elements are separated. The statement about $H$ remains true for each intermediate pair of generators. Indeed each next complete pair is a product of them through a bounded number of remaining operations.

### No long plateaus

Let $b$ be the fixed number of levels for the common terminal list. Use the finite family $\mathcal W_n$ of all suffix transfers of this list that leave at least one preceding tile, including the empty suffix. Every $W\in\mathcal W_n$ has
$$
 W F_{n+b}\subset F_n . \tag{13}
$$
Quotients of members of $\mathcal W_n$ give both letters. The nearest elements $h(W)\in H$ generate $H$ for large $n$, by (12) and separation. Each $W$ is within $D_n$ of its target.

There are constants $c>0$ and $l<\infty$ such that for all large $n$ some product $Z_n$ of at most $l$ members of $\mathcal W_n$ has target product $I$ and
$$
 cD_n\le\|Z_n-I\|\ll D_n. \tag{14}
$$
This product need not be a legal suffix. To prove the assertion take $l=3|H|+3$. Otherwise pass to a subsequence where all such products are $I+o(D_n)$ uniformly. For each $h\in H$ choose a product $R_h$ of length at most $|H|$ with target $h$, by shortest paths in the finite group. Choose $R_I=I$. Appending $R_{(ht)^{-1}}$ to compare $R_hR_t$ with $R_{ht}$ gives
$$
 R_hR_t=R_{ht}+o(D_n).
$$
Likewise $W=R_{h(W)}+o(D_n)$ uniformly. Average with $C_n=|H|^{-1}\sum_{h\in H}R_h h^{-1}$. Then $C_n\to I$ and $R_t C_n=C_n t+o(D_n)$. It follows by quotients that the two actual letters are within $o(D_n)$ of $C_n H C_n^{-1}$. The legal-product observation puts all of $F_n$ within $o(D_n)$ of that group. Since $H\subset F_n$ and $C_n\to I$, each $h\in H$ must be within $o(D_n)$ of $C_n h C_n^{-1}$ by separation. Hence $D_n=o(D_n)$, impossible. This proves (14).

The Hausdorff distance of $F_n$ and $F_{n+b}$ is at least a fixed multiple of $D_n$ for large $n$. Otherwise on a subsequence it is $o(D_n)$. By (13) each $W\in\mathcal W_n$ takes $F_n$ within $o(D_n)$ of $F_n$. Iterating a bounded number of such operations keeps this estimate, since their norms are uniformly bounded. Thus $Z_n^m$ is within $o(D_n)$ of $F_n$ for every fixed $m$. But by (14) and the binomial expansion,
$$
 \|Z_n^m-I\|\ge mc D_n/2
$$
for large $n$. Taking $m>4/c$ contradicts the definition of $D_n$, since $I$ is the nearest member of $H$ for these products.

Consequently the number of indices with $d\le D_n\le2d$ is bounded independently of $d>0$. Take every $b$th such index and at each select a point in $F_n$ at distance $\gg d$ from $F_{n+b}$. By nesting these points are pairwise separated by $\gg d$ and lie in the $2d$ neighborhood of the finite group $H$. A bounded number can fit by ordinary Euclidean packing.

### Superlinear depth

For each large $n$ there is a single $W_n\in\mathcal W_n$ with $\operatorname{dist}(W_n,H)\gg D_n$, by (12) and the letter quotients. Take levels $n_1<\cdots<n_s$ with gaps at least $b$ and $D_{n_{j+1}}\le \delta D_{n_j}$ for a sufficiently small fixed $\delta>0$. As in RETURNS, all choices
$$
 W_{n_1}^{e_1}\cdots W_{n_s}^{e_s},\qquad e_i\in\{0,1\},
$$
are genuine suffixes by constructing from right to left with a preceding tile left over at each step. At the first differing choice $n_j$, both remaining products to the right lie within $\delta D_{n_j}$ of $H$. Thus the products from this choice onward are separated by $\gg D_{n_j}$ since $W_{n_j}$ is that far from $H$. The identical earlier left factor has bounded inverse, being the quotient of two actual suffix products. Hence the full $2^s$ products are separated by $\gg D_{n_s}$ within distance $D_{n_1}$ of $H$.

The no-plateau result lets us select such levels in any interval of $J$ consecutive late levels with $s\gg J$, by taking a sufficiently large fixed stride. The Assouad bound in $K^{-1}x_*$ gives $2^s\ll_\varepsilon (D_n/D_{n+J})^\varepsilon$ for every $\varepsilon>0$. We conclude that
$$
 \lim_{J\to\infty}\inf_{n\ge n_0}
 \frac{\log D_n-\log D_{n+J}}{J}=+\infty. \tag{15}
$$

## 10. Excluding the binary hierarchy on an arm

We finish assertion 2 of §9. Use the elementary operations of §6 and measure an intermediate pair by its maximum distance to $H$. Intermediate distances tend to zero since the number of operations is bounded, the initial generators tend to $H$ and $H$ is a group. They are positive since a pair in $H$ would give the next complete pair in $H$. By (12) and (15), arbitrarily large factors of decrease must occur in one elementary operation. Swaps and multiplications cannot do this since their inverses are uniformly Lipschitz near the finite group. Thus along a subsequence we have one fixed power operation
$$
 (A_i,B_i)\longmapsto (X_i,Y_i)=(A_i^d,B_i),
 \qquad (A_i,B_i)\to(A,B)\in H^2
$$
where the ratio of the new error to the old one tends to zero. Write $n_i$ for the starting level of that transition. Both target pairs generate $H$ by §9. The same differential as in §6, now over the reals, forces $A$ nonscalar and $A^d$ scalar. Here and below we keep determinant-one lifts, so this scalar may be $-I$. In particular $B$ is nonscalar because $A^d,B$ generate the group containing $A$.

Write $X_*=A^d$, $Y_*=B$. Put
$$
 \delta_i=\max(\|X_*^{-1}X_i-I\|,\|Y_*^{-1}Y_i-I\|).
$$
After passing to a subsequence, the relative errors divided by $\delta_i$ tend to a pair $E,F$ of traceless matrices. Write $r$ for the order of $B$, and let $\Pi$ be the average of the conjugations by $I,B,\ldots,B^{r-1}$. As $X_*$ is scalar and $X_i$ commutes with $A_i$, the limit $E$ commutes with $A$. Its traceless centralizer agrees with that of $B$ since the two are nonscalar rotations in the same coordinates. Thus $\Pi E=E$.

Again $(E,\Pi F)\ne(0,0)$. Otherwise $X_i=X_*+o(\delta_i)$ and $Y_i^r=I+o(\delta_i)$. The matrix
$$
 C_i=\frac1r\sum_{t=0}^{r-1}Y_i^t B^{-t}
$$
tends to $I$ and satisfies $Y_i C_i=C_i B+o(\delta_i)$ by telescoping. Consequently both post-step matrices are within $o(\delta_i)$ of $C_i H C_i^{-1}$, and the bounded remaining operations give the same estimate for the level-$(n_i+1)$ generators. The legal-product estimate of §9 gives this for all of $F_{n_i+1}$. Since it contains $H$, separation forces $C_i h C_i^{-1}=h+o(\delta_i)$ for each $h\in H$. This contradicts the definition of $\delta_i$.

Finally, fix $J$ and pass to a subsequence fixing the remaining operations of this transition and the next $J$ transitions. The integer count matrix $N$ of the list is invertible with $\|N^{-1}\|\le e^{c(J+1)}$, since the inverse matrices for the finite set of single operations are bounded. The projection of the two limiting relative errors divided by $\delta_i$ at the output is $N(E,\Pi F)^{\mathsf T}$ as in (8). Its norm is at least $e^{-c(J+1)}\|(E,\Pi F)\|$. The targets are in the fixed finite $H$, so the errors relative to them measure the distances to $H$ for all sufficiently late members of this subsequence. Hence by (12),
$$
 D_{n_i+1+J}\gg e^{-c(J+1)}\delta_i,\qquad
 D_{n_i+1}\ll\delta_i.
$$
The second estimate uses the bounded number of operations left in the starting transition. The implicit constants are independent of $J$. We obtain arbitrarily late windows of every fixed length $J$ with logarithmic gain at most $c(J+1)+O(1)$. This contradicts (15).

Thus both the horizontal digit language and the vertical basis-change language at the selected configurations face a binary hierarchy obstruction. Neither is known here to admit such a hierarchy in general.

## 11. A smaller column search and a sharper comparison

This separate elementary argument applies at an arbitrary two-sided cut, with no triple or dimension assumption. Write $\rho=-\eta$, $a=w_0$, $\delta=\theta-a$, and let $M$ be the supremum of $\theta+\rho$ over every shift of the given word. For alphabet bound $B$, $M\le B+2$. Use the height $H(z)=\max(|s|,|t|)$ for a column $z=(s,t)^{\mathsf T}$.

**Reduction.** Transport an arbitrary nonzero integer column in either direction by the inverse digit changes of basis. Its product $D(z)$ stays fixed, and so does its evaluation by any simultaneously transported row. At some cut the transported column $z'$ satisfies
$$
 H(z')^2\le M D(z). \tag{16}
$$
If its orbit does not contain a multiple of $e_1$, the same choice satisfies $H(z')<2D(z)$.

Indeed a column on an axis gives a multiple of $e_1$ at that or a neighboring cut, and then (16) is immediate. Otherwise find a sign crossing. When the two coordinates have the same sign, make them positive by a global sign. Moving forward sends $(s,t)$ to $(t,s-at)$, decreasing the sum of absolute values as long as the new coordinates still have the same sign. For opposite signs, move backward by $(s,t)\mapsto (a's+t,s)$ with $a'$ the preceding digit. As long as signs stay opposite, the same sum strictly decreases. Thus at a suitable cut we have
$$
 s,t>0,\qquad u=at-s>0,
$$
and the next column is $(t,-u)$. Use the smaller of the two heights, namely $H_*=\max(t,\min(s,u))$. With $x=s/t$, $m=\min(x,a-x)$, one gets
$$
 \frac{H_*^2}{D}=\max(1,m)^2
 \left(\frac1{x+\rho}+\frac1{\theta-x}\right).
$$
For $m\le1$ use convexity on $[0,a]$ to bound the parentheses by the larger endpoint value. The two values $1/\rho+1/\theta$ and $1/(a+\rho)+1/\delta$ are precisely $\theta+\rho$ at the preceding and following cuts. For $m\ge1$ bound the parentheses by $2/m$, giving at most $2m\le a$. This proves (16). Moreover
$$
 D=\frac{t}{(s+\rho t)^{-1}+(u+\delta t)^{-1}}
 > \frac{t\min(s,u)}2\ge \frac{H_*}2,\qquad D>\frac{su}{a}. \tag{17}
$$
The last inequality drops both positive tail terms from the two denominators.

**Comparison.** For the simultaneous cuts of a bounded-digit irrational $x$, now take $M$ over that entire invariant set. Formula (16) gives $D(z)\ge1/M$, with equality in the infimum by using $e_1$. Thus [PROJECTIVE (1)](PROJECTIVE.md#1-an-exact-minimum-for-each-fixed-exponent) at depth zero gives $c(x)=1/M$. Applying (16) to [PROJECTIVE (2)](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone) gives
$$
 \boxed{\displaystyle c(x)d(K)\ \le\ C_p(x)\ \le\ 2d(K).} \tag{18}
$$
Indeed the transported row still lies in $K$ and the change of representative only introduces a $p$-adic unit. In particular the lower estimate $d(K)/(B+2)$ suffices when the tail digits are bounded by $B$.

### Exact floor tests

Fix a word on $1,\ldots,B$ and a row. To test through depth $N$, at **each** shifted cut carry the corresponding row $r$. The following list of tests is sufficient and necessary. For each indicated primitive $z$ set $j=\min(N,v_p(rz))$, $q=p^j$. Reject if either test exceeds $B$.

* For $z=e_1$ test $\lfloor q\theta\rfloor+\lfloor q\rho\rfloor$.
* For $z=(s,t)^{\mathsf T}$ with $s,t,u=at-s$ positive integers and $\gcd(s,t)=1$, choose any $c$ with $sc\equiv-1\bmod t$. Test
$$
 \boxed{\displaystyle
 \left\lfloor\frac qt\left(\frac1{u+t\delta}-c\right)\right\rfloor
 +\left\lfloor\frac qt\left(\frac1{s+t\rho}+c\right)\right\rfloor.} \tag{19}
$$
It suffices to test the second case with
$$
 su(B+1)<aq,\qquad
 H_*<2q/(B+1),\qquad H_*^2<M q/(B+1). \tag{20}
$$
Use any available upper bound for $M$, in particular $B+2$. For a transverse $2$-adic triple after the first level has passed, (5) gives the improved $M\le(B+2)/2$. Since $s+u=at$, $su\ge at-1$, the first filter also implies $t<q/(B+1)+1/a$.

Here is the proof. For a basis with first column $z$ at depth $j$, the gap of its inverse images of the two endpoints has absolute value $q/D(z)$. A witness for (1) therefore requires $D(z)<q/(B+1)$. At the first failing level one may assume $z$ primitive in $\mathbb Z^2$. Indeed a common prime factor would have to be $p$ by the determinant. If $p\mid z$, $z/p$ lies in the preceding lattice, and in coordinates of a basis there divide out any common factor to make it primitive in that lattice. It can then be completed to a basis at depth $j-1$. The new gap is at least $p$ times the former one, hence exceeds $B+2$. Orient the gap positively by a sign and translate to put the backward point in $(-1,0)$. This gives an earlier witness, a contradiction.

Transport a first witness along with the cut. By §11's reduction the first column is either $e_1$ up to sign, or can be placed just before a sign crossing, when (16) and (17) imply (20). The test uses the column **before** the crossing even if the smaller height occurs just after it.

For a primitive column $z$ in the lattice, choose an ordinary unimodular completion $G=(z,w)$. Then $(z,qw)$ is a basis of the whole lattice by inclusion and equal index. Orient $w$ so $\alpha=G^{-1}\theta>\beta=G^{-1}\eta$. After scaling by $q$, translation by $-\lceil q\beta\rceil$ is the unique integral translation placing the backward point in $(-1,0)$. Thus a witness with this first column exists precisely when
$$
 \lfloor q\alpha\rfloor+\lfloor-q\beta\rfloor>B.
$$
Other completions differ by signs and translations. A failure persists when $q$ is multiplied by $p$ and the column still belongs to the deeper lattice, since $\lfloor px\rfloor\ge p\lfloor x\rfloor$. This justifies choosing the maximal $j$. For (19) take $w=((1+sc)/t,c)^{\mathsf T}$, giving determinant $-1$. Direct inversion gives (19). Conversely each rejection is an actual basis witness.

### How much of the word is needed

Both floor tests are determined by $a$ and $m$ digits on either side when $F_{m+1}>p^N$, where $F_1=F_2=1$ are Fibonacci numbers. Indeed the first floor in (19) can change only at a rational $\delta$ of denominator at most $q$. At an integer value $l$,
$$
 \delta=\frac{q-u(lt+qc)}{t(lt+qc)}.
$$
The numerator is divisible by $t$ since $uc\equiv1\bmod t$, and $0<lt+qc=q/(u+t\delta)\le q$. For the second floor use the same calculation with $s,-c$ in place of $u,c$. The $e_1$ test is immediate. A length-$m$ continued-fraction cylinder for either tail has convergent denominator at least $F_{m+1}$. Its endpoints are Farey neighbors, so any rational strictly inside has denominator exceeding this bound, by expressing its primitive column in the unimodular endpoint basis. The floor tests are thus constant on the interior. This is an exact finite-window rule for the digits, together with a row modulo $p^N$.

For example at $p=2$, $B=16$ only $e_1$ needs testing through depth 3 by (20). At depth 4 every additional first witness has $H_*=1$, hence is $(1,1)$ or $(1,-1)$ up to shifts and signs. The [finite audit](search/direction_search/check_crossing.py) compares the first failing level with an independent enumeration in lattice coordinates on sample periodic words. It checked 852 residue cycles at $p=2,3,5,7$, including 1,335 cycle depths and 29,345 local checks of the digit-window rule. The script uses the larger bound $B+2$ and includes possible first columns nonprimitive in the ambient lattice on the enumeration side. This is a consistency check, separate from the argument above.

## 12. A quantitative finite-block entropy lemma

This strengthens the information argument of [ENTROPY-AUDIT](ENTROPY-AUDIT.md). All entropies and logarithms here are natural. There is no stationarity, infinite continuation or compactness hypothesis in this lemma.

Fix $A\ge1$, a prime $p$, $0<\delta\le1$ and $K<\infty$. For a block length $m$ set
$$
 a=\lfloor\log_p(1/\delta)\rfloor,\quad D=2a+1,\quad M=(A+1)^m,\quad
 N=\min\{k>D:p^k>1024 M^8/\delta^2\},\quad
 R=\max(16 M^4,p^{(N+D)/2}).
$$
Thus $N=O(m)$ and $R=\exp(O(m))$. For nonempty collections $\mathcal W_m$ of words of length $m$ on $\{1,\ldots,A\}$ put $d(m)=\log|\mathcal W_m|$.

Suppose that for sufficiently large fixed integers $L$ and all sufficiently large $m$ the following hold.

* Every word of $\mathcal W_{Lm}$ is a concatenation of $L$ words of $\mathcal W_m$. For each such long word attach one chain of primitive projective rows $Y_0,\ldots,Y_L$ with $Y_{i+1}=Y_i P(W_i)$ for its consecutive blocks $W_i$, where $P$ is the continued-fraction matrix product.
* At every entrance $Y_i$, $0\le i<L$, one has $H(z)^2|Y_i z|_p\ge\delta$ for nonzero integral columns of height at most $R$.
* Over the attached chains at all $L+1$ positions together, the log number $r$ of different row residues modulo $p^{N+D}$ satisfies
$$
 r\le K(d(m)+\log(m+1)). \tag{21}
$$
Here $K$ is independent of $L$. In fact only one sufficiently large $L$ depending on $p,\delta,K$ is needed.

**Conclusion.** For such an $L$ there is a constant $0<\theta<1$ with
$$
 \frac{d(Lm)}L\le \theta d(m)+O(\log(m+1)). \tag{22}
$$
If $d$ is subadditive or nondecreasing, it follows that $d(n)=O(n^{1-\kappa})$ for some $\kappa>0$.

### An inequality for a single finite increment

On the cyclic group of order $Q=p^D$ let $X'=uX+B$ with $u$ a fixed unit. Suppose some value of $X$ has probability zero. For $b=B\bmod p$, every $0<\varepsilon<1$ satisfies
$$
 H(b)\le\varepsilon\{H(X)+H(X')\}+A_\varepsilon e,\qquad
 e=I(X;B)+I(X';B), \tag{23}
$$
where $H$ on random variables denotes entropy, and one may take
$$
 A_\varepsilon=1+4Q^2\{1+\log(p-1)+2\log2+\log(1/\varepsilon)\}.
$$
The term with the **actual entropies** on the right, in place of a constant error per digit, is useful for sublinear information.

Write $q=1-\max_v\Pr(b=v)$, and let $s$ be the sum of the two corresponding mode errors of $X,X'$. Then $q\le s$, since when both variables are modal, $b$ has one fixed value. First we show $q\le4Q^2e$. Let $\mu,\nu$ be the laws of $uX,X'$ and let $\tau_v$ denote translation. With total variation distance $d_{\rm TV}$, conditioning on $B$ and applying Pinsker's inequality gives
$$
 \mathbb E\, d_{\rm TV}(\tau_B\mu,\nu)^2\le e .
$$
Indeed insert the conditional law of $X'$ given $B$, which is the corresponding translation of the conditional law of $uX$. Use $(x+y)^2\le2(x^2+y^2)$ and $d_{\rm TV}^2\le\mathrm{KL}/2$ with natural logs. For independent copies $B_1,B_2$ the expected squared distance between the two translates of $\mu$ is thus at most $4e$. With probability at least $q$ their difference is a unit, since the sum of squares of the probabilities of $b$ is at most the largest one. A unit translation orders all $Q$ entries of $\mu$ in a cycle. Half the total absolute variation around that cycle is at least the maximum minus the minimum, hence at least $1/Q$ by the missing entry. This proves the claim.

For the probability inequality just used, coarsen to the event where the first mass function exceeds the second. This preserves total variation and can only decrease relative entropy by the log-sum inequality. Binary relative entropy with second parameter fixed has second derivative $1/(x(1-x))\ge4$ in the first parameter, with minimum zero at equality. Integrating twice gives the bound, including boundary values by limits.

For $q>0$ we also have
$$
 q\log(1/s)\le e+2q\log2 .
$$
When $s\ge1/2$ this is immediate. Otherwise the value of $b$ from the two modes is the unique mode. On the complementary event of probability $q$, at least one of $X,X'$ misses its mode. For each variable separately, the information with $B$ is at least its information with this event, hence at least $q$ times the relative entropy of the law conditional on the event from the unconditional law. Project each to its mode indicator. If the conditional off-mode probability is $t$, this relative entropy is at least $t\log(1/s)-\log2$, by the binary entropy formula. The two conditional off-mode probabilities sum to at least one. This proves the display.

Finally $H(b)\le q\{\log(1/q)+1+\log(p-1)\}$ and
$$
 q\log(s/q)\le q\log(1/\varepsilon)+\varepsilon s,\qquad
 s\le H(X)+H(X').
$$
Combining gives (23), with $q=0$ immediate.

### The averaged block law

Choose a long word uniformly from $\mathcal W_{Lm}$, with its assigned chain. Independently select a uniform position $i\in\{0,\ldots,L-1\}$ and write $W=W_i$, $Y=Y_i$, $Z=Y_{i+1}$. In the rest of this proof use $Y[k],Z[k]$ for reductions at depth $k$. Write
$$
 I_*=I(W;Y[N+D]),\qquad t=d(Lm)/L.
$$
Subadditivity of entropy and concavity under averaging give $t\le H(W)\le d(m)$. Knowing the initial residue of the chain and earlier blocks determines the current entrance residue. Hence by the chain rule, and by conditioning also on $i$ before dropping it,
$$
 d(Lm)\le r+L H(W\mid Y[N+D]),\qquad
 I_*\le d(m)-t+r/L. \tag{24}
$$
The laws of $Y[k]$ and $Z[k]$ share $L-1$ out of $L$ mixture components. The remaining initial and terminal laws have entropy at most $r$. Thus for $k\le N+D$,
$$
 |\Delta_k|\le r/L+\log2,\qquad \Delta_k=H(Z[k])-H(Y[k]). \tag{25}
$$
This follows by conditioning on whether the selected component is the exceptional one and bounding the entropy of that indicator by $\log2$.

### Summing increments

For $D\le k<N$ use canonical projective residue charts, fixing one unit coordinate equal to one. Let $X,X'$ denote the next $D$ digits of $Y,Z$ at that depth. Condition on
$$
 C_k=(Y[k],Z[k],P(W)\bmod p^D).
$$
As in ENTROPY-AUDIT the action is $X'=uX+B\bmod p^D$ where $u$ is a unit determined by $C_k$, and $B$ is determined by $Y[k],W$. Indeed the fractional linear formula has unit denominator throughout the input ball, derivative given by the determinant divided by the squared denominator, and remainder zero modulo $p^{k+D}$ since $2k\ge k+D$.

There is a missing value of $X$ for each populated entrance residue, also after further conditioning. For an actual row in that residue, pigeonhole a square of side $\lfloor p^{(k+a)/2}\rfloor$ including its endpoints, obtaining $z\ne0$ of height at most $p^{(k+a)/2}$ annihilated modulo $p^{k+a}$. If $z=p^l z_0$ with $z_0$ primitive at $p$, then $H(z_0)^2|Yz_0|_p\le p^{-l}$, so $l\le a$. The exact kernel of $z_0$ therefore lies in the parent residue. Its depth-$(k+D)$ class would give product at most $p^{a-D}<\delta$. Both column tests are within the prescribed $R$.

Let $J_k=I(X;W\mid Y[k])$ and $e_k=I(X;B\mid C_k)+I(X';B\mid C_k)$. Since $C_k$ includes $Y[k]$ and $C_k,B$ are functions of $Y[k],W$,
$$
 I(X;C_k\mid Y[k])+I(X;B\mid C_k)\le J_k.
$$
The conditional bijection for fixed $C_k,B$ gives
$$
 I(X';B\mid C_k)=H(X'\mid C_k)-H(X\mid C_k)+I(X;B\mid C_k).
$$
Using $H(X'\mid C_k)\le H(Z[k+D]\mid Z[k])$ yields
$$
 e_k\le 2J_k+\Delta_{k+D}-\Delta_k .
$$
Telescope in the $D$ congruence classes of $k$. Since $\sum J_k\le D I_*$, (25) gives
$$
 \sum e_k\le 2D(I_*+r/L+\log2).
$$
Similarly $\sum\{H(X\mid C_k)+H(X'\mid C_k)\}\le 2Dr$, by dropping to conditioning on each individual parent. Apply (23) in each conditional distribution and average. To recover $Z[N]$ from $Y[N],P(W)\bmod p^D$, first pay at most $\log|\mathbb P^1(\mathbb Z/p^D\mathbb Z)|$ for $Z[D]$. Each subsequent digit is determined by the previous ones and $B\bmod p$, since $X\bmod p$ is already known. Therefore
$$
 H(Z[N]\mid Y[N],P(W)\bmod p^D)
 \le O_{p,D}(1)+2D\varepsilon r+2DA_\varepsilon(I_*+r/L+\log2). \tag{26}
$$

### Polynomial multiplicity and contraction

The [two-column calculation](ENTROPY-AUDIT.md#multiplicity-by-two-column-tests) gives $H(W\mid Y[N],Z[N])=O_{A,p,\delta}(\log(m+1))$. Only the finite height bound here is needed. In one fiber choose a fixed realized initial row and a reference word matrix $P_0$. The integer quotients $P(W)P_0^{-1}$ have determinant one, entries at most $2M^2$ and preserve that row modulo $p^N$. Columns of pairwise additive commutators have height at most $16M^4$ and vanish against the row at depth $N$, forcing zero. For trace $2s$ with $s=\pm1$, subtract $sI$. The resulting square-zero matrix has columns killed at depth $\lceil N/2\rceil$ by primitivity and height at most $3M^2$, again forcing zero. These use just the stated choices of $N,R$. The remaining commuting matrices give $O_A(m+1)$ possibilities by the integral trace gap for ratios on a common real eigenline, or boundedly many in the elliptic case.

Decompose $H(W)$ by the input residue and use (26), the bounded cost of the matrix modulo $p^D$, and the multiplicity bound. With (24), this gives
$$
 t\le a_1(d(m)-t)+b_1 r/L+2D\varepsilon r+O_{A,p,\delta,\varepsilon}(\log(m+1)),
 \qquad a_1=1+2DA_\varepsilon,\quad b_1=1+4DA_\varepsilon .
$$
Take $K\ge1$ by enlargement, fix $\varepsilon=1/(8DK)$, then take $L\ge4 b_1 K$. Using (21) yields (22) with $\theta=(a_1+1/2)/(a_1+1)<1$. Along powers of $L$, iteration gives $d(L^i)=O((L\theta)^i)$ since $L\theta>1$ and the logarithmic errors form a convergent weighted sum. For nondecreasing $d$ compare with the next power. For subadditive $d$ use the base-$L$ expansion and sum the geometric bound. Thus one may take $\kappa=-\log_L\theta>0$.

## 13. Application to all invariant cuts with a common constant

Fix $C>0$. Let $\mathcal X_C$ consist of **all** reduced two-sided continued-fraction cuts and primitive projective rows satisfying (2). No cap test is needed here. If this family is nonempty let $P_C(n)$ be its number of distinct length-$n$ blocks, and $N_C(h)$ its number of projective residues modulo $p^h$. The family is shift invariant by unimodular transport. Every digit is at most $A=\lfloor1/C\rfloor$, by testing $e_1$ at the corresponding cut. Thus it lies in a compact bounded-alphabet system and is itself closed.

**Quantitative conclusion.** For some $\kappa=\kappa(p,C)>0$ we have
$$
 \log P_C(n)=O_{p,C}(n^{1-\kappa}),\qquad
 \log N_C(h)=O_{p,C}(h^{1-\kappa}). \tag{27}
$$
Moreover each depth-$h$ residue ball has at most $ \exp(O_{p,C}(j^{1-\kappa}))$ occupied subballs at depth $h+j$, uniformly in $h$. These results use §12 and the short-basis multiplicity argument below. They do not assume BBEK.

In particular for an actual irrational with $C_p(x)>0$ the **recurrent** length-$n$ factors satisfy the first bound with $C=C_p(x)$. Indeed they all occur among the simultaneous limits. The bound here does not count transient factors of the original one-sided expansion.

### Counting by two finite real prefixes

We prove for fixed constants $c_1,c_2$ depending only on $p,C$ that
$$
 N_C(h)\le c_1(h+1)\,P_C(\lceil c_2 h\rceil)^2\qquad(h\ge1). \tag{28}
$$
This is the two-real-prefix version of the elementary lattice multiplicity argument. For one representative of each populated residue at depth $h$, put $q=p^h$ and take a basis of $\Lambda_h$ as in §2. Its normalization by $\sqrt q$ lies in a fixed compact subset of $\mathrm{SL}_2(\mathbb R)$. The transformed pair of endpoints and the new forward row still satisfy (2) by direct substitution, with exactly $C$.

One can make a further **bounded** unimodular basis change to reduce these endpoints. In fact any limit pair is distinct by compactness of the normalized matrices and distinctness of the input endpoints. Its normalized product is at least $C$ on every nonzero integer column, excluding rational endpoints including infinity. Each pair in that compact closure thus has a reducing matrix by the convergent argument of §3. Reduction is open at each such pair, so finitely many matrices suffice. Denote the final basis by $V$. Then $V/\sqrt q$ and its inverse are uniformly bounded, $\det V=\pm q$, and the new reduced pair with row $p^{-h}rV$ belongs to the same $\mathcal X_C$. In particular its word uses the same collection of prefixes we are counting.

Separate the two determinant signs. Group the bases by the first $\lceil c_2 h\rceil$ digits of the input and output forward endpoints. Choose $c_2$ so large that within one group the respective inputs, and likewise the respective outputs, differ by at most $\epsilon=q^{-10}$. This follows from the Fibonacci bound for continued-fraction cylinder diameters. The number of groups is at most twice the square in (28).

Choose a reference $V_0$ in a group, let $L=(1,-\theta_0)$ for its input endpoint, and for each matrix in that group put
$$
 Q_i=V_i\operatorname{adj}V_0,\qquad
 \det Q_i=q^2,\quad \|Q_i\|\ll_C q .
$$
The transformed real row $(1,-\theta_i)V_i/\sqrt q$ is a bounded scalar multiple of $(1,-\theta_i')$, where $\theta_i'$ is the output endpoint. Hence
$$
 L Q_i=q\{\lambda_i L+O_C(\epsilon)\},\qquad |\lambda_i|\ll_C1 .
$$
Indeed replace $\theta_i$ by $\theta_0$ at cost $O_C(\epsilon)$ in the normalized product, replace $\theta_i'$ by $\theta_0'$ and multiply by $\operatorname{adj}V_0/\sqrt q$. The reference real line obeys $H(z)|Lz|\ge C/2$ on nonzero integer columns by (2).

Each column $z$ of the integer matrix $Q_iQ_l-Q_l Q_i$ has $H(z)|Lz|\ll_C q^4\epsilon$. Thus for all sufficiently large $h$ all the $Q_i$ commute **exactly**. If $\operatorname{tr}(Q_i)=2s q$, $s=\pm1$, then $(Q_i/q-sI)^2=0$. Applying $L$ shows $|\lambda_i-s|\ll_C\sqrt\epsilon$. Each column of $Q_i-sqI$ now has $H(z)|Lz|\ll_C q^2\sqrt\epsilon$, so $Q_i=sqI$. All remaining nonscalar matrices are semisimple.

If there is a nonscalar member, use its two eigenlines over a splitting field of $\mathbb Q_p$ to diagonalize all matrices simultaneously. On a fixed one of those lines each eigenvalue has valuation in $\{0,\ldots,2h\}$. Indeed both eigenvalues of an integral matrix are integral at $p$, and the valuations sum to $2h$. If unequal, the smaller is the valuation of the integral trace, and if equal, both are $h$. Group by this one chosen valuation. For two matrices $Q_i,Q_l$ in a common group, the ratio $Q_i Q_l^{-1}$ has determinant one and both eigenvalues of valuation zero. Its rational trace is therefore integral at $p$, and it is integral away from $p$ since the denominator divides $q^2$. The trace is a bounded integer by the compact real normalizations. For each trace there are at most two matrices with these fixed eigenlines and determinant one. Dividing by one reference matrix in each valuation group gives $O_C(h+1)$ matrices in total. If all are scalar the estimate is immediate.

The map $V_i\mapsto Q_i$ is injective. Also $V_i$ determines the lattice, hence the primitive projective residue by its kernel. Absorbing the finitely many small depths into $c_1$ proves (28).

### Applying the entropy lemma

Take $\mathcal W_m$ to be the blocks of $\mathcal X_C$, $d(m)=\log P_C(m)$ and $\delta=C/2$. A realizing cut for each length-$Lm$ word supplies an entire row path with the required height bound by $D(z)\le2H(z)^2$. By (28) and $N+D=O_{p,C}(m)$, the log number of possible row residues is at most
$$
 O_{p,C}(\log(m+1))+2d(\lceil c_2(N+D)\rceil)
 \le K(d(m)+\log(m+1)).
$$
The second inequality follows by subadditivity and monotonicity of $d$. All constants are independent of $L$. Section 12 now gives (27) by (22) and (28).

For the relative statement use the **same** short basis $U$ for each row in a depth-$h$ ball. Their transformed rows $p^{-h}rU$ have distances multiplied by $p^h$. Each is taken to a row of $\mathcal X_C$ by one of the fixed finite reducing matrices above. These act isometrically on the projective residues. Thus the desired count is bounded by a fixed multiple of $N_C(j)$. This also supplies the local dimension input for §6 at invariant two-sided cuts.

## 14. A bounded choice of bases with few factors

At the simultaneous three-real and three-$p$-adic configuration in §8, the changes $T_h$ along each arm can be chosen so that their number of distinct length-$n$ words is
$$
 \exp\big(O(n^{1-\kappa})\big)
$$
with the same positive $\kappa$ as in §13. This also bounds the number of length-$n$ extensions of any one preceding word. The choice matters for this **upper** bound, since arbitrary independent changes of signs in the bases could insert additional information.

First the real matrix smallness in §8 for this configuration follows directly from §13. For any fixed bound $D$, consider the closure $\mathcal K_D$ of **all** normalized determinant-one bases on the three arms with norm at most $D$. The transformed real endpoints in each of the two marked pairs admit one of finitely many unimodular reductions into $\mathcal X_C$, by the compactness argument of §13. Each of the three transformed real lines consequently ranges over a finite union of projective images of forward or backward endpoints of $\mathcal X_C$. The backward words have the same factor counts by reversal. On these sets the argument with stopping cylinders in §8 applies using the shift invariance of $\mathcal X_C$ and the growth bound (27). In a ball of radius $R$ the covering count at radius $r<R$ is at most
$$
 \exp\big(O((1+\log(R/r))^{1-\kappa})\big).
$$
Indeed the tail after stopping requires at most $O(1+\log(R/r))$ additional digits by the Fibonacci bound. The same estimate for $\mathcal K_D$ follows by the three-line inverse bound of §8. Passing to the closure costs only a fixed change in radii. Thus §§8–10 at these cuts can all be obtained without the general one-real-line BBEK input.

Choose $D_0$ large enough that each lattice has some normalized basis with norm $\le D_0$. Take $D\in(D_0,D_0+1)$ outside the norm image of $\mathcal K_{D_0+1}$. This is possible since that compact image has upper box dimension zero, and the chosen cutoff has a positive gap from all these norms. Distinct bases of one normalized lattice in $\mathcal K_D$ have a fixed positive minimum separation. Indeed they differ by right multiplication by a nonidentity element of $\mathrm{SL}_2(\mathbb Z)$ and all inverses are bounded. Partition $\mathcal K_D$ into finitely many relatively clopen pieces of smaller diameter. One can use coordinate cuts outside the compact coordinate projections, each of dimension zero. Order the pieces once and for all. In each lattice select the unique candidate in the first piece containing one.

For starting indices $i$ and lengths $n$ consider the relative sublattice
$$
 L_{i,n}=U_i^{-1}\Lambda_{i+n}(r)
        =\Lambda_n(p^{-i}rU_i)\subset\mathbb Z^2 .
$$
This lattice determines all the intermediate relative lattices. In fact $L_{i,j}=L_{i,n}+p^j\mathbb Z^2$ for $0\le j\le n$ since the quotient is cyclic of order $p^n$. If $L_{i,n}=L_{i',n}$ and the normalized starting matrices $M_i,M_{i'}$ are sufficiently close, then the same $n$ successive changes must be chosen. To see this, $R=M_{i'}M_i^{-1}$ is close to identity and for each $0\le j\le n$ maps
$$
 p^{-j/2}M_i L_{i,j}\quad\text{onto}\quad p^{-j/2}M_{i'} L_{i',j}.
$$
By the gap at $D$ these maps and their inverses biject the bounded candidate bases at all these positions. They preserve their partition labels by uniform separation of the finitely many compact pieces. Thus the selected matrices satisfy $M_{i'+j}=RM_{i+j}$ throughout. Taking quotients proves equality of the step words.

It follows by a fixed finite cover of the possible starting matrices that each relative terminal lattice contributes at most a constant number of words. The rows $p^{-i}rU_i$ are contained in a fixed finite union of projective unimodular transforms of the row projection of $\mathcal X_C$, by the reduction argument of §13. Thus the number of terminal lattices is $O(N_C(n))$, proving the bound. Together with §§9–10 this gives, under the stated structure input, a separate word of subexponential growth and complexity limsup at least $3/2$ on every arm.

## 15. A rank loss for arbitrary bounded rules at marked returns

Here the rules need not decompose into elementary operations. The extra hypothesis is that the limiting matrix group $H$ is trivial, either in the $p$-adic projective group of §6 or the real matrix group of §9. Below we give ways to arrange this by marking returns. The proof adapts the commuting-kernel argument of [DIRECTIONS5 §3](lifting/DIRECTIONS5.md#3-an-exclusion-that-tolerates-singular-letter-count-matrices) to varying rules with any fixed number of types.

Let there be $d\ge2$ tile types at each level. Assume:

* Each new tile is a specified nonempty list of at most $b_0$ old tiles, lengths of the shortest tiles tend to infinity, and there are actual occurrences of tiles of arbitrarily high levels.
* After a fixed number of levels all images have a common terminal list containing all earlier types with predecessors. In the horizontal application assume also that at every level two tiles do not commute, as in RETURNS.
* The limiting group $H$ is trivial.

Let $M_n$ be the $d$-by-$d$ incidence matrix of the transition out of level $n$, with the new words as rows. There is a fixed $l$ such that for every sufficiently late $n$,
$$
 \boxed{\operatorname{rank}_{\mathbb Q}(M_{n+l-1}\cdots M_n)\le d-2.} \tag{29}
$$
In particular no such binary hierarchy is possible, since nonempty images give products with no zero rows. In three types every sufficiently long product must have rank one. No rank loss is claimed here for arbitrary unmarked hierarchies with nontrivial $H$.

### Near identity

With a trivial limiting group the tile transfers tend to identity. Use projective coordinates over $\mathbb Q_p$, or ordinary matrix entries over $\mathbb R$, and let $\epsilon_n$ be the maximum distance of the tile transfers from identity. These numbers are positive. In the horizontal case the entries of a nonempty positive word product cannot be projectively scalar. In the vertical case no nonempty legal block has scalar transfer. We have
$$
 \lim_{J\to\infty}\inf_{n\ge n_0}\frac{\log(\epsilon_n/\epsilon_{n+J})}{J}=+\infty. \tag{30}
$$
For horizontal transfers use (6) with $h_n$ now the identity depth. The proof of (6) used the three tracked rows and the finite-alphabet hierarchy of RETURNS, with no restriction to two types. For real transfers use (12) and (15). The suffix, chain and plateau arguments of §9 up to (15) likewise work for $d$ types. In particular, the quotients of common suffixes supply every tile, and the number of marked generators in an individual formal product in (14) is bounded independently of $d$. Section 10 is not needed here.

Represent a tuple close to identity by its deviations $x=(x_1,\ldots,x_d)$ in local coordinates. For projectivities normalize the top-left entry to one and use the three remaining deviations. For real matrices one can use the four entries of the difference from identity. A rule with count matrix $M$ acts by an analytic map $F$ with
$$
 F(0)=0,\qquad F'(0)=M\otimes I .
$$
Here $I$ acts on the coordinates of a single matrix. Both statements follow by differentiating products at identity. Uniformly over the finite rule list,
$$
 F(x)-F(y)=(M\otimes I)(x-y)
             +O\big((\|x\|+\|y\|)\|x-y\|\big). \tag{31}
$$
This follows by expanding the products, and in the projective chart by dividing by units near one.

An invertible $M$ bounds $\epsilon_{n+1}/\epsilon_n$ from below by a fixed positive number, by (31). Therefore arbitrarily long runs consisting entirely of invertible matrices would contradict (30). There is a bounded gap to the next singular transition at all late levels.

### A one-dimensional kernel

Suppose (29) fails. There are arbitrarily long, arbitrarily late products of rank at least $d-1$. Every subproduct has that property. Take a singular transition within bounded distance of the beginning, leaving unboundedly many subsequent levels. On a subsequence the singular rule is fixed, with matrix $M$ of rank $d-1$. Let $v$ span its kernel, with integer entries, and choose an index $s$ with $v_s\ne0$.

For each small input tuple at this transition, choose a matrix $B$ near identity whose $v_s$th power is the $s$th input. Negative exponents are allowed in this auxiliary comparison. Such a root exists locally, since the power map has invertible derivative $v_s I$ in characteristic zero. Equivalently use the convergent matrix logarithm near identity and exponentiate after division by $v_s$, taking the input sufficiently close to identity also at $p=2$. In the projective case take a near-identity representative first. The tuple of powers $(B^{v_i})_{i=1}^d$ has coordinates $y\to0$ and maps exactly to identity, since its entries commute and $Mv=0$. Its $s$th component agrees with the corresponding input, so $(x-y)_s=0$.

The map $M\otimes I$ is bounded below on this coordinate subspace. Applying (31) with $F(y)=0$ shows that the output has size comparable to $\|x-y\|$ and has distance $o(\|F(x)\|)$ from the image of $M\otimes I$. Normalize each nonzero output to norm one by a scalar in the ground field. Pass to a convergent subsequence with limit $w\ne0$ in that image.

### The next window

Fix $J$. On a further subsequence the following $J$ rules are fixed, with product count matrix $N$. The rank condition gives $\operatorname{rank}NM=d-1$, so $N$ is injective on $\operatorname{im}M$. Uniformly for such windows,
$$
 \|(N\otimes I)w\|\ge e^{-cJ-c}\|w\|.
$$
For example take $d-1$ independent columns of the fixed $M$ as a basis of its image. Their images by $N$ have integer entries of ordinary absolute value at most $e^{O(J+1)}$. Some square minor of order $d-1$ is a nonzero integer. Its real absolute value is at least one and its $p$-adic norm is at least $e^{-O(J+1)}$. The adjugate estimate gives the displayed bound in both fields.

Applying the fixed window to the normalized output and taking the limit in the linear approximation gives $(N\otimes I)w$ after scaling by the same scalar as at its entrance. The error tends to zero for each fixed $J$. Thus we have arbitrarily late length-$J$ windows with $\log(\epsilon_n/\epsilon_{n+J})\le cJ+O(1)$, with constants independent of $J$. This contradicts (30).

### Making the limiting group trivial

**Horizontal.** Adjoin a projective matrix phase modulo $p^2$ to the central digit sequence, with the phase multiplied on the right by each digit matrix. Take a minimal two-sided subsystem with the jointly transported three rows. Mark visits to any one occurring phase. These visits have bounded gaps by minimality. The word of consecutive first returns is a uniformly recurrent word on a finite alphabet of digit blocks. Indeed any finite string of returns is specified by a finite block of digits and phases, including its endpoint phase, so it occurs with bounded gaps. The return blocks form a prefix code since the phase is determined by the intervening digits. Every product between marks is the identity projectively modulo $p^2$. The group $H$ of any hierarchy of these returns is finite by the three-line argument, and lies in the projective kernel at depth two. This kernel has no nonidentity torsion. For example lift a nontrivial element as $I+T$ with $T\equiv0\bmod p^2$, choose a row it moves and apply [RETURNS (6)](RETURNS.md#the-boundary-and-its-possible-rows) to every positive power. Thus $H$ is trivial. Distinct noncommuting return words retain noncommutation in the digit coding by prefix uniqueness.

**Vertical.** Take a minimal two-sided subsystem of the limiting lattice-change words together with their normalized real basis matrices in $\mathcal K_D$. Mark visits to one nonempty sufficiently small relatively clopen region of the matrix coordinate, available by §14. The marks again have bounded gaps and the coded first returns are uniformly recurrent. All matrices between marked boundaries are of the form $x^{-1}y$ with $x,y$ in the same region. Choose it sufficiently small that these products have positive trace. The whole intersection group $H$ of suffix limits is then in a fixed neighborhood with trace bounded strictly above zero. A nontrivial finite subgroup of $\mathrm{SL}_2(\mathbb R)$ is conjugate to a cyclic rotation group and contains an element of nonpositive trace. Hence $H$ is trivial. In this application one can work directly with the products of coded returns. No unique parsing assumption on unmarked matrix words is needed, since actual consecutive returns specify their own parsing.

Neither induced word can be periodic, since its concatenation would give a periodic sequence in the respective limit language. The horizontal language has no periodic points by §4 and the vertical one has bounded powers by §9. Thus (29) restricts nonperiodic minimal systems on both sides.

## 16. A subexponential decision algorithm in the exponent depth

Fix $p,B$ and $1\le k\le p+1$. The following finite problems through depth $N\ge1$ have deterministic bit complexity
$$
 \exp\big(O_{p,B}(N^{1-\kappa})\big) \tag{32}
$$
for some $\kappa(p,B)>0$.

* Is there a two-sided digit word on $1,\dots,B$ admitting $k$ projective rows distinct modulo $p$, all passing the basis cap test (1) at every cut through depth $N$?
* Is there such a word which is uniformly recurrent and nonperiodic?

The bound uses the [finite quantitative estimates](QUANTITATIVE-DIMENSION.md) in addition to §11. Its constants need not be useful for computations. The overlap graph below gives exact small tests without estimating any of these constants. In particular at $k=3$ the second question is necessary for an infinite trivalent solution by §4. The thresholds here concern the finite simultaneous row problem.

### A finite graph with variable word lengths

Write $\sigma_q$ for the shortest prefix with continued-fraction denominator at least $q$, taking the empty word for $q=1$. Use $q=p^n$ at level $n$. If $L,R$ are the stopped left and right tails reading **away** from a central digit $a$, and $\mathbf r$ is an unordered $k$-tuple of projective row classes modulo $q$ transverse modulo $p$, make an edge
$$
 (L,\sigma_q(aR),\mathbf r)
 \quad\xrightarrow{\ a\ }\quad
 (\sigma_q(aL),R,\mathbf r H(a)).
$$
We retain the edge exactly when the tests of §11 hold at the central digit for every row through depth $n$. The floors are constant on the open cylinders once the two stopped denominators reach $q$. Prepending a digit cannot decrease a continuant, so both indicated prefixes exist.

Every admissible word with rows supplies a bi-infinite path. Conversely along such a path the two words in each vertex are the corresponding stopped prefixes of the actual infinite tails, with the digit at that vertex included on the right. For instance the future word obeys $F_i=\sigma_q(a_iF_{i+1})$. Iterating until $a_i\cdots a_{i+l-1}$ has denominator at least $q$ gives $F_i=\sigma_q(a_i\cdots a_{i+l-1})$, since a discarded suffix cannot change the earlier stopping prefix. The past works in reverse. The row transition is invertible, so there are only finitely many paths with any given bi-infinite label sequence. This also tracks individual rows if their order changes.

For the first decision retain all edges inside cyclic strongly connected components. For the second retain just those inside components with internal branching, meaning at least two outgoing internal edges somewhere. Nonemptiness is the decision in each case. Indeed any cycle supplies a two-sided path. A uniformly recurrent nonperiodic label cannot be carried entirely by a simple cycle in its positive tail, and every positive tail eventually stays in a component. In the other direction two distinct first-return loops from a branching vertex with different first edges admit arbitrary concatenations. Feed them any uniformly recurrent aperiodic binary sequence, for example an irrational rotation coding. This gives a uniformly recurrent nonperiodic edge path by unique return parsing. Its labels are uniformly recurrent and must be nonperiodic by the finite path multiplicity. These tests of existence do not require retaining edges that occur solely on transitions between components.

### Lifting only the retained edges

Initialize at $n=0$ with a single vertex, one loop per digit and no row information. If $k=p+1$ we may use only digits $a\le B/p$ from the start because one row annihilates $e_1$ modulo $p$. Each retained edge of the next graph projects by truncation and row reduction to a retained edge of the preceding graph. For cycles this follows by projecting a cycle through the given edge. For branching components the projection of the whole component lies inside one component, which must branch since the original component supports a nonperiodic label word.

For each retained old edge, extend the left word by following predecessor edges from its source and the right word by following successor edges from its target. On either side, after reading a prefix $U$ along such a walk, concatenate the old stopped word there and try to stop at $q$. At most $O_p(1)$ extra edges suffice since the denominator of a concatenation is at least the product of the two denominators and the old stopping value was $q/p$. Each side has bounded degree independently of $n$. Indeed, from a vertex with known future $\sigma_q(aR)$, the first digit is fixed and deleting it leaves an initial segment of $R$ of denominator at least $q/(B+1)$. At most $O_B(1)$ more digits give $R$ and hence the edge. The other direction uses the known past and inverse row transport. At level zero the degree is also bounded.

Consequently there are only $O_{p,B}(1)$ extension pairs per old edge, and all necessary pairs occur in this list by projection. Combine these with the $p^k$ row lifts, or $\binom{p+1}{k}$ initial choices. The earlier central tests are inherited, so only the columns annihilated modulo $q$ require new tests. After the tests take the component restriction again. The construction contains every component needed for the decisions and adds no spurious paths, by the overlap argument.

### Counting the tests and the retained graph

On an actual accepted path at level $n$, for each cut and row one has
$$
 D(z)\ge p^j/(B+2)\qquad
 (0\ne z\in\Lambda_j(r),\ 0\le j\le n). \tag{33}
$$
Otherwise make the column primitive in this lattice by dividing out its content in lattice coordinates. Complete it to a basis there. The gap exceeds $B+2$, giving a witness by §11 after orientation and translation. Since $D(z)\le 2H(z)^2$, every retained old row at level $n-1$ gives shortest sup height at least $\sqrt{q/(2p(B+2))}$ in $\Lambda_{n-1}$ and hence in the new sublattice $\Lambda_n$. This applies to **all** candidate lifts, before testing them. At the initial level use the ordinary integer lattice.

For each candidate row reduce a basis of $\Lambda_n$ by the two-dimensional nearest-integer algorithm. The shorter reduced vector has length $\gg_{p,B}\sqrt q$, and the reduced angle and determinant give both lengths $O_{p,B}(\sqrt q)$. The work is polynomial in $n+1$. Indeed after reducing $w$ against $v$ to $w'$ we have $2|\langle v,w'\rangle|\le\|v\|^2$. If the next swap occurs but $\|w'\|^2>\|v\|^2/2$, the next projection coefficient has absolute value at most one when rounded. The new remainder then has length at least $\|w'\|$ and no further swap is needed. All earlier swaps reduce the shorter length by a factor at least $\sqrt2$. Start with the triangular basis of entries bounded by $q$ obtained by solving one row coordinate.

Now (20) restricts $t=O_B(\sqrt q)$ and $0<s<at$. By Cramer's rule each such column has bounded integral coordinates in the reduced basis, with bounds depending only on $p,B$. Thus only boundedly many exact floor tests per lift are needed. Evaluate at any interior rational of each cylinder, for example the tail obtained by attaching $1/2$ to the stopped word. All arithmetic has polynomial bit cost.

It remains to bound the number of retained edges at any depth $n$. Each belongs to some accepted bi-infinite path. Use
$$
 Q=\frac{p^{n/2}}{2\sqrt{B+2}} .
$$
For $1\le H(z)\le Q$, (33) precludes $rz\equiv0\bmod p^n$. Applying it at $j=v_p(rz)$ gives $D(z)|rz|_p\ge 1/(B+2)$. This holds at **every** cut. The word count of [QUANTITATIVE-DIMENSION §§2–4](QUANTITATIVE-DIMENSION.md#2-a-family-with-finite-tests-at-the-cut) therefore bounds the number of possible blocks of length $\lfloor c n\rfloor$ by $\exp(O(n^{1-\kappa}))$ for some small fixed $c>0$ and all large $n$. The two stopped words together with the central digit use only $O_p(n)$ digits, so boundedly many such blocks suffice. Also for $L=(1,-\theta)/\theta$ we have $D(z)\le2H(z)|Lz|$. The signed estimate of [§5 there](QUANTITATIVE-DIMENSION.md#5-returning-to-the-sector-and-its-original-coordinates) counts each row through depth $\lceil2\log_p Q\rceil=n-O_B(1)$ with the same type of bound, after possibly decreasing $\kappa$. The missing depth costs a bounded factor. Multiplying over the fixed number of rows and possible words proves (32) for the number of retained edges. Each level's raw graph is at most a bounded multiple of the preceding retained graph. Even polynomial overhead in graph size for exact comparisons and component searches preserves (32), as does the sum over all depths.

### Small computations

The standard-library [implementation](search/direction_search/arms.py) gives the following first **positive** depths with no cyclic component, and with no branching component, for three transverse rows. It uses the default edge budget of $100{,}000$ per level. A budget overrun gives no conclusion.

| $p$ | $B$ | No cycle | No branching |
|---|---|---|---|
| 2 | 1–3 | 1 | 1 |
| 2 | 4 | 2 | 1 |
| 2 | 5 | 2 | 2 |
| 2 | 6 | 3 | 2 |
| 2 | 7 | 3 | 3 |
| 2 | 8 | 6 | 5 |
| 2 | 9 | 6 | 6 |
| 3 | 1–4 | 1 | 1 |
| 3 | 5 | 2 | 1 |
| 3 | 6 | 2 | 2 |

For example run §16 with `python -B search/direction_search/arms.py 2 9 8`. The numbers of retained edges are $180,1486,5360,3600,3239,0$. With `--arms 1 --branch` at $p=2$ and $B=2,3,4,5$, the first depths without branching are $1,3,5,5$ respectively, agreeing with [the one-arm computations](WINDOWS.md).

## 17. A digit radius independent of the exponent

There is a stronger locality statement than the unrestricted cylinder bound of §11. Choose any $m\ge3$ with
$$
 F_{m-1}>2p(B+2). \tag{34}
$$
For a depth-$n$ lift of a path already accepted through depth $n-1$, **every new central floor test is determined by the lifted row, the central digit and at most $m$ digits on each side**. Thus a fixed digit radius suffices at every level of the lifting algorithm, including when the exponent depth tends to infinity.

Put $q=p^n$. At each shifted cut every nonzero column in the lifted lattice has
$$
 H(z)\ \ge h=\sqrt{q/(2p(B+2))}
$$
by (33) on the previous lattice. For $e_1$ in the lifted lattice, the preceding floor test already implies $q/p\le B$, so the unrestricted bound of §11 suffices. For $z=(s,t)$ before a sign crossing use the notation of (19), including $u=at-s$ and $w=((1+sc)/t,c)^{\mathsf T}$.

Suppose the right floor has a discontinuity at $\delta=v/d$ inside the cylinder of the next $m$ digits. As in §11 set
$$
 d=l t+q c,\qquad v=(q-u d)/t,\qquad
 H(a)(d,v)^{\mathsf T}=l z+q w .
$$
Here $l$ is the integer where the floor jumps, and $0<v<d$ are integers, possibly with common factors. At the next cut we therefore have two lattice columns
$$
 z'=(t,-u)^{\mathsf T},\qquad w'=(d,v)^{\mathsf T},
 \qquad |\det(z',w')|=q .
$$
Move them through the next $m$ digit changes. The coordinates of $w'$ stay positive since its slope $d/v$ is interior to the matching continued-fraction cylinder. The coordinates of $z'$ retain opposite signs and their magnitudes change by $(x,y)\mapsto(y,x+b y)$ at digit $b$. After $m$ steps their **smaller** magnitude is at least $F_{m-1}H(z')\ge F_{m-1} h$ by comparison with all digits one. The transported $w'$ still has height at least $h$. There is no cancellation in the determinant, whence $q\ge F_{m-1}h^2$, violating (34).

For the left floor a jump at $\rho=v/d$ gives $d=l t-q c$, $v=(q-sd)/t$, and $(-v,d)^{\mathsf T}=l z-q w$ in the central lattice. Here the columns are $z$ and $(-v,d)^{\mathsf T}$. Moving backward applies $H(b)$, so $z$ stays positive with coordinates growing by $(x,y)\mapsto(b x+y,x)$. The threshold column stays of opposite signs through the $m$ backward digits, because $v/d$ matches their cylinder. The determinant gives the identical contradiction. This proves (34). With a window fixed at $m$, early tests in the lift are interpreted conditionally, after the preceding graph has accepted the whole path.

### A smaller graph using the actual thresholds

The [second solver](search/direction_search/thresholds.py) uses a variable list of comparisons, which also works without the inherited hypothesis. At each depth keep only the row/digit labels of retained components for lifting, and recompute all tests of §11 on the lifted labels. This suffices since all paths are tested again and a needed cycle or branching component projects as in §16.

Let the maximum allowed digit be $A$ and assume $A\ge1$. Put
$$
 I=(1/(A+1),(A+1)/(A+2)),\qquad f_a(x)=1/(a+x).
$$
The open interval contains every bounded tail and is mapped into itself by all $f_a$ with $1\le a\le A$. For an arc from row tuple $i$ to $j$ labeled $a$, the left variable is the past at $i$ and the right variable is the future at $j$. Each test compares the sum of two monotone integer-valued floors on $I$ with an integer $b$. If the minimum sum exceeds $b$, delete the arc. If the maximum sum is at most $b$, discard this test. Otherwise store a threshold on the relevant side for each jump between $l-1$ and $l$ where the opposite floor could take the value $b+1-l$. Omitting other jumps leaves the result of the comparison constant on each resulting open rectangle. Indeed moving one coordinate at a time across an omitted jump cannot change the decision at any value of the other coordinate. All thresholds are rational by §11.

Restrict first to arcs internal to cyclic components of this row graph. Propagate each needed **left** threshold $x$ at $j$ to $1/x-a$ at $i$ when the latter is in $I$, and each **right** threshold at $i$ similarly to $j$. Repeat to closure. Each propagation strictly decreases the reduced denominator, and for a fixed threshold only the digit $\lfloor1/x\rfloor$ is possible. Row transport by a given digit is invertible. Thus each starting threshold has at most one chain of propagation. Partition $I$ into open intervals at the resulting thresholds on each side of each vertex. The endpoints of all these intervals are rational.

For an arc $i\xrightarrow{a}j$ choose a left interval $L$ at $i$ and a right interval $R$ at $j$. Propagation makes $f_a(L)$ lie in a unique left interval $L'$ at $j$ and $f_a(R)$ in a unique right interval $R'$ at $i$. Insert
$$
 (i,L,R')\xrightarrow{\ a\ }(j,L',R)
$$
if the tests pass at an interior sample of $L\times R$. Every actual accepted path has this representation. Conversely along a bi-infinite graph path the indicated intervals contain the true tails in their closures, by composing the $f_a$ along longer and longer past and future segments. These images have diameters tending to zero by the Fibonacci estimate. The true tails are irrational, hence belong to the open intervals. This gives the same finite path multiplicity and component criteria as in §16.

### Checks

At $p=2$, cap $9$ and three transverse arms the largest raw graph of this algorithm had $3{,}274$ edges, compared with $98{,}326$ in §16. For caps $10$ and $11$, the first depth without a cycle and the first depth without branching both equal **8**. The respective numbers of retained edges at depths 1 through 8 are
$$
 (17,126,230,390,1619,1275,9,0),\qquad
 (19,159,341,831,3404,9706,8473,0).
$$
The cap-$11$ computation uses `python -B search/direction_search/thresholds.py 2 11 8 --budget 300000`. The [comparison script](search/direction_search/check_thresholds.py) checks the projection to retained row/digit labels in the two solvers and in the Python solver below, and the numbers of cyclic and branching components in those cases. It matched all 1,201 labels from 25,957 retained edges of the first solver over 34 cases and 72 levels with $p=2,3,5$. The Python solvers share column enumeration and some strong component code. The separate arithmetic comparison in §11 tests the floor reduction.

## 18. Lifting intervals and the equal-arm depths for doubling

Here are the observed cutoffs for **three simultaneous arms of equal depth**, with $p=2$. The entries indicate the first positive depth at which the specified phenomenon is absent.

| Cap | No branching | No cycle |
|---|---|---|
| 1–3 | 1 | 1 |
| 4 | 1 | 2 |
| 5 | 2 | 2 |
| 6 | 2 | 3 |
| 7 | 3 | 3 |
| 8 | 5 | 6 |
| 9 | 6 | 6 |
| 10–11 | 8 | 8 |
| 12 | 9 | 9 |
| 13 | 12 | 12 |
| 14 | 12 | 14 |
| 15 | 13 | 15 |

These are local computer-assisted results outside Lean. Combined with §§1–4 they give another route to $\sup_j B(2^j x)\ge16$ for every irrational. The [one-arm thresholds](WINDOWS.md) have a different meaning. For instance depth 13 for three arms at cap 15 gives no one-arm cutoff at that exponent. See [COMPACT §7](COMPACT.md#7-three-arms-of-equal-depth) for the separate paired algorithm.

### Carrying the intervals

The [Python interval lift](search/direction_search/lift_intervals.py) retains the entire graph of §17, including its intervals. Lift each old vertex by all new row choices, and each old edge by the unique transport of each new choice. In each lifted edge the earlier tests are already built into the graph. Use just the new depth and use the old left interval at the source and right interval at the target in place of the full interval $I$. Delete any edge failing for every pair of points in these intervals. One may discard any edges outside cyclic components before splitting intervals. It also suffices to delete sources and sinks repeatedly at this intermediate step. Each of these operations preserves every cycle. The final strong component test is still needed.

Now repeat threshold collection, propagating across **all** remaining adjacent edges whose opposite interval contains the new threshold. Before any new splits, $f_a$ already takes the old source left interval inside the old target left interval, and takes the old target right interval inside the old source right interval. These inclusions follow inductively from propagation. Thus the new open subintervals map into well-defined open subintervals at the next vertex as in §17. The proof there still works, with uniqueness of the path for a fixed label sequence and row tuple following recursively from its projection to the old graph. After splitting, retain just cyclic components, or just branching ones for that decision. Once a graph has several such components, their lifts can be processed separately since a cycle always projects inside one component.

### Integer implementation for three binary arms

The [Rust program](search/direction_search/triple.rs) uses rows $(1,x),(1,y),(z,1)$ with $x,z$ even and $y$ odd. At a lift from $q/2$ to $q=2^n$, $n\ge2$, each displayed variable gets one high bit. A digit acts on these bits by a permutation followed by addition of a fixed bit vector modulo 2. Indeed the new three coordinates are
$$
 \left(\frac{z}{1+az},\,\frac{1}{a+v},\,a+w\right)\pmod q ,
$$
where $(w,v)=(x,y)$ for $a$ even and $(y,x)$ otherwise. Both fractions have odd denominators. A change by $q/2$ in the relevant input changes its output by $q/2$ modulo $q$. Thus each edge needs only a mask of possible high-bit choices and the translation vector to describe its preliminary lift.

This implementation enumerates the columns of (20) independently of the rows, assigning each to its unique annihilator modulo $q$. For $t$ odd that row is $(1,-s/t)$ and otherwise it is $(-t/s,1)$. The $e_1$ test belongs to $(0,1)$. Arithmetic is integral. The wrapped multiplications in inversion and row reduction are reductions modulo a power of two. For an odd denominator $u$, the iteration $v\mapsto v(2-uv)$ squares $1-uv$, so starting at $v=u$ and iterating four times suffices modulo $2^{32}$. The solver bounds the cap by 32 and the depth by 18. It checks the packed row and interval identifiers by decoding and compares the full transformed rows at each new edge. It stops on a failed allocation estimate or assertion, which gives no exclusion.

Use a fresh destination for the executable. In PowerShell the replay commands from the repository root are

~~~powershell
rustc --edition=2021 -O -C codegen-units=1 -C overflow-checks=yes search/direction_search/triple.rs -o .work/direction_search/triple.exe
& .work/direction_search/triple.exe 15 18 split
python -B search/direction_search/check_thresholds.py --rust .work/direction_search/triple.exe
~~~

The destination directory must exist first. The split option processes the depth-three components separately and sums their counts. For cap 15 the retained-edge counts with all cyclic components kept were
$$
 27,\ 213,\ 941,\ 5445,\ 21327,\ 113402,\ 419845,\ 1511710,\ 5027088,\ 11436574,\ 6250030,\ 796,\ 300,\ 64,\ 0 .
$$
There were two branching components at depth 12 and none at depth 13. The last two cycles disappear at depth 15. The last replay command compared all raw edge counts and all retained edge and component counts between Rust and the Python interval lift at 50 levels for caps 1–12. Rust also allocates isolated vertices in Cartesian products, so the raw vertex counts need not match. At cap 16 the depth-10 lift in one component reached the program's memory bound. This computation gives no cap-16 exclusion.

## 19. Exact quadratic depths at a stationary split involution

This is a necessary condition in the remaining singleton case of [STATIONARY §4](STATIONARY.md#4-the-finite-cyclic-case) at the prime 2. It uses the positive two-generator operations of that note. It concerns a fixed stationary rule, with no analogous assumption on an arbitrary survivor of §§1–4. Compare [C's changing-rule depth law](coordination/C/SLOPE-AUDIT.md#13-the-exact-depth-law-in-the-residual-dyadic-case), which gives exact step increments in terms of square errors. The fixed-cycle calculation here also identifies the contracting diagonal direction and the eventual coefficient in (35).

### Statement and choice of phase

Take a fixed repeated list of swaps, left or right multiplication by the other generator, and single-generator powerings, with primitive two-by-two count matrix. Start from noncommuting positive digit words. Suppose the limiting projective group is generated by a split involution, and at one recurrent phase a powering kills a nonidentity element of the group. Use a cycle beginning just **after** that step and repeat the cycle a fixed number of times if necessary so that the matrix limits in every phase are fixed, including their signs. This is possible by the finite reduction and deterministic update argument in STATIONARY. Relabel so that the first generator was the one powered. Write the pairs at cycle boundaries as
$$
 (X_n,Y_n)\longrightarrow(\epsilon I,B),\quad
 \epsilon=\pm1,\quad B^2=I,\quad \operatorname{tr} B=0,\quad \det B=-1 .
$$
Indeed the other generator must retain the nonidentity class, and a determinant-one split projective involution would require a square root of $-1$ in $\mathbb Q_2$. All limiting matrices throughout the repeated list belong to $\{\pm I,\pm B\}$.

Let $N$ be the count matrix of this **whole** cycle, with images as rows. Write $\nu=v_2(\det N)>0$ and let $m\ge1$ count its power steps that take a limiting nonscalar to a scalar. The matrix $N$ and all its cyclic phase versions are primitive. A cyclic interchange of $A_1 A_2$ has a positive power since $A_2(A_1 A_2)^k A_1$ is positive for large $k$, the factors having no zero row or column. They are invertible over $\mathbb Q$ by the operation list. In particular the two off-diagonal entries of each such matrix are positive.

For either primitive fixed row $r$ of $B$, let
$$
 k_n(r)=\min\{v_2\det(r,rX_n),\,v_2\det(r,rY_n)\}.
$$
The determinant here uses the two indicated rows. This is the depth at which the generated group fixes the line. Then there is a common integer $c$ and an integer $d_r$ for each line such that **exactly** for every sufficiently large $n$,
$$
 \boxed{\displaystyle k_n(r)=m\nu\,\frac{n(n-1)}2+c n+d_r.} \tag{35}
$$
In particular the two depths differ by an eventual constant, whether or not the second line is admissible. For a singleton survivor only the original line is required to be admissible. Formula (35) is consistent with the superlinear growth required by RETURNS.

### The commutator and the limiting eigenspaces

Write $[U,V]=UV-VU$ here, and let $C_n=[X_n,Y_n]$, $s_n$ the minimum valuation of its entries. The initial commutator is invertible. Indeed in an eigenbasis of the first positive word matrix singularity of the commutator forces a shared eigenline. This line and its quadratic conjugate would both be shared by rationality, giving commutation. The positive word matrix has two distinct quadratic lines by its continued-fraction fixed points.

Each elementary multiplication multiplies the commutator on the left or right by the unchanged generator. A swap changes its sign. A power $A\mapsto A^d$ multiplies it by $c_d(A)$, where $A^d=c_d(A)A+b_d(A)I$ by Cayley–Hamilton. The coefficient is a nonzero integer since the positive word $A$ has eigenvalues of unequal real absolute value. Thus
$$
 s_{n+1}-s_n=\sum_{\text{power steps of cycle }n} v_2(c_d(A)),
 \qquad v_2\det C_n=2s_n+\text{constant}. \tag{36}
$$
In particular $2^{-s_n}C_n$ ranges in a compact set of invertible matrices.

The additive commutator of $X_n$ or $Y_n$ with any positive word in them has entries divisible by $2^{s_n}$, by $[U,VW]=[U,V]W+V[U,W]$. Taking subsequent $Y_l\to B$ gives the same divisibility for $[X_n,B]$ and $[Y_n,B]$.

Use a **fixed** change of basis $Q$ whose rows are primitive eigenrows of $B$ ordered by $+1,-1$, and use hats for conjugation by $Q$. Then $\widehat B=\operatorname{diag}(1,-1)$. The last divisibility shows that all four off-diagonal entries of $\widehat X_n,\widehat Y_n$ have valuation at least $s_n-O(1)$. Conversely $C_n$ anticommutes with $Y_n-\tfrac12\operatorname{tr}(Y_n)I$ by Cayley–Hamilton. Hence any limit of $2^{-s_n}\widehat C_n$ is invertible and anticommutes with $\widehat B$. Both off-diagonal entries of the normalized commutator are therefore bounded away from zero.

### A single contracting direction in the diagonal entries

Use the maximum entry norm over $\mathbb Q_2$ in the original coordinates and put
$$
 e_n=\max(\|X_n-\epsilon I\|_2,\|Y_n-B\|_2).
$$
It decreases weakly to zero and is positive. Indeed integral multiplication is nonexpansive on integral matrices, and a nonempty positive word never gives a scalar. We have
$$
 2^{-s_n}=o(e_n). \tag{37}
$$
To see this use the powering $X_n=A_n^d$ immediately preceding the boundary. Its input $A_n$ tends to $\pm B$. The traceless part of $X_n$ equals $c_d(A_n)$ times the traceless part of $A_n$, so $|c_d(A_n)|_2\ll e_n$. On the other hand $[A_n,Y_n]\to0$, and multiplication by that coefficient gives $C_n$.

Now put
$$
 t_n=\big((\epsilon^{-1}\widehat X_n)_{11}-1,\
             (\widehat B^{-1}\widehat Y_n)_{11}-1\big)^{\mathsf T}.
$$
The two relative determinants are one for all large $n$ because the actual determinants are $\pm1$ and converge. For a relative error $E$ this gives $\operatorname{tr}E=-\det E=O(e_n^2)$ in 2-adic norm. By (37) the off-diagonal errors are $o(e_n)$. Thus $\|t_n\|_2\asymp e_n$. Multiplying the fixed lists of matrices, all of whose limits are diagonal in these coordinates, gives
$$
 t_{n+1}=N t_n+O(e_n^2). \tag{38}
$$
At any intermediate phase the same expansion holds with the count matrix of the initial part of the list. The first diagonal entry is always measured relative to its own limiting value.

The orientation signs give $N(0,1)^{\mathsf T}=(0,1)^{\mathsf T}$ modulo 2. Since $2\mid\det N$, the trace is odd. The eigenvalues in $\mathbb Q_2$ are a unit $\mu$ and $\lambda$ of valuation $\nu$. For instance the map $z\mapsto\det N/(\operatorname{tr}N-z)$ contracts $2\mathbb Z_2$ into itself, with fixed point $\lambda$. Write $t_n=a_n u+b_n v$ in the two fixed eigenvectors in this order. From (38),
$$
 a_{n+1}=\mu a_n+O(e_n^2),\qquad b_{n+1}=\lambda b_n+O(e_n^2).
$$
Iterating the first equation forward, dividing by the unit powers, and using $a_l\to0$ and $e_l\le e_n$ for $l\ge n$ gives $|a_n|_2\ll e_n^2$ by the ultrametric inequality. Therefore $|b_n|_2\asymp e_n$ and eventually $v_2(b_{n+1})=v_2(b_n)+\nu$.

At every intermediate phase each first-diagonal relative error has valuation $\nu n$ plus a fixed integer. Indeed if $P$ is its initial count product, $Pv$ is a nonzero eigenvector of the cyclically shifted count matrix. Neither coordinate can vanish by the positive off-diagonal entries. Thus the leading term in either coordinate is the corresponding coordinate of $b_n Pv$, with an $O(e_n^2)$ remainder.

### The exact increments

For a power step whose limiting input is scalar, $c_d$ at the limit is $\pm d$, and for odd $d$ on a limiting involution it is 1. Their valuations are eventually constant. In the remaining case $d=2j$ and the limiting input is $\pm B$. The identity
$$
 c_{2j}(A)=\operatorname{tr}(A)c_j(A^2)
$$
follows by squaring first, and $c_j(A^2)\to j$. In the hatted coordinates the limiting input is $\pm\widehat B$. The trace of $A$ is consequently $\pm2$ times its first-diagonal relative error plus $O(e_n^2)$, by the relative determinant identity. Its valuation is eventually $\nu n$ plus an integer. Summing in (36) proves
$$
 s_{n+1}-s_n=m\nu n+c \tag{39}
$$
for an integer $c$ and all sufficiently large $n$.

Finally, for each of the two off-diagonal positions $(i,j)$,
$$
 v_2((\widehat C_n)_{ij})=s_n+\beta_{ij}
$$
for a fixed integer $\beta_{ij}$ at all late levels. Indeed over a whole cycle the normalized commutator is multiplied by a scalar unit and on the left and right by fixed word products tending to diagonal matrices with entries $\pm1$. Its off-diagonal entries are bounded away from zero, so their valuations are unchanged for all sufficiently late cycles.

The $(i,j)$ entry of $\widehat C_n$ equals
$$
 ((\widehat X_n)_{ii}-(\widehat X_n)_{jj})(\widehat Y_n)_{ij}
 -((\widehat Y_n)_{ii}-(\widehat Y_n)_{jj})(\widehat X_n)_{ij}.
$$
The first term has norm $o(2^{-s_n})$ and the diagonal difference in the second tends to $\pm2$. Thus $v_2((\widehat X_n)_{ij})=s_n+\beta_{ij}-1$. The ratio $(\widehat Y_n)_{ij}/(\widehat X_n)_{ij}$ is bounded. In fact it tends to an ordinary integer. Expand the word for $Y_{n+1}$ to first order in the off-diagonal entries. At the limiting diagonal inputs the coefficient of $(\widehat X_n)_{ij}$ is an integer $t$, since it sums products of signs. The coefficient of $(\widehat Y_n)_{ij}$ is 1. Indeed the number of $Y$ occurrences is odd, the product of the scalar $X$ signs is 1, and the sum of the alternating products of the $Y$ signs is 1. All other terms in this entry have size $o(2^{-s_n})$ by the off-diagonal bounds and convergence of the diagonal entries. By (39) the output $(\widehat Y_{n+1})_{ij}$ is itself $o(2^{-s_n})$. Division by $(\widehat X_n)_{ij}$ gives the assertion with limit $-t$. In particular the ratio is eventually in $\mathbb Z_2$.

For row $r$ in position $i$ of $Q$, the determinant $\det(r,rX_n)$ is $\pm(\widehat X_n)_{ij}\det Q$, and likewise for $Y_n$. Consequently
$$
 k_n(r)=s_n+\beta_{ij}-1+v_2\det Q
$$
eventually. This and (39) prove (35). The argument gives no assertion that the central contracting direction is actually achieved by positive words. Establishing its impossibility, or excluding admissible rows along such an orbit, remains open here.

## 20. The two fixed lines give two continuous sections

In the stationary setting of §19 there is also a restriction on the admissible rows themselves. Use the two level-zero generators $X_0,Y_0$ at the chosen phase as a coding of binary letters by nonempty digit words. Let $M(U)$ denote the coded matrix of a binary word $U$. The cycle of elementary operations gives a primitive binary substitution $\sigma$, so the two coded matrices of $\sigma^n$ are $X_n,Y_n$. Take its two-sided minimal language $\mathcal L$ and assume the coded language aperiodic. Work at **binary boundaries**. Thus no uniqueness of parsing an arbitrary digit sequence into the two initial digit blocks is required.

Say that a primitive projective row $r$ is admissible above $w\in\mathcal L$ if its transported rows $r_i$ at every positive and negative binary cut, including the original cut, satisfy
$$
 H(z)^2 |r_i z|_2\ge\gamma\qquad(0\ne z\in\mathbb Z^2) \tag{40}
$$
for some common $\gamma>0$. This gives the same positivity condition as requiring all cuts inside the two coded blocks, since there are only finitely many fixed proper prefixes. The constant may decrease. More generally a fixed nonsingular integral matrix $T$ applied on the right preserves the existence of a uniform positive lower bound for such rows. Apply (40) to $Tz$, use $H(Tz)\ll_T H(z)$ and note that making the new row primitive can only increase the $2$-adic evaluation. This assertion is local to the specified rows, with no statement that $T$ commutes with the digit shifts.

**Conclusion.** If any point of $\mathcal L$ has an admissible row then every point has exactly two. There are two distinct continuous choices of them, each equivariant under the binary shift. They are exchanged by reversing the binary word at its cut and multiplying the row on the right by
$$
 K_0=X_0Y_0-Y_0X_0 .
$$
In particular both fixed lines of §19 occur over the same centered fixed point. This concerns the union over positive constants in (40). No equality of the best constants for the two rows is claimed.

### A fixed point and its possible rows

Replace $\sigma$ by a power so that there is an occurring pair $a b$ with $\sigma(a)$ ending in $a$ and $\sigma(b)$ beginning in $b$. Here $a,b$ need not be different. Indeed iterate the map on occurring pairs that reads the last and first letters of their respective images, and choose a periodic pair. Let $w_*$ be the two-sided fixed point with central blocks $\sigma^n(a)\mid\sigma^n(b)$ for all $n$. All level-$n$ tiles have lengths tending to infinity by primitivity. Any admissible row at any point yields one at $w_*$ by minimality, compactness and closedness of (40) at fixed $\gamma$.

Every admissible row at $w_*$ is an eigenrow of $B$. To see this, use the returns after $a$ on the fixed past as in [STATIONARY §1](STATIONARY.md#1-reduction-to-rapidly-growing-depths-of-two-generators). The limiting group there is precisely the projective group $\{1,B\}$. Indeed all sufficiently late generator matrices approach $\{\pm I,\pm B\}$ and $Y_n\to B$. For the argument of [RETURNS §1](RETURNS.md#1-a-test-for-a-hierarchy-of-blocks), the compact set of rows is now the closure of the transported rows on this orbit. The local dimension estimate applies by (40), the elementary column reduction (16) and §13, after including the boundedly many inner digit positions. The equality of the limiting return group with that for the two letters follows from the free-group inclusions of STATIONARY. Thus the preservation depths for the orbit $\{r,rB\}$ of an admissible row $r$ must grow superlinearly.

If $r$ is not an eigenrow, $X_n\to\epsilon I$ must preserve $r$ individually at those depths, since $rB$ is distinct. But in the fixed eigenbasis its first relative diagonal error has valuation $\nu n+O(1)$ by §19, its second is the negative of that error up to $O(e_n^2)$, and its off-diagonal entries are $O(2^{-s_n})$. Both coordinates of $r$ are nonzero in this basis. Its determinant with its image under $X_n$ therefore has valuation $\nu n+O(1)$, giving a contradiction. This also follows from the two-point case of STATIONARY.

Fix one admissible line $r$ at $w_*$ and denote the other eigenline by $r'$. At every level-$n$ boundary in $w_*$ the transported row agrees with $r$ projectively modulo $2^{k_n(r)}$, since the intervening product uses whole level-$n$ tiles or their inverses.

### Reversing the elementary lists

Let $\operatorname{rev}$ denote binary reversal. The matrix $K_0$ is nonsingular by §19. The identities
$$
 K_0 M(U)=\operatorname{adj}\big(M(\operatorname{rev} U)\big)K_0
$$
hold by Cayley–Hamilton for the two generators and then by multiplication. Thus if a row tracks a two-sided binary word under (40), its right multiple by $K_0$ tracks the reversed binary word with a uniform positive constant. This reverses the order of the **blocks**, without requiring the blocks of digits to be palindromes.

Every intermediate pair of binary words $U,V$ in the elementary construction has a common conjugator $W$ with
$$
 U W = W\operatorname{rev} U,\qquad V W = W\operatorname{rev} V
 \tag{41}
$$
in the free group. We can choose $W$ to be a positive word, the inverse of a positive word, or empty. Moreover
$$
 [M(U),M(V)]\ \text{is a nonzero scalar multiple of }M(W)K_0 . \tag{42}
$$
Start with the empty word at level zero. A swap or power leaves $W$ unchanged. Replacing $U$ by $UV$ gives $W'=V^{-1}W$, and replacing it by $VU$ gives $W'=VW$. Interchange the roles for replacement of $V$. Direct substitution gives (41), and (42) follows from the commutator rules of §19 and the adjugate identity above. For example $M(W)K_0 M(V)$ is proportional to $M(W)M(\operatorname{rev}V)^{-1}K_0=M(V)^{-1}M(W)K_0$. For the sign assertion, when $W$ is positive the words $V,W$ agree up to the length of the shorter at their starts by (41). Thus $V^{-1}W$ reduces to a word of one sign. When $W=P^{-1}$ for a positive word $P$, the relation $PV=(\operatorname{rev}V)P$ similarly gives agreement at the ends, so $VP^{-1}$ reduces to a word of one sign. The other products already have one sign.

### The same two-sided point

Apply (41) at level $n$ with $W=W_n$. Move each level-$n$ boundary by the same signed number of binary letters, namely $|W_n|$ to the right for a positive word and $|P|$ to the left for $W_n=P^{-1}$. The blocks between the new boundaries are the reversals of the old blocks, in their original order. Indeed in the positive case every right-infinite concatenation at an old boundary begins with $W_n$, as seen by applying (41) to arbitrarily long tile lists. Removing this prefix leaves exactly the concatenation of reversed tiles. In the negative case use the corresponding assertion at the end of left-infinite lists, from $PU=(\operatorname{rev}U)P$ for each tile $U$. The row at a new boundary is the old one multiplied by $M(W_n)$ in both cases.

The opposite pair $ba$ occurs in $w_*$. This is immediate for equal letters, and otherwise follows because each of two binary letters occurs with bounded gaps. Choose an occurrence of $\sigma^n(b)\mid\sigma^n(a)$ at an actual level-$n$ boundary and let its row be $u_n$. After the move above, reverse the entire binary word at the new boundary. This gives the central blocks $\sigma^n(a)\mid\sigma^n(b)$, so the reversed points converge to $w_*$. Their rows
$$
 [u_n M(W_n)K_0]=[u_n\,2^{-s_n} C_n]
$$
are admissible with one positive constant by (40) and the reversal identity. They converge to $r'$. Indeed $u_n\to r$ by the boundary agreement, and every limit of the normalized commutators is invertible and off-diagonal in the eigenbasis by §19. Thus $r'$ too is admissible at $w_*$.

### The two graphs

For each fixed level $n$ the decomposition of $w_*$ into $\sigma^n$ tiles can be detected locally. Here is an elementary argument for this particular list of rules. In the image of the rule $a\mapsto ab,\ b\mapsto b$, each occurrence of $a$ begins one $ab$ and the other $b$'s are singletons. For $a\mapsto ba$ pair each $a$ with its preceding $b$. In the image of $a\mapsto a^d,\ b\mapsto b$ divide every run of $a$'s into consecutive groups of length $d$. The runs are bounded because each intermediate two-sided image of the uniformly recurrent binary point still has both letters with bounded gaps. Swaps and the other-letter versions work identically. Apply the local parsings successively to the finitely many stages of $\sigma^n$ in the order undoing its outermost maps first. Each decoded window of fixed length uses only a bounded original window, by finite block lengths at each stage. This gives the assertion for each $n$, with no uniform radius in $n$.

Consequently any sequence of shifts returning to $w_*$ eventually marks genuine level-$n$ boundaries for every fixed $n$. The transported rows from $r$ converge back to $r$ by (35), and likewise for $r'$. In the joint orbit closure of $(w_*,r)$ the fibre above $w_*$ is therefore a singleton. The projection to the binary coordinate is all of $\mathcal L$. At each finite residue depth the cardinality of the set of rows above a word is upper semicontinuous and shift invariant, by closedness and invertible transport. Minimality makes it constant. Hence every fibre is a singleton, and the orbit closure is the graph of a continuous equivariant section. The other row gives a second such graph. Their separation is constant since the shift acts isometrically on the rows. In fact the rows have separation one or $1/2$. If both primitive eigenrows of $B$ agreed projectively modulo 4, rescale to make them equal modulo 4 and apply $B$ to obtain equality with opposite signs modulo 4, impossible for primitive rows.

No other row can satisfy (40) with any positive constant. Otherwise decrease the common constant to include it and the two graphs. At some finite depth three rows would occur over the same word. The same cardinality argument for this closed family forces three above $w_*$, contradicting the fixed-point result.

Finally reversal of $\mathcal L$ preserves it. Every factor of $w_*$ is contained in some tile by primitivity, and the reverse of each tile occurs by the shifted decomposition in the preceding argument. The map consisting of reversal and multiplication by $K_0$ conjugates the skew shift with its inverse projectively. It carries the first graph to a minimal closed invariant set containing $(w_*,r')$ by the reflected boundary construction. Therefore it carries the first graph onto the second. Since $K_0$ is traceless with nonzero determinant, the operation is an involution projectively, completing the proof.

The two graphs are separate minimal systems over the same words. Exchanging them by reversal does not realize an exchange by a positive return in either system. In particular this does not give the transitive two-point orbit excluded in STATIONARY.

## 21. A restriction on common margins and its limit

The two continuous sections of §20 rule out **every** pair of distinct finite binary fillings of the same infinite margins in this stationary case. In fact any one continuous equivariant projective section suffices provided the relevant row cannot be quadratic. The value of such a section is determined separately by the whole past and by the whole future. For each finite depth a bounded two-sided window determines its residue by uniform continuity. Moving sufficiently far into either side and transporting back proves the one-sided assertion. Thus for words $LUR,LVR$ in the language, with $L$ a common infinite past and $R$ a common infinite future, the starting row is fixed projectively by $M(U)M(V)^{-1}$. The matrix is nonscalar for distinct $U,V$. Indeed two noncommuting words freely generate a positive submonoid. If a relation exists their shorter word must be a prefix of the other, so remove it from that longer word to get a shorter pair with a relation. This replacement preserves distinctness of the formal sides since the old words have distinct last symbols as lists in the new pair. Induction would give commutation. Finally positive digit products are projectively injective by reading successive integer parts on $(1,\infty)$. Hence the row would be rational or quadratic. For (40) such a row contradicts the [quadratic endpoint test](QUADRATIC-ROWS.md) at the aperiodic uniformly recurrent coded word.

The conclusion about fillings is compatible with rapid depth growth by itself. For example [C's nonstationary construction](coordination/C/SLOPE-AUDIT.md#14-an-integral-hierarchy-realizing-the-residual-case) gives choices of a nonquadratic eigenrow at the terminal left-infinite word, and [its continuous section](coordination/C/SLOPE-AUDIT.md#continuous-rows-with-sparse-global-covering) has the same separate dependence on past and future. In general this fact at one terminal word alone does **not** preclude a quadratic section value elsewhere. One needs an additional argument to infer absence of fillings directly from the nonquadratic terminal row.

Here is a direct argument for those examples, using their actual gap rules. At each step the two images are $0^{m-1}1$ and $0^{m+d-1}1$, with $(m,d)=(1,1),(2,1),(1,2)$ for $F,T,P$. Suppose two sequences have identical infinite margins around distinct fillings. Cut just after the last $1$ in the common left margin and just after the first $1$ in the common right margin. Both are tile boundaries. The sequences between these cuts desubstitute to finite fillings with common infinite margins, still distinct by unique parsing. These new fillings have uniformly bounded lengths under iteration. Each cut adds at most three letters per side. In two successive steps an added letter of the intermediate alphabet uses at most three original letters. Every two-step image has length at least two, as every image contains $1$ and its next expansion has length at least two. Thus a filling of length $l$ has length at most $(l+24)/2$ two steps later.

Write $v$ for the difference of the count rows of the two original fillings. The simultaneous cutting operation adds the same counts on both sides. Consequently
$$
 v=v_i N_i,\qquad v_i\in\mathbb Z^2,
$$
where $N_i$ is the product of the first $i$ count matrices with the latest factor on the left. If $v\ne0$, all $v_i$ are nonzero, and their two coordinates have strictly opposite signs for large $i$. Otherwise the original count difference would have absolute sum at least the shortest level-$i$ tile length, which tends to infinity. In absolute coordinates $(u,w)$ the inverse operations are then
$$
 F:(u,w)\mapsto(u+w,u),\qquad
 T:(u,w)\mapsto(u+2w,u+w),\qquad
 P:(u,w)\mapsto(u/2+w,u/2).
$$
They never decrease the sum, and $T$ occurs infinitely often and increases it strictly. This contradicts the uniform length bound.

If $v=0$, the actual transfer ratio $D=M(U)M(V)^{-1}$ is unimodular of determinant $+1$. The same padding argument conjugates it into the group generated by the level-$i$ matrices for every $i$. In fact the two padded fillings are lists of level-$i$ tiles after expansion to the original alphabet. The right padding cancels from the ratio and the left padding conjugates it. The conjugators are integral unimodular matrices and have a convergent subsequence in $\mathrm{GL}_2(\mathbb Z_2)$. Since the closed projective groups decrease, their intersection contains a conjugate of $D$. In these examples the intersection is the split involution group of order two. Its nonidentity class has no determinant-one lift since $-1$ is not a square in $\mathbb Q_2$. This forces $D$ scalar, again impossible. Thus these examples have **no** distinct fillings of common infinite margins, independently of any lower bound in (40).

### What a single killing power does to runs

At a phase immediately before $A\mapsto A^d$ with $d$ even and limiting input a split involution, let $k,k'$ be the depths for a fixed eigenrow $r$ before and after this operation. Suppose $k'>k$ at the late phases under consideration. In the expansion of the next pair into the old alphabet every run of $A$ has length divisible by $d$, because the two immediate blocks are $A^d$ and $B$. At every boundary of these immediate blocks the same row agrees with $r$ modulo $2^{k'}$, when the path is taken from a common high-level boundary. Intermediate rows are thus just
$$
 [r A^j]\pmod{2^{k'}},\qquad 0\le j<d .
$$
In particular squaring gives only two possibilities, both attained in any $A^2$ tile. There is no unbounded alternating displacement in this description.

More generally put $e=v_2(d)$ and $b=v_2(\operatorname{tr} A)$, which tends to infinity. At all sufficiently late such steps, for a fixed finite list of power exponents,
$$
 v_2\det(r,r A^j)=
 \begin{cases}
 k & j\text{ odd},\\
 k+b+v_2(j)-1 & j>0\text{ even}
 \end{cases}
$$
for $1\le j\le d$. Indeed $B$ already preserves $r$ modulo $2^{k'}$, so $A$ moves it at depth $k$. Apply $A^j=c_j(A)A+b_j(A)I$ and the coefficient calculation in §19. The exact increment $k'=k+b+e-1$ follows from the commutator-and-row calculation of [C's split depth law](coordination/C/SLOPE-AUDIT.md#13-the-exact-depth-law-in-the-residual-dyadic-case), which uses just the split limit and its inclusion in the preceding closed groups. Hence the $2^{e-1}$ even exponents $0,2,\ldots,2^e-2$ give every depth-$k'$ descendant of the ball of depth $k+b$ about $r$. Indeed for two such exponents the distance is determined by their difference, since the matrix acts isometrically. The odd ones similarly cover the descendants about $rA$. This is a fixed number of descendants for a fixed exponent. Bounded powers alone give no contradiction from these particular points.

## 22. Cyclic reduction of signed words

This test applies at **every** prime. It does not require that the signed words themselves be legal paths.

### A short cyclic word forces a quadratic line

Work in the free group on the two initial symbols $a,b$, with $M$ the matrix product after coding by two noncommuting positive digit words. Allow inverse letters and use ordinary inverses for their matrices. At level $n$ let $U_n,V_n$ be the **binary** tiles. Assume:

* There is a left-infinite admissible path over a uniformly recurrent nonperiodic coded language with compatible level-$n$ boundaries ending at its terminal cut. Both level-$n$ types occur arbitrarily far back for each $n$.
* The terminal row $q$ is fixed projectively by both level-$n$ matrices modulo $p^{k_n}$, with $k_n\to\infty$. All transported rows along the path obey (40) at $p$ in place of 2, with one constant. In particular the same congruence with $q$ holds at every level-$n$ boundary.

Then among all signed words in $U_n,V_n$ whose actual matrix is nonscalar, the minimum **cyclically reduced length in the original binary alphabet** tends to infinity.

Otherwise choose arbitrarily late levels with signed products
$$
 W_n=P_n D P_n^{-1}
$$
after free reduction, where $D$ is a fixed cyclically reduced word on a subsequence and $M(D)$ is nonscalar. The projective row $qM(P_n)$ is fixed by $M(D)$ modulo $p^{k_n}$. The point is to realize this row to the same accuracy on the *actual* language.

The prefix $P_n$ of the reduced word is the free reduction of some prefix of the original unreduced concatenation of whole tiles and their inverses. Indeed the cancellation stack of the original word retains the letters of $P_n$ up to the moment its last surviving letter is pushed. At that moment no extra earlier stack letter can remain below it and be removed later. The empty prefix also works. Such a raw prefix consists of full tiles or inverses and at most one partial tile. All full factors fix $q$ at the indicated precision. A prefix of an inverse tile $T^{-1}$ is of the form $T^{-1}A$ in the group for an ordinary positive prefix $A$ of $T$, by cancelling its complementary suffix. Thus $qM(P_n)$ agrees modulo $p^{k_n}$ with a row at a genuine cut inside an occurrence of a single level-$n$ tile. This uses the actual label only for that last tile.

Choose those occurrences far enough back to give increasing margins on both sides. Pass to a simultaneous limit of words and rows. The limiting row is projectively fixed by $M(D)$, hence rational or quadratic, and satisfies the lower bound along the limiting word. The word remains nonperiodic by minimality. This contradicts [the quadratic row exclusion](QUADRATIC-ROWS.md).

### A stationary all-prime consequence

Let $\sigma$ be a primitive binary substitution obtained by the elementary operations of [STATIONARY](STATIONARY.md). Regard it also as an endomorphism of the free group. Suppose a nontrivial primitive free-group word $W$ is sent by some positive iterate to a conjugate of $W$ or $W^{-1}$. Here “primitive” means **a member of some free basis**. Code by any two noncommuting nonempty positive digit words. Whenever an irrational has arbitrarily long continued-fraction factors in common with the resulting language, it satisfies
$$
 \boxed{ C_p(x)=0\quad\text{for every prime }p.} \tag{43}
$$

Indeed assume a survivor at some prime. The periodic coded case is excluded by the [bounded-power test](lifting/substitutions/POWERS.md), so use the nonperiodic case. As in STATIONARY §1 pass to a power fixing a terminal symbol, also making the conjugacy condition hold. In the limiting fixed past cut just after that symbol, the limiting group acts on the terminal row by a singleton by STATIONARY §§2–4. These sections are needed to reach the singleton conclusion at arbitrary primes. The return-word argument of §1 there gives $k_n\to\infty$ for the two original level generators, so both assumptions of the signed test hold. But $\sigma^n(W)$ has bounded cyclically reduced length. Its coded matrix is nonscalar. Otherwise the images of a free basis containing $W$ under $M\circ\sigma^n$ would commute. The two actual high-level matrices would then commute, impossible since every elementary operation preserves nonsingularity of the additive commutator by (36). This proves (43).

For example take
$$
 a\mapsto b,\qquad
 b\mapsto b^\ell a^d b^{d-1-\ell},
 \qquad d\ge2,\quad 0\le\ell<d . \tag{44}
$$
The pair is produced by powering $a$, adjoining $b$'s on the two sides of that powered letter, then swapping. Its count matrix has strictly positive square. For $W=a^d b^{-1}$, the pair $a,W$ freely generates, as one recovers $b=W^{-1}a^d$. Directly
$$
 \sigma(W)=b^{\ell+1}a^{-d}b^{-\ell}=b^\ell W^{-1} b^{-\ell}.
$$
Thus (43) holds for (44), including all placements of the block $a^d$. This argument covers unequal coding lengths and does not need the transfer ratio to have infinite projective order.

### A test using just the elementary count factors

Write the count matrix as $N=N_s\cdots N_1$, where the operations on pairs of tile words take place in chronological order $1,\ldots,s$. Suppose the following tests pass.

1. There is a primitive integer **row** $v$ with $vN=\varepsilon v$ for $\varepsilon\in\{1,-1\}$.
2. Start with $v$ and multiply on the right successively by $N_s,\ldots,N_1$. Just before each power operation in this reversed list, the **unchanged** coordinate has absolute value one.

Then (43) holds. All intermediate signed count rows have strictly opposite signs. Indeed the eigenrow has opposite signs since the primitive nonnegative matrix has expanding positive eigenvalue, or simply because a power of $N$ has all entries positive and increases the absolute sum of any nonzero row with entries of one sign. An intermediate row of one sign, allowing a zero entry, could never recover the final opposing signs. The coordinates stay coprime since a common divisor would persist to the final row.

Here is an elementary free-group proof. For a row $(u,-w)$ with $u,w>0$ coprime, form a cyclic word $D(u,w)$ in $a$ and $b^{-1}$ by the subtractive Euclidean algorithm. Put $A=a,\ B=b^{-1}$. Start with $D(1,1)=AB$. If $u>w$, take $D(u-w,w)$ and replace each $B$ by $AB$. If $w>u$, take $D(u,w-u)$ and replace each $A$ by $AB$. For a negated row use the inverse cyclic word. All these words are primitive in the free group because $AB$ is primitive and each replacement is an automorphism. Left and right adjoining give the same cyclic class, since the two morphisms are related by conjugation by the unchanged generator. Induction therefore shows that reversing the word preserves its cyclic class and interchanging $A,B$ gives the class with the two counts interchanged. In particular interchanging $a,b$ acts as required on the signed count rows.

Read the elementary word morphisms in order $s,\ldots,1$, which is the order in which they act on any word under substitution by the final pair. A multiplication $a\mapsto ab$ or $a\mapsto ba$ changes $w$ to $w-u>0$. It precisely undoes the Euclidean replacement of $A$ by $AB$ or $BA$. Similarly multiplying $b$ by $a$ undoes the other replacement. A power $a\mapsto a^d$ occurs only when $w=1$, so it takes $a^u b^{-1}$ to $a^{du} b^{-1}$. The other case uses $u=1$. The same assertions hold for inverse classes. Hence $\sigma$ sends the starting primitive word to a conjugate of itself or its inverse, as required.

The [finite check](search/direction_search/check_signed.py) compares this test with direct free and cyclic reduction. Among 62,524 operation lists of lengths one through five containing a power, using exponents two and three, all 456 positive tests produced the required conjugacy. This is a consistency check of the sufficient condition.

## 23. Audit of the global cap-16 exclusion

This is a recheck of §§1–5 and §11 above and an independent reading of [COMPACT §§6–7](COMPACT.md), its [C++ solver](search/compact/equi.cpp) and the three logs linked below. I did not repeat the multi-gigabyte calculation. The numerical step remains outside Lean.

**Implication needed.** Suppose $B(2^k x)\le16$ at all $k\ge0$ for one irrational $x$. By [RIGIDITY §2](RIGIDITY.md#2-the-test-is-exact-for-real-tail-limits) and [PROJECTIVE](PROJECTIVE.md), simultaneous limits pass (1) and satisfy (2). If the input tail is periodic, take powers of a period product tending to the identity in all finite quotients. The limiting denominator row at that phase is rational, contradicting (2) at an integer kernel vector. Otherwise a nonperiodic cut limit exists and its orbit has infinitely many rows by RIGIDITY §§3–4. In §§2–3 above the two close cuts use **one** small basis of their common lattice. Formula (3) gives the two forward rays and the backward segment of length $h$ at precisely the same cap. Bounded normalized basis and inverse ensure the transformed endpoints coalesce pairwise without identifying the forward endpoint with the backward one. Equation (4) keeps both limits irrational. Thus one gets a transverse triple at every depth. This proof may change the central digit word.

**Alignment.** With $f_a(t)=1/(a+t)$ the edge $v\xrightarrow{a}w$ takes $(1/\theta,\rho)=(f_a(\delta),\rho)$ to $(\delta,f_a(\rho))$. The two test coordinates are consequently $\rho$ at $v$ and $\delta$ at $w^*$, where the star applies $J(s,t)=(-t,s)$ to the kernel lines. In reverse order $JH(a)^{-1}(s,t)=(at-s,t)$, interchanging $s,u$ in (19) and changing $c$ to $-c$ modulo $t$. An integral change of representative cancels between floors. The axis goes to the same axis. Thus the reverse test supplies exactly the right-hand jumps. The first-failure argument permits the crossing filters (20) with $M\le9$ from the level-one axis test. In fact for an upper exclusion every tested failure is itself a genuine forbidden basis, so omitting a test could only weaken the exclusion.

**Computation.** I checked the lift of the kernel lines by $H(a)^{-1}$, the two classes of the odd determinant product modulo sign and $8$, the signed floor and open-endpoint arithmetic, the paired pruning, and the orientation of the real interval propagation. Outward hulls and projection can add paths. A required trajectory retains both orientations at every lift. For a cyclic-component deletion one can first take a minimal subsystem of the full compact joint trajectory space, so every finite-digit and residue pattern it uses recurs and both orientations survive.

| Class of $\Delta$ | Cyclic components at depth 13 | Branching components at depth 13 | First logged empty depth |
|---|---:|---:|---:|
| [$\pm1$](results/compact/equi16-0.csv) | 2 | 0 | 14 |
| [$\pm3$](results/compact/equi16-1.csv) with [component replay](results/compact/equi16-1-scc.csv) | 22 | 0 | 16 |

The emptiness runs retain periodic cycles. They suffice for $\sup_{k\ge0} B(2^k x)\ge17$ for every irrational $x$, without using the converse realization, an entropy bound, or exclusion of periodic central words. Using depth 13 alone additionally needs §4, since no all-depth allowed triple can have a periodic central word. The equal-arm cutoffs here do not by themselves specify a last exponent for the original one-ray problem.

## 24. A test for two adjacent trivalent vertices

Work at $p=2$ and write $C$ for the digit cap. An allowed row always refers to the exact lattice test (1). For two distinct projective rows $r,s$ represented primitively put
$$
 \nu(r,s)=v_2\det\binom rs.
$$
This counts their common initial steps. Say four rows form **adjacent branches** if they can be named $a,b,d,e$ with $a,b,d$ pairwise transverse modulo $2$ and $\nu(d,e)=1$. Equivalently $d,e$ agree modulo $2$ but differ modulo $4$. The common first vertex on those last two rays has three outgoing possibilities, back toward the center and separately toward $d,e$.

At depth $H\ge2$ test all four rows through $H$, measured from the first center. The neighboring center automatically has digit cap $\lfloor C/2\rfloor$ by (5), since the three adjacent vertices there pass the cap. A useful description of the level-one restrictions at $C=17$ is to mark digits at least 9 and the middle digit of $181$. Each such mark forbids exactly one direction, namely the annihilator of $e_1$ at its own cut, transported back to the chosen cut. Indeed the level-one crossings in (20) are empty. Thus on any vertex of a bi-infinite chain of allowed steps these marks either are absent or agree on a single forbidden direction. The legal pair is forced in the latter case.

At a digit $17$ the two neighboring legal cuts have endpoint pairs
$$
 \left(\frac{17+\delta}{2},-\frac{\rho}{2}\right),
 \qquad
 \left(\frac{16+\delta}{2},-\frac{1+\rho}{2}\right).
$$
These are the inverse images by bases with first column $(2,0)^{\mathsf T}$ and second column $(0,1)^{\mathsf T}$ or $(1,1)^{\mathsf T}$. Each gives an $8$ with exactly one neighboring $1$, on opposite sides in the two cuts. Also, in any all-depth trivalent solution at $C=17$, some vertex along one of its three rays must have a digit at least $9$ within five steps. Otherwise those same rays through five steps pass cap $8$, contrary to §18 since the central word is aperiodic. Here the digits of a lattice vertex mean those from all its reduced bases. To see why a failure gives an actual large digit, apply the witnessing inverse basis to both endpoints and read the resulting reduced pair as a cut.

### An invariant allowing a three-line computation

At $Q=2^h$ express $d=\alpha a+\beta b$ in primitive representatives, so both coefficients are odd. There is a unique odd $\lambda\bmod Q$ with
$$
       e \ \sim\ \alpha a+\lambda\beta b. \tag{45}
$$
It is independent of the representatives, unchanged by any common invertible linear map, and $\lambda\equiv3\bmod4$ for adjacent branches. This also holds if each row is replaced by its kernel column, since the identification is by a single linear map after transposing. Thus one can store the ordered triple only, splitting the computation according to consecutive bits of $\lambda$. Interchanging $a,b$ or interchanging $d,e$ takes $\lambda$ to its inverse. Doing both fixes it.

The determinant product $\Delta(a,b,d)=\det(a,b)\det(b,d)\det(d,a)$ modulo sign and $8$ of [COMPACT §7](COMPACT.md#7-three-arms-of-equal-depth) gives a second invariant. Substituting $e$ for $d$ multiplies the product by $\lambda$ times an odd square. Thus if $\lambda\equiv3\bmod8$ the simultaneous interchange above exchanges the two classes of $\Delta$ while preserving all tests. It suffices to keep one of them. For $\lambda\equiv7\bmod8$ both are needed.

For each parity class normalize by a fixed unit coordinate. In going from $Q/2$ to $Q$ the high bit of each representative can change independently. The high bit of $e$ changes precisely with the one of $d$, for fixed $\lambda$. Indeed before normalization one may use
$$
    d+(\lambda-1)\frac{\det(a,d)}{\det(a,b)} b .
$$
The second term is unchanged modulo $Q$ by the lift choices because $\lambda-1$ is even. The normalizing coordinate stays odd and unchanged by the choices. Thus each test at $e$ can be imposed by a mask on the very same high bit as at $d$.

### Computation at cap 17

**Result outside Lean.** No adjacent four-line configuration at $C=17$ persists through depth 15. Already at depth 11 there is no branching strongly connected component. Hence §§25–29 apply at this cap. This calculation alone allows the possibility of a single trivalent vertex.

The [paired solver](search/direction_search/four.cpp) specializes the interval and projection procedure of [COMPACT §7](COMPACT.md#7-three-arms-of-equal-depth). It uses kernel columns. The initial eight unordered triples modulo $4$ have six possible orderings each. Both digit transport and the reversal $J$ act on these orderings by their permutations of the parity classes. The fourth line is tested in the initial layer, the lift masks, and every interval refinement. The extra ordering gives a finite invertible permutation action over any prescribed path, so finite cyclic trajectories lift to cyclic trajectories, possibly of a longer period. Pair deletion and the outward interval estimates preserve every recurrent trajectory by the same argument as for three lines.

The search tree branches on the next bit of $\lambda$. For each inverse pair it takes the smaller in order of bits starting at the least significant. The rule is compatible with all shorter prefixes because inversion commutes with reduction. At depth three it also splits by $\Delta$, with the omission justified after (45). A child needs testing only if its parent retained an edge. The [cap-17 sweep](results/direction_search/adjacent17.csv) retained periodic cycles throughout. Above 50,000 refined vertices it used the weaker paired deletion, so component counts there are unspecified.

| Depth | Parameter choices tested | Nonempty after pruning | Cyclic components counted | Branching components |
|---|---:|---:|---:|---:|
| 2–5 | 17 | 17 | 17 | 17 |
| 6–10 | 382 | 382 | — | — |
| 11 | 386 | 184 | 6,006 | 0 |
| 12 | 367 | 42 | 470 | 0 |
| 13 | 83 | 2 | 40 | 0 |
| 14 | 4 | 4 | 72 | 0 |
| 15 | 8 | 0 | 0 | 0 |

The totals refer to the retained parameter representatives. There were 1,247 calls. The largest interval graphs had 6,411,530 vertices and 6,867,336 edges. The sweep's largest storage estimate was 453,086,262 bytes. A [separate replay](results/direction_search/check17-2191.csv) at $\lambda=2191$ without skipping any component tests found, in class $\Delta=\pm3$, seventeen cyclic components with one branching at depth 10 and sixteen cyclic components at depth 14. At these finite depths each component is in the exact interval graph. Indeed projection preserves all cycles and all real tests are recomputed. The argument of §17 lifts each periodic path to actual digit tails, and a branching component gives an aperiodic trajectory since a fixed digit word has only finitely many trajectories. Thus the first absence of branching and of cycles in this particular test occurs at depths 11 and 15 respectively.

The [log checker](search/direction_search/check_adjacent.py) verifies that all parameter choices required after each pruning step have corresponding entries. Its SHA-256 of the count fields in traversal order, omitting timing and memory estimates, was

~~~text
d071ccba62a8ab1541d67ac557807e41dbe53fece6d1b229d30b6f6ac165c350
~~~

Checking the log alone does not verify the actual graphs. For an independent implementation the [Rust variant](search/direction_search/adjacent.rs) of §18 uses row coordinates and retains its old refined intervals during lifting. It also imposes the marked neighbor's digit bound already at the initial step. On caps 8–12 the [two-program comparison](results/direction_search/check-adjacent.txt) agreed on all cyclic and branching component counts at each depth from 2 to the stopping point, in both retention modes. This comparison uses all ratio classes on the C++ side and weights inverse pairs by multiplicity on the Rust side. The full cap-17 sweep uses C++ only.

Replay from the repository root with a preexisting scratch directory, using C++17 and Rust 2021. The last line replays the separate finite enumeration of §28.

~~~sh
c++ -std=c++17 -O3 search/direction_search/four.cpp -o .work/direction_search/four
rustc --edition=2021 --cfg adjacent -O -C codegen-units=1 -C overflow-checks=yes search/direction_search/triple.rs -o .work/direction_search/adjacent
.work/direction_search/four 17 16 --cycles > .work/direction_search/adjacent17.csv
.work/direction_search/four 17 15 --cycles --fixed 2191 --peel 0
python3 -B search/direction_search/check_adjacent.py --cover .work/direction_search/adjacent17.csv --compare .work/direction_search/adjacent .work/direction_search/four
python3 -B search/direction_search/cube.py
~~~

## 25. No two consecutive splitting depths in a common context

The assumption of this section is **absence of an all-depth adjacent configuration at cap $C$**. An empty finite graph of §24 suffices. Let $X$ be the compact shift of words with a transverse triple allowed at every depth, along with any choice of such a triple. Different points may use unrelated choices.

**Claim.** There is an integer $m$ such that among any points of $X$ with a common digit block on $[-m,m)$, no three of their marked rows $r,s,t$ satisfy
$$
      \nu(r,s)=h,\qquad \nu(r,t)=h+1,\qquad h\ge0. \tag{46}
$$
One can choose the rows at different points or at the same point.

Suppose there is a sequence violating the claim with $m\to\infty$. Take subsequences so all three real pairs converge to the same pair and each triple converges. If $h=0$, the limiting rows $r,t$ split at the neighboring vertex, and the other two parity classes are supplied by the original triple at $r$. If $h>0$ is bounded, fix it along a subsequence. In the limit the three rows agree through $h$. Recenter on their common lattice there using an integral basis $U$ of determinant $2^h$. The three forward rows $2^{-h}rU,2^{-h}sU,2^{-h}tU$ have corresponding depths $0$ and $1$ from the first. A fourth row, pointing back, extends indefinitely. To see this take a row $w$ transverse to $r$ in its original triple. Then $wU$ is primitive and reduces to the backward row modulo $2$. Up to depth $h$ one has the backward identity (3). For every $j\ge0$,
$$
     U\Lambda_{h+j}(wU)=2^h\Lambda_j(w).
$$
Indeed $rz$ and $wz$ both divisible by $2^h$ force $z$ divisible by $2^h$, by transversality. This proves the identity, so the entire reverse extension passes the exact cap. A common unimodular reduction of the endpoints finishes this case.

When $h\to\infty$ repeat §§2–3 on all three cuts using their common lattice at depth $h$. For clarity the needed positive constant follows directly from the cap. At each level $j$, for a nonzero $z\in\Lambda_j$ divide out its content in lattice coordinates before completing it to a basis. The gap argument of §11 gives $2^j/D(z)\le C+2$, since otherwise the completed basis would give a witness after orientation and translation. Thus (2) holds with $1/(C+2)$. A bounded normalized basis and (4) give common irrational transformed endpoints in the limit. The three forward rows still split at depths $0,1$ from the first, and the backward segment through $h$ gives a fourth infinite row. This again contradicts the hypothesis.

### Recovering the phase

In particular all points over a common sufficiently long block have the same unordered triple modulo $4$. There is also a finite-depth version. If the §24 graph is empty at $H$, any one word admitting a transverse triple through $H$ has a unique unordered triple modulo $4$ at that precision. Otherwise a differing row together with the other triple is a forbidden four-line witness. On the compact space of such words these residues are locally constant, since the support of each possible residue tuple is closed. As in §8, either a long enough past block alone or a long enough future block alone determines the answer by transporting from an interior cut. This works on the full finite survivor space, without a minimality assumption.

### Squares between marks

Take a cylinder of width $[-m,m)$ as above and a projective matrix phase modulo $4$, multiplied on the right by the digit matrix at each step. Mark all occurrences of this joint cylinder and phase. The word of consecutive first returns, coded by the digit blocks between marks, is square-free. Indeed two copies of the same block of returns give three marks with rows $r,rW,rW^2$ along a chosen arm, where $W$ is the product for the first copy. It is scalar modulo $4$ and is a nonscalar matrix over the integers by positivity. Choose an arm it does not fix, possible since there are three. Then Cayley–Hamilton gives
$$
 \det\binom{r}{rW^2}=(\operatorname{tr}W)\det\binom{r}{rW}.
$$
Here $v_2(\operatorname{tr}W)=1$, contradicting (46).

Without phase marks one still excludes factors of period $l$ and length at least $6l+2m$. Indeed at cuts $l$ apart with the same $[-m,m)$ window the product for one period preserves the unordered triple modulo $4$. The order of the induced permutation is some $t\in\{1,2,3\}$. Its $t$th power fixes all three lines modulo $4$, hence is scalar there by using two as a basis and testing the third. Three cuts separated by $tl$ in the stated factor have the required equal windows and period products, giving the same contradiction.

## 26. At least four types of marked returns

Continue under the assumption of §25 and take any minimal subsystem of the joint space of digits, a transverse triple and the projective matrix phase modulo $4$. For every occurring marked cylinder of §25, or any longer centered digit cylinder with one specified phase, there are **at least four distinct digit blocks of first returns**. The proof also uses the rank estimate (29). The result applies to the central marked system. It gives no analogous assertion about unmarked returns in an arbitrary original digit word.

The blocks between successive marks are nonempty and have bounded length, by minimality. Their two-sided coding is uniformly recurrent, since any fixed string of returns with its two end marks is recognized with finite margins in the marked word. For a prefix code shift **all block boundaries forward by the future length of the common cylinder**, say $l$. Each shifted block is now read between ends of successive occurrences of the common digit word, with a common phase there. Equality of the shifted blocks is equivalent to equality of the original blocks, by adjoining the common length-$l$ string at the end and removing it at the beginning. This works also for overlapping occurrences. At these shifted boundaries the first return is recognized from the previous marked word and the digits read so far, proving prefix uniqueness for the shifted code. All its matrices are still scalar modulo $4$. Its square-freeness follows from equality of the two codings. Use this shifted prefix code only at the final rank step below. The next argument uses the unshifted blocks.

### A walk with only two states

Suppose the number of types is at most three. By square-freeness it is exactly three, since a binary sequence either contains equal adjacent symbols or alternates, giving a square of length four. Denote their unshifted products by $P_i$. Write $h\ge2$ for the largest depth at which all three are scalar modulo $2^h$. It is finite by positivity. Normalize the matrices by odd units to write them as $I+2^h T_i$. Some $T_i$ is nonscalar modulo $2$.

At a mark take one of its three transverse rows which this matrix moves at depth exactly $h$. Such a row exists since fixing three transverse lines modulo $2^{h+1}$ implies scalarity there. Follow that same arm through all marks in both directions. In an integral unimodular chart take the initial row to $(1,0)$. The rows at all marks then have representatives $(1,2^h x_n)$ with $x_n\in\mathbb Z_2$. In this chart the change modulo $4$ is
$$
             x_{n+1}-x_n\equiv (T_i)_{12}\pmod4 \tag{47}
$$
when the block is of type $i$, using the conjugated $T_i$. Indeed the first coordinate before renormalizing is $1\bmod 2^h$, and all terms after division by $2^h$ involving an additional factor $2^h$ disappear modulo $4$. The same type giving an odd increment at the original mark gives an odd increment wherever it actually occurs.

Both parities therefore occur among $x_n$. Two different values of the same parity modulo $4$, together with one of the other parity, would violate (46). Thus there are exactly two states. After naming them $0,1$, the possible letter increments are $0,+1,-1$, distinguished by (47) because the difference of the original two states was odd. Both nonzero signs must occur and they alternate after deleting all zero letters.

If no letter has zero increment, one of the two signs has a single letter. This gives a fixed symbol at every other position. The binary subsequence in the remaining positions has a square, lifting to a square in the full coding. Hence there is one letter of each increment. Denote the state sequence by $(u_i)\in\{0,1\}^{\mathbb Z}$, and the three letters by $Z,P,N$ according as $u_{i+1}-u_i$ equals $0,1,-1$.

### Binary desubstitution

The sequence $u$ contains no factor of period $r\ge1$ and length $2r+1$, since taking consecutive differences would give a square. This implies that it is an image of another such sequence under $\mu(0)=01,\ \mu(1)=10$, up to a shift. Indeed call two equal adjacent symbols a double. There are doubles in every length-five block since the alternative is an alternating overlap. Consecutive starting positions of doubles are separated by at least two and at most four. Distance three gives $00100$ or $11011$. Neither can extend on both sides without a triple or an overlap of period three. Thus all doubles start at the same parity, and pairing at the opposite parity gives the desired decomposition. An overlap in the parent would double to one in the image. This argument iterates at every depth.

In any such binary parent take returns to the symbol $0$, from a $0$ inclusive to the next $0$ exclusive. Their possibilities are
$$
                   A=0,\qquad B=01,\qquad D=011 .
$$
The substitution $\mu$ carries this parsing to the return substitution
$$
       A\mapsto B,\qquad B\mapsto DA,\qquad D\mapsto DBA . \tag{48}
$$
Indeed the three images as binary words are $01,0110,011010$, each followed by the start of another image with digit $0$. Returning from $u$ to its differences takes the three types to $Z,PN,PZN$. The last difference in each uses the next $0$. Thus arbitrarily high tiles of (48) occur in the return coding and hence, under the shifted prefix code above, in the digit sequence.

### The rank contradiction

The list $Z,PN,PZN$ is a prefix code, as are the images in (48). All tile types at every level therefore have distinct prefix-incomparable positive digit images. In particular two cannot commute, since commuting finite words are powers of a common word. The minimum lengths grow. All second iterates in (48) start with $D$, so by further iteration there is a common prefix containing all types with successors. Reverse the entire digit trajectory and the tile words to obtain the common suffix required in §15. Transposition of each product preserves scalarity modulo $4$, and reversal preserves (2) with transformed rows. Indeed $J$ acts on endpoints by $x\mapsto-1/x$, interchanging the roles of past and future. The normalized product of the two forms is symmetric in those roles. The limiting group is trivial by the marked congruence argument of §15.

But the count matrix
$$
    \begin{pmatrix}0&1&0\\1&0&1\\1&1&1\end{pmatrix}
$$
has eigenvalues $2,-1,0$, so every positive power has rank two. Equation (29) requires eventual rank at most one, a contradiction.

## 27. A complexity bound for the marked system

In the setting of §26 let $P_*(n)$ count words of length $n$ in the minimal sequence of **digit and projective matrix phase modulo $4$**, with no further row labels. Then
$$
                  P_*(n+1)-P_*(n)\ge3\quad(n\ge2m). \tag{49}
$$
Here $m$ is as in §25, enlarged to at least one. A useful part of the proof excludes an alternating two-vertex presentation even when it is obtained by grouping longer blocks.

### Marks and groups of blocks

In §26 the lower bound of four did not need the occurrences to be *all* the visits to a cylinder once the code properties were supplied. It applies to any two-sided sequence of selected cuts with a common $[-m,m)$ context and common phase, provided the blocks between the cuts take finitely many values and have a prefix code after moving every boundary $m$ digits to the right. Indeed square-freeness at the selected cuts still follows from Cayley–Hamilton, (47) still applies to each block, and (48) only needs actual occurrences of arbitrarily high tiles. We use just this version. The marked cuts in what follows are always $m$ digits **before** the corresponding boundaries of a prefix code. Thus their products are computed at the common contexts.

For $n\ge2m$ follow the graph of length-$n$ marked words with edges given by length-$(n+1)$ words. It is strongly connected by minimality. The excess of edges over vertices is the left side of (49). With no branching the sequence would be periodic. With only one vertex of outdegree greater than one and excess at most two, the returns to this vertex are determined by one of at most three exits. The digit blocks between the ends of the marked words form a prefix code, since the phase at the next position is determined and the different exits read different digits. The corresponding cuts $m$ places earlier share the required context and phase. This contradicts §26.

The remaining case with excess at most two has two vertices of outdegree two. Contract the forced paths from each exit up to the next such vertex. If one vertex has an exit returning directly to itself, take returns to that vertex. There is the direct return, and the other exit goes to the second vertex. From there either both choices return to the first vertex or one can go round a loop at the second vertex before returning. The loop can occur at most once consecutively by §25 at the second vertex. Thus there are again at most three returns, with a prefix code at the ends of the marked words, a contradiction.

### The alternating presentation

Suppose then that the two types of boundary alternate. Write $A_0,A_1$ for the two choices at the first, $B_0,B_1$ at the second, using the same notation for the positive digit matrices between the corresponding unshifted marked cuts. At every boundary of a given type there is a common context and phase. After shifting all boundaries by $m$ digits, each type has a prefix code for its two choices. No block of an even number of choices can repeat immediately, by the square test of §25. Each pair $A_iB_j$, and each pair $B_jA_i$, must occur. Otherwise grouping pairs at one type gives at most three blocks, with the required prefix property. These conditions are the only ones needed for the argument below. In particular they will apply again to new groupings with the same context and prefix properties.

Put $F_{ij}=A_iB_j$. Let $h\ge2$ be the largest common projective identity depth of these four matrices. The following three matrices are also scalar modulo $2^h$,
$$
       U=A_1A_0^{-1},\qquad V=A_0B_0,\qquad
       W=A_0B_1B_0^{-1}A_0^{-1},\qquad
       F_{ij}=U^i W^j V .
$$
Choose a transverse row at a first-type cut detecting motion at depth $h$ by some $F_{ij}$ as in (47). Write $f_{ij}$ for the increments modulo $4$ in that calculation. They satisfy
$$
 f_{00}+f_{11}=f_{01}+f_{10}\pmod4,\qquad
 f_{ij}\in\{0,1,-1\}. \tag{50}
$$
The relation follows by adding the linear terms, since products of errors are divisible by $2^{h+2}$. The allowed states are two residues differing by an odd number, and both signs occur. At second-type cuts first right-multiply the rows by $A_0^{-1}$ to compare in the same chart. The step $B_jA_i$ then acts by $A_0 B_j A_i A_0^{-1}=W^j V U^i$. Its increment is the same $f_{ij}$. The second-type rows in this chart are congruent to the initial row modulo $2^h$, since $A_i A_0^{-1}$ is scalar there. They too see both parities because all pairs occur. Thus at each type the nonzero increments alternate. All chart changes here preserve determinant valuations.

The number of nonzero entries in (50) is either two or four. With four, there are two signs of each kind by (50). A checkerboard is impossible. Indeed number the successive choices by a binary sequence $b_k$. For a checkerboard, the sign on each adjacent pair is determined by $b_k+b_{k+1}\bmod2$. These bits at distance two must be opposite by alternation at each boundary type. They are thus periodic of period four, forcing $b$ to be periodic, a contradiction. The other possibility is signs constant on each row or on each column. After interchanging the roles of the two types if necessary, the $A$ labels alternate. Group the next two choices at each first-type boundary, using the two new types according as the first label is $0$ or $1$. The new choices are
$$
        A'_j=A_0 B_j,\qquad B'_j=A_1 B_j. \tag{51}
$$
The two types alternate and the required prefix property is retained. All four pairs in each order are required again by §26.

### The other grouping

With two nonzero entries, they are opposite signs on a diagonal by (50). Temporarily relabel so that
$$
                            f_{ij}=j-i .
$$
Write $x_n,y_n$ for the successive labels in the pairs $A_{x_n}B_{y_n}$. The two possible states at each boundary type can be named $0,1$ with the positive increment taking $0$ to $1$. Thus for two binary state sequences we have the integer identities
$$
   p_{n+1}-p_n=y_n-x_n,\qquad q_{n+1}-q_n=y_n-x_{n+1}.
$$
It follows that $p_n-q_n-x_n=p_{n+1}-q_n-y_n$ is constant, either $0$ or $-1$ since both labels occur. If it is zero, an $A_1$ takes state $1$ to state $0$ when going from $p_n$ to $q_n$, and a $B_1$ takes state $0$ to state $1$ when going from $q_n$ to $p_{n+1}$. The other choices preserve the state. If the constant is $-1$ the two distinguished labels are instead $A_0,B_0$. Thus in the original notation one distinguished choice of each type occurs alternately after deleting the other choices. The two distinguished labels have zero joint increment.

Call the distinguished labels $1$ at both types for the moment. The gap between successive distinguished choices is odd. It is $1$ or $3$, since four nondistinguished choices in a row would be a square. Use as new boundaries the cuts just **after** distinguished choices, so the new options at the two alternating types are
$$
   (A'_0,A'_1,B'_0,B'_1)=
   (B_1,\ B_0 A_0 B_1,\ A_1,\ A_0 B_0 A_1). \tag{52}
$$
The boundaries are subsets of the previous boundaries according to type. For each type the two new words start with different previous options, retaining the prefix property at shifted boundaries. Again §26 requires both options and all four pairs in both orders.

### A conjugacy forces the next grouping

After **either** grouping, $U'$ and $W'$ are conjugate by a projectively scalar matrix modulo $4$. For (51) put $D=A_1A_0^{-1}$. Then $U'=A_0B_1B_0^{-1}A_0^{-1}$ and $W'$ is its conjugate by $A_0B_0 D$. For (52), $U'=B_0 A_0$ and $W'$ is its conjugate by $B_1 A_0$. Every stated conjugator is scalar modulo $4$ since all pair products return to the original phase.

At the new common depth $h'$, conjugation by such a matrix leaves the increments in (47) unchanged. Indeed it does not change the reduction modulo $4$ of the coefficient of $2^{h'}$ after using a common scalar normalization. Consequently the new table has $f_{10}=f_{01}$. In the four-entry case this would force the prohibited checkerboard. In the two-entry case the nonzero entries are therefore at $00,11$. In the current labels the distinguished choices of (52) must have **opposite** indices, since their joint increment is zero.

Use the symbols $0,1,2,3$ in order for $A_0,A_1,B_0,B_1$. The only possible recodings after the first grouping now have the following lists of images,
$$
       G=(2,302,1,031),\qquad J_0=(3,213,0,120).
$$
Any two further groupings give a contradiction. The table gives a required pair at the last level and its image at the level before both groupings. The first map indicated is applied to the letters in the output of the second.

| Maps | Pair | Image |
|---|---|---|
| $G,G$ | $13$ | $03\,1212\,031302$ |
| $G,J_0$ | $31$ | $30\,2121\,302031$ |
| $J_0,G$ | $13$ | $12\,0303\,120213$ |
| $J_0,J_0$ | $31$ | $21\,3030\,213120$ |

Each contains a square with a two-choice root. This completes the proof of (49).

For the projection to digits, if the number of possible phases above an infinite word is $k$, it is constant by minimality and the finite sets of phases are locally constant as in §8. Thus $P_*(n)=kP(n)$ for all sufficiently large $n$ by centering a determining window in the digit block. By §25 and the fact that a phase transports the unordered triple modulo $4$, $k\le6$. To see the latter assertion directly, the unordered triple multiplied on the right by the inverse phase is a continuous shift-invariant quantity and hence constant on the joint minimal system. A projectivity fixing the three transverse lines modulo $4$ individually is scalar. Therefore the unmarked lower bound on successive differences provided by this argument is $\lceil 3/k\rceil$, with no claim of a factor-three bound for general unmarked complexity.

## 28. The residual graph for the unmarked complexity

Continue under the absence of adjacent branches in §25. Let $X$ now denote a minimal digit language with a transverse triple above each word. Write $P(n)$ for its unmarked factor complexity. The following is a further restriction, using the small [finite enumeration](search/direction_search/cube.py) below.

Suppose $P(n+1)-P(n)=1$ infinitely often. Then the phase multiplicity $k$ in §27 must be six. At every sufficiently large such $n$ there is one right-special word of length $n$ and the blocks of first returns between its ends have two types. The products of these two types act modulo $2$ as a **three-cycle and a transposition**. Write $R,S$ respectively for the two types. There is an additional state in $\mathbb Z/3\mathbb Z$, with all three values attained, such that

* $R$ advances the state by $1$,
* $S$ is forbidden at state $0$ and adds one fixed $b\in\{-1,0,1\}$ elsewhere.

The statements about the labels concern this coding for each $n$. The restriction does not rule out the remaining three-state graphs.

### A minimal extension by the full matrix

Adjoin a matrix coordinate $F\in G=\mathrm{PGL}_2(\mathbb Z_2)$ to the digit shift, multiplied on the right by the digit matrix at each step. Take a minimal subsystem $\Omega$, translating on the left so it contains a pair $(w,I)$. There is a finite group $H\subset G$ for which all fibers of $\Omega$ are left orbits $HF$. Indeed the left translations stabilizing $\Omega$ form a closed group. Two points with the same digit word differ by such a translation, since the translate is minimal and intersects $\Omega$. For a transverse triple $q_0,q_1,q_2$ above $w$, the rows $q_jF$ are allowed above the word at every point of $\Omega$ by density and closedness. Thus $H$ preserves the unordered triple modulo $4$ by §25. An element trivial modulo $2$ must fix this triple individually modulo $4$, so is projectively scalar there. A nonidentity such element moves at least one of the three exact rows. Its powers on that row fill a ball in the closure by the binomial argument of [RETURNS §1](RETURNS.md), giving an impossible rational allowed row above $w$. Thus $H$ injects into $S_3$ modulo $2$, and $|H|=k$. The projection to digits and phase modulo $4$ is a minimal system as in §27.

Use an occurring long digit block with the cut $m$ digits before its end, so the $[-m,m)$ context and the set of possible phases modulo $4$ are fixed there. Here one may enlarge $m$ first to cover a determining radius for the latter finite sets. Consider visits in $\Omega$ to this block, including all phases. More generally we may take any nonempty clopen set of marks in $\Omega$, invariant under left $H$, with this same context and a constant set of phases modulo $4$. For later groupings the latter means a single left coset modulo $4$ at the marks. Normalize again by left translation so some marked pair has $F=I$, conjugating $H$ and transporting the reference triple accordingly. Every marked matrix is now congruent modulo $4$ to a unique member of $H$.

Suppose the first-return digit blocks take two values. This is automatic in the opening situation. From the unique right-special vertex each exit is followed by forced steps until returning, and the two options differ on their first digit when boundaries are moved to the ends of the marked words. In later groupings we will still have two choices distinguishable from finite windows in $\Omega$. Use $W_0,W_1$ for the matrices between the actual marks before moving boundaries. The shift to the ends conjugates both by the same matrix because the $m$ digits following the marks agree. In particular permutation orders do not change.

Let $h\ge2$ be maximal such that all marked $F$ lie in $H G_h$, where $G_h$ is the projective kernel modulo $2^h$. It is finite since otherwise every marked matrix lies in the finite group and a nonempty positive return product would have finite order. Write
$$
      F=g K,\qquad K=I+2^h T,\qquad
      W_i=g_i(I+2^h D_i),\qquad g,g_i\in H .
$$
The factors near identity use integral unit-normalized representatives. Existence of $g_i$ follows by comparing the two endpoint marks of any occurrence. The update of $g$ is right multiplication by $g_i$. The two $g_i$ generate $H$ by minimality and left invariance.

### Three coordinates on the first two varying levels

Record $x_j=\det\binom{q_j}{q_jT}\bmod4$. This does not depend on the choice of normalized representative of $K$. Differences of $x_j$ detect the corresponding differences between the possible rows $q_j K$ at levels $h$ and $h+1$, by expanding the determinant and using $2h\ge h+2$. Those rows are allowed at the marks because the system is left $H$-invariant. Each coordinate range includes $0$. If both parities occur, (46) leaves exactly two residues differing by an odd number. Otherwise the range is contained in $\{0,2\}$. At least one coordinate sees both parities since fixing three transverse rows at the next level would contradict maximality of $h$.

After translation of the active coordinates, the possible states lie in an eight-point box, with a factor $\{0,1\}$ in each active coordinate and $\{0,2\}$ in each remaining coordinate. The update for a letter is a restriction to the box of
$$
       x'_j=\operatorname{sgn}(\pi_i)x_{\pi_i(j)}+c_{i,j}\pmod4,\qquad
       q_jg_i^{-1}\sim q_{\pi_i(j)}\pmod4 . \tag{53}
$$
Indeed the new near-identity factor has linear term $g_i^{-1}Tg_i+D_i$ modulo $4$. In the determinant evaluation the conjugation contributes $\det g_i$ times an odd square, and $\det g_i\bmod4$ is the sign of the permutation. To verify the sign, use a projective chart taking the three lines to the two coordinate lines and their sum, where the two elementary transpositions have determinant $-1$. The term from $D_i$ and the coordinate translations only affect the fixed $c_{i,j}$.

The observed states lie in a strongly connected component of the graph given by (53), with both letter choices possible somewhere in that component. Otherwise the coding is periodic. Moreover the lift of this component by the phase $g\mapsto gg_i$ is strongly connected on its full product with $H$. For observed states this follows because each normalized $K$ occurs with all $g$ by left invariance, and the first return map of a minimal system on a nonempty clopen section is minimal. For any additional state in the component one can attach a path to and from an observed state. Each path permutes the phase bijectively, giving the same conclusion.

### Finite enumeration and induction

By (49), $k\ge3$ if differences of one occur infinitely often. The enumeration uses the seven nonempty choices of active coordinates, all $4^3$ translations for each letter, and five generating pairs up to renaming the three coordinates and interchanging letters. Write $r$ for a three-cycle, $s,t$ for distinct transpositions. Keep any branching component varying in every indicated active coordinate and passing the lifted connectivity test. The [counts and return lists](results/direction_search/cube.txt) show that all surviving components have three active coordinates. Counts include distinct assignments giving the same graph.

| Generators | States | Branching states | Count |
|---|---:|---:|---:|
| $1,r$ | 3 | 1 | 12 |
| $r,r$ | 3 | 1 | 24 |
| $r,r$ | 5 | 1 | 12 |
| $r,r^{-1}$ | 3 | 1 | 24 |
| $s,t$ | 3 | 1 | 4 |
| $r,s$ | 3 | 2 | 6 |

The last line consists of the three-state graphs in the statement. To read the other lines, mark the unique branching state of the new graph. It must occur with both choices, or the observed coding would be periodic. These marks again form a clopen left-$H$-invariant section since the normalized $K$ is unchanged by this left action. Each first return is determined by the initial option, with both options occurring. In the shifted prefix code the two new words still begin with different digits. The induction above can therefore be repeated.

For the cyclic group, the printed return words in the enumeration show that at most two inductions are needed to reach the case $1,r$, allowing relabeling. From then on, with letter $0$ for the identity and $1$ for the cycle, the next pair in this same order is always
$$
                   (111,\;01)\quad\text{or}\quad(111,\;011).
$$
The next cycle can be the inverse of the previous one. Each rule is a bounded composition of the elementary operations of §6. Both images end with $1$ and a bounded number of iterations gives a common suffix containing the two types with predecessors. The minimum lengths grow, and the shifted codes remain prefix codes. Thus §6 excludes the cyclic case.

### The case of two transpositions

The enumeration gives only $(010,110)$ or $(001,101)$ for the two first returns, and the resulting permutations are again distinct transpositions. If the two starting digit words between the shifted marks are $A,B$, the iterated words are therefore
$$
  A_i=A T_i,\qquad B_i=B T_i,\qquad
  T_0=\varnothing,\qquad
  T_{i+1}=T_i F_i,\qquad F_i=A_iB_i\ \text{or}\ B_iA_i .
$$
In the coding by the level-$i$ words both two-letter factors $AB,BA$ are right-special, viewing $A,B$ as labels. For example, if every next-level tile is a variable symbol followed by $AB$, this fixed $AB$ is followed by either symbol. The other pair $BA$ occurs before $B$ inside the tile starting with $B$ and before $A$ straddling a tile boundary followed by a tile starting with $A$. The other choice of fixed suffix is identical with letters exchanged.

For all large $i$ the common suffix of the digit pasts at level-$i$ boundaries has length exactly $s_i=|T_i|+c$ for one fixed $c$. Indeed the original boundaries are the ends of successive occurrences of one fixed right-special digit word. The last return type is determined there by reading that word's length plus $\max(|A|,|B|)$ digits backward, locating the preceding occurrence and reading the intervening block. In particular two pasts ending in different original return types differ within that bounded window. Immediately before the last $T_i$, pasts at a level-$i$ boundary end in $T_i A$ or $T_i B$. In a fixed window these two possibilities stabilize since the $T_i$ grow by adding a prefix to their common final subword: explicitly $T_{i+1}=T_i F_i$ ends in $T_i$. Thus their exact common backward agreement is a constant $c$.

Extend the two right-special pairs at level $i$ on the left by the common $s_i$ digits. Each extended digit word remains right-special since $A,B$ begin with different digits. The two words have equal length $s_i+|A_i|+|B_i|=s_{i+1}$ and their final digits agree for exactly $s_i$ places. Taking suffixes gives two distinct right-special digit words at **every** length in $(s_i,s_{i+1}]$. This contradicts infinitely many differences of one. It dispenses with any assumption on the trace of the fixed ratio $P(A)P(B)^{-1}$.

### A count restriction between exceptional lengths

In the remaining mixed case let $W$ be the right-special block at one sufficiently large length $n$ of difference one. For any sufficiently long right-special block $W'$ the final $n$ letters are $W$. Between consecutive ends of $W'$ count returns of each type to $W$. Then
$$
                        \#R+b\#S\equiv0\pmod3. \tag{54}
$$
In particular, between two such lengths of difference one with the larger sufficiently large depending on the smaller, the two-by-two matrix of return counts has determinant divisible by three. No nonzero determinant is asserted. Labeling the next pair $R',S'$ by their permutation types as well, the counts of $S$ in $R'$ and $S'$ respectively are even and odd.

Indeed the three-state function on the marks is continuous and invariant under left $H$, so descends to a locally constant function of the digit word alone. The quotient map from $\Omega$ identifies exactly the left $H$-orbits. The state at an end of $W$ is determined by sufficiently many preceding digits. To see this, choose an earlier occurrence far enough back for its determining window to be in the known past. Bounded gaps ensure it can be found within bounded distance. From there transport forward along the known return blocks. Thus all ends of $W'$ have the same state, giving (54). The parity assertions follow by multiplying the signs of the permutations.

## 29. Short powers on every aperiodic one-row trajectory

Assume no all-depth adjacent configuration exists at cap $C$. There is an integer $m=m(C)$ such that in any **aperiodic** two-sided word with just one all-depth allowed row, a factor of period $l$ has length strictly less than
$$
\begin{cases}
 4l+2m&\text{if the period product has even trace},\\
 3l+2m&\text{if it has odd trace and determinant }-1,\\
 6l+2m&\text{if it has odd trace and determinant }1 .
\end{cases} \tag{55}
$$
In particular the upper limit of length divided by period, as the period tends to infinity, is at most six, or four on odd periods. For a genuine survivor $x$ of item 1 in §1, the result applies to every factor recurring arbitrarily far out in $x$, since every simultaneous word limit is aperiodic by [QUADRATIC-ROWS](QUADRATIC-ROWS.md). A bound for all transient factors of the one-sided input is not asserted.

### Four samples

Among any cuts with a common $[-m,m)$ block, each carrying an all-depth allowed row, two configurations are impossible once $m$ is sufficiently large.

* Four of the rows form adjacent branches modulo $4$ at the present cut.
* Four of the rows $r,r_0,s,t$ have
$$
       \nu(r,r_0)=h_0<h=\nu(r,s),\qquad \nu(r,t)=h+1. \tag{56}
$$

For the first use compactness. For the second suppose instead there are examples with $m\to\infty$. If $h\to\infty$, use the same zoom at $h$ on $r,s,t$ as in §25. It uses no third direction at any of the original cuts. If $h$ is bounded, fix $h_0,h$ and take limits on one common word. First pass to a common lattice basis at depth $h_0$. All four forward rays survive, and their mutual depths decrease by $h_0$ by taking determinants. The new $r_0$ is transverse to the new $r$. At the remaining depth $h-h_0$, use the extension through $r_0$ in the fixed-depth argument of §25. This gives four infinite rays at adjacent branches, again impossible.

### Period products

In a factor long enough to supply the indicated cuts, start $m$ places inside it. The cuts at multiples of the period, stopping at least $m$ from its other end, all have matching $[-m,m)$ windows. The rows there are $rP^i$ for a positive period product $P$, up to units. Cyclic rotation of the period leaves trace and determinant unchanged. No row here can be fixed by a positive power of $P$. Indeed by (2) with constant $1/(C+2)$ as in §25 the two individual endpoint forms satisfy the hypothesis of [the quadratic row test](QUADRATIC-ROWS.md#the-endpoint-test). Both endpoints would be fixed by that power. Its positive and negative eigenlines are exactly the forward and backward endpoints of the periodic repetition, contradicting aperiodicity.

Write $T=\operatorname{tr}P$, $D=\det P$. For any $i\ge1$ Cayley–Hamilton gives
$$
 \nu(r,rP^{2i})=\nu(r,rP^i)+v_2(\operatorname{tr}P^i).
$$
If $T$ is even, $\operatorname{tr}P^2=T^2-2D$ has valuation one. Thus cuts $0,1,2,4$ in period units give (56).

If $T$ is odd then modulo $2$ the product cycles the three projective lines. For $D=1$, $T^3-3T$ has valuation one, so the cuts $0,1,3,6$ give (56). For $D=-1$ use cuts $0,1,2,3$. The first three rows are transverse. The last agrees with $r$ modulo $2$. If it also agreed modulo $4$, then $P^3$ would fix all three lines there by commutation with $P$. It would be projectively scalar modulo $4$, impossible since its determinant is $-1$ and every odd square is $1$ modulo $4$. This proves (55).

## 30. Transitivity and two separated branch points

At the prime two fix any digit cap $C$. Suppose some cut has four all-depth allowed rows $a,b,d,e$, with $a,b,d$ pairwise transverse and $\nu(d,e)=l$ a finite positive integer. Then there is a **minimal** trivalent digit language admitting this configuration for which the stabilizer $H$ of §28 acts **intransitively** modulo two. It need not be the orbit closure of the initial word.

In particular, if the cap excludes adjacent branches and still permits two trivalent vertices at any finite distance, it permits a minimal trivalent language with
$$
                 P(n+1)-P(n)\ge 2\qquad(n\text{ sufficiently large}). \tag{57}
$$
Indeed the intransitive group injects into $S_3$ under that exclusion, hence has order at most two. Then (49) gives (57).

### Finite trees and recentering

For clarity, directions are rays in the tree of index-two lattice steps up to homothety. The root is the integral lattice. A vertex at distance $k>0$ is represented uniquely by a sublattice of index $2^k$ containing a primitive vector at two. In a basis containing such a vector its elementary divisors are $1,2^k$, so it is the kernel of a primitive projective row modulo $2^k$. Of its three index-two sublattices one is twice the parent and the other two give its children, the two lifts of that residue. This also describes adjacency from any other root by using a lattice basis there. The cap condition at a vertex is unchanged by scaling a basis and is imposed with the two endpoints in the corresponding coordinates.

Use finitely many allowed rays at one cut and take the union of their paths. We can root this tree again at any vertex on these paths. In fact a basis of the new root lattice changes the endpoint pair by its inverse. A further unimodular basis change reduces the pair as in §3, since the endpoints are irrational. Every path from the new root to a chosen end lies in the old union, and all its vertices still satisfy the same cap by the basis rule. Thus the same ends give allowed rows at the new reduced cut. The depth of a split of two rays from this cut is again their determinant valuation.

We may also take a minimal digit system **while retaining this finite arrangement**. Record the digit word and the finitely many rows, and take a minimal subsystem of their joint shift orbit closure. All pairwise split depths persist, as finite congruence conditions preserved by every shift. Each row still passes the cap by closedness. The projected digit system is minimal. At a word $w$ of this system take the minimal extension by matrices of §28, with $(w,I)$ in it. Every allowed row at $w$ has all its $H$-images allowed there, by density of the orbit of $(w,I)$ and closedness. The use of $H$ here needs neither finiteness nor absence of adjacent branches.

### Growing the tree

Suppose that every minimal trivalent language exhibiting the specified split $l$ has transitive $H$ modulo two. Root the initial arrangement at its first trivalent vertex and take a minimal system retaining it. From this root the pair $d,e$ makes a new trivalent vertex at distance $l$ in one direction. Transitivity provides such a pair in each of the other two directions. Retain all these rays.

At any new terminal trivalent vertex, recenter and take a minimal subsystem retaining the whole arrangement so far. The preceding trivalent vertex still lies $l$ steps away. Two ends through its other two directions give a pair that splits at depth $l$ in the backward direction. There are also ends in both forward directions at the new root. Thus this minimal system again has the required four-row pattern, and transitivity inserts a pair splitting at depth $l$ in each forward direction. These additions preserve all previously recorded ends. Only finitely many steps are needed to perform the construction through any fixed generation. No assertion of uniform recurrence for a limit of recentered words is used.

Root again at the original distinguished vertex of the resulting finite pattern. With $s$ generations of new vertices the pattern has at least $3\cdot 2^{s-1}$ different allowed residues at depth $sl$. The cap implies (2) with constant $1/(C+2)$ by §25. Thus (27) bounds the logarithm of this number by $O_C((sl)^{1-\kappa})$, a contradiction as $s\to\infty$ with $l$ fixed.

### The remaining case for (57)

Assume the cap excludes adjacent branches, permits an all-depth triple, and no minimal trivalent language satisfies (57). The preceding proof and §28 now give the following restrictions.

* Every trivalent cut has **exactly three** allowed rows. In a minimal system its group $H$ permutes those three exact rows as the full $S_3$.
* For each fixed $L$ one can choose a single $m(L)$ such that in a common $[-m(L),m(L))$ digit block of trivalent cuts there are no rows $r,s,t$ with
$$
       \nu(r,s)=h,\quad \nu(r,t)=h+l,\quad 1\le l\le L.
$$
Indeed the compactness and recentering argument of §25 applies verbatim after passing to a subsequence with $l$ fixed. It would produce a four-row configuration with split $l$.

The last assertion controls a bounded interval of splitting depths uniformly in its starting depth. It does not supply a rate for $m(L)$.

## 31. A second congruence test on the three-state case

Continue in the remaining case of §30, where (57) fails on every minimal trivalent language. Work at the marks of §28 with mixed return matrices $R,S$. For this section assume all five edges of its three-state graph actually occur. This does **not** assume that paths obtained by joining the edges all occur.

The first variation depth $h$ of §28 now gives a second depth $n$ with
$$
                      h+2\le n\le 2h. \tag{58}
$$
If $n<2h$, both counts of returns between sufficiently long matching digit blocks at marks are zero modulo three. More specifically a second continuous state $j$ modulo three can be used along with the state $i$ of §28. One of the following holds.

* $R$ adds $1$ to $j$, while $S$ requires $j\ne0$ and adds $b'\ne b$ modulo three.
* $b=1$, $R$ preserves $j$, and $S$ adds $1$ to $j$. At $i=1,2$ the letter $R$ requires $j\ne0$.

The case $n=2h$ has smaller necessary graphs listed below. These are restrictions at the chosen marks. No sufficiency for infinite survival is asserted.

### Missing edges in the first graph

The five edges are the three $R$ edges and two $S$ edges. To see how the hypothesis arises, retain only the occupied edges and impose the phase connectivity of §28. In the [enumeration](results/direction_search/cube.txt) the bit of weight $2^{2i}$ denotes an $R$ edge at $i$, the bit of weight $2^{2i+1}$ an $S$ edge. All proper possibilities have just one branching state. Their first returns, writing $R=0,S=1$, are

| $b$ | Mask | Returns |
|---:|---:|---|
| $-1$ | 45 | $01,10$ |
| $1$ | 45 | $010,110$ |
| $1$ | 57 | $001,101$ |

The first case induces two distinct transpositions. In each of the other two cases we can pass to the two new mixed returns. Repetition of those two rules forever is excluded by the common-suffix proof of §28 for the two transpositions. That proof uses only the rules themselves, keeping at each step the names of the two letters according to their original first digits. For a finite number of preliminary groupings the new marks are recognizable from a sufficiently long digit past. Indeed membership in each marked section is locally determined, and the state at a return boundary is recovered from an earlier determining window by forward transport as in (54). This provides the same bounded backward recognition used in that proof. Thus one reaches a mixed coding using all five edges, possibly after taking such further returns.

### Choice of coordinates

Use a reference mark in state zero and translate the extension on the left so its frame is the identity. The exact three allowed rows are permuted by $H$ by §30. A simultaneous projective change over $\mathbb Z_2$ lets us use
$$
 g=\begin{pmatrix}0&-1\\1&-1\end{pmatrix},\qquad
 t=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
 q_0=(1,-1),\quad q_1=(0,1),\quad q_2=(1,0)
$$
for the rotation, transposition, and rows. Indeed a projectivity is determined by the images of a transverse triple, and the triples can be identified using the first two as axes and rescaling by units. Label the rows so that $q_jg^{-1}\sim q_{j+1}$ and $q_jt\sim q_{-j}$. The return $R$ has determinant $+1$, since its reduction modulo four is projectively $g$. Take its sign so that $V=Rg^{-1}\equiv I\bmod4$ as matrices. All other matrix congruences below are projective unless indicated.

At each mark use the normalized $K$ of §28. Let $n$ be the largest depth such that all normalized frames in any **one** of the three states agree modulo $2^n$ within that state. This means the congruence is required in all three states separately. It holds at $h+2$ since the three determinant coordinates determine the near-identity frame to that depth. It cannot hold indefinitely since this would give a finite set of frames along a trajectory, whereas no positive digit product is scalar.

Set $K_i=g^{-i}R^i$ for integer indices. Since the three $R$ edges occur, the representative in state $i$ is $K_i\bmod2^n$ for $i=0,1,2$, and $R^3\equiv I\bmod2^n$. The two $S$ edges give
$$
                  C_i=t^{-1}K_i S K_{i+b}^{-1}\equiv I\bmod2^n,\qquad i=1,2.
$$
Here $K_3=R^3$ is used when $2+b=3$. As $K_{i+1}K_i^{-1}=g^{-(i+1)}Vg^{i+1}$, comparison of the $C_i$ shows that $V$ commutes modulo $2^n$ with the reflection
$$
                        J=g^{2+b}t g^{-2}.
$$
Indeed $C_2C_1^{-1}$ is the product of $t^{-1}K_2K_1^{-1}t$ and the $C_1$-conjugate of $K_{1+b}K_{2+b}^{-1}$. This conjugation can even be dropped modulo $2^{n+2}$ because the latter factor is scalar modulo four.

### The depth of the first correction

For actual matrices write $T=\operatorname{tr}R$. From $R^3=(T^2-1)R-TI$ and nonscalarity modulo two one gets $T\equiv-1\bmod2^{n-1}$, since $T\equiv-1\bmod4$. If $JVJ\equiv zV\bmod2^n$ as matrices, taking traces gives $z\equiv1\bmod2^{n-1}$ since $\operatorname{tr}V$ has valuation one. The centralizer of $J$ modulo $2^{n-1}$ is spanned by $I,J$, as a column and its $J$-image can be chosen to form a basis already modulo two. Using $\operatorname{tr}(Jg)=0$ and the value of $T$, we get
$$
                  V\equiv I+\lambda J\pmod{2^{n-1}},\qquad v_2(\lambda)=h. \tag{59}
$$
The valuation follows because scalarity of $V$ to depth $h+1$ would make all three $K_i$ scalar there. Since $\det V=1$, we have
$$
                 v_2(2-\operatorname{tr}V)=v_2\det(V-I)=2h.
$$
In particular $n\le 2h+1$. We next eliminate equality and separate $n=2h$ from the earlier depths.

For any integral matrix $Y$ use the linear forms
$$
  D_j(Y)=\det\binom{q_j}{q_jY},\qquad
  L(Y)=\sum_j D_j(Y)=\operatorname{tr}((g-g^{-1})Y).
$$
For a projectivity scalar modulo $2^n$ let $[I+2^nY]$ denote the vector of the three $D_j(Y)$ modulo four, using any representative in this form. Brackets add under multiplication. Conjugation $Y\mapsto g^{-1}Yg$ gives the cyclic shift $\rho x=(x_{j+1})_j$ and conjugation by $t$ gives $\tau x=(-x_{-j})_j$.

Write $u=[R^3]=(a,a,a)$, $c=[C_1]$, $E=[C_2C_1^{-1}]$. At a mark in state $i$ put $y=[K K_i^{-1}]$. The update on $(i,y)$ uses the same first state as §28. The second coordinate changes by
$$
\begin{aligned}
 R &: y\longmapsto \rho y+\mathbf 1_{i=2}u,\\
 S &: y\longmapsto \tau y+c+\mathbf 1_{i=2}E+\mathbf 1_{i=2,\ b=1}u .
\end{aligned} \tag{60}
$$
The final term accounts for $K_3$ in place of $K_0$. The comparison of the $C_i$ above gives
$$
              E=[g^{-(2+b)}JVJV^{-1}g^{2+b}],\qquad
              E+\tau\rho^{-b} E=0.
$$
The reflection conjugates its displayed commutator to the inverse, and $g^{-(2+b)}Jg^{2+b}=t g^b$.

The key scalar test is
$$
        \chi=2a+\sum_j E_j
              \equiv \frac{2(2-\operatorname{tr}V)}{2^n}\pmod4 . \tag{61}
$$
Indeed $a=(T^2-1)/(2^n T)\bmod4$ since each $D_j(g)=-1$. Thus $2a\equiv4(T+1)/2^n\bmod4$. Write $JVJ=z(I+2^n Y)V$ with $z\equiv1\bmod2^{n-1}$. Applying $L$, and using $L(JVJ)=-L(V)$ and $V\equiv I\bmod4$, gives
$$
   \sum_j E_j\equiv -(1+z^{-1})L(V)/2^n
              \equiv -2L(V)/2^n\pmod4 .
$$
The last replacement uses $L(V)=2T+\operatorname{tr}V\equiv0\bmod2^{n-1}$ and $n\ge4$. This proves (61).

### Sharing a coordinate across two states

Within each state and each coordinate, the possible values of $y_j$ occupy at most two residues modulo four by (46). At least one state and coordinate exhibit both parities by maximality of $n$. The origin $(0,0)$ occurs, as does $(1,0)$ by its forced $R$ edge.

The additional comparison is between $i$ and $i+1$ modulo three. Write $j_*= -1-b\bmod3$, the index of the row fixed by $J$, and $j_i=j_*-(i+1)=1-b-i\bmod3$. The displacement $D_{j_*}(V)$ is divisible by $2^{n-1}$ by (59). Using $q_{j_*}J=\pm q_{j_*}$, $\det J=-1$ and the same equation for $JVJ$ gives
$$
    E_b\equiv -(1+z^{-1})D_{j_*}(V)/2^n
          \equiv -2D_{j_*}(V)/2^n\pmod4.
$$
Here the coordinate index $b$ comes from $j_*-(2+b)\bmod3$.

* If $E_b$ is odd, the corresponding two rows at the different states are separated at depth exactly $n-1$, by the formula for $K_{i+1}K_i^{-1}$. Thus within either state the coordinate $y_{j_i}$ has only one parity, by (46).
* Otherwise let $d=D_{j_*}(V)/2^n\bmod4$, so $2d=E_b\bmod4$. The union of the values $y_{j_i}$ in state $i$ and the values $y_{j_i}+d-\mathbf 1_{i=2}a$ in state $i+1\bmod3$ has at most two elements. To see this compare the rows after multiplying on the right by $K_i^{-1}$. The projective update $g^{-(i+1)}Vg^{i+1}$ moves $q_{j_i}$ by determinant $2^n d\bmod2^{n+2}$, and is the identity as a matrix modulo four, so all displacements add in that chart. For the comparison with state zero subtract the contribution of $K_3=R^3$. Three distinct residues in the union would violate (46).

### Second enumeration

The [C++17 program](search/direction_search/second_cube.cpp) enumerates $b,a,c,E,d$ subject to the reflection condition and this comparison, with $d=-1$ as a flag in the odd case. It starts from all $3\cdot4^3$ vertices of (60), takes the strongly connected component of the origin, and tests for all five projected edges. A violating coordinate range is split into all possible two-element subranges, or the two choices of parity in the odd case. In the two-state comparison the same restriction is pulled back with the indicated translation. Only the component of the origin needs retaining after any restriction. This covers every observed subgraph, since it is strongly connected, contains the origin and satisfies the coordinate tests. The lifted connectivity test is as in §28. For fixed parameters components contained in other retained components can be discarded.

The [resulting list](results/direction_search/second_cube.txt) uses columns $b,a,c,E,d,\chi,b'$ followed by the vertices of the component. A vector is stored as $x_0+4x_1+16x_2$ and vertex $(i,y)$ as $64i$ plus the encoding of $y$. The second counter is tested by propagating each of the three possible initial values along the graph, including the edge requirements and injectivity of the pair $(i,j)$. Code $2$ for $b'$ denotes the reflection-count case and $9$ records no second counter.

| $b$ | $\chi$ | States | Branching states | $b'$ | Number |
|---:|---:|---:|---:|---|---:|
| $-1$ | 0 | 9 | 4 | $0,1$ | 6 each |
| $0$ | 0 | 9 | 4 | $-1,1$ | 6 each |
| $1$ | 0 | 9 | 4 | $-1,0,2$ | 6 each |
| $-1$ | 2 | 5 | 2 | 9 | 6 |
| $0$ | 2 | 5 | 3 | 9 | 2 |
| $1$ | 2 | 4 | 1 | 9 | 2 |

By (61) the absence of odd $\chi$ proves (58), and $\chi=0$ is exactly $n<2h$. Both counters then descend to continuous functions of the digit word at the marks by left $H$-invariance. They can be recovered from a long enough digit past by the transport argument for (54). On returning to the same pair their two linear congruences force both counts zero modulo three, as claimed. In particular any two-by-two return-count matrix at sufficiently deeper such sections has every entry divisible by three in this case.

Replay with the following commands from the repository root.

~~~sh
c++ -std=c++17 -O3 search/direction_search/second_cube.cpp -o .work/direction_search/second_cube
.work/direction_search/second_cube > .work/direction_search/second_cube.txt
~~~

## 32. Excluding cap 17 at every exponent

For every irrational $x$ the [cap-17 calculation](COMPACT.md#9-cap-17-with-the-three-direction-assumption) gives
$$
 \boxed{\displaystyle\sup_{k\ge0}B(2^kx)\ge18.}
$$
In fact the set of such $k$ is infinite. Apply the assertion to $2^m x$ for arbitrary $m$. In each qualifying row there are infinitely many digits at least 18.

Suppose $B(2^kx)\le17$ at every exponent for some irrational $x$. The implication in [§23](#23-audit-of-the-global-cap-16-exclusion) applies up to the numerical test, with the constant in (2) now at least $1/19$. The central digits are at most eight by (5). The common change of basis and the limit in `2–3 give three pairwise transverse rows above one two-sided word. At depth 17 take a minimal subsystem of the finite-residue trajectory and its digits. Every projected edge it uses recurs. It stays inside a cyclic component of each enclosing graph, including at an intermediate stage where real intervals have been forgotten and later recomputed.

| Class of $\Delta$ | Cyclic components at depth 14 | Branching at 14 | Cyclic at 15 | Cyclic at 16 | Cyclic at 17 |
|---|---:|---:|---:|---:|---:|
| [$\pm1$](results/compact/term17-0.csv) | 25 | 1 | [0](results/compact/final17-0.csv) | 0 | 0 |
| [$\pm3$](results/compact/term17-1.csv) | 41 | 1 | [10](results/compact/final17-1.csv) | 8 | 0 |

The counts describe the computed enclosures. All ten components in the second class at depth 15 are simple cycles. In both classes the last lift was [separately checked](COMPACT.md#checking-the-last-lift-separately), allowing periodic words. Its emptiness contradicts the required trajectory. This argument uses neither the entropy results nor the converse in §4.

These are also the **exact equal-arm cutoffs**.

| Cap | First depth excluding every non-eventually-periodic right tail | First depth admitting no word |
|---|---:|---:|
| [16](COMPACT.md#7-three-arms-of-equal-depth) | 13 | 16 |
| [17](COMPACT.md#9-cap-17-with-the-three-direction-assumption) | 15 | 17 |

In the first column a trajectory with non-eventually-periodic right tail would require an internal branch in its eventual component. A bi-infinite word with a transient connection between two periodic ends is outside that claim. The lower bounds are the noncommuting loop pairs and the single cycles in [the cap-16 log](results/compact/star16.log) and [the cap-17 log](results/compact/star17.log). All joins are tested. For a noncommuting pair $u,v$, the equal-length returns $uv$ and $vu$ are distinct. Their concatenations include uncountably many right tails.

The [one-ray result](WINDOWS.md) has a different quantifier. It forces a digit limsup of at least 17 within **44** exponents of a given nonquadratic input. A three-arm cutoff gives no such exponent count directly. All numerical upper bounds in this section use ordinary compiled programs outside Lean.

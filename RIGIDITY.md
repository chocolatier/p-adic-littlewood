# A finite window for the tail problem, if the quadratic slopes are set aside

**Research draft.** This is the principal qualitative result proposed here. It is a mathematical argument, separate from the numerical experiments and the Lean interval verifier. It requires independent review. There is no claim of priority.

For an irrational $x$ let $B(x)$ be the limsup of its regular continued-fraction digits. Fix a prime $p$ and a positive integer $C$. Consider the two assertions

* **Universal threshold.** For each irrational $x$ there is some $j\ge0$ with $B(p^jx)>C$.
* **Uniform window off the quadratics.** There is an $N=N(p,C)$ such that for every nonquadratic irrational $x$, some $0\le j\le N$ satisfies $B(p^jx)>C$.

**Claim. These assertions are equivalent, at the same cap $C$.** The second assertion also applies after every starting exponent, since multiplying by a nonzero rational preserves nonquadratic irrationality.

The exclusion of quadratics is necessary in general. [Vitorino–Vukusic, Theorems 3–4](https://arxiv.org/pdf/2506.04110) explain the difficulty with the unrestricted finite-window assertion. The conclusion here would make the finite-window approach complete for the *tail* problem. It would not provide an a priori search depth. The proof is inspired by [Badziahin's limit words](https://arxiv.org/pdf/1406.3594) and the finite graphs in [Niedbala Giraudin, §§3–9](https://hexagonmath.org/pdf/2611.00009v1). The key additional step is to construct a real slope following increasingly accurate returns in the projective coordinate.

## 1. A closed test on two-sided words

Let $w=(w_i)_{i\in\mathbb Z}\in\{1,\ldots,C\}^{\mathbb Z}$ with a cut before $w_0$. Set
$$
\theta=[w_0;w_1,\ldots],\qquad \eta=-[0;w_{-1},w_{-2},\ldots].
$$
These are continuous functions of the word by the continued-fraction cylinder estimates. Attach a primitive projective row $[\ell]\in\mathbb P^1(\mathbb Q_p)$ and set
$$
\Lambda_k(\ell)=\{v\in\mathbb Z^2:\ell v\equiv0\bmod p^k\}.
$$
This lattice has index $p^k$ and depends only on the residue of the projective row. Moving the cut one place to the right acts by the left shift on words and by $\ell\mapsto\ell H(w_0)$ on rows, where $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. Both real points change by $H(w_0)^{-1}$. This is an invertible dynamical system on a compact space.

At level $k$ forbid the existence of any integral basis matrix $U$ of $\Lambda_k(\ell)$ (columns as basis vectors) for which
$$
 U^{-1}\theta>C+1,\qquad -1<U^{-1}\eta<0. \tag{1}
$$
The first condition is in the ordinary real chart and excludes infinity. All endpoint ambiguities disappear because the two real directions are irrational. Existence of such a basis is open, being a union of open tests for fixed matrices. Its truth is unchanged by moving the cut: the next lattice is $H(w_0)^{-1}\Lambda_k(\ell)$ and the next basis can be $H(w_0)^{-1}U$.

Let $Z_N$ consist of pairs passing the test (having **no** witness (1)) for all $0\le k\le N$, and $Y_N$ be the projection to words. They are compact, invariant, nested sets. Define $Z_\infty,Y_\infty$ by intersection. The projection of $Z_\infty$ is exactly $Y_\infty$ by compactness of the nested fibers.

## 2. The test is exact for real tail limits

Write $x=[a_0;a_1,\ldots]$ with bounded digits, and define
$$
 G_n=H(a_0)\cdots H(a_n)=
 \begin{pmatrix}b_n&b_{n-1}\\q_n&q_{n-1}\end{pmatrix},
\quad \theta_n=[a_{n+1};a_{n+2},\ldots],\quad
 \eta_n=-q_{n-1}/q_n,\quad \ell_n=(q_n,q_{n-1}).
$$
Take simultaneous limits of the digits on both sides of cuts $n_i\to\infty$ and of the projective rows. All such limits use digits at most $C$ exactly when $B(x)\le C$.

For a fixed $k$, the following are equivalent whenever $B(x)\le C$.

* $B(p^kx)>C$.
* Some such limit admits a witness (1) at $k$.

**From a witness to large digits.** Use $R_i=\operatorname{diag}(1,p^{-k})G_{n_i}U$. The congruence and determinant give an integral unimodular matrix for all sufficiently large $i$. Its bottom row $(c,d)$ has $-d/c=U^{-1}\eta_{n_i}\in(-1,0)$, so up to sign $c>d>0$. Also $c\to\infty$. As proved in [the transfer argument](REPETITIONS.md#1-a-criterion-for-a-word-at-a-fixed-exponent), such a matrix is a valid regular continued-fraction prefix. The identity $p^kx=R_i(U^{-1}\theta_{n_i})$ gives a digit at least $C+1$ immediately after that prefix. The lengths tend to infinity because these are prefixes of a single irrational with denominators tending to infinity.

**From large digits to a witness.** Mark the data for $p^kx$ with primes. Its digits are bounded since $d\Vert dp^kx\Vert\ge m(x)/p^k$ for $m(x)=\inf_{q\ge1}q\Vert qx\Vert>0$. Take $m\to\infty$ immediately before digits at least $C+1$ in this expansion. Choose $n$ with
$$q_n\le p^k q'_m<q_{n+1}.$$
The integer matrices
$$U_m=G_n^{-1}\operatorname{diag}(1,p^k)G'_m$$
have determinant $\pm p^k$ and uniformly bounded entries for this fixed $k$. Indeed each transformed column $(R,Q)^{\mathsf T}$ of $\operatorname{diag}(1,p^k)G'_m$ satisfies $|Q|\le p^k q'_m$ and $|Qx-R|\le1/q'_m$. The inverse $G_n^{-1}$ gives coefficient magnitudes at most
$$q_n/q'_m+p^k q'_m/q_n\le p^k+A+1,$$
where $A$ bounds the digits of $x$. This follows by adding and subtracting $Qx$ in the determinant expressions and using the usual two convergent errors.

Pass to a constant $U_m=U$ and convergent subsequences of all cut data. The rows $\ell_n U$ are divisible by $p^k$, so the limiting congruence and index make $U$ a basis. The exact identities $U^{-1}\theta_n=\theta'_m$ and $U^{-1}\eta_n=\eta'_m$ pass to the limit. The primed limits have infinite bounded digits, hence lie strictly in $(C+1,\infty)$ and $(-1,0)$ respectively. This proves (1). It was important here to choose input cuts of comparable denominator, without assuming the two expansions advance at the same speed.

Consequently $B(p^k x)\le C$ through $k=N$ holds precisely when every simultaneous cut limit of $x$ lies in $Z_N$. The statement also holds for $N=\infty$ by using it one fixed level at a time.

## 3. Compactness and periodicity

Assume that the uniform window assertion fails. For every $N$ choose a nonquadratic irrational $x_N$ passing the first $N+1$ tail bounds. All its two-sided digit limits are in $Y_N$.

We use two elementary facts about finite alphabets.

1. A closed shift-invariant set consisting entirely of periodic two-sided words is finite. Otherwise take distinct periodic words converging to a periodic word $v$, with agreement on growing central intervals. Each has a first disagreement to the right beyond that interval, since periodic words agreeing on an entire right half agree everywhere. Shift each to this disagreement, fix the phase of $v$ along a subsequence, and pass to a limit. The result has a periodic left half followed by a mismatch and cannot be periodic.
2. A finite union $F$ of periodic orbits can be recognized by forbidding finitely many blocks. Choose $m$ so that the length-$m$ forward words distinguish the finitely many phases of all distinct points of $F$. Every allowed $m$-block has unique continuation within the allowed $(m+1)$-blocks. A one-sided word whose sufficiently late $(m+1)$-blocks all occur in $F$ is eventually periodic.

If $Y_\infty$ were empty some $Y_N$ would be empty by compactness. If it were a finite union of periodic orbits, for some $N$ every $(m+1)$-block of $Y_N$ would already occur in $Y_\infty$. Otherwise a forbidden block survives arbitrarily large $N$ and hence survives the intersection by compactness. Every block recurring infinitely often in $x_N$ occurs in a two-sided cut limit, so $x_N$ would be eventually periodic. Both alternatives contradict the choice of $x_N$. Thus $Z_\infty$ contains a pair $(w,[\ell])$ with $w$ nonperiodic.

## 4. The row orbit is infinite

Follow this pair in both time directions, with row $\ell_i$ at each cut. If only finitely many rows occur, choose one recurring infinitely far to the left, and another recurring infinitely far to the right. Between successive visits to the same row, the digit matrix product fixes the corresponding projective kernel line. Every such product has two irrational quadratic fixed points, one positive and one negative. Indeed the positive fixed point is the purely periodic continued fraction of the return word, and the negative fixed point is minus the backward value of that periodic word. The fixed polynomial is irreducible over $\mathbb Q$. All return words to the same row have the same two real fixed points since their fixed polynomials share the $p$-adic root. The positive fixed point identifies the repeating digit word uniquely up to taking powers of its primitive period.

It follows that the left half before a chosen visit is periodic, and the right half after a later visit is periodic. Call these cuts $i<j$ and the intervening word matrix $T$. The kernel at $i$ is $T$ applied to the kernel at $j$. Since $T$ is rational, it also sends the unordered pair of real conjugates at $j$ onto the pair at $i$. The positive endpoint of the periodic right half at $j$ is one of these conjugates. Its image under $T$ is exactly the forward endpoint at $i$ and is positive. Hence it is the positive conjugate there. This forces the unique periodic continuation of the left half at $i$. The whole word would be periodic, a contradiction.

## 5. Constructing a genuine irrational without increasing the cap

Take a limit $(w^*,[r])$ of shifted pairs along an infinite sequence of **distinct rows**. For every $m\ge1$ there are infinitely many visits matching $w^*$ on the window of $m$ digits on either side and $[r]$ modulo $p^m$. Choose two times among them, separated by at least $2m$, whose rows have different distances to $[r]$. This is possible since distinct rows approach $[r]$. Order the two times chronologically, even if the infinite sequence of visits escaped to the left.

Let $W_m$ be the word between these visits, $P_m=H(W_m)$. The map on rows given by $P_m$ preserves the ball $U_m(r)$ and does not fix $r$, by isometry and the different distances. Every intermediate row along $W_m$, if started anywhere in that ball, agrees modulo $p^m$ with the corresponding reference row.

By [the local motion lemma](STEERING.md#2-three-preliminary-facts) a positive power of $P_m$ acts cyclically on the residue subballs of some ball $U_{d_m}(r)$ at every finer depth. Arrange $d_m\ge m$ strictly increasing by taking further powers. Start with a finite ordinary continued-fraction prefix with denominator row in $U_{d_1}(r)$. This is possible by the elementary shears in [§3 of the construction](STEERING.md#3-reaching-successive-residue-balls). At stage $m$ repeat $W_m$ a suitable positive number of times to reach $U_{d_{m+1}}(r)$. This constructs a real irrational $x$ with all digits after the prefix bounded by $C$.

The matching **digit windows** make this stronger than just tracking row congruences. Fix $h$. In all sufficiently late stages, every cut has the same radius-$h$ digit window and row modulo $p^h$ as a cut in the reference orbit. For an interior cut this follows by shadowing the chosen word. A window crossing a join sees matching words on the two sides of that join because both return endpoints agree with the same central window of $w^*$. For a cut near the join use the corresponding cut in its own word as reference. Each word has length at least $2h$, so a window sees at most one joining boundary in its interior.

Thus every simultaneous cut limit of $x$ lies in the closure of the reference orbit, hence in $Z_\infty$. Section 2 gives $B(p^k x)\le C$ for all $k$ at the **original** cap. Failure of the uniform window therefore implies failure of the universal threshold.

The converse follows since a quadratic irrational has $c(p^k x)\to0$ by [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 3.3](https://arxiv.org/pdf/1405.5545#page=7), which rules out $B(p^k x)\le C$ for all $k$. This completes the argument.

## 6. Abundance at the same cap

There is an additional conditional conclusion. If the uniform window fails at $p,C$, then in every real open interval the set of irrationals satisfying both
$$
B(p^k x)\le C\quad(k\ge0),\qquad L_p(x)=0
$$
has infinite Hausdorff measure for every specified positive nondecreasing gauge $h$ with $h(t)\to0$ and $\log(1/h(t))=o(\log(1/t))$ as $t\downarrow0$. The constructed subset can depend on the gauge. This refines the [construction without a prescribed cap](STEERING.md). Here are the two extra points needed to preserve the cap.

**No rational row occurs in $Z_\infty$.** If the row had a primitive integer kernel vector $z$, complete it to a unimodular matrix $T=(z,z')$. Then $U=T\operatorname{diag}(1,p^k)$ is a basis of $\Lambda_k$. The coordinates $a=T^{-1}\theta$ and $b=T^{-1}\eta$ are distinct irrational real numbers, and $U^{-1}$ gives $p^k a,p^k b$. Compose $U^{-1}$ on the left with the unimodular affine map
$$
y\longmapsto \sigma y-\lceil \sigma p^k b\rceil,\qquad \sigma=\operatorname{sign}(a-b).
$$
The image of the backward point is in $(-1,0)$, and the image of the forward point exceeds $p^k|a-b|-1$. For large $k$ this gives a forbidden basis in (1).

**Noncommuting returns can satisfy the matching conditions of §5.** Take the distinct visiting rows tending to $r$ along a single time direction. At each depth $m$, restrict to visits agreeing with the specified digit window and residue and separated by gaps at least $2m$. If the words between successive visits all commuted, they would be powers of a single primitive word. That entire half of the reference word would be periodic. At the period boundaries either the row is fixed, contradicting infinitely many distinct visiting rows, or the orbit closure contains a whole ball by [local motion](STEERING.md#2-three-preliminary-facts). The latter gives a rational row by compactness, which was just ruled out. This argument also works to the left, because powers of a permutation and powers of its inverse have the same orbit on every finite residue space. Thus there are two noncommuting returns at every depth.

Use these two returns for the equal-length choices in [§5 of the construction](STEERING.md#5-how-many-such-slopes) and the moving return of the present §5 for the final steering in each stage. The steering can target a rational row to higher precision as in [§4 there](STEERING.md#4-forcing-the-ordinary-littlewood-conclusion-at-the-same-time), giving $L_p(x)=0$. Every block used at stage $m$ has matching endpoint windows and preserves $U_m(r)$, so the proof with digit windows still puts every simultaneous cut limit in $Z_\infty$. The length and separation estimates for the gauge construction are unchanged. This proves the conditional assertion at the original cap.

## 7. What can be computed

One consequence is a finite search that must eventually succeed for a true fixed threshold, with no bound on how long the search takes. For a finite word around a cut and a projective residue modulo $p^m$, a matrix witness (1) with $k\le m$ can be certified by integer congruences and strict rational interval bounds on the two continued-fraction coordinates. Increase all search parameters, retaining certified excluded cylinders. Every actual forbidden pair is covered by some such cylinder because the inequalities are strict.

If $Y_\infty$ is finite, choose $m$ distinguishing its phases as in §3. Every forbidden central $(m+1)$-block defines a compact cylinder in the full word-and-row space disjoint from $Z_\infty$. Finitely many certified exclusions cover each. Hence eventually the surviving $(m+1)$-blocks have only periodic continuations. Conversely any such finite certificate implies the universal threshold by §2 and the quadratic result. This is a semidecision procedure for a positive threshold statement.

For $p=2$, the [uncompressed six-state graph with SCC pruning](WINDOWS.md#3-why-the-uncompressed-doubling-graph-is-exact-at-finite-depth) has a direct converse at each finite depth. Combining this with the compactness argument, the first empty graph is the least possible last exponent for nonquadratic inputs, and such an empty graph occurs if and only if the universal threshold holds. This statement concerns the mathematical search without a resource cutoff.

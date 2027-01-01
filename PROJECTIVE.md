# What the tail problem sees at a continued-fraction cut

**Verification status.** Lean proves the attained minimum (1) in [ReverseCut.lean](PadicLittlewood/ReverseCut.lean) and the infimum formula and comparison (2) in [CutComparison.lean](PadicLittlewood/CutComparison.lean). [Tail.lean](PadicLittlewood/Tail.lean) includes the real cut identity, $D\le 2H^2$ and $L_p\le C_p$. The later applications in §§3–4 remain research drafts.

The main points are an exact formula, a restriction on hypothetical counterexamples, and the sharp bound
$$
 c(2^k x)\le \frac{\sqrt5}{2^k}\quad(k\ge0)
$$
whenever the continued fraction of $x$ contains arbitrarily long runs of the digit 1. Here $c(y)=\liminf_{q\to\infty} q\Vert qy\Vert$. The constant $\sqrt5$ cannot be lowered uniformly over this class, even if only sufficiently large $k$ are considered.

## 1. An exact minimum for each fixed exponent

Assume for now that $x=[a_0;a_1,\ldots]$ is irrational with $a_i\le A$ for $i\ge1$. If the digits are unbounded then $c(x)=0$, and $c(p^k x)\le p^k c(x)=0$ for every $k$, so the tail question is immediate.

Use the cut notation of [the repeated-block argument](REPETITIONS.md#1-a-criterion-for-a-word-at-a-fixed-exponent). Thus the columns of $G_n$ are the consecutive convergents $(b_n,q_n)^{\mathsf T},(b_{n-1},q_{n-1})^{\mathsf T}$. Set
$$
\theta_n=[a_{n+1};a_{n+2},\ldots],\quad
\rho_n=q_{n-1}/q_n,\qquad \ell_n=(q_n,q_{n-1}).
$$
Let $\Omega$ be the compact set of limits $(\theta,\rho,[\ell])$ along $n_i\to\infty$ in $\mathbb R^2\times\mathbb P^1(\mathbb Q_p)$. The second real point called $\eta$ in the other note is $-\rho$. Both $\theta$ and $\rho$ are irrational by bounded digits and diagonal extraction, with $\theta>1$ and $0<\rho<1$. Always use a primitive integral $p$-adic representative for a row, so multiplying by a unit does not affect anything. Set
$$
D_{\theta,\rho}(s,t)=
\frac{|s+t\rho|\,|s-t\theta|}{\theta+\rho},\qquad
\Lambda_k(\ell)=\{z\in\mathbb Z^2:\ell z\in p^k\mathbb Z_p\}.
$$

For every fixed $k$ there is an **attained minimum**
$$
p^k c(p^k x)
=\min_{\substack{(\theta,\rho,[\ell])\in\Omega\\0\ne(s,t)^{\mathsf T}\in\Lambda_k(\ell)}}
D_{\theta,\rho}(s,t). \tag{1}
$$

To see one direction take fixed integers $s,t$, not both zero, and form $(R,Q)^{\mathsf T}=G_n(s,t)^{\mathsf T}$. The unimodular determinant and $x=G_n\theta_n$ give the exact equality
$$
|Q|\,|Qx-R|=D_{\theta_n,\rho_n}(s,t).
$$
For any limit triple used on the right of (1), $|Q|\to\infty$ along its subsequence because $s+t\rho\ne0$. The congruence holds eventually, so $|Q|/p^k$ supplies arbitrarily large denominators for $p^kx$. Taking the limit gives the upper bound for the left side.

For the reverse direction choose $d_i\to\infty$ realizing $c(p^kx)$ and put $Q_i=p^kd_i$, $R_i$ the closest integer to $Q_ix$, and $\epsilon_i=|Q_ix-R_i|$. Then $Q_i\epsilon_i\to p^k c(p^kx)$. Pick $n=n_i$ with
$$q_n\le T_i=\sqrt{Q_i/\epsilon_i}<q_{n+1}.$$
The inverse integer matrix $G_n^{-1}$ gives coefficients $s_i,t_i$ for $(R_i,Q_i)^{\mathsf T}$. For example
$$
|s_i|\le q_{n-1}\epsilon_i+Q_i|q_{n-1}x-b_{n-1}|
 \le T_i\epsilon_i+Q_i/q_n\le(A+2)\sqrt{Q_i\epsilon_i}.
$$
Here $q_{n+1}\le(A+1)q_n$. The corresponding bound for $t_i$ uses $q_n\epsilon_i+Q_i/q_{n+1}$. Hence the coefficients are bounded for this fixed $k$. Pass to a constant pair and a convergent subsequence of cuts. The congruence is closed and the identity gives equality. This step explains why one must hold $k$ fixed when taking a tail.

**Lean proof.** The theorem `regular_cut_minimum` takes an irrational real, a bound on its [regular digits](PadicLittlewood/RegularCuts.lean), a prime and any natural exponent, including zero. The proof constructs the convergents from floors and inverse fractional parts. [CutHeight.lean](PadicLittlewood/CutHeight.lean) uses the weaker estimate $q_n|q_nx-b_n|\le1$ for the second coefficient, which gives the same common height bound. The theorem `CutData.attained` retains that bound along with the minimizing column. All four coordinates converge along one subsequence. [RowLimit.lean](PadicLittlewood/RowLimit.lean) proves that the row is primitive and that divisibility at a fixed depth is equivalent to eventual divisibility.

The formal set of values uses limits of actual row representatives in $\mathbb Z_p^2$. A projectively convergent sequence admits such a lift after passing to a subsequence by compactness. The determinant excludes the zero row in the reduction modulo $p$. The lemma `CutData.Limit.rescale` checks that changing a representative by a unit preserves both the congruence and the norm. For the forward inequality, `CutData.Limit.product_ne_zero` derives noncancellation from the height estimate.

## 2. A characterization by the denominator directions alone

Let $K$ be the projection of $\Omega$ to the $p$-adic coordinate and let $H(s,t)=\max(|s|,|t|)$. Put
$$
C_p(x)=\inf_{k\ge0}c(p^kx),\qquad
d(K)=\inf_{\substack{[\ell]\in K\\0\ne z=(s,t)^{\mathsf T}\in\mathbb Z^2}}H(s,t)^2|\ell z|_p.
$$
Taking the infimum over all $k$ in (1), for each fixed triple and vector taking as large a valuation as possible, gives
$$
C_p(x)=\inf_{\Omega,\,z\ne0}D_{\theta,\rho}(s,t)\,|\ell z|_p,\qquad
\boxed{\ \frac{d(K)}{(A+2)^2}\le C_p(x)\le 2d(K)\ }. \tag{2}
$$
If $\ell z=0$ take $k$ arbitrarily large. For the upper comparison $D\le2H^2$ follows by considering $st\ge0$ and $st\le0$ separately. For the lower comparison the minimizing pair constructed for (1) has $H^2\le(A+2)^2 p^k c(p^kx)$ and $|\ell z|_p\le p^{-k}$. This gives the inequality after taking the infimum over $k$.

Thus a counterexample to $\sup_k B(p^kx)=\infty$ is exactly a bounded-digit slope with **uniformly badly approximable projective limit directions**, $d(K)>0$. Here we used $1/(B+2)\le c\le1/B$. The definition uses the *limit set*. Every actual finite denominator row has a rational kernel and would give zero if substituted directly into $d(K)$.

In particular if $K$ contains a rational row, choose a primitive integer vector $z$ in its kernel. For all $k$, (1) gives $c(p^kx)\le 2H(z)^2 p^{-k}$. For a two-sided periodic limit with a non-eigenline row, the rational row produced in [§3 of the other note](REPETITIONS.md#3-a-row-which-is-not-an-eigenline) really is a limit row. Moving back $j$ periods multiplies the denominator row on the right by $P^{-j}$. First take a cut limit with $j$ fixed and then take $j\to\infty$. The same follows by a diagonal subsequence.

## 3. What a counterexample would force

Assume $C=C_p(x)>0$. A few useful consequences follow from (2).

**Quadratic and periodic obstruction.** No row in $K$ is rational or quadratic and neither real endpoint can be quadratic. Here is the elementary proof. Rational rows fail the defining bound on an integer column in their kernel. For a quadratic row choose a nonscalar integral matrix $T$ fixing its projective line. Bounding either unused real factor in (2) gives
$$
H(z)|f z|\,|\ell z|_p\ge \gamma>0,\qquad f=(1,-\theta)\ \text{or}\ (1,\rho).
$$
The [endpoint test](QUADRATIC-ROWS.md#the-endpoint-test) forces both real kernels to be eigenlines of $T$. The [Lean proof](PadicLittlewood/RowConclusion.lean) uses [transfer on the kernel lattice](QUADRATIC-ROWS.md#a-transfer-that-only-needs-to-act-on-a-lattice), including at primes dividing the determinant factor. Thus an imaginary quadratic is impossible, and in the real case $\theta,-\rho$ are the two real conjugate slopes.

The [periodic-limit argument](QUADRATIC-ROWS.md#genuine-cut-limits) excludes periodic points by taking a cut at the first mismatch, treating eventually periodic inputs separately. Either quadratic real endpoint would yield such a point by [eventual periodicity](QUADRATIC-ROWS.md#a-one-sided-word-and-an-elementary-periodicity-check), reversing repeated blocks for the backward endpoint. [PeriodExclusion](PadicLittlewood/PeriodExclusion.lean) proves all three implications in Lean. In particular `PeriodicEdge.zero_of_quadratic_row` gives $d(K)=C_p(x)=L_p(x)=0$ for any nontrivial homogeneous quadratic relation on a limiting row, independently of the dimension theorem used next.

**Zero box dimension.** The uniform statement of [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 4.2](https://arxiv.org/pdf/1405.5545#page=9) applies in two charts. The [Lean proof](TRACK3.md#formal-verification) establishes the fixed-bound pair theorem for every prime as `TrackThree.uniformBBEK`. If $v$ is a unit, use $(s,t)=(a,b)$ with $a\ge1,b\ge0$. Since
$$D_{\theta,\rho}(a,b)\le2\max(a,b)|a/\theta-b|,$$
the pair $(1/\theta,-u/v)\in[0,1]\times\mathbb Z_p$ satisfies their (4.4) with lower bound $C/2$. If $u$ is a unit, use $(s,t)=(-b,a)$ and the pair $(\rho,v/u)$ with the same lower bound. The projective coordinate in each chart is therefore in a set of upper box dimension zero. So is $K$ in the usual projective metric.

**Cardinality.** The shift of the cuts preserves $\Omega$. In the real coordinates this is the shift of bi-infinite bounded digit words, with no ambiguous continued fractions. On rows it acts by right multiplication by $H(a_{n+1})$. The map is continuous on the compact limit space. Take an invariant probability by averaging along an orbit. No row in $K$ can return exactly to itself, since a nonempty positive digit matrix product has only quadratic projective fixed lines. For any given row, the inverse images of its fiber under different nonnegative iterates are pairwise disjoint. Invariance forces its mass to be zero. The projected probability on $K$ is nonatomic, so this compact set has cardinality continuum. This conclusion concerns the set of limiting directions of one putative counterexample.

**Entropy and packing dimension.** [TrackThree](PadicLittlewood/TrackThree.lean) proves `regular_word_entropy_zero` and `regular_forward_zero` directly from $C_p(x)>0$. Alternatively, when $v$ is a unit the first chart already bounds the upper box dimension of $1/\theta$. If $v$ is not a unit, shift once. The next denominator row is $(a_{n+1}u+v,u)$, with second coordinate a unit. Recover $1/\theta$ via one of the finitely many Lipschitz branches $y\mapsto 1/(a+y)$. Thus all limiting forward tails in $(0,1)$ together have upper box dimension zero.

A length-$m$ digit cylinder over $\{1,\ldots,A\}$ has length at least $1/(2(A+1)^{2m})$. An interval of that length meets the interiors of at most two such cylinders, since their interiors are disjoint. Every length-$m$ factor occurring infinitely often belongs to a limiting forward tail. Consequently the number $R(m)$ of such recurrent factors is $\exp(o(m))$. For fixed $m$ all sufficiently late length-$m$ factors are recurrent, since the alphabet is finite. Tiling a length-$n$ block by whole $m$-blocks and a remainder gives
$$P_x(n)\le N_m+R(m)^{\lfloor n/m\rfloor}A^m$$
for a fixed initial cutoff $N_m$. Taking $n\to\infty$ and then $m\to\infty$ proves zero word entropy. Applying the [countable grouping argument in the survey](SURVEY.md#what-changed-with-recent-ai-assisted-work) gives packing dimension zero for the entire tail-exceptional set. This route uses the 2015 uniform theorem directly. It does not require the 2026 positive-entropy preprint.

## 4. A sharp bound from runs of ones

Suppose the digits of $x$ contain $1^m$ for arbitrarily large $m$. At cuts deep inside these blocks, a limit triple has $\theta=\varphi=(1+\sqrt5)/2$, $\rho=1/\varphi$, and
$$
D_{\varphi,1/\varphi}(s,t)=|s^2-st-t^2|/\sqrt5.
$$
Write $P=H(1)$. Moving the cut any fixed number of places inside such blocks preserves the two real coordinates while multiplying the row by the corresponding power of $P$. Therefore the closed set of rows over these two real coordinates contains a whole orbit closure.

The projective lines modulo 8 split into two cycles of length 6 under $P$. Write $(1,t)$ as $A_t$ and $(t,1)$ for even $t$ as $B_t$. Direct multiplication gives
$$
A_0,A_1,B_2,A_6,A_7,B_0;\qquad
A_2,A_3,B_4,A_4,A_5,B_6.
$$
Each class in either cycle lifts to its entire ball in the orbit closure. Indeed $P^6=5I+8P$, and $\det(\ell,\ell P)=u^2-uv-v^2$ is odd for every primitive 2-adic row $\ell=(u,v)$. Apply the binomial argument of [§3](REPETITIONS.md#3-a-row-which-is-not-an-eigenline) to $5^{-1}P^6$, with initial valuation 3. Thus one can take the exact rational line represented by $(1,0)$ or by $(1,2)$ in the limit set. Their kernel vectors $(0,1)$ and $(-2,1)$ have absolute form values 1 and 5. Applying (1) proves
$$
\boxed{\quad c(2^k x)\le\sqrt5\,2^{-k},\qquad B(2^k x)\ge 2^k/\sqrt5-2\quad}
$$
for every $k$. If the first cycle occurs, the upper bound for $c$ improves to $2^{-k}/\sqrt5$.

**Sharpness.** Take $x=[0;4,\overline{1}]$. All limiting real coordinates are the pair above. The denominator row begins the repeating part at $(4,1)=B_4$, so all limiting rows reduce to the second cycle. Modulo 8 we can transport any of these rows to $A_2$ by a power of $P$ and transport the test column by the inverse power. This preserves divisibility and the absolute value of the form $f(s,t)=s^2-st-t^2$ since $f(Pz)=-f(z)$.

Let $k\ge4$. A test column primitive at 2 orthogonal to $A_2$ modulo 8 has $s\equiv-2t\bmod8$ with $t$ odd. Thus $f(s,t)\equiv5\bmod8$. The only possibility with $0<|f|<5$ is $-3$, impossible since $4f=(2s-t)^2-5t^2$ forces $4f$ to be a square modulo 5. A column divisible by 2 just once reduces to the same argument after division by 2, since $k-1\ge3$. A column divisible by 4 has form value divisible by 16. The form has no nonzero integral zero. Consequently every nonzero test column has $|f|\ge5$, and (1) gives equality $c(2^k x)=\sqrt5\,2^{-k}$ for every $k\ge4$.

This example concerns a sharp constant for a specified class of continued fractions. The uniform one-prime conjecture concerns all real slopes.

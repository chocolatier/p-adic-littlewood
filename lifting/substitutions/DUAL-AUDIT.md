# Audit of the real-interval entropy proof

I find the argument in [DUAL-ENTROPY](../DUAL-ENTROPY.md) valid for its stated **all-integer-column** condition. This is a mathematical check. It does not establish the general theorem with one-sided tests. The $p$-adic part of the proof through §4 suffices for [ZOOM](ZOOM.md) after Euclidean normalization. The proof of the real projection also uses [the forward entropy argument](../../ENTROPY-AUDIT.md).

Let $F_\gamma$ consist of projective pairs with a real unit row $r$ and a primitive integral $p$-adic row $u$ satisfying
$$
 H(z)|rz|\,|uz|_p\ge\gamma\quad(0\ne z\in\mathbb Z^2),
 \qquad H(z)=\|z\|_\infty .
\tag{1}
$$
Constants below may depend on $p,\gamma$. An empty set needs no argument.

## 1. The compact process and the endpoint information

The lower bound on $H(z)$ in the index-$p^i$ kernel lattice follows from $|rz|\le\sqrt2 H(z)$ and $|uz|_p\le p^{-i}$. Thus after the determinant normalization $g_i=p^{-i/2}U_i$ the reduced bases and their inverses are uniformly bounded. The fixed positive definite form $Q$ in the draft is equivalent to the Euclidean norm squared. Its irrational coefficients remove every tie except sign on integer vectors. The projective sign convention matters for the word count.

For $r_i=[rg_i]$, applying (1) to $U_i z$ gives $H(z)|r_i z|\ge c$ with a unit representative, since $\|rg_i\|$ is bounded above. The lower bound persists on the compact shift closure. It gives uniform porosity there by rational approximation in bounded slope charts. In particular the **support** of the stationary real marginal is porous, because all the individual inequalities are closed. Every finite word in the closure has an actual occurrence in an original path by discreteness of the finite alphabet. This fact is needed only for individual finite words.

The stationary reduction does not require the shift to be onto. The law uniform over representatives of distinct $n$-words has initial $n$-block entropy $\log N(n)$. Splitting into disjoint $\ell$-blocks at every offset counts each contained block once, with at most $2\ell^2\log|\mathcal A|$ total end loss. Averaging the first $n$ shifts, taking a weak subsequential limit and using concavity gives block entropy at least $\ell h$ for every fixed $\ell$. Finite letter cylinders are clopen, so these entropies pass to the limit. The limit is stationary by telescoping and has rate $h$ by subadditivity. Here $h=\lim_n n^{-1}\log N(n)$.

For $m$ adjacent length-$n$ words start with the cell of the first real row at level $k$. Given it and the preceding words, the next entrance cell has at most $B$ possibilities. This uses the Lipschitz bound for the **whole prefix**. The chain rule bounds the next word's contribution by
$$
 \log B+H(W\mid X_k).
$$
The terminal cell and the succeeding words give the bound $\log B+H(W\mid Y_k)$ in reverse order, since inverse products obey the same uniform estimate. This only reverses a finite block. It needs no backward extension of the stationary process. Sending $m\to\infty$ at fixed $k,n$ gives a common information bound $H(W)-nh+\log B=o(n)$ at every finite resolution and every grid origin.

## 2. Checking probability transport

Use half-open nested dyadic cells on the circle with a common translated origin. Write $\rho=2^{-k}$, $h_0=2^{-t}\rho$ and $L=L_0$, $\tau=\tau_0$ as in [§3 of the draft](../DUAL-ENTROPY.md#3-the-interval-argument). Take $k\ge s+1$ large enough for local lifts. All parameters other than $k,n,N$ can be fixed after the error budget is chosen.

**Why most samples qualify.** Averaging the grid origin bounds the two parent-edge failures by $2\epsilon$ and the next-child-edge failure by $4\tau<\epsilon$. At fixed $w,J$ there are at most $B$ possible $P$. The joint probability given $w$ of all pairs with $\mu_w(P)<\kappa\nu_w(J)$ and this $J$ is at most $B\kappa\nu_w(J)$. Summing and reversing the roles gives total ratio loss at most $2B\kappa$. The small input-cell loss is at most $2^{s+t}\beta$ by summing over cells within each parent under the unconditioned law.

The expected divergence in the input parent is $I(W;X_{k+t}\mid X_{k-s})$. Its sum over $k$ is at most $(s+t)\sup_j I(W;X_j)$ because the grid is nested. The output has the same bound with $Y$. Thus the summed probability of either conditional total variation error exceeding fixed $\delta$ is $o(n)$ uniformly in the origin. One may use the positive minimum of relative entropy at total variation at least $\delta$ on the fixed finite simplex, using lower semicontinuity. A single origin therefore has summed failure probability at most $5\epsilon N+o(n)$.

**Why two good samples must choose the same child.** Suppose they share $X_N,Y_k$ and the piece of the compact map family, with $k+t\le N$. If they choose different children then
$$
 d(x,\tilde x)\le h_0,\qquad
 2\tau\rho\le d(y,\tilde y)\le\rho.
$$
For $T=f_{\tilde w}^{-1}f_w$ this gives $\tau\rho/K\le d(Tx,x)\le2K\rho$. Choose the lift with this small displacement at $x$. The uniform derivative bound on $T-\mathrm{id}$ keeps that displacement of fixed sign and between $3\tau\rho/(4K)$ and $3K\rho$ in magnitude within $L\rho$ of $x$.

Let $x_i$ be a support point within $L\rho/2$ of $x$, and $I_i$ its fine cell. If $a_i=\mu(I_i\mid P)$, the $w$ input condition gives
$$
 \mu_w(I_i)\ge(a_i-\delta)\mu_w(P).
$$
Its image meets at most $B$ fine cells in $J$. Indeed all such cells lie within $K(L\rho/2+h_0)+h_0$ of $y$. One cell $J_i$ receives at least $1/B$ of the displayed mass. Dividing by $\nu_w(J)$ and using the $w$ output condition gives
$$
 b_i=\mu(J_i\mid J)\ge(\kappa/B)(a_i-\delta)-\delta .
$$
Now use the **other** word's output condition, pull back the resulting mass and use that word's input condition. Every fine cell meeting the pullback lies within
$$
 K\bigl(K(L\rho/2+h_0)+h_0+\rho\bigr)+h_0
$$
of $\tilde x$, less than the margin $10K^2L\rho$ in $P$. At most $B$ such cells occur. One of them satisfies
$$
 a_{i+1}\ge(\kappa/B)(b_i-\delta)-\delta .
$$
The two ratios needed here are $\mu_w(P)/\nu_w(J)$ and $\nu_{\tilde w}(J)/\mu_{\tilde w}(P)$. There is no comparison of the sizes of different words' parent masses.

For an explicit choice put $\theta=\kappa/B<1$ and $m=\lceil2KL/\tau\rceil+2$. Starting at $\beta$, after $j\le2m$ applications of $v\mapsto\theta v-(1+\theta)\delta$ the lower bound is at least $\beta\theta^{2m}-4m\delta$. Thus $0<\delta<\beta\theta^{2m}/(4m+2)$ leaves all required masses positive. This choice depends only on the fixed error budget and uniform constants.

Pick any support point in the resulting positive-mass cell. The two maps' Lipschitz bounds give error at most $(K^2+K+1)h_0$ from $T(x_i)$. Hence each step moves in the same direction by between $\tau\rho/(2K)$ and $4K\rho$. Within $m$ steps the chain reaches distance at least $L\rho/2$, with overshoot at most $4K\rho$. The interval between its first and last support points has a hole larger than any step. This is the contradiction. It uses the same two conditional comparisons throughout, so there is no need for later points themselves to be good samples.

**Entropy sum.** Reveal the map piece only once. Conditional on $X_N,Y_k$ and the piece, the next binary choice is fixed among good samples. Revealing the failure indicator costs at most $h_2(p_k)$ and the failed case costs at most $p_k\log 2$. Concavity gives $H(Y_N\mid X_N)=o(n)$ for $N=O(n)$, first using a fixed small $\epsilon$, then sending it to zero. On subsequences with $N=o(n)$ the trivial bound suffices. Changing origins costs at most $2\log 2$ since each same-level cell meets at most two cells of the other grid.

## 3. Product counts and word counts

Let $\eta=2^{-N}\le p^{-6n}$. Pick a unit row $r$ from a realization in the compact process for one product $M_0$ in the fixed pair of cells. For another realized product $M_w$, an input $r_w$ in that same cell may differ from $r$. The common final cell and the two Lipschitz estimates still give
$$
 d([rM_w M_0^{-1}],[r])\le K(K+1)\eta.
$$
With $B_w=M_wM_0^{-1}$ this implies $rB_w=\lambda_w r+O(\eta)$ for bounded real scalars. The entries of $B_w,B_w^{-1}$ lie in $p^{-n}\mathbb Z$ and are bounded in the real norm. Each column $z$ of $p^{2n}(B_vB_w-B_wB_v)$ has $H(z)|rz|=O(p^{4n}\eta)=o(1)$. Thus the matrices commute exactly by the real lower bound. For trace $2e$ with $e=\pm1$, $(B_w-eI)^2=0$ implies $(\lambda_w-e)^2=O(\eta)$. Applying the same test to columns of $p^n(B_w-eI)$ gives $O(p^{2n}\sqrt\eta)=o(1)$, excluding nontrivial Jordan blocks.

If a nonscalar occurs, the commuting family is diagonal on its two lines over an algebraic closure of $\mathbb Q_p$. Integral traces at $p$ give unit eigenvalues, hence integral traces for all quotients. If some trace has $p$-adic absolute value above 1, the contracting map in the draft supplies two distinct eigenvalues in $\mathbb Q_p$. The first-line eigenvalue valuations lie in $[-n,n]$ by the bounds on both matrix and inverse. Equal valuations give integral quotient trace. In each of at most $2n+1$ classes, quotient by one representative. The quotient traces are real-bounded integers because the only possible denominators are powers of $p$. Each trace gives at most two diagonal matrices in the common basis. Scalar families are immediate. This proves $O(n)$ products.

For the multiplicity at a fixed product $A$, the quotient $\Lambda_j/\Lambda_{j+n}$ is cyclic as a subgroup of a cyclic group. Hence $A$ fixes every intermediate lattice $A_i\mathbb Z^2$. The uniform direct and inverse bounds give $O(1)$ candidates per column by packing, at each level. In a block starting at $j$, a single form $Q(g_j z)$ ranks those candidates at **all** levels, since $U_j A_i=\pm U_{j+i}$. This form has no ties up to sign on distinct candidates since $Q(g_j z)=p^{-j}Q(U_j z)$. Although a limit form might have ties, every finite word in the closure occurs at an actual start. The order comparisons are linear in the coefficients of a trace-one form, with $O(n)$ lines in a plane. Each region determines the ordered columns up to simultaneous sign by independence and positive orientation. It determines all projective letters as well. Thus there are $O(n^2)$ words per product and $O(n^3)$ words per pair of endpoint cells.

This gives $H(W\mid X_N,Y_N)=O(\log n)$. The endpoint estimates force $h=0$. Since the initial lattice basis is fixed and a prefix determines the kernel modulo $p^n$, the $p$-adic projection of $F_\gamma$ has upper box dimension zero.

## 4. Consequences for ZOOM and both projections

Apply the preceding result directly to [ZOOM (3)](ZOOM.md#uniformity-after-rescaling). The real row there has maximum norm one, so its Euclidean norm lies between 1 and $\sqrt2$. The rescaled pair belongs to $F_{\gamma/(\sqrt2 C^2)}$ after Euclidean normalization. Here $\gamma=c/(A+2)^2$ in ZOOM's notation. This constant is uniform over all centers and starting depths. The determinant identity $\Delta(u',v')=p^d\Delta(u,v)$ then gives the entire local estimate for $E_{A,c}$, including the three-row matrix consequence. No one-sided change of coordinates or forward entropy result is needed for that application.

In fact both projections of $F_\gamma$ have Assouad dimension zero if we include [the forward proof](../../ENTROPY-AUDIT.md). For the $p$-adic projection apply the same lattice rescaling, since (1) gives $H(z)^2|uz|_p\ge\gamma/\sqrt2$. For the real projection use finitely many signed permutations to write $r=(-x,1)/\sqrt{1+x^2}$, $0<x<1$. The omitted rational lines fail (1). The digits of $x$ are uniformly bounded by its real lower bound. For the prefix matrix $P_j$ one has $\|P_j\|\ll q_j$ and $\|rP_j\|\ll q_j^{-1}$. Consequently
$$
 (rP_j/\|rP_j\|,\ uP_j)\in F_{\gamma'}
$$
with a fixed $\gamma'>0$, by testing $P_j z$ in (1). In the same slope convention the new real coordinate is the tail $[0;a_{j+1},a_{j+2},\ldots]$. They also give the stationary forward proof's hypothesis $H(z)^2|uP_jz|_p\ge\gamma'/\sqrt2$ at every shift, so the real projection has upper box dimension zero as in [DUAL-ENTROPY §5](../DUAL-ENTROPY.md#5-the-scope-of-the-conclusion).

At a real scale $0<R<1$ choose for each word the shortest prefix with $q_j\ge R^{-1/2}$. The resulting prefixes are prefix-free, and their cylinders have disjoint interiors and lengths $1/(q_j(q_j+q_{j-1}))\asymp_\gamma R$ since the digits are bounded. A ball of radius $R$ meets $O_\gamma(1)$ such cylinders. The inverse branch mapping a tail into its cylinder has derivative of absolute value at most $1/q_j^2\le R$. Thus the box estimate on the real projection of $F_{\gamma'}$ covers the part in the ball at scale $R\epsilon$ with $\exp(o(\log(1/\epsilon)))$ intervals, uniformly in $R$. The finite charts are bi-Lipschitz. Taking products with the $p$-adic estimate gives the same local conclusion for pairs in the maximum metric.

These estimates bound possible coordinates and their concentration. They do not exclude every admissible trajectory or imply the continued fraction of the Lai–Sprang lift satisfies a substitution hypothesis.

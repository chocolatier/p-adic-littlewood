# Quadratic directions and transfer on the kernel lattice

**Canonical research note.** The endpoint theorem needs a rational matrix to act integrally on a particular lattice. This distinction lets the same argument handle primes dividing the determinant factor and quadratic fields with no real embedding. The [integrality audit](#why-global-integrality-fails) explains the obstruction at 2. The [Lean proof](#formalization-status) goes through the digit mismatch to the exclusion of rational and quadratic limiting rows.

## The endpoint test

Let $p$ be prime, $\ell=(a,b)$ a primitive row over $\mathbb Z_p$ and $f$ a nonzero real linear form on columns. Put $H(z)=\max(|z_1|,|z_2|)$ and
$$
\Lambda_k=\{z\in\mathbb Z^2:\ell z\in p^k\mathbb Z_p\}.
$$

**Theorem.** Suppose that for some $\gamma>0$,
$$
H(z)|f(z)|\,|\ell z|_p\ge\gamma
\qquad(0\ne z\in\mathbb Z^2). \tag{1}
$$
If a nonscalar rational matrix $P$ fixes the projective row $[\ell]$, then **the real column line $\ker f$ is an eigenline of $P$**.

A rational row violates (1) on its integral kernel. A nonscalar rational matrix fixing an irrational row has irreducible characteristic polynomial over $\mathbb Q$, since a rational eigenvalue would give a rational left eigenline. Thus an imaginary quadratic row is impossible under (1). For two independent real forms satisfying (1) with the same quadratic row, the kernels are the two real conjugate eigenlines.

Clear the denominators of $P$. For the proof take $T=2P-\operatorname{tr}(P)I$, so $T$ has the same eigenlines and $T^2=\Delta I$ with $\Delta=-\det T$. Equivalently, for any irrational quadratic ratio $b/a$ with $A b^2+B_0 ab+C a^2=0$ and $A\ne0$, take
$$
P=\begin{pmatrix}0&-C\\ A&-B_0\end{pmatrix},
\qquad
T=\begin{pmatrix}B_0&-2C\\2A&-B_0\end{pmatrix}.
$$
The row equation $\ell T=\lambda\ell$ gives $\lambda\in\mathbb Z_p$ by a unit coordinate. This construction uses no division by 2 in $\mathbb Z_p$.

By homogeneity, (1) is equivalent to
$$
H(w)|f(w)|\ge\gamma\qquad
(0\ne w\in p^{-k/2}\Lambda_k,\ k\ge0). \tag{2}
$$
For the reverse implication take $k=v_p(\ell z)$, or let $k$ grow if $\ell z=0$. We will construct normalized columns violating (2) if $\ker f$ is not invariant.

## A transfer that only needs to act on a lattice

**Choose short columns.** Use even depths $k=2n$. The square $\{0,\ldots,p^n\}^2$ has more than $p^k$ points. Two have the same row value modulo $p^k$, so their difference gives $0\ne v_k\in\Lambda_k$ with $H(v_k)\le p^{k/2}$. Set
$$
X_k=[v_k,Tv_k],\qquad V_k=p^{-k/2}X_k .
$$
Both columns lie in $\Lambda_k$. Any two columns there have determinant divisible by $p^k$, by eliminating the coordinate with a unit row coefficient. Since $T$ has no rational eigenline, $\det X_k=m_k p^k$ with $0<|m_k|\ll_T1$. Pass to an infinite subsequence with constant $m_k=m$, constant $X_k\bmod |m|$ and $V_k\to V$ over the reals. The matrices $V_k$ are bounded and $\det V=m\ne0$.

**Choose pairs.** Write $q_k=p^{-k}\ell v_k\in\mathbb Z_p\setminus\{0\}$. In any remaining tail, choose an index $k$ minimizing $v_p(q_k)$ and take the next retained index $l$. This gives arbitrarily late pairs with $q_l=cq_k$ for some nonzero $c\in\mathbb Z_p$. Put
$$
d=l-k,\qquad B=X_lX_k^{-1},\qquad G=p^{-d/2}B=V_lV_k^{-1}.
$$
The identity $\ell X_k=(\ell v_k)(1,\lambda)$ gives $\ell B=p^dc\ell$. Also $\det B=p^d$, and $BT=TB$ since $T$ acts by the same companion matrix in both column pairs. In particular $B$ cannot be scalar. Its row multiplier has valuation at least $d$, whereas a scalar with this determinant would have valuation $d/2$.

**Transport a column.** For $z\in\Lambda_{k+j}$ with $j\ge0$, Cramer's rule gives
$$
mX_k^{-1}z=\frac1{p^k}
\begin{pmatrix}\det(z,Tv_k)\\ \det(v_k,z)\end{pmatrix}=:r\in\mathbb Z^2 .
$$
Write $X_l-X_k=mY$ with $Y$ integral. Then
$$
 Bz=z+Yr\in\mathbb Z^2,\qquad
 \ell Bz=p^dc\,\ell z,\qquad
 \boxed{B\Lambda_{k+j}\subseteq\Lambda_{l+j}}. \tag{3}
$$
This is the only integrality needed. The factor $m$ cancels by an integer identity even when $p\mid m$. Since $l>k$, we can repeat the same step. For every $0\ne u\in\mathbb Z^2$ and $i\ge0$,
$$
 z_i=B^iX_ku\in\Lambda_{k+id}\setminus\{0\},\qquad
 w_i=p^{-(k+id)/2}z_i=G^iV_ku. \tag{4}
$$
In particular (2) holds throughout this orbit. There is no extra scaling factor on $z_i$.

## Crossing an endpoint

As the selected pairs recede, $G\to I$ and $\det G=1$. A matrix commuting with $T$ is determined by its value on a cyclic vector $v$ since it then acts on $Tv$ as well. Thus
$$
G=\alpha I+\beta T,\quad \alpha^2-\Delta\beta^2=1,\quad
\alpha\to1,\quad 0\ne\beta\to0 .
$$
Pass to a fixed sign $\sigma=-\operatorname{sgn}(\beta)$. Put $h=|\beta|$, $e=\alpha-1$ and $M=1+|\Delta|$. Eventually $|e|\le Mh$ by $(\alpha-1)(\alpha+1)=\Delta\beta^2$.

Suppose $\ker f$ is not invariant. Then $f$ and $fT$ are independent. For a fixed scale $R>0$ use the coordinates $F=f/R$ and $J=\sigma fT/R$. Write $x_i=F(w_i)$ and $y_i=J(w_i)$. Equation (4) and $T^2=\Delta I$ give
$$
x_{i+1}=(1+e)x_i-hy_i,\qquad
y_{i+1}=(1+e)y_i-h\Delta x_i . \tag{5}
$$

Choose **one** integral $u$ and scale $R$ so that, for every sufficiently late selected pair,
$$
 0<x_0\le1,\qquad |y_0-1|+8Mx_0\le1/4 .
$$
Indeed the limiting map $u\mapsto(fVu,\sigma fTVu)$ is invertible. Approximate the inverse image of $(1/(64M),1)$ by a rational vector and clear its denominator using the same positive scale $R$ in both coordinates. The strict inequalities at the limit persist for $V_k$.

Stop at the first $x_i\le2h$. Until then maintain $0<x_i\le x_0$ and $|y_i-1|+8Mx_i\le1/4$. These bounds imply $3/4\le y_i\le5/4$ and $Mx_i\le1/32$. By (5),
$$
h/2\le x_i-x_{i+1}\le2h,\qquad |y_{i+1}-y_i|\le4Mh .
$$
Thus $x_{i+1}>0$ and the decrease in $8Mx_i$ bounds the change in $y_i$. The lower bound on the decrement forces a finite stop, with $0<x_i\le2h$ and $|y_i-1|\le1/4$. Independence of $F,J$ now bounds $H(w_i)$ uniformly, while $|f(w_i)|\le2Rh\to0$. This contradicts (2) and proves the theorem.

## Why global integrality fails

**Audit.** For this observation one can strengthen the pair selection to make $c$ a unit. Indeed $\ell X_k\operatorname{adj}(X_k)=mp^k\ell$ gives $0\le v_p(q_k)\le v_p(m)$, so we can keep the valuation constant. Write $\eta=p^dc$ and $\xi=p^d/\eta$ for the eigenvalues of $B$. Then $\eta$ has valuation $d$ and $\xi$ is a unit.

Take $p=2$ and $P=H(8)=\left(\begin{smallmatrix}8&1\\1&0\end{smallmatrix}\right)$. Its roots $4\pm\sqrt{17}$ exist in $\mathbb Q_2$ since $17\equiv1\bmod8$. Use $\ell=(4+\sqrt{17},1)$. If $B$ were integral at 2, its reduction would commute with the coordinate swap $P\bmod2$. Such a matrix has equal diagonal entries and trace zero modulo 2. But $\operatorname{tr}B=\eta+\xi$ is a unit. Hence $B\notin M_2(\mathbb Z_2)$ even though (3) holds. Replacing $P$ by $T$ in the column pairs amounts to the same right change of basis at both depths, so the quotient is unchanged.

For completeness the **global** bound for this strengthened selection is $p^s B^i\in M_2(\mathbb Z)$ for all $i\ge0$. Here $s=v_p(\lambda_P-\mu_P)$ for the eigenvalues of the integral matrix $P$, with $\lambda_P$ corresponding to $\ell$. In the example $s=1$. Away from $p$, $B=I+Y\operatorname{adj}(X_k)/p^k$ is integral. At $p$ use
$$
B^i=\frac{(\eta^i-\xi^i)P+(\lambda_P\xi^i-\mu_P\eta^i)I}
{\lambda_P-\mu_P}.
$$
The numerator is integral at $p$ since the eigenvalues of $P$ belong to $\mathbb Z_p$. This bound concerns arbitrary integral starting columns. The orbit (4) starts inside $\Lambda_k$, so neither this bound nor the strengthened selection enters the proof.

## The basis variant

One may replace the short pairs by positively oriented bases $U_k$ of $\Lambda_k$, which has index $p^k$ by primitivity. A shortest Euclidean vector has length $\asymp p^{k/2}$ by the square argument and (2). It is primitive in the lattice, so extend it to a basis and reduce the parallel component of the second vector to at most half its length. The perpendicular component is $p^k$ divided by the first length. Consequently $p^{-k/2}U_k$ stays bounded with determinant one. The integral matrices $U_k^{-1}TU_k$ are bounded and hence constant on a subsequence with converging normalized bases. Then $U_lU_k^{-1}$ commutes with $T$ and maps $\Lambda_k$ onto $\Lambda_l$. It preserves the simple left eigenline, and the minimum valuation on $\Lambda_k$ is exactly $k$ by a unit coordinate. Thus the row multiplier has valuation $l-k$, giving equality in (3). The same crossing applies. The short-column argument needs only inclusion.

## What this replaces

### Genuine cut limits

Assume bounded digits and $C_p(x)>0$, equivalently $d(K)>0$ by [the cut comparison](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). At each simultaneous cut $(\theta,\rho,[\ell])$, bound the unused real factor by a constant times $H$ to get (1) separately for $f=(1,-\theta)$ and $f=(1,\rho)$. If a nonscalar rational $P$ fixes $[\ell]$, its two column eigenlines therefore have slopes $\theta,-\rho$ in coordinates $(y,1)^{\mathsf T}$.

1. **Eventually periodic input.** At the start of a period the denominator row is rational. Moving forward by arbitrarily late multiples of the order of the period matrix modulo $p^k$ returns that row modulo $p^k$. A diagonal subsequence puts its rational direction in $K$, contradicting $d(K)>0$.
2. **First digit mismatch.** Extend arbitrarily long repetitions of a fixed nonempty word to their first right mismatch. Fix the phase along a subsequence and take a simultaneous cut limit just before the mismatch. The past repeats a rotated word starting with $d$, yet $\lfloor\theta\rfloor\ne d$ by stability of the floor at the irrational limit. Let $P$ be the product of this rotated word. Choose $m>0$ with $Q=P^{-m}\equiv I\pmod{p^2}$. For each fixed $j\ge0$, moving back $mj$ periods gives $[\ell Q^j]\in K$. If $Q$ moved the row, the [binomial calculation](REPETITIONS.md#3-a-row-which-is-not-an-eigenline) would give a fixed nonzero integral column whose evaluations along this orbit approach zero, contradicting $d(K)>0$. Thus $Q$ fixes the projective row. Applying the endpoint test to $P^m$ forces the forward endpoint to have first digit $d$, a contradiction.
3. **Quadratic endpoints and rows.** Either quadratic real endpoint would give an eventually periodic expansion by the argument below. Shifting into that tail gives a periodic point of the two-sided limit system, reversing the repeated blocks for the backward endpoint. The first two cases exclude this. A quadratic limiting row would force both endpoints to be quadratic, so it too is excluded.

This also rules out fixed rows of nonscalar rational differences of fillings. For the resulting bounded-power estimate see [RESIDUE-GROWTH §3](coordination/A/RESIDUE-GROWTH.md#3-why-uniform-bounded-powers-hold-under-positive-dk).

### A one-sided word and an elementary periodicity check

For an admissible row $\ell$ along the forward trajectory of a bounded word $w$, set $y=[0;w_1,w_2,\ldots]$. Use [ZOOM (2)](lifting/substitutions/ZOOM.md#the-real-coordinate) directly with $f=(-y,1)$. It gives (1) for the **specified starting row**. Passing to a two-sided limit could change that row unless one proves a joint return of row and word.

If $(1,y)^{\mathsf T}$ is an eigenline of an irreducible integral matrix $T$, then $Q(z)=\det(z,Tz)$ is a nonzero integral quadratic form with real factor $f$. Let $P_j$ have consecutive convergent columns $(q_j,b_j)^{\mathsf T},(q_{j-1},b_{j-1})^{\mathsf T}$. Both have norm $O(q_j)$ and $f$-value $O(1/q_j)$. Factoring $Q$ therefore bounds all three integral coefficients of $Q(P_jz)$, including the mixed coefficient. Only finitely many nonzero forms occur. Each has at most two projective zeros, and the next complete quotient supplies one since $P_j$ maps its line to $(1,y)^{\mathsf T}$. Two complete quotients repeat, which forces eventual periodicity. For a general quadratic real endpoint use its integral minimal polynomial homogenized in these coordinates, taking the reciprocal or changing sign as needed.

Thus a non-eventually-periodic admissible word has no rational or quadratic starting row, also after a fixed shift. An abstract periodic word can admit quadratic rows. The mismatch argument uses the additional information available for a genuine cut limit.

The [separate finite entropy and lattice argument](TRACK3.md#formal-verification) proves `TrackThree.uniformBBEK`. The quadratic exclusion alone gives no growth rate for return depths.

## Formalization status

The construction lives in `PadicLittlewood.QuadraticRows`. The endpoint test lives in `PadicLittlewood.CutData.Limit`. The final theorems in [PeriodExclusion](PadicLittlewood/PeriodExclusion.lean) live in `PadicLittlewood.PeriodicEdge` and are exported by `import PadicLittlewood`.

For a direct statement about $K$, use `quadratic_ne_zero_of_mem_charts`. Under $d(K)>0$, any $y$ in either [affine chart](PadicLittlewood/DirectionHoles.lean) satisfies $Ay^2+By+C\ne0$ for every nonzero integer triple $(A,B,C)$. Passing from $b=ya$ to $a=yb$ reverses the coefficients, so the proof never divides by a nonunit.

* [RowEigen](PadicLittlewood/RowEigen.lean), [RowShort](PadicLittlewood/RowShort.lean) and [RowSelect](PadicLittlewood/RowSelect.lean) construct the trace-zero frame, short columns and convergent subsequence at even depths. `Ladder.pairs` uses the tail-minimum valuation argument. The multiplier $c$ need only be nonzero in $\mathbb Z_p$.
* [RowDet](PadicLittlewood/RowDet.lean) proves `transport`. [RowTransfer](PadicLittlewood/RowTransfer.lean) expresses (3) by `Transfer.Step` on integral columns. `step_ev` cancels a nonzero $m$ and `orbit` proves divisibility at depth $k+id$ and nonvanishing for a starting column with nonzero evaluation. Neither theorem assumes that $m$ is a unit.
* [RowMotion](PadicLittlewood/RowMotion.lean), [RowCone](PadicLittlewood/RowCone.lean), [RowCoordinates](PadicLittlewood/RowCoordinates.lean) and [RowConstruction](PadicLittlewood/RowConstruction.lean) give the real motion, fixed initial cone and `quadratic_transfers`. For a primitive quadratic row with no integral kernel and $A\ne0$, the transverse condition for $f=(1,-\theta)$ is $A\theta^2-B_0\theta+C\ne0$. The output gives arbitrarily small positive steps with one fixed coordinate bound $U$.
* [RowStep](PadicLittlewood/RowStep.lean) proves `affine_row_crossing`. The update (5) is the case with transverse coefficient $1$ and remaining coefficients $0,-\Delta,0$. [RowTransfer](PadicLittlewood/RowTransfer.lean) and [RowEndpoint](PadicLittlewood/RowEndpoint.lean) give `Transfer.Test.bound`, namely $C_p(x)\le16U^2h$ for one cut test with $0<h\le1$. `Transfer.zero_of_tests` gives $d(K)=C_p(x)=L_p(x)=0$ from arbitrarily small tests with fixed $U$.
* [RowOneSided](PadicLittlewood/RowOneSided.lean) proves the single-form statement directly. Under the row relation $Ab^2+B_0ab+Ca^2=0$ with $A\ne0$, `one_form` applied to (1) for $f(s,t)=us+vt$ gives $Av^2+B_0uv+Cu^2=0$. For $f(s,t)=t-ys$, `forward_form` gives $Cy^2-B_0y+A=0$ for the specified starting row.
* [RowConclusion](PadicLittlewood/RowConclusion.lean) connects the construction to a cut. For irrational $x$ with $C_p(x)>0$, `quadratic_endpoints` sends the same row relation to $At^2-B_0t+C=0$ for **both** $t=\theta$ and $t=-\rho$. If either endpoint fails that polynomial, `zero_of_quadratic_mismatch` gives $d(K)=C_p(x)=L_p(x)=0$.
* [RowOrbit](PadicLittlewood/RowOrbit.lean) proves the one-sided bound in `Admissible.lower`. For irrational $0<x<1$ with bounded digits, a positive orbit bound and a primitive quadratic starting row, `Admissible.periodic` gives eventual periodicity.
* [QuadraticTail](PadicLittlewood/QuadraticTail.lean) and [BackwardTail](PadicLittlewood/BackwardTail.lean) produce arbitrarily late powers from either quadratic real endpoint. [RecurrentMargins](PadicLittlewood/RecurrentMargins.lean) handles an eventually periodic input.
* [PeriodicEdge](PadicLittlewood/PeriodicEdge.lean) proves `limit_at_mismatch`. [PeriodMatrix](PadicLittlewood/PeriodMatrix.lean) supplies the inverse power modulo $p^2$. [PeriodOrbit](PadicLittlewood/PeriodOrbit.lean) supplies `HasPast.orbit` and `digit_of_fixed`, which uses `quadratic_endpoint` from [RowConclusion](PadicLittlewood/RowConclusion.lean). [OrbitBall](PadicLittlewood/OrbitBall.lean) proves `fixed_of_orbit`. Together they give `HasPast.continuation`, contradicting the digit mismatch.
* [PeriodExclusion](PadicLittlewood/PeriodExclusion.lean) proves `zero_of_fixed_powers` for every prime. One occurrence of each power of a fixed nonempty word suffices for $C_p(x)=L_p(x)=0$, with no digit bound assumed. For regular cuts of an irrational input with bounded digits, `zero_of_quadratic_forward`, `zero_of_quadratic_backward` and `zero_of_quadratic_row` each give $d(K)=C_p(x)=L_p(x)=0$. The row theorem allows any nonzero integer triple $(A,B_0,C)$ in $Ab^2+B_0ab+Ca^2=0$. When $A=0$, the relation factors and an integral kernel suffices. [Verify](Verify.lean) checks the dependencies of these results.

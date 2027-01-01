# A uniform smallness lemma for the projective coordinate

This research draft gives the local estimate used in [the substitution argument](LIMITS.md). The top-level [TRACK3.md](../../TRACK3.md#a-stronger-local-bound-for-limiting-rows) derives this same local rescaling for the two-real-endpoint cut inequality. Here the input can instead be an arbitrary admissible one-sided trajectory. The estimate also applies to the set $K$ in [PROJECTIVE.md](../../PROJECTIVE.md) whenever $d(K)>0$. It concerns limit directions and arbitrary initial lines. The finite denominator rows of an actual continued fraction have rational kernels.

For a prime $p$, write $\Delta(u,v)=|\det(u,v)|_p$ for the distance on the projective line, with both rows primitive in $\mathbb Z_p^2$. Write $H(z)=\|z\|_\infty$ for integer columns. Fix $A<\infty$ and $c>0$. Say a primitive row $u$ is admissible if there is a word $w$ on $1,\dots,A$ such that for every prefix product
$$
 P_j=H(w_1)\cdots H(w_j),\qquad
 H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad P_0=I,
$$
one has
$$
 H(z)^2 |uP_jz|_p\ge c\quad(0\ne z\in\mathbb Z^2).
\tag{1}
$$
The two uses of $H$ are distinguished by column and digit arguments. Denote the set of these rows modulo units by $E_{A,c}$. At a limit of continued-fraction cuts with $d(K)>0$ the next digits give the required word since every fixed forward shift is again a limit of cuts.

**Claim.** Uniformly in $d\ge0$ and the center, a ball of radius $p^{-d}$ meets at most $\exp(o(k))$ residue classes of $E_{A,c}$ modulo $p^{d+k}$. In particular the set has Assouad dimension zero. The estimate at depth zero is the box-dimension argument of [Peronvuo, Proposition 6](https://hexagonmath.org/pdf/2612.10101v1#page=6), with coordinates transposed and swapped. The extra step is to reduce a lattice at the starting depth.

## The real coordinate

Let $x=[0;w_1,w_2,\ldots]$, $r=(-x,1)$ and $z=(a,b)^{\mathsf T}$. For $e=|rz|>0$ the decomposition $z=a(1,x)^{\mathsf T}+(0,b-ax)^{\mathsf T}$ gives
$$
 H(P_j^{-1}z)\le H(z)/q_j+q_j e .
$$
Here $P_j$ has convergent denominators in the first row, numerators in the second. The estimate includes $j=0$. Choose $q_j$ at or just above $\sqrt{H(z)/e}$, taking $q_0=1$ if this is below 1. Since $q_{j+1}\le(A+1)q_j$ and $e\le 2H(z)$ the right side is at most $(A+2)\sqrt{H(z)e}$. Thus (1) applied to $P_j^{-1}z$ gives
$$
 H(z)|rz|\,|uz|_p\ge \gamma,\qquad \gamma=c/(A+2)^2 .
\tag{2}
$$
In particular a non-eventually-periodic digit word admits no rational or quadratic initial line. Rational rows already fail (1). For a quadratic row choose a nonscalar integral $T$ fixing it. Apply the [elementary single-form test](../../QUADRATIC-ROWS.md#the-endpoint-test) directly to (2). The real column $(1,x)^{\mathsf T}$ must be an eigenline of $T$, so $x$ is quadratic and has [eventually periodic digits](../../QUADRATIC-ROWS.md#a-one-sided-word-and-an-elementary-periodicity-check). This also applies after any fixed shift or to a limiting row obtained by returns to that word, as the lower bounds are closed for each fixed test. The argument keeps the specified initial row.

## Uniformity after rescaling

Take $u_0$ in the given ball from $E_{A,c}$, if there is one. The common lattice
$$
 \Lambda=\{z\in\mathbb Z^2:u_0z\equiv0\bmod p^d\}
$$
has index $p^d$. Every nonzero element has $H(z)\ge\sqrt c\,p^{d/2}$ by (1). There is a basis matrix $U$ with columns of Euclidean length at most $B p^{d/2}$ for a constant $B$ depending only on $c$. Indeed take a shortest nonzero Euclidean vector. Its length is at most $2\sqrt2\,p^{d/2}$ by pigeonholing the square of side $\lceil p^{d/2}\rceil$. It is primitive in the lattice and extends to a basis by Bézout in any lattice coordinates. Subtract a multiple of the first column to make the parallel component of the second at most half the first length. Its perpendicular component has length $p^d$ divided by the first length.

For every primitive $u$ in the ball put $u'=p^{-d}uU$. This is integral and primitive. Otherwise $\Lambda$ would lie inside the index-$p^{d+1}$ lattice defined by $u$ at the next depth. The determinant gives the exact formula
$$
 \Delta(u',v')=p^d\Delta(u,v).
$$
For each admissible $u$ separately normalize $r'=rU/\|rU\|_\infty$. With $C=2B$ both $H(Uz)\le C p^{d/2}H(z)$ and $\|rU\|_\infty\le C p^{d/2}$ hold. Since $|uUz|_p=p^{-d}|u'z|_p$, applying (2) to $Uz$ gives
$$
 H(z)|r'z|\,|u'z|_p\ge\gamma/C^2.
\tag{3}
$$
There is no cost for a small real norm of $rU$.

**Two elementary routes from (3).** Since $1\le\|r'\|_2\le\sqrt2$, Euclidean normalization keeps the lower bound $\gamma/(\sqrt2 C^2)$ on all integer columns. The [real-interval proof, §§1–4](../DUAL-ENTROPY.md) gives upper box dimension zero for this $p$-adic projection directly. See the [independent audit](DUAL-AUDIT.md). Alternatively [ELEMENTARY-DIMENSION §§1–4](../../ELEMENTARY-DIMENSION.md) count balanced lattices using two real lines. Every depth-$k$ kernel in (3) is balanced since $H(z)^2\ge\gamma p^k/(2C^2)$ there for $z\ne0$. Its §5 treats the wider sector of tests. Either route gives $\exp(o(k))$ classes of $u'$ at depth $k$, uniformly in $d$. The determinant identity gives the claim.

**Route via the published theorem.**
Only finitely many changes of coordinates are needed to apply [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 4.2, (4.4)](https://arxiv.org/pdf/1405.5545#page=9). Take $i$ with $|r'_i|=1$ and let $j$ be the other index. If $u'_i$ is a unit take $w=e_i$. Otherwise take $w=e_i\pm e_j$, aligning the signs of the real terms. Then $u'w$ is a unit and $1\le |r'w|\le2$. Choose $v=\pm e_j$ so that $x'=-r'v/r'w\in[0,1]$, and put $y'=-u'v/u'w\in\mathbb Z_p$. Substituting $z=av+bw$ in (3) gives
$$
 \max(a,b)|ax'-b|\,|ay'-b|_p\ge\gamma/(4C^2)\qquad(a\ge1,\ b\ge0).
$$
That uniform set of pairs has upper box dimension zero. Projection onto $y'$ is Lipschitz, and for each of the finitely many bases $(v,w)$ the chart of $u'$ is an isometry on the indicated unit domain. The number of classes of $u'$ at depth $k$ is therefore at most $\exp(o(k))$ independently of $d$. Undo the exact rescaling to obtain the claim.

**Consequence for matrices.** If three distinct rows track the same word with (1), then the set of projective prefix matrices has Assouad dimension zero. Indeed the map carrying a projective matrix in $\mathrm{PGL}_2(\mathbb Z_p)$ to the three image rows is bi-Lipschitz onto its image, using reduction modulo $p^k$ up to unit scalar for the matrix metric. To see the inverse bound, if a matrix $V$ moves all three fixed lines by at most $p^{-k}$ then the quadratic form $z\mapsto\det(z,zV)$ is that small at three distinct projective points. Evaluation is an invertible linear map on binary quadratics over $\mathbb Q_p$. Its inverse loses only a fixed number of digits. Hence both off-diagonal entries and the difference of the diagonal entries are divisible by $p^{k-O(1)}$. Apply this to the quotient of two matrices. Products of a fixed finite number of sets satisfying the claim satisfy it in the maximum metric.

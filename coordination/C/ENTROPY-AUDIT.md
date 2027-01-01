# Entropy from finite projective paths

Research draft. This is an independent check of the one-block entropy argument in [ENTROPY.md](../../ENTROPY.md), a quantitative version, and a second proof using simultaneous choices along a finite path. Only finite alphabets and finite probability distributions occur. The arithmetic input is the uniform missing-class property and the elementary size of a fiber of the continued-fraction matrix action. The argument does not use a dimension theorem, a variational principle, or an external quadratic approximation theorem.

**Strongest statement.** [Sections 9–13](#9-a-stronger-rate-by-keeping-the-same-parameters) give a power saving $\log P(n)=O(n^{1-\sigma})$ for some $\sigma>0$ on the entire real language and the same rate for logarithmic row counts under the fixed BBEK sector tests. The proof uses the collision count in §2, the affine identity and entropy sums of §§3–4, the hole calculation in §5 and the commutation calculation in §7. [The parallel finite-test theorem](../../QUANTITATIVE-DIMENSION.md) reaches the related conclusion from a finite height budget.

The weaker rate in §§1–4 applies to any language carrying paths with uniform holes, even without Diophantine control on every column. Section 8 gives a separate finite counting check for zero entropy.

## 1. Finite-path statement

Use the matrices $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ for digits $1\le a\le A$, and write $P(W)$ for their product in reading order. Fix a prime $p$. Take a nonempty factorial, right-extendable language $\mathcal L$ and a set $K\subseteq\mathbb P^1(\mathbb Z_p)$ with these two properties.

1. Every word in $\mathcal L$ labels a path of rows in $K$, each digit acting by right multiplication by its matrix.
2. For some integer $D\ge1$, every depth-$j$ ball meeting $K$, $j\ge1$, has a descendant at depth $j+D$ missing $K$.

Write $P(n)=\#\mathcal L_n$ and use natural logarithms. There are constants $c,C>0$ depending only on $A,p,D$ such that, for $n\ge2$,
$$
 \boxed{\displaystyle
 \log P(n) \le C n\exp\big(-c(\log n)^{1/3}\big).}
 \tag{1}
$$
In particular the entropy is zero. Recurrence, minimality, bounds on powers, and the lifting of paths with prescribed initial rows are all unnecessary.

For the continued-fraction problem take the language of all two-sided limits and the compact set $K$ of all their simultaneous limiting rows. If $C_p(x)>0$, digits are bounded and all such rows satisfy $H(z)^2|\ell z|_p\ge C_p(x)/2$, with $H(z)$ denoting the maximum absolute coordinate. The [uniform hole argument](../../RETURNS.md#a-finite-bound-on-time-spent-at-one-depth) gives property 2 with $D=2\lfloor\log_p(2/C_p(x))\rfloor+1$. This proves (1) for the **limit language**. The original expansion also has zero entropy. For each fixed $n$, every sufficiently late length-$n$ block occurs infinitely often and therefore belongs to the limit language. Split long words lying in that tail into length-$n$ blocks and a remainder, and bound words starting earlier by the fixed number of earlier starting indices. This gives an entropy upper bound $\log P(n)/n$ for every $n$. A rate for the original expansion would additionally require control of the transient words.

## 2. One fixed pair of row residues admits few words

Write $\mathcal R_j=\mathbb P^1(\mathbb Z/p^j\mathbb Z)$ and $r^{(j)}$ for reduction. We have $|\mathcal R_j|=p^j+p^{j-1}$. Take
$$
 L=L(n)=2D+2+\left\lceil\log_p(512(A+1)^{8n})\right\rceil.
$$
At this depth, given any $y,z\in\mathcal R_L$, the number of length-$n$ digit words satisfying $yP(W)=z$ is $O_A(n+1)$.

Indeed take one solution $W_0$. All matrices $G=P(W)P(W_0)^{-1}$ have determinant $1$, maximum entry at most $B=2(A+1)^{2n}$, and fix $y$ modulo $p^L$. For any two such matrices $G,F$, the additive commutator $GF-FG$ has determinant divisible by $p^L$. A common fixed row makes both triangular in a suitable basis at that depth. Since
$$
 |\det(GF-FG)|\le 32 B^4 < p^L,
$$
the determinant is zero over the integers.

Fix one nonscalar $G$ if there is any. In a basis of its eigenvectors, the determinant condition forces one off-diagonal entry of $F$ to be zero. In a Jordan basis of a repeated eigenvalue it forces the lower left entry to be zero. Thus each $F$ preserves one of at most two fixed column lines of $G$ over the algebraic closure. Distinct positive digit words give distinct projective matrices, since the first digit is recovered by taking the floor of the action on a real number larger than one, after which it can be cancelled.

* For a real quadratic line, $F$ fixes both conjugate lines. Its eigenvalue on the chosen line has absolute value between $(2B)^{-1}$ and $2B$. Distinct projective matrices have distinct such absolute values, and the ratio $r>1$ of two has $r+r^{-1}$ an integer at least three by the trace of a quotient. Thus there are $O(\log B)$ possibilities. For a nonreal line the eigenvalues are conjugate of modulus one, with integer trace between $-2$ and $2$, giving at most ten choices.
* For a rational line take a unimodular integral basis $M$ with primitive first column on that line. Then $M^{-1}FM=\pm \tau^b$, where $\tau=\left(\begin{smallmatrix}1&1\\0&1\end{smallmatrix}\right)$ and $b\in\mathbb Z$. We claim $|b|\le2An$. Let $E(v)$ count subtractions of the smaller absolute coordinate from the larger until a coordinate is zero. Interchange and sign changes cost nothing, and $\tau^{\pm1}$ increases $E$ by at most one. For a sign cancellation with $0<r<s$ this uses $E(s-r,s)=1+E(s-r,r)=E(r,s)$. The Euclidean algorithm writes each fixed unimodular basis change as a finite product of these operations. Since $H(a)=\tau^a\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$, apply this bound to $M^{-1}F^t M(0,1)^{\mathsf T}$ to get $t|b|\le 2Ant+O_M(1)$ for all $t$. Now divide by $t$ and let it tend to infinity.

This proves the count, including residue classes which may lie very close to a rational or quadratic direction.

## 3. A single scale

In a depth-$j$ ball with $j\ge D$ choose the affine chart in which the first coordinate is normalized to $1$ if it is a unit, and otherwise the second. A lift to depth $j+D$ is a child coordinate $X\in\mathbb Z/p^D\mathbb Z$ in that chart, by subtracting the chosen residue representative and dividing by $p^j$. The two charts are used consistently over each ball.

For a random block $W$ and a path from $Y$ to $Z=YP(W)$ let
$$
 \mathcal C_j=(Y^{(j)}, Z^{(j)},P(W)\bmod p^D).
$$
The child coordinates $X,X'$ of $Y,Z$ satisfy
$$
 X'=a X+B \pmod{p^D}
 \tag{2}
$$
where the unit $a$ is determined by $\mathcal C_j$ and $B$ by $Y^{(j)},W$. Indeed a fractional-linear map $(b x+c)/(d x+e)$ with unit denominator on the input ball has derivative $(be-cd)/(d x+e)^2$, a unit already determined modulo $p^D$. The terms of order two are divisible by $p^{2j}$.

Write
$$
 u_j=I(Y^{(j+D)};W\mid Y^{(j)}),\qquad
 \delta_j=I(X;B\mid\mathcal C_j)+I(X';B\mid\mathcal C_j).
$$
All entropy identities below apply to finite distributions. They follow from $I(U;V)=H(U)-H(U|V)$ and its conditional version. The following inequalities require no independence.
$$
\begin{aligned}
 I(X;B\mid\mathcal C_j)&\le u_j ,\\
 I(X';B\mid\mathcal C_j)-I(X;B\mid\mathcal C_j)
 &=H(X'\mid\mathcal C_j)-H(X\mid\mathcal C_j)\\
 &\le H(Z^{(j+D)}\mid Z^{(j)})
    -H(Y^{(j+D)}\mid Y^{(j)})+u_j .
\end{aligned}
 \tag{3}
$$
The first inequality follows since $\mathcal C_j,B$ are determined by $Y^{(j)},W$ and $\mathcal C_j$ contains $Y^{(j)}$. The equality uses (2) after fixing $B$. For the last inequality drop conditioning variables on the output side and note that the extra conditioning on the input side can cost at most $u_j$.

Here is the quantitative gain from a missing child. Put $q=p^D$. At one value of $\mathcal C_j$, let $\mu$ be the law of $X$, $\nu$ that of $X'$, and $\mu_b$ the conditional law of $X$ given $B=b$. Write $T_b x=a x+b$. If $b,b'$ differ modulo $p$, then
$$
 \|(T_b)_*\mu-(T_{b'})_*\mu\|_1\ge1/q .
$$
Indeed one is a translate of the other by an additive generator. Going around the resulting cycle, some atom has mass at least $1/q$ and another has mass zero by the hole. The triangle inequality bounds the left side by the sum for $s=b,b'$ of $\|\mu-\mu_s\|_1+\|(T_s)_*\mu_s-\nu\|_1$. Square, use $(\sum_{r=1}^4 v_r)^2\le4\sum_r v_r^2$, and average over two independent draws of $B$ from its conditional law. The probability $e$ of disagreement modulo $p$ satisfies
$$
 e\le16 q^2\big(I(X;B)+I(X';B)\big)
 \tag{4}
$$
at this fixed context. Here $\|\alpha-\beta\|_1^2\le2D_{\rm KL}(\alpha\|\beta)$ follows by grouping the coordinates where $\alpha\ge\beta$ and their complement, then using the binary relative entropy's second derivative $1/(s(1-s))\ge4$ in its first argument.

Since the largest residue mass of $B$ modulo $p$ is at least $1-e$, its residue entropy is at most $e\log(\mathrm e p/e)$, by isolating that largest mass and bounding the other part by the entropy of a uniform distribution on $p$ symbols. With
$$
 \omega(t)=
 \begin{cases}
  t\log(\mathrm e/t)&0<t\le1,\\
  0&t=0,\\
  1&t>1,
 \end{cases}
$$
concavity, (4), and averaging over contexts give a constant $C_1=C_1(p,D)$ with
$$
 H(B\bmod p\mid\mathcal C_j)\le C_1\omega(\delta_j).
 \tag{5}
$$
In particular when both information terms vanish, the offset has a single possible next digit once the context is given.

## 4. Finite blocks and a telescoping estimate

Put $F(n)=\log P(n)$ and $f(n)=F(n)/(n\log(A+1))\in[0,1]$. For integers $n,t\ge1$, select a uniform legal word of length $nt$, together with one arbitrary witnessing path for each word. Split it into $t$ blocks $W_i$ of length $n$, with boundary rows $Y_0,\ldots,Y_t$. For each block apply §3 with $Y=Y_{i-1},Z=Y_i$. Use subscripts $ij$ for the resulting quantities.

The entropy of the initial row is at most $\log|\mathcal R_L|=O(n)$. By the entropy chain rule,
$$
 \sum_{i=1}^t I(W_i;Y_{i-1}^{(L)})
 \le tF(n)-F(nt)+O(n).
 \tag{6}
$$
Indeed $Y_{i-1}^{(L)}$ is determined by $Y_0^{(L)}$ and the preceding blocks. Thus the sum of the conditional block entropies is at least $H(W_1,\ldots,W_t\mid Y_0^{(L)})$. Also $\sum_{j=D}^{L-D}u_{ij}\le D I(W_i;Y_{i-1}^{(L)})$, by decomposing the information into its nonnegative one-digit increments. Summing (3) over consecutive blocks telescopes the two row entropies at each depth. Their difference at the two endpoints is at most $D\log p$. Hence
$$
 \sum_{i,j}\delta_{ij}\le D L\log p+
     3D\big(t F(n)-F(nt)+O(n)\big).
 \tag{7}
$$

Conversely, encode the word by its boundary rows modulo $p^L$, the matrices modulo $p^D$, and the indices in the fibers from §2. The latter two cost at most $O(t\log(\mathrm e n))$. Given the initial row of a block modulo $p^L$, the matrix modulo $p^D$ and the output so far to depth $j$, its next output digit is determined by (2) and $B\bmod p$. The context in (5) is known. The first $D$ and last $D$ digits cost $O(1)$ per block. By the chain rule and conditioning,
$$
 F(nt)\le O(n+t\log(\mathrm e n))+
        \sum_{i,j} H(B_{ij}\bmod p\mid\mathcal C_{ij}).
 \tag{8}
$$
Apply (5), (7) and concavity in (8). As $L=O(n)$, for a constant $C_2$ independent of $n,t$,
$$
 f(nt)\le C_2\left(
 \frac{\log(\mathrm e n)}n+
 \omega\left(f(n)-f(nt)+\frac1t\right)\right).
 \tag{9}
$$
Here $f(nt)\le f(n)$ by subadditivity, $\omega(u)\ge\min(u,1)$ and a fixed constant in the argument of $\omega$ changes the bound by at most a fixed factor. Taking $t=n$ and using existence of the subadditive limit already gives zero entropy.

### Iterating for a rate

Choose a sufficiently large fixed $K$. At step $m\ge0$ take $t_m=\lceil\exp(K(m+1))\rceil$ and suppose $n\ge t_m$. If $f(t_m n)>\exp(-m-1)$, (9) forces
$$
 f(n)-f(t_m n)\ge c_0\frac{\exp(-m)}{m+1}
 \tag{10}
$$
for some $c_0>0$ independent of $m$. To see this, $\omega(2c_0\exp(-m)/(m+1))$ divided by $\exp(-m)$ is at most $2c_0(3+|\log(2c_0)|)$ for small $c_0$. First choose $c_0$ so $C_2$ times this bound is less than $1/(2\mathrm e)$. Then take $K$ large enough to absorb both $1/t_m$ into $c_0\exp(-m)/(m+1)$ and the first term of (9) into $\exp(-m-1)/2$ after multiplication by $C_2$.

Start at $n_0=t_0$ and set $n_{m+1}=n_m t_m^{r_m}$ with $r_m=\lceil2(m+1)/c_0\rceil$. In particular $n_m\ge t_m$. If $f(n_m)\le\exp(-m)$, then iterating (10) shows $f(n_{m+1})\le\exp(-m-1)$, since otherwise the accumulated decrements would exceed $f(n_m)$. Thus this holds by induction. Also $\log n_m=O((m+1)^3)$. For $n_m\le n<n_{m+1}$, monotonicity of $P$ and splitting into pieces of length at most $n_m$ give $f(n)\le2 f(n_m)$. This proves (1).

## 5. The exact positive sector

For $\varepsilon>0$ consider the set $\mathcal E_\varepsilon$ of pairs $(\alpha,r)$ with $0\le\alpha\le1$ and a primitive projective row $r$ over $\mathbb Z_p$ satisfying
$$
 H(z)\,|a\alpha-b|\,|rz|_p\ge\varepsilon,\qquad
 z=(a,b)^{\mathsf T}\in\mathbb Z^2,\quad a\ge1,\quad b\ge0.
 \tag{11}
$$
The row $r=(\beta,-1)$ gives exactly the restricted inequality from [BBEK (4.4)](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8). We allow either chart to facilitate changes of basis.

**Claim.** The union of **all factors** of all regular continued fractions of real coordinates in $\mathcal E_\varepsilon$ satisfies (1), with uniform constants depending only on $p,\varepsilon$. This includes the prefixes. We need only the finite-depth version of the hole condition after discarding a controlled initial segment.

The condition excludes rational $\alpha$, including the endpoints. Write
$$
 P_j=H(a_1)\cdots H(a_j)=
 \begin{pmatrix}
 q_j&q_{j-1}\\ p_j&p_{j-1}
 \end{pmatrix},\quad P_0=I,\quad
 \alpha_j=[0;a_{j+1},a_{j+2},\ldots].
$$
All digits are bounded uniformly in terms of $\varepsilon$ by applying (11) to $(q_j,p_j)^{\mathsf T}$ and using $q_j|q_j\alpha-p_j|<1/a_{j+1}$. The elementary convergent identities give
$$
 (\alpha,-1)P_j
 =-(q_{j-1}\alpha-p_{j-1}) f_j,\quad
 f_j=(\alpha_j,-1),\quad
 |q_{j-1}\alpha-p_{j-1}|=(q_j+\alpha_j q_{j-1})^{-1}.
$$
Set $r_j=rP_j$. As $P_j$ maps the tested sector into itself and $H(P_jz)\le 2q_j H(z)$, (11) gives
$$
 H(z)|f_j z|\,|r_j z|_p\ge\varepsilon/2
 \tag{12}
$$
for all $z$ in that sector. In particular $(\alpha_j,r_j)\in\mathcal E_{\varepsilon/2}$. We also have
$$
 H(z)|f_j z|\ge\varepsilon/2\qquad(0\ne z\in\mathbb Z^2).
 \tag{13}
$$
For (13) drop the $p$-adic factor and use common sign reversal, or use $|a\alpha_j-b|\ge1$ for opposite signs with $b\ne0$ or for $a=0$.

Take any nonzero $z$ with $2H(z)<q_j$. The first coordinate of $P_jz$ is nonzero by coprimality of consecutive denominators. Reverse both signs to make that coordinate positive. The second coordinate must be nonnegative since $|(\alpha,-1)P_jz|\le 2H(z)/q_j<1$. Applying (11) to this pair proves
$$
 H(z)^2|r_j z|_p\ge c_*=\varepsilon/4
 \qquad(0<2H(z)<q_j).
 \tag{14}
$$
This derives short signed tests from precisely the sector in (11).

Fix $r_*=\lfloor\log_p(1/c_*)\rfloor$ and $D=2r_*+1$ in the nonempty case. For each block size $n$, choose $L=L(n)$ as in §2 and take $J(n)=O(n)$ large enough that $q_j>2p^{(L+r_*)/2}$ for every $j\ge J(n)$ in every such expansion. This follows from $q_{j+2}\ge2 q_j$.

The union $K_n$ of **all** these $r_j$ with $j\ge J(n)$ has the required hole at every depth $1\le l\le L-D$. Indeed, fix $s\in K_n$ and pigeonhole the square of nonnegative integer points of height at most $\lfloor p^{(l+r_*)/2}\rfloor$ by the value of the linear form $s$ modulo $p^{l+r_*}$. Their difference gives a nonzero $z=p^v z_0$ with $z_0$ primitive at $p$, $H(z)^2\le p^{l+r_*}$ and $|sz|_p\le p^{-l-r_*}$. Applying (14) to $z_0$ gives $c_*\le p^{-v}$, so $v\le r_*$. The rational row annihilating $z_0$ is then in the depth-$l$ ball about $s$. Its class at depth $l+D$ is forbidden for every member of $K_n$, since $H(z_0)^2p^{-l-D}\le p^{r_*-D}<c_*$. All uses of (14) are within its height bound.

Apply the proof of §4 to the union language. For a uniform word of length $tn$ choose one actual occurrence and its path. Discard the first $b_0$ whole blocks for a fixed integer $b_0$ with $b_0n\ge J(n)$ for all $n$. Every remaining boundary row is in $K_n$. This deletion costs at most $b_0 n\log(A+1)=O(n)$ in (6) and (8), and all remaining blocks still have entropy at most $F(n)$ for the same union language. Thus (9) holds for $t>b_0$, enough for the iteration. This proves the claim.

Length-$n$ continued-fraction cylinders have diameter at most $1/q_n^2\le 2^{1-n}$. Consequently the real projection has upper box dimension zero. For fixed $p,\varepsilon$ and any fixed $b>0$, its covering number at radius $p^{-bk}$ is at most
$$
 \exp\big(C_b k\exp(-c_b(\log k)^{1/3})\big)
 \tag{15}
$$
for $k\ge2$. The same estimate holds for its number of prefixes of length $O(k)$.

## 6. Rescaling the row into a second real direction

We claim that the number of projective row residues of $\mathcal E_\varepsilon$ modulo $p^k$ satisfies (15) as well, with modified constants. This gives the joint upper-box conclusion by multiplying the two covering numbers.

Write $N=p^k$. Use a **common** index $j=O(k)$ so large that $q_j$ for each input is at least a sufficiently large fixed multiple of $\sqrt N$. All constants needed for this choice will depend only on $p,\varepsilon$. Write $g_j=(1,q_{j-1}/q_j)$, $f=f_j$, $g=g_j$ and $\ell=r_j$. The lattice
$$
 \Lambda=\{z\in\mathbb Z^2:\ell z\equiv0\bmod N\}
$$
has index $N$ by primitivity. For $q_j>2\sqrt N$, every nonzero lattice vector has height at least $\sqrt{c_* N}$ by (14) when $H(z)\le\sqrt N$, and directly otherwise. Thus there exists a basis matrix $U$ of determinant $N$ with $B=U/\sqrt N$ uniformly bounded in maximum entry norm. Indeed a shortest Euclidean vector has length $O(\sqrt N)$ by pigeonholing a square in the $N$ cosets. It is primitive in lattice coordinates, so extends to an oriented basis. Subtract an integral multiple of the first column from the second so its parallel component has size at most half the first length. Its perpendicular component is $N$ divided by the first length, also $O(\sqrt N)$.

There is a **fixed finite list** of nonsingular integral matrices $V$ from which we may choose one satisfying
$$
 g B V>0\text{ in both coordinates},\qquad f B V=(a,-b),\qquad
 0<a<b,\quad b\asymp1 .
 \tag{16}
$$
For instance form the real matrix $J$ with rows $gB,fB$. Its entries are bounded and $|\det J|=1+\alpha_j q_{j-1}/q_j\ge1$. Round each entry of
$$
 M J^{-1}\begin{pmatrix}1&1\\1&-2\end{pmatrix}
$$
to a nearest integer for a fixed sufficiently large integer $M$. In $JV$ this creates only bounded errors independent of $M$. Take $M$ large enough that all four errors are below $M/4$. This proves (16), nonsingularity, and finiteness since $J^{-1}$ is bounded. We do not require $V$ to be unimodular.

The columns of $P_j U V$ have positive first coordinates by (16). Their second coordinates are nonnegative since the absolute errors under $(\alpha,-1)$ are at most $b\sqrt N/q_j<1$. This is the remaining fixed requirement on $q_j$. Thus $P_j U V$ sends the whole tested sector into itself. The row $\ell'=N^{-1}\ell U V$ is integral over $\mathbb Z_p$. Applying (11) to $P_j U Vz$ for a sector vector $z=(s,t)^{\mathsf T}$ gives
$$
 \begin{aligned}
 \varepsilon
 &\le H(P_j U Vz)\,|(\alpha,-1)P_j U Vz|\,|\ell U Vz|_p\\
 &\le C_3 q_j\sqrt N H(z)
   \cdot\frac{b\sqrt N}{q_j}\,\left|\frac{a}{b}s-t\right|
   \cdot N^{-1}|\ell' z|_p .
 \end{aligned}
$$
Normalize $\ell'$ to a primitive row by removing its common $p$-power, which can only increase its norm on each column. We have proved that
$$
 \alpha'=\frac a b\quad\text{belongs to the real projection of }
 \mathcal E_{\varepsilon'}
 \tag{17}
$$
for a fixed $\varepsilon'>0$. This explains why a positive-sector test suffices even after the change of basis.

## 7. Counting lattices in two real cells

Partition the inputs by the length-$j$ prefix, the choice of $V$, and real cells of diameter $\delta=N^{-6}$ for both $\alpha_j$ and $\alpha'$. By (12), (15), (17) the number of parts satisfies (15), with modified constants. For each distinct initial row residue modulo $N$ in a part choose one representative and its basis $U_i$, using index $0$ for a reference. Write $f_i=(\alpha_{j,i},-1)$ and
$$
 C_i=U_i U_0^{-1}\in\mathrm{SL}_2(\mathbb Z[1/p]).
$$
The matrices and their inverses are uniformly bounded over the reals. Moreover $N C_i$ and each $N C_i C_l^{-1}=U_i\operatorname{adj}(U_l)$ are integral. From
$f_i U_i V=\sqrt N b_i(\alpha'_i,-1)$ and the two common cells we obtain
$$
 f_0 C_i=\lambda_i f_0+O(\delta),\qquad
 \lambda_i=b_i/b_0\asymp1.
 \tag{18}
$$
Indeed the change from $f_0$ to $f_i$ in the left side costs $O(\delta)$, and $\sqrt N V^{-1}U_0^{-1}$ is bounded by finiteness and nonsingularity of the $V$.

The matrices $C_i$ commute exactly once $N$ is large. Each column $z$ of $N^2(C_i C_l-C_l C_i)$ is integral and has $H(z)=O(N^2)$ while $|f_0 z|=O(N^2\delta)$ by (18). This contradicts (13) unless $z=0$. Also no nonscalar $C_i$ has a repeated eigenvalue. If the repeated eigenvalue is $\lambda=\pm1$, put $J=C_i-\lambda I$. Then $J^2=0$ and $f_0J=(\lambda_i-\lambda)f_0+O(\delta)$, so applying $J$ again gives $|\lambda_i-\lambda|=O(\sqrt\delta)$. Any column of $NJ$ would have height $O(N)$ and image under $f_0$ of size $O(N\sqrt\delta)$, again impossible for a nonzero column by (13).

If all $C_i$ are scalar there are at most two matrices. Otherwise all are diagonal in a fixed common eigenbasis over a splitting field since some member has distinct eigenvalues. Among such determinant-one matrices each trace gives at most two possibilities. There are only $O(k+1)$ possible matrices, as follows.

* If all traces are $p$-integral they are bounded ordinary integers, since their denominators divide $N$.
* If a trace $t$ has $|t|_p>1$, the map $z\mapsto1/(t-z)$ is a strict contraction of $\mathbb Z_p$ into itself. The fixed point and its reciprocal are distinct roots of $z^2-tz+1$. Hence the common eigenbasis can be taken over $\mathbb Q_p$. Fix one of its lines. The valuation of the eigenvalue of $C_i$ there is in $[-k,k]\cap\mathbb Z$ since both $NC_i$ and $NC_i^{-1}$ are integral. In each valuation class choose a reference $C_l$. The trace of $C_iC_l^{-1}$ in this class is $p$-integral because both eigenvalues are units. Its denominator divides $N$ and its real size is uniformly bounded. Thus only a bounded number of ordinary integer traces and hence of matrices is possible in each class.

Finally the sublattice $U_i\mathbb Z^2$ is the kernel of the surjective linear form $\ell_i$ modulo $N$. A common kernel determines the primitive row up to a unit since both maps identify the same cyclic quotient with $\mathbb Z/N\mathbb Z$. The fixed prefix $P_j$ is unimodular and therefore the initial row residue is recovered as well. This proves the claimed bound on the number of initial residues.

Combining the two projections yields joint upper box dimension zero for (11), in particular for rows $(\beta,-1)$ under the exact positive-sector inequality. The chart $\beta\mapsto(\beta,-1)$ preserves residue distances. This is a draft deduction, independent of the proof route in the cited paper.

## 8. A different check by simultaneous refinement

Here is a second proof of zero entropy under §§1–2. It counts the cost of avoiding a hole in independently sampled concatenations. This time we do not compare the input and output entropies of a single step.

Suppose $h=\lim F(n)/n>0$. As in §4 take $t=n$, with $L=L(n)\le C_4 n$. Under law $\mathsf P$, take one witnessing path for every length-$n^2$ word and sample such a word uniformly. Retain the initial residue modulo $p^L$ and the $n$ consecutive blocks $W_i$ of length $n$. Under a second law $\mathsf Q$ take the initial residue uniformly on $\mathcal R_L$ and the $W_i$ independently and uniformly on $\mathcal L_n$. For both laws obtain the remaining boundary rows by the matrix actions. The relative entropy satisfies
$$
 D_{\rm KL}(\mathsf P\|\mathsf Q)
 =\log|\mathcal R_L|+n F(n)-F(n^2)=o(n^2).
 \tag{19}
$$

Reveal the initial residue and the reductions of all $P(W_i)$ modulo $p^D$. Write $\mathcal C$ for these data and $Z_j=(Y_i^{(j)})_{1\le i\le n}$. Reveal the successive $Z_j$ in increasing order $D\le j\le L$. Since $\mathcal C$ costs $O(n)$ and the fibers of §2 cost $O(n\log(\mathrm e n))$, we have
$$
 \sum_{j=D}^{L-D} H_{\mathsf P}(Z_{j+1}\mid \mathcal C,Z_j)
 \ \ge\ h n^2-O(n\log(\mathrm e n)).
 \tag{20}
$$
Here $Z_D$ is known from $\mathcal C$ and the final $D-1$ omitted steps cost $O(n)$. In contrast, the relative entropy chain rule gives
$$
 \sum_{j=D}^{L-D}\mathbb E_{\mathsf P}
 D_{\rm KL}\left(\mathsf P(Z_{j+D}\mid \mathcal C,Z_j)
                 \,\middle\|\,\mathsf Q(Z_{j+D}\mid \mathcal C,Z_j)\right)
 \le D\,D_{\rm KL}(\mathsf P\|\mathsf Q)=o(n^2).
 \tag{21}
$$
Each one-digit contribution occurs at most $D$ times, and discarding data cannot increase relative entropy.

Fix one context $\mathcal C,Z_j$ of positive $\mathsf P$-probability. Under $\mathsf Q$ the block choices remain **independent** after conditioning, since each block separately must realize its prescribed matrix residue and the transition between its two given depth-$j$ endpoints. With the notation $q=p^D$ and $x_i$ for the child coordinate at boundary $i$, the equations
$$
 x_i=a_i x_{i-1}+b_i\bmod q,\qquad i=1,\ldots,n
$$
have a fixed input $x_0$ and fixed units $a_i$. The $b_i$ are independent under the conditional reference law. Thus refinements are in bijection with the vector of offsets, both modulo $q$ and modulo $p$.

For any fixed $\eta>0$, consider contexts where the one-digit refinement entropy under $\mathsf P$ is at least $\eta n$. Denote the two conditional offset laws by $P,Q$ and their one-variable marginals by $P_i,Q_i$. For at least $\eta n/(2\log p)$ indices the $P_i$ residue entropy modulo $p$ is at least $\eta/2$, by subadditivity. For these indices the maximum residue mass is at most $1-\tau$ for some $\tau>0$ depending only on $p,\eta$. If half or more have a $Q_i$ residue mass above $1-\tau/2$, then
$$
 D_{\rm KL}(P\|Q)\ \ge\ \sum_i D_{\rm KL}(P_i\|Q_i)\ \gg n
$$
by the product property of $Q$ and the finite variation bound in §3.

Otherwise at least $\eta n/(4\log p)$ indices have **two** values of $b_i$ differing modulo $p$, each of $Q_i$ mass at least $\tau/(2q)$. Group these indices consecutively in batches of $q-1$, allowing intervening inactive indices. In each batch condition on the incoming child and all inactive offsets. At the last index the possible outputs using the two choices at each active index are a translate of the subset sums of $q-1$ units in $\mathbb Z/q$. These sums cover the group. Indeed adjoining a unit to the list enlarges a nonfull set of subset sums by at least one, since invariance under translation by that unit forces fullness. Every child at the last index therefore has probability at least $(\tau/(2q))^{q-1}$, uniformly in the incoming child. At least one of these children is missing from $K$. The conditional reference probability that every batch ends in an allowed child is consequently at most $\exp(-c_\eta n)$ for large $n$. Under $P$ this event is certain, giving again $D_{\rm KL}(P\|Q)\ge c_\eta n$.

Finally choose $0<\eta<h/(4 C_4)$. By (20), using the upper bound $n\log p$ per one-digit refinement, the sum over $j$ of probabilities of these high-entropy contexts is bounded below by a positive constant times $n$. Their relative entropy costs contradict (21). This establishes zero entropy by a separate route.

## 9. A stronger rate by keeping the same parameters

The following strengthens §§5–7 and uses the trace shortcut from [ELEMENTARY-DIMENSION §4](../../ELEMENTARY-DIMENSION.md#4-multiplicity-for-two-small-real-intervals). The two main changes are a family **closed at exactly the original constants** under shifting and lattice reduction, and a local information estimate that charges a small multiple of the entropy of the endpoint rows. Neither change needs an external entropy theorem.

Fix a prime $p$ and constants $0<C,R\le1$. For parameters $0<\alpha<1$, $0\le\rho\le1$, set
$$
 f=\frac{(\alpha,-1)}{1+\alpha\rho},\qquad
 g=(1,\rho).
$$
The matrix with rows $f,g$ has determinant $1$ and entries at most one in absolute value. Let $\mathcal T(C,R)$ consist of triples $(\alpha,\rho,r)$ with a primitive projective row $r$ and
$$
 |fz|\,|gz|\,|rz|_p\ \ge C
 \qquad\text{whenever }0\ne z\in\mathbb Z^2,\quad |fz|\le R |gz|.
 \tag{22}
$$
This includes any zero of $f$ among the tested vectors. Write $F(n)$ for the logarithm of the number of length-$n$ prefixes of the regular continued fractions of all $\alpha$ in this family, assumed nonempty. Write $R_l$ for the logarithm of the number of depth-$l$ residues of all its rows $r$.

**Claim.** There is a $\sigma>0$ depending only on $p,C,R$ such that
$$
 F(n)=O(n^{1-\sigma}),\qquad R_l=O(l^{1-\sigma}).
 \tag{23}
$$
Both projection covering numbers and the joint covering number at scale $p^{-l}$ are at most $\exp(O(l^{1-\sigma}))$.

This suffices for (11). We may assume $\varepsilon\le1$. The test at $(1,0)$ gives $\alpha\ge\varepsilon$. Use $\rho=0$, $R=\varepsilon/2$ and $C=\varepsilon/(1+R)$. In the sector of (22) the first entry of $z$ is nonzero, and after common sign change it is $a>0$. The condition $|a\alpha-b|\le Ra$ gives $b\ge0$ and $H(z)\le(1+R)a$, so (11) gives (22). More generally if a norm-one real form is tested whenever $|fz|\le\eta H(z)$ with $H(z)|fz||rz|_p\ge\delta$, use a signed coordinate permutation and the same choice $\rho=0$ with $R\le\min(\eta,1)$ and $C\le\delta/(1+R)$. The test excludes rational kernels.

For genuine simultaneous cuts one has $\alpha=1/\theta$ and the product $|fz||gz|$ is exactly $D_{\theta,\rho}(z)$. Thus the positive lower bound on the full cut product gives (23) for the recurrent language, without a claim of this rate for all transient blocks of the original input.

## 10. Exact closure under two operations

First, (22) implies a uniform ordinary real lower bound
$$
 H(z)|fz|\ge c_0>0\quad(0\ne z\in\mathbb Z^2).
 \tag{24}
$$
In the sector use $|gz|\le2H(z)$ and $|rz|_p\le1$. Outside it, the inverse matrix gives $H(z)\le |fz|+|gz|\le(1+1/R)|fz|$. This also shows $\alpha$ irrational and bounds its regular digits by a constant $A$ via the convergent test of §5.

For $d=\lfloor1/\alpha\rfloor$ put $\alpha'=1/\alpha-d$, $\rho'=1/(d+\rho)$ and $Q=d+\rho$. Then $gH(d)=Q g'$ and $fH(d)=-f'/Q$, with $f',g'$ the forms of the new parameters. Since $Q\ge1$, every column in the new sector maps into the old one and the product of real evaluations is unchanged. Hence $(\alpha',\rho',rH(d))$ belongs to $\mathcal T(C,R)$. All factors are therefore prefixes of members, so $F$ is nondecreasing and subadditive.

Over a prefix $P_j$ this gives
$$
 gP_j=Q_j g_j,\qquad fP_j=(-1)^j f_j/Q_j,\qquad
 Q_j=q_j+\rho p_j\ge q_j
 \tag{25}
$$
with the same parameters throughout and with row $r_j=rP_j$. In particular at this position
$$
 H(z)^2|r_j z|_p\ge C/4
 \qquad\text{for }0<H(z)\le M,\quad Q_j>4M/R .
 \tag{26}
$$
Indeed $w=P_jz=(a,b)^{\mathsf T}$ has $|fw|<R/2$, so $|a\alpha-b|<1$. As $w\ne0$, a common sign change gives $a\ge1,b\ge0$. Therefore $|gw|\ge1$ and $w$ is in the sector. The product bound and $|f_jz|,|g_jz|\le2H(z)$ prove (26).

For the second operation let $N=p^l$ and take a row $s$ of a member with
$$
 \Lambda=\{z\in\mathbb Z^2:sz=0\bmod N\},\qquad
 H(z)\ge\sqrt{C N/4}\quad(0\ne z\in\Lambda).
$$
Call the real forms of this member $f,g$. Take an oriented basis matrix $U$ of $\Lambda$ as in §6, so $B=U/\sqrt N$ and $B^{-1}$ are uniformly bounded. Set
$$
 \phi=fB,\qquad \psi=gB,\qquad s'=N^{-1}sU .
$$
The row $s'$ is integral and primitive because $Ne_i\in\Lambda$ at a unit coordinate of $s$. For any integral $z\ne0$ with $|\phi z|\le R|\psi z|$, apply (22) to $Uz$. The two real factors together contribute the multiplier $N$ and the $p$-adic one $N^{-1}$. This gives the **same** $C,R$ for $\phi,\psi,s'$.

To return to the original form of the parameters, the pairs $(\phi,\psi)$ range in a bounded set, of determinant one, whose closure contains only irrational kernels for $\phi$. Indeed the argument of (24), with the uniform bounds on entries and inverses, gives $H(z)|\phi z|\ge c_1>0$ for all nonzero integral $z$, a closed restriction for each $z$. We show there is a fixed finite list of unimodular integral matrices $V$ from which one may choose a matrix with
$$
 \psi V=Q'(1,\rho'),\qquad
 \phi V=\pm\frac{(\alpha',-1)}{Q'(1+\alpha'\rho')},\qquad
 Q'>1,\quad 0<\rho',\alpha'<1 .
 \tag{27}
$$
For one pair in the compact closure, first choose a signed coordinate permutation $D_0$ so $\ker(\phi D_0)$ is spanned by $(1,x)^{\mathsf T}$ with $0<x<1$ and $\psi D_0(1,x)^{\mathsf T}>0$. Take $V=D_0P_m(x)$ for a long convergent prefix. The two values of $\phi V$ have opposite signs, with absolute ratio of first to second equal to $[0;a_{m+1}(x),\ldots]\in(0,1)$. The values of $\psi V$ are the same strictly positive multiple of $q_m,q_{m-1}$, respectively, up to bounded errors. They are both positive with the first larger than the second and larger than one for all large $m$, since $q_m-q_{m-1}\ge q_{m-2}\to\infty$. The absolute determinant one condition gives exactly the normalization in (27). The strict inequalities persist in a neighborhood, so compactness supplies a finite list. By $Q'>1$, all tests in the restored sector again map into the previous sector, proving
$$
 (\alpha',\rho',s'V)\in\mathcal T(C,R).
 \tag{28}
$$
No parameter loss occurs, including in the aperture $R$.

## 11. The row entropy budget in the same language

We obtain the estimate
$$
 R_l\le C_5\big(F(l)+\log(\mathrm e l)\big)
 \qquad(l\ge1).
 \tag{29}
$$
Take one common $j=O(l+1)$ with $q_j>4\sqrt{p^l}/R$ on every input. By (26) the shifted row $s=rP_j$ at depth $l$ has a lattice satisfying the assumption of the second operation. Apply (27)–(28) to this shifted member. Record the length-$j$ prefix, the chosen matrix $V$, and prefixes of length $b(l+1)$ of the real expansions of both $\alpha_j$ and the restored $\alpha'$. Here $b$ is a fixed integer with $2^{1-b(l+1)}\le p^{-6l}$. The first record costs at most $F(j)$ in logarithmic size, the two real records at most $2F(b(l+1))$ by exact closure, and the finite list costs a constant. These are together $O(F(l)+1)$ by subadditivity and monotonicity.

Each record has $O(l+1)$ possible original row residues. To see this, use the proof of §7 taking $f_i$ there to be the **unnormalized** $(\alpha_{j,i},-1)$, so its value is determined to $O(N^{-6})$ regardless of $\rho_{j,i}$. It satisfies (13) with a uniform positive constant by (24). The relation
$$
 f_i U_i V=\sqrt N\, b_i(\alpha'_i,-1)
$$
holds with $|b_i|$ bounded above and below by positive constants by (27), since the factor $1+\alpha_{j,i}\rho_{j,i}$ is between one and two and $Q'$ is bounded by finiteness of the list and boundedness of $\psi$. This proves (18), including if the $b_i$ have either sign. Commutation and exclusion of nonscalar repeated roots follow unchanged.

Here is the direct trace version of the remaining count. In the commuting family $C_i=U_iU_0^{-1}$ all nontrivial members are diagonal on a common pair of complex eigenlines. A trace allows at most two diagonal matrices of determinant one in that basis. All traces are in $\mathbb Z[1/p]$ with real size bounded and denominator dividing $N$. Traces integral at $p$ already give a bounded number of possibilities. For the others partition by $|\operatorname{tr}(C_i)|_p=p^e$ with $1\le e\le l$. Within one class take a reference $B_0$ and another matrix $A_0$. Write $a,b$ for their traces in either order. The traces $X=\operatorname{tr}(A_0B_0^{-1})$ and $Y=\operatorname{tr}(A_0B_0)$ satisfy
$$
 X+Y=ab,\qquad XY=a^2+b^2-4
$$
by the common diagonalization. Hence $\max(|X|_p,|Y|_p)\ge p^{2e}$ and $|XY|_p\le p^{2e}$. One trace is a bounded ordinary integer, so there are a bounded number of possible matrices $A_0$ for the fixed $B_0$. This proves the count. A lattice determines the shifted row residue, and the prefix recovers the original, proving (29). All sufficiently small exceptional depths may be absorbed into the constant.

## 12. Charging rare offsets to endpoint entropy

A direct linear bound of $H(B\bmod p)$ by the two mutual informations of §3 fails for $q=p^D\ge3$. Let $B=1$ with probability $u$ and $B=0$ otherwise. Conditional on $B=0$, take $X$ uniform on $\{0,1\}$, and conditional on $B=1$ take $X=0$. Both $X$ and $X'=X+B$ omit values. Each mutual information is $u\log2+O(u^2)$ while $H(B\bmod p)$ is asymptotic to $u\log(1/u)$ as $u\downarrow0$.

The useful replacement is the following. For every fixed $\eta>0$ and $q=p^D$ there exists $C_\eta$ such that if $X$ misses a value and $X'=aX+B$ modulo $q$ with $a$ a fixed unit, then
$$
 H(B\bmod p)
 \le \eta\big(H(X)+H(X')\big)
      +C_\eta\big(I(X;B)+I(X';B)\big).
 \tag{30}
$$

Choose modal values $x_0,x'_0$ of $X,X'$ and put
$u=\Pr(X\ne x_0)+\Pr(X'\ne x'_0)$. If $u\ge1/16$, at least one entropy is at least $\log(32/31)$ by the maximum atom bound. Thus when $H(B\bmod p)<\eta\log(32/31)$ the first term suffices. On the remaining set, (4) and the residue entropy estimate following it give a positive lower bound on the information sum, sufficient since $H(B\bmod p)\le\log p$.

For $u=0$ the assertion is immediate. For $0<u<1/16$ put $E=\{B\not\equiv x'_0-a x_0\bmod p\}$ and $e=\Pr(E)\le u$. We have
$$
 H(B\bmod p)\le e\log(\mathrm e p/e),\qquad
 H(X)+H(X')\ge u\log(1/u).
$$
The latter follows by summing the contributions outside the two modal values, each atom there having mass at most $u$. If $e\le c_\eta u$ the first term of (30) suffices for sufficiently small fixed $c_\eta>0$, by monotonicity of $s\log(\mathrm e p/s)$ and $c_\eta\log(1/c_\eta)\to0$.

Otherwise, on the event $E$ at least one of the variables must be outside its modal value. Choose $Z$ among $X,X'$ for which this conditional probability is at least $1/2$. Its unconditional probability is at most $u$. Grouping the two outcomes in relative entropy yields
$$
 I(Z;B)\ge I(Z;\mathbf 1_E)
 \ge e\left(\tfrac12\log(1/u)-\log2\right)
 \ge (e/4)\log(1/u).
$$
Indeed the conditional binary entropy costs at most $\log2$. Since $e>c_\eta u$, this absorbs the required $e\log(\mathrm e p/e)$ after multiplication by a constant depending on $p,\eta$. This proves (30). Conditioning throughout and averaging is valid, as the constants are uniform in the missing value and in $a$.

## 13. Fixed-ratio contraction

Choose $D$ as in §5 with $c_*=C/4$, and $L=L(n)$ as in §2 with the digit cap from (24). By (29), increasing $K$ if necessary,
$$
 R_L\le K\big(F(n)+\log(\mathrm e n)\big).
 \tag{31}
$$
Also by (26) and the pigeonhole argument of §5, there is a fixed integer $s$ such that all boundary rows after position $sn$ in all members have the required common holes through depth $L$. Take $Q_j>4p^{(L+r_*)/2}/R$ there. This needs only $j=O(n)$ uniformly.

Choose a uniform legal word of length $tn$, where $t>s$, together with a witness in $\mathcal T(C,R)$ giving its boundary rows. Work on the last $t-s$ blocks. The first $s$ blocks cost at most $s F(n)$ in entropy. Every boundary row, including the initial one, lies in the family by shift closure. Thus the information estimate (6) for **all** blocks improves to
$$
 \sum_{i=1}^t I(W_i;Y_{i-1}^{(L)})
 \le tF(n)-F(tn)+R_L.
$$
For any one row the sum over $D\le j\le L-D$ of $H(Y^{(j+D)}\mid Y^{(j)})$ is at most $D H(Y^{(L)})\le D R_L$, by counting each entropy increment at most $D$ times. Therefore the sum over the active blocks in (7) satisfies
$$
 \sum_{i>s,j}\delta_{ij}\le
 3D\big(t F(n)-F(tn)\big)+4D R_L .
$$
At the same time the endpoint entropies charged by (30) sum to at most $2Dt R_L$, since the relevant coarse row is in each context and further conditioning does not increase entropy. Replace (5) by (30) in the encoding argument (8) for the active blocks. The result is
$$
 \begin{aligned}
 F(tn)\ \le\ &s F(n)+R_L+O(t\log(\mathrm e n)) +2\eta Dt R_L\\
 &+ C_\eta\left(3D\big(t F(n)-F(tn)\big)+4D R_L\right).
 \end{aligned}
 \tag{32}
$$
The term $R_L$ pays for the starting residue of the active blocks. All matrix and collision costs are as in (8).

Choose $\eta$ so $2\eta DK\le1/4$. Then fix an integer $t\ge3$, $t>s$, large enough that
$$
 \big(s+(1+4D C_\eta)K\big)/t\le1/4 .
$$
Using (31) and moving the $F(tn)$ term to the left gives
$$
 F(tn)\le \lambda t F(n)+O_t(\log(\mathrm e n)),\qquad
 \lambda=\frac{3D C_\eta+1/2}{1+3D C_\eta}<1 .
$$
Since $\lambda t>1$, iteration at $n=t^m$ gives $F(t^m)=O((\lambda t)^m)$ by summing a convergent geometric series with linear weights. Monotonicity extends this to all $n$ with $\sigma=-\log\lambda/\log t>0$. Equation (29) gives the same power saving for $R_l$. Continued-fraction cylinder diameters and the product of the two covers now prove (23).

This rate is a research deduction. The information estimates, the exact closure at constant $C,R$, and the lattice count are the three independent issues to check. There is no assertion here that the exponential of a sublinear power is a polynomial bound on the number of words.

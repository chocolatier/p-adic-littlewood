# A finite entropy argument for the regular digit language

**Results checked in Lean.** A positive tail constant $C_p(x)$ implies zero entropy for the entire regular digit language. More generally the real projection of the fixed-constant pair set in [BBEK (4.4)](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8) has upper box dimension zero. The proof uses finite probability spaces and elementary matrix estimates. It needs no entropy classification, periodicity theorem, recurrence rate or external dimension theorem. Sections 1–6 treat continued-fraction cuts. Section 7 treats the precise one-sided tests and the union over all inputs. See [Track 3](TRACK3.md) for the comparison with the paper and [the lattice argument](ELEMENTARY-DIMENSION.md) for the second projection.

For a bound at each scale, [the quantitative proof](TRACK3-RATE.md) keeps both sector parameters unchanged. It gives a power saving in the logarithm of the covering number, including for the pair set and both projections.

## 1. A finite path criterion

Fix a prime $p$ and a finite alphabet of digits in $[1,A]$. Write
$$
 H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad
 P(a_1\cdots a_n)=H(a_1)\cdots H(a_n).
$$
Suppose each word in a nonempty factorial language $\mathcal L$ with words of all lengths is realized by a path of projective rows
$$
 r_{i+1}=r_i H(a_{i+1}),\qquad r_i\in K\subset\mathbb P^1(\mathbb Q_p).
$$
All rows are represented primitively over $\mathbb Z_p$. The row at either end is included. We require two uniform hypotheses.

* **A hole.** For some integer $D\ge1$, every ball of depth $k\ge1$ misses at least one of its $p^D$ depth-$(k+D)$ descendants in $K$.
* **Few collisions.** For $N=N(n)=O(n)$ tending to infinity and some $b_n$ with $\log b_n=o(n)$, fix any $r\in K$ and any depth-$N$ residue $s$. At most $b_n$ different words $w$ of length $n$ can satisfy $[rP(w)]_N=s$. The notation $[\,\cdot\,]_j$ denotes projective reduction modulo $p^j$. Only the depth-$N$ residue of $r$ matters.

Then with $P(n)=|\mathcal L\cap[1,A]^n|$,
$$
 \lim_{n\to\infty}\frac{\log P(n)}n=0. \tag{1}
$$
Here and below logs are natural. Sections 2–5 prove the criterion. Section 6 supplies both hypotheses for a positive tail constant.

## 2. Local coordinates and affine action

Use the chart $(1,t)$ when the first coordinate is a unit, and $(t,1)$ otherwise, so the chart is determined at depth one. At depth $k$ use as center $t_0$ the ordinary representative in $[0,p^k-1]$ of $t\bmod p^k$. For $k\ge D$ put
$$
 X=[(t-t_0)/p^k]\pmod {p^D}.
$$
The digit $X\bmod p$ is the first new digit. Knowing $[r]_k$ and $X$ is equivalent to knowing $[r]_{k+D}$.

A unimodular matrix $G$ acts isometrically on these projective balls. Within the specified source and target charts write $t'=(a t+b)/(c t+d)$. The denominator is a unit throughout the source ball and $ad-bc=\pm1$. Expanding the difference from the center gives
$$
 X'=a_* X + B\pmod{p^D},\qquad
 a_*=\frac{ad-bc}{(c t_0+d)^2},\quad
 B=\frac{(a t_0+b)/(c t_0+d)-t'_0}{p^k}\pmod{p^D}. \tag{2}
$$
The expansion is exact at this precision since $2k\ge k+D$. In particular $a_*$ is a unit determined by $[r]_k,[rG]_k,G\bmod p^D$. The translation $B$ can depend on the whole matrix, but is determined by $[r]_k,G$. These two different information requirements are important.

## 3. A finite entropy lemma

Let $R=\mathbb Z/p^D$, let $a$ be a unit, and let $X,B$ have an arbitrary joint distribution on $R^2$ such that $X$ omits at least one value. Set $X'=aX+B$. For each $\eta>0$ there is $c_\eta<\infty$ depending only on $\eta,p,D$ such that
$$
 H(B\bmod p)\le \eta+c_\eta \big(I(X;B)+I(X';B)\big). \tag{3}
$$

Indeed, if both mutual informations vanish then $X$ is independent of $B$, and so is $X'$. For any two values $b,b'$ of positive probability, the laws of $aX+b$ and $aX+b'$ are identical. If $b,b'$ differ modulo $p$, their difference generates the additive group of $R$. Invariance forces the uniform distribution, impossible since $aX$ omits a value. Thus $B\bmod p$ is constant. For the quantitative version, the finite probability simplex is compact, the missing-value condition is a finite union of closed faces, and there are finitely many possible units. On the closed set $H(B\bmod p)\ge\eta$, the nonnegative sum of the two mutual informations has a strictly positive minimum if the set is nonempty. Use $H(B\bmod p)\le\log p$ there. This proves (3). Its conditional version follows by averaging, allowing $a$ and the missing value to vary with the conditioning data.

## 4. One block at all depths

Consider **any** distribution of a length-$n$ word $W$ and a path realizing it. Write $Y,Z$ for its starting and ending projective rows, $Y_k=[Y]_k$, $Z_k=[Z]_k$, $G=P(W)$ and $U=G\bmod p^D$. For $k=D,\ldots,N-1$ use the child coordinates $X,X'$ in (2) and condition on
$$
 \mathcal C_k=(Y_k,Z_k,U).
$$
This is a function of $(Y_k,W)$. The hole condition applies even after conditioning because the initial depth-$k$ ball is specified. Define
$$
 d_k(Y)=H(Y_{k+D}\mid Y_k),\quad
 e_k=I(Y_{k+D};W\mid Y_k)=I(Y_{k+D};W)-I(Y_k;W)\ge0 .
$$
By (2) the translation $B$ is known given $\mathcal C_k,W$. Given these data, the child map is bijective. Therefore
$$
\begin{aligned}
 I(X;B\mid\mathcal C_k)
 &\le I(X;W\mid\mathcal C_k)\le e_k,\\
 I(X';B\mid\mathcal C_k)
 &\le I(X';W\mid\mathcal C_k)\\
 &\le H(Z_{k+D}\mid Z_k)-H(Y_{k+D}\mid Y_k,W)
 =e_k+d_k(Z)-d_k(Y).
\end{aligned} \tag{4}
$$
To see the second line, the subtracted entropy is exactly $H(X'\mid\mathcal C_k,W)=H(X\mid Y_k,W)$. No independence of row and word has been assumed.

The next output digit is determined by $\mathcal C_k,Y_{k+1}, B\bmod p$. Consequently
$$
 H(Z_{k+1}\mid Z_k,Y_N,U)
 \le H(B\bmod p\mid\mathcal C_k)
 \le\eta+c_\eta\big(2e_k+d_k(Z)-d_k(Y)\big). \tag{5}
$$
Since every coarser residue is a function of the finer one,
$$
 \sum_{k=D}^{N-1}e_k\le D I(Y_{N+D};W).
$$
The chain rule for $Z_N$ and the bounded initial costs $H(U)\le4D\log p$, $H(Z_D)\le\log((p+1)p^{D-1})$ now give, for $N>D$,
$$
 H(Z_N\mid Y_N)\le C_D+N\eta+
 c_\eta\left(2D I(Y_{N+D};W)+\sum_{k=D}^{N-1}(d_k(Z)-d_k(Y))\right). \tag{6}
$$
Here $C_D$ is the sum of the two stated costs. Collision control gives the complementary estimate
$$
 H(W\mid Y_{N+D})\le H(W\mid Y_N)
 \le H(Z_N\mid Y_N)+\log b_n. \tag{7}
$$
Only the **two projective endpoint residues** are used in (7). Counting words between two specified actual vectors would not justify this step.

## 5. Telescoping over many blocks

Take a uniform length-$mn$ word and choose one witnessing path for each word, arbitrarily. Split into $m$ successive blocks $W_i$ of length $n$ with successive boundary rows $Y_0,\ldots,Y_m$. Apply (6) and (7) to each block separately, using $Y=Y_{i-1}$ and $Z=Y_i$. All variables are now on one finite probability space. The intermediate terms $d_k(Y_i)$ cancel, leaving at most $ND\log p$ for the double sum.

Put $T=N+D$ and $b(T)=\log((p+1)p^{T-1})$. The initial depth-$T$ residue and the previous blocks determine the current depth-$T$ residue. Thus
$$
\begin{aligned}
 \sum_{i=1}^m H(W_i\mid [Y_{i-1}]_T)
 &\ge H(W_1,\ldots,W_m\mid [Y_0]_T)\ge\log P(mn)-b(T),\\
 \sum_{i=1}^m I([Y_{i-1}]_T;W_i)
 &\le m\log P(n)-\log P(mn)+b(T).
\end{aligned} \tag{8}
$$
Combining gives the finite inequality
$$
\begin{aligned}
 \log P(mn)-b(T)
 &\le m(C_D+\log b_n+N\eta)\\
 &\quad+c_\eta\left(2D\{m\log P(n)-\log P(mn)+b(T)\}+ND\log p\right).
\end{aligned} \tag{9}
$$

The limit $h=\lim \log P(n)/n$ exists by subadditivity. Set $m=n$, divide (9) by $n^2$ and let $n\to\infty$ with $\eta$ fixed. The normalized expression in braces tends to $h-h=0$, since $T=O(n)$. All other terms vanish except the one with $\eta$, giving $h\le \eta\limsup N(n)/n$. Let $\eta$ tend to zero. This proves (1).

Equivalently one may first take $m\to\infty$ at fixed $n$. In this form (9) is an explicit constraint on the excess of finite block entropy over its limiting rate.

## 6. Verifying the criterion at continued-fraction cuts

Suppose $C=C_p(x)>0$. The regular digits are bounded by some $A$. Let $\mathcal L$ be the language of factors occurring arbitrarily late. Each factor gives a path of genuine simultaneous limits by choosing a sequence of occurrences and passing to a subsequence. Each row of the path belongs to the same set $K$ of limiting denominator directions. For any such primitive row $r$, the [cut comparison](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone) gives
$$
 H(z)^2\, |rz|_p\ge C/2\quad(0\ne z\in\mathbb Z^2),\qquad
 H(z)=\max(|z_1|,|z_2|).
 \tag{10}
$$
Here $H(z)$ denotes height, separately from the entropy notation. Choose $h_0$ with $2p^{-(h_0+1)}<C$. The [missing-class theorem](PadicLittlewood/DirectionHoles.lean) gives the first hypothesis with $D=2h_0+1$. Its two charts are treated together.

For the second hypothesis use
$$
 B=2(A+1)^{2n},\qquad 2(4B^2)^2 < C p^N .
 \tag{11}
$$
One can take $N=O(n)$, uniformly over rows. For any nonempty collection of length-$n$ collisions at initial row $r$, choose a reference $P_0$ from the products. Put $G_i=P_i P_0^{-1}$. The determinant of every $G_i$ is 1 and its entries have absolute value at most $B$ by unimodularity and the elementary digit bounds. The row $r$ is a left eigenrow of each $G_i$ modulo $p^N$, since the image rows are projectively equal and primitive. Each column of $G_iG_j-G_jG_i$ is annihilated by $r$ modulo $p^N$, and has height at most $4B^2$. Hence (10) and (11) force that column to vanish. **All the $G_i$ commute over the integers.**

There are only polynomially many words of a given length in this commuting family of quotients. Here is a direct argument.

* If they are all scalar, the positive word matrices are identical. Otherwise choose a nonscalar $G$ among them. If it has nonreal eigenvalues, its real centralizer is conjugate to the complex scalar matrices. In determinant one these are rotations. Their traces are integers from $-2$ to $2$, giving at most two rotations for each trace. Distinct positive words of a fixed length have distinct matrices by continued-fraction digit recovery.
* If $G$ has a real eigenrow $u$, choose its one-dimensional real eigenline. Every $G_i$ preserves this line by commutation. All $P_i$ therefore send $u$ projectively to the same $s=uP_0$. We bound words sending any specified nonzero real row $u$ to a specified projective row $s$.

Call a row good if the product of its two coordinates is nonnegative. Good is absorbing under $(a,b)\mapsto(da+b,a)$ for $d\ge1$. Record the first good cut $j$ (possibly zero, or $n+1$ if none). Before it, the prefix of length $j-1$ ends at a row with strictly opposite signs, when that prefix exists. Its kernel is spanned by a strictly positive column, which the prefix matrix takes to the fixed kernel of $u$. The ratio of the two coordinates is positive. Each digit sends a positive ratio $t$ to $d+1/t>1$. Consequently the output ratio determines every prefix digit except possibly the last, by repeated floors. In the good suffix, after at most two forward steps the row ratio is finite and at least one, including vertical or horizontal starting rows. Subsequent digits are recovered backwards from $s$ by $d=\lceil t'\rceil-1$ since $d<t'\le d+1$. Record the switching digit when it exists, the one exceptional prefix digit and the first two good suffix digits. This gives at most $(n+2)(A+1)^4$ possibilities. The conventions when no switch occurs just retain the applicable prefix or suffix argument. Thus $b_n=10+(n+2)(A+1)^4$ suffices.

This supplies both hypotheses. No margin length has entered the estimates. The conclusion applies to the full recurrent language, including nonminimal limits. At each fixed block size, all transient blocks of that size have disappeared beyond some index. Partitioning long words there into consecutive blocks proves zero entropy also for the original input. The real forward cluster set has upper box dimension zero because a length-$n$ regular cylinder has diameter $O(2^{-n})$ and its occurring prefixes lie in $\mathcal L$.

## 7. The exact cone and the entire real projection

Fix $\delta>0$. Take **all** $(x,\beta)\in[0,1]\times\mathbb Z_p$ such that
$$
 \max(a,b)|a x-b|\,|a\beta-b|_p\ge\delta
 \qquad(a,b\in\mathbb Z,\ a\ge1,\ b\ge0).
$$
In particular $x$ is irrational, $x\ge\delta$ by $(1,0)$, and the tests at convergents give a common digit cap. Use $r=(\beta,-1)$ and
$$
 P_j=\begin{pmatrix}q_j&q_{j-1}\\ b_j&b_{j-1}\end{pmatrix}
$$
for the convergents $b_j/q_j$ of $x$. Fix a nonzero integer column $z$. Write $(a,b)^t=P_j z$. For $q_j>2H(z)$ the error satisfies $|ax-b|\le 2H(z)/q_j<1$. Since $P_j$ is unimodular this forces $a\ne0$. After a simultaneous sign change, $a\ge1$ and $0\le b\le a$ follow from $0\le x\le1$ and integrality. The test allows $b=0$. Also $a\le 2q_jH(z)$ after this change. Thus
$$
 H(z)^2\,|rP_j z|_p\ge\delta/4.
$$
The cut product estimate in [SectorCut](PadicLittlewood/SectorCut.lean) gives $\delta/2$. The threshold here depends on $z$, uniformly over the input pairs.

Use the language of blocks occurring arbitrarily far out **across this whole family**. For each word choose occurrences with starting indices tending to infinity. The entering rows have a convergent subsequence by compactness. The digit action gives limits at all positions of this word. Every fixed test column satisfies the bound eventually at each of these positions. Passing to the limit gives (10) with a common positive constant on every such path. The finite criterion applies.

Finally, for any fixed block size $m$ there is one cutoff $R_m$ valid across the entire family. Indeed each of the finitely many length-$m$ words outside the late language occurs only at bounded starting indices across the family. Hence for $n\ge R_m$ at most $A^{R_m+m}P(m)^{n/m}$ length-$n$ prefixes occur. Let $n$ tend to infinity first and then $m$ tend to infinity. Their log count is $o(n)$. The regular cylinders have diameters $O(2^{-n})$, giving the required **upper** box bound for the union. The empty family needs no argument.

## Lean verification

The checked proof uses [conditional affine entropy](PadicLittlewood/ConditionalAffine.lean) for (3), [the digit step](PadicLittlewood/InformationStep.lean) and [summation](PadicLittlewood/InformationSum.lean) for (4)–(6), [projective collisions](PadicLittlewood/PathCollision.lean) for (7), [path information](PadicLittlewood/PathInformation.lean) for (8), and [the finite bound](PadicLittlewood/InformationBound.lean) and [limit](PadicLittlewood/InformationLimit.lean) for (9). For (7) Lean uses a separate trace count with bound $p^8(4An+5)$ at sufficiently large linear depth. The real eigenrow proof above is an alternative.

The applications are [RegularEntropy](PadicLittlewood/RegularEntropy.lean), [SectorProjection](PadicLittlewood/SectorProjection.lean) and [TrackThree](PadicLittlewood/TrackThree.lean). In namespace `PadicLittlewood.TrackThree` the theorems `regular_word_entropy_zero`, `regular_forward_zero`, `fixedPairs_real_zero` and `forwardValues_zero` have no external theorem hypothesis. These conclusions concern the sizes of the languages and projections. They leave open the existence of infinite aperiodic words satisfying all the inequalities.

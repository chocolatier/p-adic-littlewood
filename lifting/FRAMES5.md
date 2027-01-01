# A test using only the 5-adic past

The object in this note is the ordinary $0,2,3$ word of [WITNESS5](WITNESS5.md). The test uses an actual expansion in $\mathbb Z_5$. No assumption about the continued fraction of $x$ is needed to run it. Sections 1–3 are elementary. The dimension and substitution tests in §§4–5 are research arguments that use the cited box-dimension theorem.

For an independent route to the box estimate in §4 see [the interval proof](DUAL-ENTROPY.md) and [its audit](substitutions/DUAL-AUDIT.md), or [the sector proof](../ELEMENTARY-DIMENSION.md). The [integer replay](balance5.py) also verifies the past transfer for the three main witnesses.

## 1. An asymmetric approximation constant

Put the cut just **before** the hole in the two-sided word of [DIRECTIONS5 §1](DIRECTIONS5.md#1-an-exact-two-sided-formula). Define
$$
 \alpha=\sum_{j\ge1}a(-j)5^{j-1},\qquad
 P_n=\sum_{j=1}^n a(-j)5^{j-1},\qquad Y_n=P_n/5^n .
$$
The three possible right tails at this cut are $y_A=(A+x)/5$, $A=0,2,3$. In particular $0<y_A<1$. The rows there denoted by $(\alpha_A,1)$ are $(A+5\alpha,1)$.

**Identity.** Write $L=L_5(x)$. Then
$$
 \boxed{\quad L=\inf_{d\ge1,\ c\in\mathbb Z}
       d(d+|c|)\,|c+\alpha d|_5
   =\inf_{n\ge0} Z_n=\liminf_{n\to\infty} Z_n,\qquad
 Z_n=\min_{d\ge1}\left(d\|dY_n\|+\frac{d^2}{5^n}\right).\quad}
\tag{1}
$$
One can impose $5\nmid d$ in **all** these expressions. For vanishing one can equivalently use $d\max(d,|c|)$, losing at most a factor of two. In particular using only $d|c|$ would omit a whole range of heights, and admits the trivial $c=0$.

**Proof.** The tail $T_{n,A}=(P_n+y_A)/5^n$ occurs in the shift-orbit closure. For each fixed $d>0$ the continuous function $X\mapsto d\|dX\|$ is at least $L$ there. Indeed every finite word returns arbitrarily late, and writing a denominator as $5^s d$ for $d$ prime to 5 gives the converse infimum over all shifts and such $d$. Allowing $5\mid d$ preserves the lower bound by shifting forward. Thus
$$
 L\le d\|dT_{n,A}\|\le d\|dY_n\|+y_A d^2/5^n .
$$
Conversely every original shift $X_s$ is a subsequential limit of the $Y_n$. To match $w$ digits, take $n=kR-s-1\ge w$ where $R$ is any multiple of eight times the largest 2-part among $s+1,\ldots,s+w$. The digits at $-n,\ldots,-n+w-1$ then agree. Let $w\to\infty$ for **fixed** $s,d$ before taking the infimum. This proves both assertions about $Z_n$.

For any $n,d$ the minimum over $c\equiv-P_nd\bmod 5^n$ of $d(d+|c|)/5^n$ is the displayed expression defining $Z_n$. For fixed $d,c$ instead, take $n=v_5(c+\alpha d)$, or arbitrarily large $n$ if this is infinite. Interchanging infima proves (1). The same calculation with $|c-dy_A|$ gives
$$
 L=\inf_{d\ge1,\ c\in\mathbb Z}d|c-dy_A|\,|c+\alpha d|_5
\tag{2}
$$
for each $A$. More generally, the weight $d+|c|$ in (1) can be replaced by $\lambda d+|c|$ for any fixed $\lambda\ge\min_A y_A$. The triangle inequality above and fixed-$d$ limit still apply.

This argument only needs a recurrent two-sided word whose past contains every finite factor arbitrarily far to the left, and works in other prime bases. It is related to the use of reversed finite digit strings in [Bugeaud, §3](https://arxiv.org/pdf/2110.01855#page=5). Here the penalty $d^2/5^n$ is essential. A large partial quotient far into the second half of a finite expansion need not help the real problem.

### A finite test and recovery of the witnesses

For a score below $1/2$ the penalty forces $2d^2<5^n$. A minimum below $1/2$ must use a reduced pair $(e,d)$ with $e$ nearest to $dY_n$, since a common divisor divides the score by its square on reduction. Thus $e/d$ is a convergent of $Y_n$ by the continued-fraction criterion $|Y_n-e/d|<1/(2d^2)$. An exact search needs only the initial segment of this finite continued fraction. Equivalently the lattice test (1) uses $c=5^ne-P_nd$. For $d=5d'$ the displayed score is five times that for $n-1,d'$ when $n\ge1$.

An integer certificate at shift $s$ with prefix $W=W(s,w)$ and recurrence step $R$ transfers **without a new search**. At $n=kR-s-1\ge w$, use the same $d$ and center $e$ as in the certificate. Then
$$
 Z_n\le d\,|dW/5^w-e|+d^2/5^w+d^2/5^n.
\tag{3}
$$
Thus each strict upper bound in [the lattice table](lattice5.txt) also holds for all sufficiently large $k$ in this progression. Conversely, to turn a small score in (1) into ordinary homogeneous approximants, repeat the finite past string in the positive word and put the power of 5 in the shift. Its arbitrary continuation costs at most the penalty in (1). The witness at $s=121$ can in particular be read on the past at $n=3974$.

## 2. Exact integral transitions

Let $\Lambda_n=\{(d,c)^{\mathsf T}:c+P_nd\equiv0\bmod 5^n\}$. Its index is $5^n$. Choose a positively oriented Gauss-reduced basis $U_n$ of this lattice, starting at $U_0=I$, and put
$$
 g_n=5^{-n/2}U_n,\qquad V_n=U_n^{-1}U_{n+1},\qquad
 u_n=5^{-n}(\alpha,1)U_n .
\tag{4}
$$
Thus $g_n\in\mathrm{SL}_2(\mathbb R)$, $V_n$ is integral of determinant 5 and $u_n$ is a primitive integral 5-adic row. Indeed non-primitivity would give $\Lambda_n\subseteq\Lambda_{n+1}$. To take one step reduce $u_n$ modulo 5, find a basis $V$ of its kernel modulo 5 and Gauss-reduce $U_nV$, recording the basis changes in $V$. Then $u_{n+1}=u_nV_n/5$. Only the next digit of precision is needed at each step.

There are **finitely many possible** $V_n$ even without assuming $L>0$. Write the old Gram matrix as $(x,y;y,z)$ with $x\le z$ and $2|y|\le x$. Its form is at least $(xa^2+zc^2)/2$ on $(a,c)$. The new first and second lengths are at most $5\sqrt{x}$ and $5\sqrt{z}$ since the old basis times 5 is available. Here a Gauss-reduced pair realizes both successive minima. This follows by completing the square for a vector with second coefficient of magnitude at least two, and checking the closest multiple of the first vector for second coefficient $\pm1$. For $V_n=(a,b;c,d)$ in row order, $|a|,|c|,|d|\le7$. If $c\ne0$ then $|b|\le54$ by the determinant, and if $c=0$ then $|b|\le (|a|+|d|)/2\le3$ by new reduction.

Every product along a nonempty consecutive interval of this word has an entry prime to 5. Otherwise $\Lambda_{n+k}\subseteq5\Lambda_n$, impossible since $\Lambda_{n+k}$ has a vector with first coordinate 1. In particular no such product is scalar.

Two direct ways to force $L=0$ now follow.

* If the $g_n$ are unbounded then the shortest normalized lengths approach zero on a subsequence, by Gauss reduction and determinant one. A shortest column has $d\ne0$ for $n\ge1$ since a vertical vector has length at least $5^n$ and $(1,c)$ with $|c|\le5^n/2$ is available. Apply (1) to that column.
* Otherwise put $v_n=(1,0)g_n$ and $H(z)=\max_i|z_i|$. Then
$$
 L=0\quad\Longleftrightarrow\quad
 \inf_{\substack{n\ge0,\ z\in\mathbb Z^2\\v_n z\ne0}}
 H(z)\,|v_n z|=0 .
\tag{5}
$$
Indeed $H(g_n z)$ is comparable to $H(z)$ in both directions, uniformly in $n$. Formula (1) on $U_nz$ is precisely the infimum of $|v_n z|\,\|g_n z\|_1$. The exact kernel must be excluded at every finite depth.

The [exact iteration](frames5.py) and [run log](frames5.txt) check 32,768 steps on the actual past. Shortest columns alone give an inverse score above 729,979 at depth 27,988 with $A=3$ in (2). The deterministic reduction used 29 transitions, with largest observed integer repetition exponent 5 among periods up to 512. These observations neither prove boundedness nor give an unbounded sequence of scores.

## 3. A power test on the transitions

**Claim.** If $V_0V_1\ldots$ contains $m$ consecutive copies of any nonempty block, then $L\ll m^{-1/5}$, with a constant independent of the block and its position. In particular unbounded repetitions suffice. This is about the transitions computed from the past, not repetitions in the base-5 digit word.

**Proof.** Suppose $\eta=L>0$. Use Euclidean norms and their operator norms in this section. Put $r_A=(-y_A,1)$. For every $v=g_n z$, $0\ne z\in\mathbb Z^2$, we have
$$
 \|v\|\,|r_A v|\ge\eta .
\tag{6}
$$
For nonvertical vectors this follows from (2), since $U_nz$ lies in $\Lambda_n$. For vertical vectors the product is at least $5^n$. In particular the shortest lengths are $\gg\sqrt\eta$, and reduction gives $\|g_n^{\pm1}\|\ll\eta^{-1/2}$.

Suppose a block of length $l$ repeats starting at $n$, and let $G$ be its product divided by $5^{l/2}$. Put $F=g_nGg_n^{-1}$. Then
$$
 g_{n+il}=F^i g_n,\qquad \|F^i\|\le R=C/\eta\quad (0\le i\le m).
$$
No $F^i$ for $1\le i\le m$ is scalar by §2.

**A small step.** For any fixed sufficiently small $\epsilon>0$ and integer $M\ge1$ with $m\ge C_\epsilon R M^2$, there exists $k$ with $2Mk\le m$ and
$$
 B=\pm F^k=I+\delta D,\qquad \|D\|=1,\qquad 0<\delta\le\epsilon/M .
$$
To see this replace $F$ by its negative if needed to give it nonnegative trace and put $u=\operatorname{tr}(F)/2$. For $u=\cosh t\ge1$, the traceless part of $F^m$ is $\sinh(mt)/\sinh(t)$ times that of $F$, with ratio $m$ at $t=0$. Thus $\|F-uI\|\le2R/m$ and $|u-1|\le\|F-uI\|$, so take $k=1$. For $u=\cos t<1$, $0<t\le\pi/2$, write $F^j=\cos(jt)I+\sin(jt)S$ by Cayley–Hamilton. If $mt\le\pi/2$ then $\|\sin(t)S\|\le\pi R/m$, again sufficient. Otherwise some $1\le j\le m$ has $|\sin(jt)|\ge1/2$, so $\|S\|\le4R$. Pigeonhole $0,t,\ldots,Kt$ modulo $\pi$ with $K=\lfloor m/(2M)\rfloor$. Some $kt$, $1\le k\le K$, is within $\pi/K$ of a multiple of $\pi$. This gives the claimed bound after enlarging $C_\epsilon$.

**Crossing a rational line.** The trace of $D$ is $-\delta\det D$. For some $A$ we have
$$
 |r_A D(1,y_A)^{\mathsf T}|\ge c_0>0
$$
uniformly for small $\epsilon$. Indeed the three expressions evaluate a quadratic at three distinct points. If all vanished, $D$ would be scalar, impossible for a traceless norm-one limit. By compactness there is a fixed $c_1>0$ such that $|r_A Dv|\ge c_1\|v\|$ whenever $|r_A v|/\|v\|$ is sufficiently small for this choice of $A$.

Use the middle lattice $g_{n+Mkl}\mathbb Z^2$. At $T=C_0/\sqrt{\eta M\delta}$ there is a nonzero $v$ with $|v_1|\le T$, $|r_A v|\le2/T$. Indeed the centered parallelogram has area 8 and the lattice has covolume one, so two points of the half-size parallelogram agree modulo the lattice. Thus $\|v\|\ll T$ and by (6) also $\|v\|\ge\eta T/2$. In particular
$$
 |r_A v|/\|v\|\le 4M\delta/C_0^2 .
$$
Choose $C_0$ sufficiently large and $\epsilon$ sufficiently small. For $|j|\le M$ the uniform expansion $B^j=I+j\delta D+O((M\delta)^2)$ follows by the binomial series, including negative $j$. Hence $r_A B^jv$ has opposite signs at $j=-M,M$. Consecutive values differ by $O(\delta\|v\|)$, so one value has absolute size at most this. Up to sign $B^jv$ lies in the lattice at $n+(M+j)kl$. Applying (6) there gives
$$
 \eta\ll\delta T^2\ll1/(\eta M).
$$
Taking $M=\lceil C_2/\eta^2\rceil$ with $C_2$ sufficiently large therefore forces $m<C_\epsilon R M^2\ll\eta^{-5}$. This proves the claim. In particular the proof does not require a dimension theorem.

## 4. The real matrix restriction if $L>0$

For the rest of the note suppose $\eta=L>0$. The set of **all normalized frames** $\{g_n:n\ge0\}$ has upper box dimension zero. So does its closure. This is a real counterpart of the three-row restriction on continued fractions in [DIRECTIONS5](DIRECTIONS5.md).

In fact for every $A$, $n$ and $0\ne z\in\mathbb Z^2$ we have
$$
 H(z)|r_A g_n z|\,|u_n z|_5\gg_\eta 1.
\tag{7}
$$
For nonvertical vectors this follows from (2), (4) and the uniform bound for $g_n$. If $U_nz=(0,5^n b)$, the product with $\|g_nz\|$ in place of $H(z)$ is $5^n b^2 |b|_5\ge1$. Since $g_n$ and its inverse are bounded, the norms of $r_Ag_n$ are bounded above and away from zero.

Normalize each real row and apply the finite charts in [ZOOM §Uniformity](substitutions/ZOOM.md#uniformity-after-rescaling) to (7). More explicitly, choose an index $i$ where the normalized real row has entry of magnitude 1. Use $w=e_i$ when $(u_n)_i$ is a unit, and otherwise $w=e_i\pm e_j$ with $j\ne i$ and signs aligning real entries. In either case $u_n w$ is a unit and the real value on $w$ has magnitude in $[1,2]$. Take $v=\pm e_j$ to make the negative ratio of the real values on $v,w$ belong to $[0,1]$. Testing $av+bw$ for $a\ge1,b\ge0$ gives the uniform lower bound of [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 4.2, (4.4)](https://arxiv.org/pdf/1405.5545#page=9). Their set of pairs has upper box dimension zero. Projecting to the real coordinate and undoing the finitely many charts gives the same conclusion for the projective real rows.

Three distinct real points determine a projectivity. On this compact set the inverse on image triples is Lipschitz up to the sign of the matrix. For example, if two matrices give triples within $\epsilon$, their quotient moves all three original points by $O_\eta(\epsilon)$. Evaluating the quadratic $r\mapsto\det(r,rQ)$ for this quotient $Q$ at the three rows shows its off-diagonal entries and diagonal difference are $O_\eta(\epsilon)$. The determinant then gives $Q=\pm I+O_\eta(\epsilon)$. Finite products of upper box dimension zero sets have the same property. This proves the assertion.

The same argument gives a useful **two-extension variant**. In a recurrent digit system with two distinct right tails at the same past, use $(1,0)$ as the third real row on the set of subsequential limits as $n\to\infty$. For fixed $z\ne0$ the vertical exception is impossible for large $n$ by the $5^{n/2}$ lower bound for the normalized vertical length and boundedness of $g_n$. Inequality (1) on $U_nz$ therefore gives (7) with $(1,0)$ in place of $r_A$ eventually for each fixed $z$. Pass to a joint limit of $(g_n,u_n)$, retaining primitivity. The set of **limiting** frames has upper box dimension zero. This argument alone need not give a bound for the entire countable sequence before taking limits.

## 5. Two substitution tests on the actual transitions

Code letters $a,b$ by any two nonempty finite blocks of the integral transitions $V$. Either of the following conditions implies $L=0$.

1. Arbitrarily long prefixes of the word generated by $a\mapsto a^{e_i} b$, $b\mapsto a$ with any positive integers $e_i$ occur as factors in the transition word, after coding.
2. The same holds for $a\mapsto(ab)^{r_i}$, $b\mapsto(ba)^{r_i}$ with any positive integers $r_i$.

Use the convention that earlier substitutions are applied on the outside. The conclusion still holds for arbitrarily long common factors. For bounded directives each fixed prefix occurs in every sufficiently long factor, since every image at two successive levels contains both letters. This latter observation also works for a fixed unbounded directive, as each needed two-level image still has finite length. If the directive is unbounded, the resulting coded word contains arbitrarily large powers, so §3 applies. From now on the directives belong to a finite list.

The argument below uses the legal prefixes from [the substitution return lemma](substitutions/RETURNS.md). It is included to explain why it works with the **real** group and these determinant-5 steps. No coding of our computed transition word by either family has been proved.

### Compactness, returns and a rate test

Normalize each step by $\sqrt{5}$, so the products lie in $\mathrm{SL}_2(\mathbb R)$. Every finite factor product in the coded word belongs to
$$
 \overline{\{g_i\}}^{-1}\,\overline{\{g_i\}},
$$
a compact set of upper box dimension zero by §4 and smoothness on this compact domain. All nonempty factor products are nonscalar by §2. Write $X_j,Y_j$ for the products of the two level-$j$ tiles. Let $s_j$ denote the infinite word on letters obtained by starting the directive at level $j$.

In case 1 all prefixes of $s_j$ are legal. In case 2 use the prefixes just before an $a$. Include the empty prefix. Legal gaps are bounded. A word beginning in a legal letter at a sufficiently deep level expands to any fixed initial stretch of $s_j$, uniformly in $j$. In case 1 both images start with $a$ and minimum lengths grow at least every two levels. In case 2 the image of $a$ is the required prefix and lengths at least double. In both cases a bounded list of legal prefixes generates the two letters as group elements, uniformly in $j$. For case 1 take consecutive prefixes at each letter. For case 2 use the prefixes just before the first and last $a$ in $aa$ and in $aba$. These patterns occur at bounded positions by the junctions obtained by successively expanding $ba$ and $aa$, as in [LIMITS §2](substitutions/LIMITS.md#2-word-and-return-properties).

Take the closures $S_j$ of legal prefix products in the level-$j$ tiles. They decrease. Their intersection $R$ is a compact group. Indeed one can approximate a second factor by a legal prefix at level $j$ and then a first factor by a prefix at a much deeper level. The next letter there expands to a word starting with the chosen second prefix and its following letter, giving closure under products. Compactness of the powers gives inverses. The group $R$ is finite cyclic. To see this, a compact subgroup of $\mathrm{SL}_2(\mathbb R)$ preserves an inner product by averaging, and hence is conjugate into the rotation group. An infinite closed subgroup there is the full circle, impossible by the box bound.

Make this fixed conjugation so $R$ is orthogonal. Set
$$
 e_j=\max(\operatorname{dist}(X_j,R),\operatorname{dist}(Y_j,R)).
$$
These numbers tend to zero since the bounded generators above are quotients and products of elements of $S_j$ and $\sup_{B\in S_j}\operatorname{dist}(B,R)\to0$. They are positive since a coding using only a finite group has a scalar product on some nonempty factor, by equal prefix products. For large $j$ round the two tile matrices to their unique nearest elements of $R$. The rounded letters generate $R$. Indeed as one advances through consecutive legal prefixes, there are a bounded number of intervening tiles. The nearest element of the next prefix must be the preceding nearest element times the rounded intervening product, by uniform closeness and finiteness. Every element of $R\subset S_j$ must be reached by rounding some prefix. Also the rounded letters evolve by the same substitution recursion, since its lengths are bounded.

**Rate test.** The inequality $e_{j+1}\ge c e_j$ for all large $j$ and some fixed $c>0$ is impossible.

In fact some legal prefix $W_j$ of bounded length has distance at least $c' e_j$ from $R$ and at most $C'e_j$. This follows from the bounded group expressions for the two letters and local Lipschitz bounds. Select a subsequence $j_i$ with gaps large enough to concatenate these prefixes from higher to lower levels. At each step take the first later index after the required gap where $e_j\le\delta e_{j_i}$, for a fixed sufficiently small $\delta>0$. The putative lower ratio bound gives $e_{j_{i+1}}\ge c'' e_{j_i}$ as well, by minimality or the fixed gap.

Choose each of $W_{j_h},\ldots,W_{j_1}$ or the empty prefix independently and concatenate down the levels. Each resulting word is a genuine prefix by the legal following letter. For two choices, cancel their common right suffix, which costs at most a bounded factor in norm since the suffix is a factor. At the first differing level $j_i$ the higher-level products are within $O(\delta e_{j_i})$ of $R$ by summing the geometric errors, using that $R$ is orthogonal. Thus one truncated product is within $O(\delta e_{j_i})$ of $R$ and the other is at distance at least $(c'-O(\delta))e_{j_i}$. This separates $2^h$ prefixes by $\gg e_{j_h}\gg (c'')^h$ up to fixed constants, contradicting zero upper box dimension. This argument uses distances to the whole group, so the two alternatives need not round to the same rotation.

### Applying the rate test

For case 1 the recursion is $(X,Y)\mapsto(X^eY,X)$ and its inverse on pairs is $(U,V)\mapsto(V,V^{-e}U)$. It is uniformly Lipschitz near the finite set of rounded pairs and preserves it. This contradicts the rate test.

For case 2 the recursion is $(X,Y)\mapsto((XY)^r,(YX)^r)$. The matrices have equal traces after one step. Because $R$ commutes, the rounded pair is eventually $(B,B)$ with $B$ generating $R$, and $B^{2r}$ still generates it. If $R$ is nontrivial, its order must be odd. In particular $B$ and $B^{2r}$ are nonscalar.

In this last situation the recursion has a uniform lower linear bound on the equal-trace locus. Here are the details. If it failed, take a subsequence fixing $B,r$ where the output error divided by the input error tends to zero. Write $X=(I+e_j U_j)B$, $Y=(I+e_j V_j')B$ and pass to limits $U,V$. They have trace zero by determinant one, at least one is nonzero, and $\operatorname{tr}((U-V)B)=0$. Put $T=\operatorname{Ad}_B$. The sum and difference of the two normalized first variations, after removing $B^{2r}$ on the right, are
$$
 \sum_{i=0}^{2r-1}T^i(U+V),\qquad
 \sum_{i=0}^{2r-1}(-T)^i(U-V).
$$
Both must vanish. On the rotation generator $T$ is identity. On the plane of traceless symmetric matrices it rotates by twice the angle of $B$, so $T^{2r}$ has no eigenvalue 1 there. Both geometric sums are invertible on that plane, and the first is invertible on the generator. The rotation component of $U-V$ vanishes by the trace condition, since the sine of the angle of $B$ is nonzero. Hence $U=V=0$, a contradiction.

Finally if $R$ is trivial, $X_j,Y_j\to I$. Consecutive output matrices are conjugate by $X_{j-1}$ in the sense $Y_j=X_{j-1}^{-1}X_jX_{j-1}$. Thus $\|Y_j-X_j\|=o(e_j)$. The expansion $(X_jY_j)^{r_j}=I+2r_j(X_j-I)+o(e_j)$ contradicts the rate test as well. This proves both criteria.

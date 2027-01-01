# A palindromic prefix excludes a unipotent limit

This research draft treats arbitrary initial projective rows. It extends [the three-row criterion and derivative argument](../DIRECTIONS5.md#3-an-exclusion-that-tolerates-singular-letter-count-matrices) in a direction where a single row suffices. It does not assert that the real continued fraction of the Lai–Sprang lift has such a language.

## 1. Statement

Let $\sigma$ be a primitive binary substitution with a nonperiodic fixed point $s$. Suppose its incidence matrix has rank one and nonzero eigenvalue $\lambda$. Suppose also that there is a finite word $P$, possibly empty, with
$$
 \sigma(i)P=P\,\operatorname{rev}\sigma(i)\qquad(i=a,b).
\tag{1}
$$
Here $\operatorname{rev}$ reverses order in the **binary alphabet**. In particular this includes both images palindromic, and also the class P condition $\sigma(i)=P P_i$ with $P,P_a,P_b$ palindromes. The common palindrome can have odd length.

At $p=5$ assume $6\mid\lambda$ and $5\nmid\lambda$. Replace $a,b$ by any noncommuting nonempty blocks of positive digits. Then the conclusion (1) of [LIMITS.md](LIMITS.md) holds for all initial rows over all words in the shift closure. Thus every bounded-digit irrational sharing arbitrarily long continued-fraction factors with this word has $d(K)=0$. The same proof works at $p=7,17$ under $6\mid\lambda$ and $p\nmid\lambda$, and more generally if
$$
 p\not\equiv\pm1\bmod5,\qquad p\nmid\lambda,\qquad
 q\mid\lambda\ \text{for every prime }q\mid6(p^2-1).
\tag{2}
$$
Only the group argument in §3 uses (2) and rank one. The unipotent exclusion in §2 holds at every prime.

## 2. The midpoint of a genuine prefix

Write $M(V)$ for the product of the digit matrices of a binary word $V$ after the fixed coding, in reading order. In particular let $X=M(a)$ and $Y=M(b)$. Put
$$
 K_0=XY-YX .
$$
This integral matrix is traceless and invertible. Indeed $X$ has distinct irrational quadratic eigenlines, as any positive nonempty digit transfer does. In an eigenbasis of $X$ singularity of $K_0$ would mean that $Y$ shares an eigenline, and by rationality also its distinct conjugate. This would give $XY=YX$, impossible by the injectivity of digit products and the noncommuting hypothesis. Injectivity follows by recovering the first digit from the image of $(1,\infty)$ and cancelling successively.

Cayley–Hamilton gives $XK_0+K_0X=(\operatorname{tr}X)K_0$ and the same identity for $Y$. Hence for every binary word $V$,
$$
 K_0^{-1}M(V)K_0=\operatorname{adj}\big(M(\operatorname{rev}V)\big).
\tag{3}
$$
The adjugate reverses the order of multiplication. This works for either sign of each digit-block determinant.

First $P$ in (1) is palindromic. Reversing (1) shows that $\operatorname{rev}P$ is another solution. Each solution is an initial segment of $\sigma(a)^\infty$ by iterating the equality, and these two have equal length. For $n\ge1$ put
$$
 P_n=\sigma^{n-1}(P)\cdots \sigma(P)P .
$$
Then $P_n$ is a palindrome and
$$
 \sigma^n(i)P_n=P_n\operatorname{rev}\sigma^n(i).
\tag{4}
$$
In fact $\sigma(V)P=P\operatorname{rev}\sigma(\operatorname{rev}V)$ for every finite word $V$, giving both assertions by induction from $P_{n+1}=\sigma(P_n)P$. Also $P_n$ is an actual prefix of $s$. Apply (4) to the successive letters of an arbitrarily long prefix of $s=\sigma^n(s)$.

Put $X_n=M(\sigma^n(a))$, $Y_n=M(\sigma^n(b))$. By (3) and (4) the matrix $L_n=M(P_n)K_0$ satisfies
$$
 L_n^{-1} X_n L_n=\operatorname{adj}X_n,\qquad
 L_n^{-1} Y_n L_n=\operatorname{adj}Y_n.
\tag{5}
$$
Indeed $K_0 M(P_n)^{-1}$ has this property and is proportional to $L_n$ by palindromicity. Write $P_n=D_n c_n\operatorname{rev}D_n$ with $c_n$ empty or a single letter. Then (3) gives the projective identity
$$
 [L_n]=[M(D_n) M(c_n) K_0 M(D_n)^{-1}].
\tag{6}
$$
There are only **three** possible middle matrices $M(c_n)K_0$. They are integral, invertible and traceless by (3) or the preceding anticommutation identities. In particular all are nonscalar.

Suppose a row $u$ satisfies the uniform positive lower bound of [ZOOM.md](ZOOM.md) over the coded fixed point. **No subsequential limit of either generator can be a nontrivial projective unipotent fixing $u$.** Otherwise pass to a further subsequence with $c_n=c$ fixed and $M(D_n)\to D$ in $\mathrm{GL}_2(\mathbb Z_p)$. By (5) and (6), $L=D M(c)K_0D^{-1}$ conjugates the limiting matrix to its adjugate. A nontrivial projective unipotent has a unique fixed line, the same as that of its inverse. Thus $uL=u$ projectively. Now $uD$ is an eigenline of the fixed nonscalar integral matrix $M(c)K_0$. It is rational or quadratic over $\mathbb Q$.

The contradiction uses the **word** as well as the row. The $D_n$ are genuine prefixes, so $uM(D_n)$ track the corresponding digit tails. Take a limit of these tails along a further subsequence. Uniform recurrence and nonperiodicity imply every word in this orbit closure is non-eventually-periodic. The limiting row $uD$ tracks that limiting word by closedness of the lower bounds at every fixed prefix. Apply [ZOOM (2)](ZOOM.md#the-real-coordinate) and [the elementary one-sided exclusion](../../QUADRATIC-ROWS.md#a-one-sided-word-and-an-elementary-periodicity-check), using $T=M(c)K_0$ itself in [the endpoint test](../../QUADRATIC-ROWS.md#the-endpoint-test). This works also if $T$ has no real eigenlines. A positive-word hypothesis on $T$ is unnecessary. Alternatively [Bugeaud–de Mathan, Theorem 1.1](https://arxiv.org/pdf/2507.16503#page=3) gives the quadratic exclusion. A quadratic row in isolation would not justify this step.

## 3. The limiting group under (2)

Assume an admissible row. As in [LIMITS.md, §2](LIMITS.md#2-word-and-return-properties) uniform recurrence lets us work on the coded fixed point. Let $R$ denote the **projective** image of the limiting group from [the return lemma](RETURNS.md) and [the binary passage](JACOBIAN.md#2-passing-between-binary-letters-and-returns). Every limiting pair of generators lies in $R$ and generates it topologically, as does its image after any fixed number of further substitutions. The orbit $E=uR$ is finite. Writing $M$ here for the incidence matrix, $M^2=\lambda M$. Therefore $R$ has no continuous quotient of order $q$ for any prime $q\mid\lambda$. In such a quotient, two successive substitutions would send both generators to zero.

If $R$ is finite, it must be trivial. A finite cyclic group of projectivities has prime divisors among those of $p(p^2-1)$ by reduction and its pro-$p$ kernel. For $p\ge5$ an element of order $p$ is impossible, since its eigenvalue ratio would have degree $p-1>2$ by Eisenstein on the translated cyclotomic polynomial. Thus all cyclic possibilities are excluded by (2). The elementary finite-group count in [CYCLIC.md, §3](CYCLIC.md#3-finite-noncyclic-possibilities) leaves only noncyclic groups having a quotient of order two or three, or a group containing an order-five element. The latter is impossible since $p\not\equiv\pm1\bmod5$, using the same reduction and degree arguments at 5.

A trivial projective limit group would give convergence of both generators to identity. Here we use the extra hypothesis $p\nmid\lambda$. The [rank-one calculation near identity](../DIRECTIONS5.md#why-approach-to-the-identity-cannot-be-too-fast) applies over every $\mathbb Q_p$. In local projective coordinates the substitution map $F$ has derivative $A=M\otimes I_3$. For an integral generator $(v_1,v_2)$ of the kernel of $M$, the whole graph $(B^{v_1},B^{v_2})$ maps exactly to identity and is tangent to the kernel of $A$. As in that calculation, it is locally a graph $K(z)$ over $\ker A$ along $\operatorname{im}A$. Write the actual input as $x_n=K(z_n)+w_n$, $w_n\in\operatorname{im}A$. Subtracting $F(K(z_n))=0$ gives
$$
 x_{n+1}=A w_n+o(\|w_n\|_p).
$$
More explicitly the remainder has norm $O((\|K(z_n)\|_p+\|w_n\|_p)\|w_n\|_p)$. The actual outputs are nonzero since positive digit transfers are nonscalar. Since $Aw_n=\lambda w_n$ and $|\lambda|_p=1$, the output $x_{n+1}$ differs from a vector in $\operatorname{im}A$ by $o(\|x_{n+1}\|_p)$. Thus $x_{n+2}=\lambda x_{n+1}+o(\|x_{n+1}\|_p)$ and the norm is eventually constant, a contradiction.

If $R$ is infinite, $E$ has at most two elements since a projectivity fixing three distinct points is trivial. A two-element orbit would give a quotient of order two, so $E=\{u\}$. By [the single-line derivative lemma](../DIRECTIONS5.md#4-a-test-for-a-single-direction-when-the-incidence-matrix-has-rank-one) the two derivative multipliers at $u$ of any limiting pair are torsion in $\mathbb Z_p^\times$. Hence the derivative image of $R$ is finite. Its possible prime divisors divide $p-1$ or are 2, by torsion-freeness of principal units at odd primes and of $1+4\mathbb Z_2$ at 2. The quotient exclusion makes it trivial. Every nonidentity element then fixes $u$ with derivative 1, so is projectively unipotent. A limiting pair must contain a nonidentity element since it generates $R$. This contradicts §2.

**Limitation.** For a single row and $p\mid\lambda$, the same calculation near identity gives identity depths rising by $v_p(\lambda)$ per step. The line displacements could still be much smaller than the distance to identity when the projective deviations approach a semisimple direction fixing that line. The midpoint argument directly eliminates a nontrivial unipotent, which has a unique fixed line. A semisimple direction can have two distinct eigenlines exchanged by the involution. The proof therefore leaves this one-row case open. With three distinct rows the [identity-depth obstruction](../DIRECTIONS5.md#3-an-exclusion-that-tolerates-singular-letter-count-matrices) does apply.

## 4. Conjugacy and binary return words

If two primitive substitutions $\tau,\sigma$ satisfy $\tau(i)Z=Z\sigma(i)$ for a common word $Z$, their languages coincide. Indeed $\tau^n(i)$ and $\sigma^n(i)$ are cyclic rotations by iteration. For a fixed factor of one language, sufficiently high images contain many disjoint occurrences by primitivity, so at least one survives the rotation cut. Interchanging the substitutions gives the other inclusion. The argument persists after a fixed coding. In particular (1) may be imposed after simultaneous conjugacy, or on a positive power with a fixed point, whenever the other hypotheses hold there.

One may instead apply the statement to a primitive binary substitution on an alphabet of **return words**. If a marker has exactly two returns, the tail starting at the marker is a coding of the derived word by those two blocks. An initial admissible row shifts to one for that tail. The same reasoning works for a uniformly recurrent language by passing to the required word in its orbit closure. The rank, divisibility and reversal conditions are to be checked for the derived substitution itself.

For example take $a\mapsto aabbaa,\ b\mapsto abaaba$, two palindromes with counts $(4,2)$ and $\lambda=6$. The word is not periodic. Any period must be divisible by three by the letter frequencies, yet the least period would be coprime to 6 by reading the distinct length-six images. Encoding $a=01,b=02$ gives the fixed point of the primitive ternary substitution
$$
 0\mapsto01,\qquad 1\mapsto0102020101,\qquad 2\mapsto0201010201 .
$$
The two returns to 0 are $01,02$. These are letters at this stage. They can subsequently be coded by positive continued-fraction digits, for instance $0,1,2\mapsto1,2,3$.

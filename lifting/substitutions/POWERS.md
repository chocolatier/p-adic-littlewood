# Arbitrary repeated blocks and the complexity gap

**Research draft.** The word being repeated may vary with the instance. The first statement needs only integer arithmetic. The second concerns limiting rows, and the third uses the independent top-level [complexity-gap argument](../../COMPLEXITY-GAP.md). The quantitative statement below concerns the homogeneous problem. It is distinct from both the inhomogeneous version for a fixed repeated word in [Bugeaud–Drmota–de Mathan, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82088#page=3) and the question of [frequencies at fixed exponents](../../REPETITIONS.md). No assertion of priority is intended.

For an irrational $x$ and prime $p$ let
$$
 S_p(Q,x)=Q|Q|_p\|Qx\|,\qquad
 L_p(x)=\liminf_{Q\to\infty}S_p(Q,x),\qquad
 C_p(x)=\inf_{a\ge0}\liminf_{m\to\infty}m\|mp^a x\|.
$$
Write $k\ge1$, $N=p^k$, $h=\lfloor k/2\rfloor$ and
$$
 E_p=\begin{cases}
 6&p=2,\\
 p&p\equiv1\bmod4,\\
 p+1&p\equiv3\bmod4 .
 \end{cases}
$$
For a particular word $W$, one may replace $E_p$ everywhere by the projective order $e$ of its transfer modulo $p$ at odd primes, modulo 4 at 2.

**Finite witness.** If a nonempty positive digit word $W$ occurs $E_p(N+\lceil h/2\rceil)$ times consecutively anywhere after the integer part of the continued fraction of $x$, there is an integer $Q\ge1$ with
$$
 S_p(Q,x)\le 2p^{-\lceil k/2\rceil}.
\tag{1}
$$
No bound on the digits, period length or starting position is needed. In particular, arbitrarily high powers of possibly changing words imply $L_p(x)=0$. Different nonzero $Q$ are forced as the bounds tend to zero because $x$ is irrational.

**Limiting version.** If a power $W^{E_p(N-1)}$ occurs in a limit word of $x$, then
$$
 C_p(x)\le 2p^{-\lceil k/2\rceil}.
\tag{2}
$$
In (2) the word has to occur arbitrarily far out for each fixed test. This quantifier matters when the word varies. On a single admissible non-eventually-periodic word satisfying [the projective lower bound (1)](ZOOM.md) with constant $c$, no $W^{E_p(N-1)}$ occurs whenever $p^{-\lceil k/2\rceil}<c$. The coarser bounds $2p^2(p^2-1)N$ and $p^2(p^2-1)N$ for the two repetition counts also follow.

## 1. Motion and the two height cases

Use row coordinates, $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ for digits and $H(z)=\max(|s|,|t|)$ for integer columns $z=(s,t)^{\mathsf T}$. Let $P=P(W)$ be the product in reading order and $A=P^e$ for the actual projective order $e$ above. Thus $A$ agrees with a unit scalar modulo $p$ at odd primes and modulo 4 at 2.

Indeed $e\le E_p$. At 2 the order after reduction modulo 2 is at most three, and a further square is identity modulo 4. At odd primes, a nondiagonalizable reduction has projective order $p$. A split semisimple matrix has eigenvalue ratio of order dividing $p-1$. In the nonsplit case the two eigenvalues are interchanged by Frobenius and their ratio has order dividing $p+1$. If the determinant is square modulo $p$, scale the matrix to determinant one in the residue field. Its nonsplit eigenvalues are then inverse, so the ratio is the square of an element of order dividing $p+1$, giving order at most $(p+1)/2$. This applies at every $p\equiv1\bmod4$ since $\det P=\pm1$, and at every odd prime for even-length $W$. Thus throughout the proof we can use $E_p=p$ for even-length $W$ at odd primes. A common multiple of the projective orders is unnecessary.

Let $u$ be any primitive $p$-adic row not fixed projectively by $A$, and set
$$
 d=v_p\det(u,uA).
$$
For each positive integer $j$ we have
$$
 v_p\det(u,uA^j)=d+v_p(j).
\tag{3}
$$
For the binomial argument compare [the return lemma](RETURNS.md#2-the-limiting-group-and-a-finite-orbit), [the top-level return argument](../../RETURNS.md#the-boundary-and-its-possible-rows) and [Peronvuo, Lemma 3](https://hexagonmath.org/pdf/2612.10101v1#page=2). Here divide $A$ by a unit scalar to write it as $I+T$, with every entry of $T$ of valuation at least $b=1$ at odd primes and $b=2$ at 2. By Cayley–Hamilton the coefficient of $T$ in $T^i$ has valuation at least $b(i-1)$. For $i\ge2$ this is strictly greater than $v_p(i)$. Since $v_p\binom ji\ge v_p(j)-v_p(i)$, the term $jT$ strictly dominates the other contributions to that coefficient. Taking the determinant with the first row $u$ gives (3). The scalar division has no effect on valuations.

Thus in **any** interval of $N$ consecutive nonnegative exponents, the $uA^j$ realize all $p^k$ projective classes at depth $d+k$ in the depth-$d$ ball about $u$. Indeed these classes are distinct by (3) and the isometry property. In a unit chart a depth-$d$ ball contains exactly $p^k$ such classes.

Pigeonhole the pairs in the integer square $[0,\lfloor p^{(d+h)/2}\rfloor]^2$ modulo $p^{d+h}$ under $u$. There are strictly more pairs than residues, giving a nonzero difference $z$ with
$$
 H(z)\le p^{(d+h)/2},\qquad uz\equiv0\bmod p^{d+h}.
$$
Write $z=p^a z_0$ with $z_0$ primitive at $p$. Now $H(z_0)^2\le p^{d+h-2a}$.

* If $a\le h$, the projective row orthogonal to $z_0$ is in the depth-$d$ ball. Choose $j$ hitting it at depth $d+k$. This gives $H(z_0)^2|uA^jz_0|_p\le p^{h-2a-k}\le p^{-\lceil k/2\rceil}$.
* If $a>h$, we only know $v_p(uz_0)\ge d+h-a$, below the depth $d$ of the ball. Every $uA^j$ agrees with $u$ projectively to depth $d$, so $v_p(uA^jz_0)\ge d+h-a$ for **every** $j$. Hence
$$
 H(z_0)^2|uA^jz_0|_p\le p^{d+h-2a-(d+h-a)}=p^{-a}\le p^{-\lceil k/2\rceil}.
$$

This balances the possible loss from removing a common factor against the gain from moving around a ball. It is closely related to the porosity argument of [Peronvuo, Lemma 2](https://hexagonmath.org/pdf/2612.10101v1#page=2).

There is no a priori upper bound on $d$ in terms of $k$. For example choose $m$ a common multiple of the orders of $H(1)$ and $H(2)$ modulo $p^B$ and take $W=1^m2^m$. This word is primitive since it has just two cyclic changes of letter, and $A\equiv I\bmod p^B$ gives $d\ge B$. The first case above uses the actual starting depth, however large it is.

## 2. A finite denominator row

Let $u=(q_n,q_{n-1})$ be the ordinary row of consecutive convergent denominators at the cut before the power. Use $(1,0)$ at $n=0$. It is rational and primitive. It is not fixed by $A$, since a nonempty positive digit product has two irrational quadratic eigenlines and so do its positive powers. To see this, its expanding eigenvalue has modulus greater than one and the product has determinant $\pm1$. A rational eigenline would give an integer unit as eigenvalue and both eigenvalues would have modulus one.

The exact rational kernel at another finite cut must be excluded. Put $M=\max_{i,l}|A_{il}|=A_{11}$. Its positive off-diagonal entries are divisible by $p$ at odd primes, or 4 at 2. Thus $M\ge p$ and $M>2$. Let $b_0$ be the least positive integer with $M^{2b_0-1}>2p^h$. We have $b_0\le1+\lceil h/2\rceil$. Take $b_0\le j<b_0+N$ in §1, so the last cut uses at most $e(N+\lceil h/2\rceil)$ copies. We have
$$
 p^d\le|\det(u,uA)|\le 2 q_n^2 M,\qquad
 q_{n+je|W|}\ge q_n M^j .
$$
For the determinant bound, each term in the difference of the two nonnegative products is at most $2q_n^2 M$. By the choice of $b_0$,
$$
 H(z_0)\le p^{(d+h)/2}<q_n M^j\le q_{n+je|W|}.
$$
The denominator row $uA^j$ has coprime integer entries, so any nonzero integral vector in its kernel would have height at least its first entry. Thus $Q=|uA^jz_0|>0$.

Use the same coefficients $z_0=(s,t)^{\mathsf T}$ on the corresponding convergent numerators, with the matching sign. The [exact continued-fraction cut identity](../../PROJECTIVE.md#1-an-exact-minimum-for-each-fixed-exponent) gives
$$
 S_p(Q,x)\le \frac{|s+t\rho|\,|s-t\theta|}{\theta+\rho}\,|uA^jz_0|_p
 \le 2 H(z_0)^2 |uA^j z_0|_p .
$$
Here $\theta>1$, $0\le \rho\le1$. For $st\ge0$ use $|s-t\theta|\le H(z_0)\theta$, and for $st<0$ use $|s+t\rho|\le H(z_0)$. Section 1 proves (1). The argument uses the cut identity at the **actual** cut and avoids putting a rational row into a limit set.

The algebraic identities used here are also formalized as `cut_identity` and `cutProduct_le` in [PadicLittlewood/Tail.lean](../../PadicLittlewood/Tail.lean). This does not formalize the new pigeonhole and orbit argument.

The [integer implementation](power_witness.py) uses the actual $e$ and $b_0$. For prefix $(1,3)$ after the integer part and $W=(2,1)$ at $p=5$, $k=2$, it finds $e=3$, $d=1$, $b_0=1$, $z_0=(1,-4)^{\mathsf T}$ and $j=25$. Thus 75 copies suffice for (1) in this example. The universal counts use $E_5=5$.

## 3. Limit words and the complexity gap

For an admissible non-eventually-periodic digit word, no initial or shifted row is rational or quadratic by [ZOOM.md](ZOOM.md). Thus (3) applies at the start of every power, and §1 with $0\le j<N$ proves the claim about $c$.

For the limiting statement assume $C_p(x)>0$, since otherwise (2) holds. The digits are bounded. By the [projective comparison](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone) all limiting rows satisfy $H(z)^2|uz|_p\ge C_p(x)/2$. No such row can be rational or quadratic by the [elementary endpoint and mismatch argument](../../QUADRATIC-ROWS.md#genuine-cut-limits). For this particular power test it suffices to exclude a row fixed by the positive word matrix, as in [RESIDUE-GROWTH §3](../../coordination/A/RESIDUE-GROWTH.md#3-why-uniform-bounded-powers-hold-under-positive-dk).

Now all $uA^j$ inside a limiting power remain in the limiting row set $K$. Apply §1 to get (2).

**Complexity consequence.** Let $P_x(n)$ count the distinct length-$n$ blocks of partial quotients after the integer part. If $C_p(x)>0$, choose any $k\ge1$ with $2p^{-\lceil k/2\rceil}<C_p(x)$, and set $B=E_p(p^k-1)$. Every minimal subsystem of the two-sided limits is $B$-power-free by (2). The parallel [COMPLEXITY-GAP.md, §5](../../COMPLEXITY-GAP.md#5-why-a-survivor-would-supply-a-power-free-minimal-language) also deduces a uniform power bound for minimal subsystems using porosity. Its [§§1–4](../../COMPLEXITY-GAP.md) give
$$
 \limsup_{n\to\infty}\frac{P_x(n)}n\ge 1+\frac1B,\qquad
 \liminf_{n\to\infty}\frac{P_x(n)}n>1 .
$$
The power-free hypothesis needed there is automatic at the level of the minimal subsystem. In particular $\liminf P_x(n)/n=1$ implies $C_p(x)=0$. A counterexample to the ordinary conjecture would have $C_p(x)\ge L_p(x)>0$ and already (1) would force a single finite bound on the exponents of all its powers, even those occurring only transiently.

There is a convenient explicit form of the limsup bound. Choose the least $r\ge1$ with $2p^{-r}<C_p(x)$ and set $k=2r-1$. Since $C_p(x)\le1$ by the ordinary convergents, $p^{r-1}\le 2/C_p(x)$ also holds when $r=1$. Thus $B=E_p(p^{2r-1}-1)<4pE_p/C_p(x)^2$, giving
$$
 \limsup_{n\to\infty}\frac{P_x(n)}n>1+\frac{C_p(x)^2}{4pE_p}
 \qquad (C_p(x)>0).
$$
At 5 the added term is $C_5(x)^2/100$.

For context, [Badziahin, Theorem 2](https://arxiv.org/pdf/1406.3594#page=5) excludes bounded $P(n)-n$ along a subsequence in a nonperiodic limit word. Here the complexity-gap deduction uses the separate combinatorial proof in this workspace.

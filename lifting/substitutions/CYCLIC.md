# Binary substitutions with cyclically conjugate complements

This extends the calculation in [LIMITS.md](LIMITS.md) beyond repetitions of $ab$. It is a research draft. In a few cases there is a remaining obstruction to this method, recorded explicitly below. The related case of a complement obtained by rotating the reversal is covered in [REVERSE.md](REVERSE.md).

Let $W$ be a nonempty binary word, and let $\bar W$ interchange $a$ and $b$. Assume $\bar W$ is a cyclic rotation of $W$. Consider
$$
 \sigma(a)=W,\qquad \sigma(b)=\bar W .
$$
Use the fixed point starting in $a$ if $W$ starts with $a$. Otherwise first replace $W$ by $\bar W$, since the squares of the two substitutions agree by commutation with complementation, and the trace maps are identical. The images are balanced, with equal numbers of both letters. Write
$$
 W=(U\bar U)^m,\qquad l=|U|,\qquad L=|W|=2lm .
$$
Such a decomposition always exists. In the cyclic group of positions of the primitive root of $W$, a shift interchanging the letters has order two. It shifts by half the root length. Any displayed decomposition may be used.

Replace the two letters by fixed noncommuting nonempty positive digit blocks. The fixed point before coding is aperiodic. Indeed a periodic word of least period $q$ fixed by a length-$L$ substitution with distinct images has $\gcd(q,L)=1$, since reading the distinct tiles would otherwise give a smaller period. In our case the balance of the two letters forces $q$ even. An ultimately periodic uniformly recurrent word is periodic. Uniform recurrence follows from primitivity, and noncommuting block coding preserves non-eventual-periodicity as in [LIMITS.md, §2](LIMITS.md#2-word-and-return-properties).

## Statement

The conclusion (1) of [LIMITS.md](LIMITS.md) holds under **any** of the following conditions, including for all initial projective rows, all words in the orbit closure, and therefore for $d(K)$ of an irrational whose continued fraction has arbitrarily long common factors.

* $l$ is odd, at every prime.
* $p=2$, for every such word.
* $p=3$ if both coding blocks have odd length, including every one-digit coding.
* $p=3,5$ or $p\equiv2,3\pmod 5$, and either $3\mid L$ or $4\nmid l$.
* The exact finite test in §5 has no cycle containing a singular step, after any applicable prime and group exclusions.

For example, the first case covers every $L\equiv2\pmod4$. The fourth includes every length divisible by six at $p=5$. When only a prime-independent test is wanted, [cycles.py](cycles.py) tests fourteen trace pairs over $\mathbb Z[(1+\sqrt5)/2]$. Among the 8,191 half-words $U$ starting in $a$ of lengths 1 through 13 with $W=U\bar U$, the test [passes 8,117](cycles.txt). The other 74 are **inconclusive**. A singularity of this test supplies no admissible trajectory.

The [density theorem and coding test](DENSITY.md) give two further consequences. For *every* such $W$ and prime, the conclusion holds for a density-one set of pairs of coding blocks of any prescribed lengths as the digit alphabet grows. At 5 all 8,191 examples just listed pass for **every pair of distinct one-digit codings from 1 through 4**.

## 1. The fixed direction

Suppose an admissible trajectory exists. Let $X_n,Y_n$ be the transfers of the two coded level-$n$ blocks. Use the derived return alphabet of [RETURNS.md](RETURNS.md) and the binary passage in [JACOBIAN.md, §2](JACOBIAN.md#2-passing-between-binary-letters-and-returns). Every limiting pair generates the same compact group $R$ topologically. Its finite orbit $E$ of the initial line contains neither a rational nor a quadratic line. The depth $\epsilon_n$ on the original generators satisfies
$$
 \epsilon_n/n\longrightarrow+\infty .
\tag{1}
$$
Indeed the return depths do by the stationary plateau bound, and $\delta_n\le\epsilon_{n+b}$ for some fixed $b$. There is no prescribed rate of recurrence of the original real number in this argument.

After two levels the matrices have determinant one and equal trace by the cyclic rotation hypothesis. At one level put $t=\operatorname{tr}X=\operatorname{tr}Y$, $v=\operatorname{tr}(XY)$, $Z=X+Y-tI$ and $J=X-Y$. Then
$$
 Z^2=(v-2)I,\quad ZJ=-JZ,\quad Z X Z^{-1}=Y.
$$
At genuine finite levels $v>2$. For any binary word $D$ write its matrix in the form
$$
 D(X,Y)=aI+bX+cY+dXY,\qquad a,b,c,d\in\mathbb Z[t,v].
$$
This follows from Cayley–Hamilton and $YX=t(X+Y)+(v-t^2)I-XY$. Put
$$
 T_D=2a+t(b+c)+vd,\qquad B_D=b+c+td .
$$
Then $D$ and $\bar D$ have common trace $T_D$ and their sum minus $T_DI$ equals $B_D Z$. For the full word the recursion is
$$
 t'=T_W(t,v),\qquad v'=2+(v-2)B_W(t,v)^2,\qquad Z'=B_W(t,v) Z.
\tag{2}
$$
Thus $Z_n=c_n Z_2$ with nonzero integral $c_n$ and nondecreasing valuations. If $v_p(c_n)\to\infty$, then at any limiting pair $Y=X^{-1}$, so the balanced words give $X'=Y'=I$. By compactness the entire pair sequence tends to $(I,I)$. At $(t,v)=(2,2)$ we have $B_W(2,2)=L$ by taking $X=Y$ to be the same nonscalar unipotent matrix. Therefore $v_p(c_n)=O(n)$. Using $u$ for the initial row, $\epsilon_n\le v_p\det(u,uZ_n)=O(n)$ since the permutations eventually are trivial and $Z_2$ has no eigenline at $u$. This contradicts (1).

Otherwise $v_p(c_n)$ stabilizes, $v-2$ stays away from zero $p$-adically, and $B_W$ is eventually a unit. Each limiting pair has $t\ne0$. Indeed when $t=0$, $X^2=Y^2=-I$. Any even word is then a signed power of $XY$ and the complement is the same signed power of $YX=(XY)^{-1}$. Their sum is scalar. This would force $Z'=0$. Since an element interchanging two points has trace zero, $|E|\le2$ would now force the two limiting matrices to fix $u$, again making $u$ an eigenline of $Z_2$. Hence $|E|\ge3$ and $R$ is finite by its action on $E$ and the determinant restriction.

Let $X_n^*,Y_n^*$ be the closest limiting pair for large $n$. They follow the same recurrence and are eventually periodic by finiteness and continuity. Agreement on the three lines gives
$$
 (X_n,Y_n)\equiv(X_n^*,Y_n^*)\pmod{p^{\epsilon_n-O(1)}} .
\tag{3}
$$
For this estimate see [the interpolation argument in LIMITS.md](LIMITS.md#4-two-alternatives). The finitely many limiting pairs have determinant one in both coordinates. Write $G$ for the projective image of $R$.

## 2. A cyclic limit group

Suppose $G$ is cyclic. Its generating pair of lifts commutes since each lift is a scalar times a power of one matrix. At each limiting pair write $X= X_n^*,Y=Y_n^*$. The two are simultaneously diagonalizable, of equal trace and determinant one. The possibility $Y=X^{-1}$ is excluded by $v\ne2$, so $Y=X$. The common projective order $q$ is greater than one, and $\gcd(q,L)=1$ since the next pair of $L$-th powers still generates $G$.

Telescope $W(X_n,Y_n)-\bar W(X_n,Y_n)$ one position at a time. This writes $J_{n+1}$ as a linear map of $J_n$ with coefficients continuous in the pair. At $(X,X)$ the linear map is
$$
 D\longmapsto\sum_{i=0}^{L-1} e_i X^i D X^{L-1-i},\qquad
 e_i=\begin{cases}1&W_{i+1}=a,\\-1&W_{i+1}=b.\end{cases}
$$
Each $J_n$ anticommutes with $Z_2$, so is off-diagonal in the eigenbasis of $X$ over a splitting field. On the off-diagonal plane the two multipliers are nonzero scalar multiples of $\sum e_i\lambda^i$ for the two eigenvalue ratios $\lambda$ of $X$. Each ratio has order $q$. The signed polynomial is nonzero at either one. Indeed $q$ is odd and reduction in the cyclotomic integers at a prime above 2 preserves this order. For any nontrivial $q$-th root reducing to 1, the sum of its first $q$ powers would reduce to the nonzero element $q\bmod2$, a contradiction. The signed sum therefore reduces to a nonzero geometric sum because $\gcd(q,L)=1$.

It follows that the minimum entry valuation of $J_n$ increases by at most a bounded amount per step for large $n$. The maps are close to one of finitely many maps injective on the fixed plane. The matrices $J_n$ do not vanish, since equality of the two transfers implies equality of the two digit blocks and a periodic output. The injectivity for positive words follows by acting on $(1,\infty)$ to recover the first digit, cancelling it, and iterating. Hence this valuation is $O(n)$, contradicting (1) and (3).

## 3. Finite noncyclic possibilities

Here is a short count avoiding a general classification theorem. A finite noncyclic $G\le\mathrm{PGL}_2(\mathbb Q_p)$ of order $N$ acts on the projective line over an algebraic closure. Each nonidentity element has two fixed points. The stabilizer of a point is cyclic, since in affine coordinates its multiplier is injective on a finite group in characteristic zero. On the finitely many orbits of points with nontrivial stabilizers let their orders be $d_1,\ldots,d_j$. Counting incidences gives
$$
 \sum_i(1-1/d_i)=2-2/N.
$$
Two orbits would force both stabilizers to have order $N$, making the group cyclic. Thus there are three, and ordering the $d_i$ gives
$$
 (2,2,n),\quad(2,3,3),\quad(2,3,4),\quad(2,3,5).
$$
Every element order divides one of the listed orders.

There is no quotient of order 2, since a pair of generators is sent by the substitution to the same element of such a quotient and the next pair to zero. This excludes $(2,2,n)$ by the two-point orbit. It also excludes $(2,3,4)$. In that case $N=24$ and there are three cyclic subgroups of order four from the six points with this stabilizer. The two fixed points of any such generator have the same stabilizer. The three squares are distinct involutions since each has exactly the two fixed points of its subgroup. The transitive action on the three subgroups cannot have cyclic image of order three, since a kernel of order eight could not contain those three involutions and the six elements of order four. So the image is the full symmetric group on three points, with a quotient of order two.

For $(2,3,3)$ the order is 12 and its faithful action on four points identifies the group with the alternating group on four letters. Indeed a projective transformation fixing three points is trivial, and an index-two subgroup of the symmetric group is its alternating subgroup by conjugacy of transpositions. The quotient by the Klein four group has order three. Necessarily $3\nmid L$ since on that quotient each substituted pair is equal and the next substitution multiplies both values by $L$.

For $(2,3,5)$ an element of order five must exist. The reduction kernels at depth 1 are pro-$p$, and $|\mathrm{PGL}_2(\mathbb F_p)|=p(p^2-1)$. At $p=5$ a primitive fifth root of unity as eigenvalue ratio would have degree four by Eisenstein on the translated cyclotomic polynomial, whereas the splitting field has degree at most two. So this case needs $p\equiv\pm1\pmod5$. At $p=2$ neither remaining case is possible. The finite determinant-one group $R$ has only scalar matrices in the kernel modulo 2. Their squares lie in the torsion-free group $I+4M_2(\mathbb Z_2)$ by the binomial formula, and a determinant-one involution is scalar. Hence $|G|\le|\mathrm{GL}_2(\mathbb F_2)|=6$.

At $p=3$ reduction embeds the finite projective group $G$ in $\mathrm{PGL}_2(\mathbb F_3)=S_4$, acting on four points. Indeed a nonscalar representative $I+3^h B$ with $h\ge1$ and $B$ nonscalar modulo 3 has infinite projective order by the binomial formula. Cubing increases its depth by exactly one, whereas prime-to-three powers preserve it. The square-determinant subgroup of $S_4$ has index two and is $A_4$. When both coding blocks have odd lengths, their determinants are $-1$, so their initial projective images are odd permutations. In $S_4/V_4=S_3$ they give transpositions $x,y$, possibly equal. In this quotient the first two substituted words give inverse rotations. Group adjacent pairs in the even word $W$ since $xx=yy=1$ and $xy=(yx)^{-1}$. Complementing reverses each rotation. At the next step the balance of the letter counts sends both images to the identity in this quotient. Therefore every limiting pair reduces into $V_4$, excluding order twelve.

## 4. A dyadic derivative check independent of the target prime

In the two remaining signatures the traces $t,v$ belong to
$$
 \mathcal T=\{\pm1,\ \pm\varphi,\ \pm(1-\varphi)\},\qquad
 \varphi=(1+\sqrt5)/2.
$$
The projective order for $X,Y$ is 3 or 5 since their common trace is nonzero and they generate a noncyclic group. The product $XY$ cannot be projectively trivial either. Here is why it cannot have order two.

* In the order-12 case, the two generators have the same image in the cyclic quotient of order three by cyclic rotation at the preceding step. Their common image generates that quotient, so their product cannot have order two.
* In the order-60 case, two elements $x,y$ of order three with $xy$ of order two generate a group of order at most twelve. Indeed the three conjugates of $u=xy$ by $1,x,x^2$ are involutions with product one in some order by $(x^{-1}u)^3=1$. They commute and generate a group of order at most four normalized by $x$. For $x,y$ of order five and $v=0$, the commutator trace $2t^2-2$ is not in $\mathcal T\cup\{0\}$, contrary to §5.

This argument also applies to the intermediate pair from $U,\bar U$. It generates the same group since its later outputs do, and has nonzero common trace since otherwise the $ab$ step gives $v'=2$, which persists. Its two images in the quotient of order three are equal because the original letters have equal images there and the intermediate words have equal lengths. Thus the intermediate traces lie in $\mathcal T$ too. All elements of $\mathcal T$ are units above 2.

For the half-word calculation factor (2) into the map for $U$, then for $ab$, then simultaneous $m$-th powers. The last two maps are
$$
 (t,v)\longmapsto(v,2+t^2(v-2)),\qquad
 (t,v)\longmapsto (T_m(t),\,2+(v-2)F_m(t)^2)
$$
where $T_m,F_m$ are the single-matrix polynomials of [LIMITS.md](LIMITS.md#3-matrix-calculation). Their Jacobian determinants are $-2t(v-2)$ and $m F_m(t)^3$. They do not vanish on an active transition because the final $v'-2$ is nonzero. Put $T=T_U$, $B=B_U$. The elements $t,v,T$ are units above 2 by the preceding calculation, and $B$ is a unit too since the intermediate $v$ equals $2+(v-2)B^2$. Thus the determinant of the half-word map
$$
 J_U=T_t\big(B^2+2(v-2)B B_v\big)-2(v-2) B B_t T_v
\tag{4}
$$
is a unit above 2 for odd $l$. Indeed $T(-t,v)=(-1)^l T(t,v)$ by simultaneous negation of both matrices, so $t T_t\equiv lT\bmod 2$. A nonzero algebraic determinant is invertible over the target field, regardless of its valuation there.

In the order-12 case $t,v$ and their intermediate values are $\pm1$. To see the stronger conclusion for $l\equiv2\bmod4$, allow a common matrix determinant $D$ in the polynomial reduction. Then $T$ is weighted homogeneous of weight $l$ in $t,v,D$ of weights $1,2,2$, and $B$ of weight $l-1$. At $D=1$,
$$
 tT_t+2vT_v+2T_D=lT,\qquad tB_t+2vB_v+2B_D=(l-1)B .
$$
Here $T_D$ denotes a partial derivative. For even $l$ we have $T_D\equiv0\bmod2$ at $t=v=1\bmod2$. Over $\mathbb F_2[\epsilon]/(\epsilon^2)$ take $X=Y$ with trace 1 and determinant $1+\epsilon$, for instance its companion matrix. Then $\operatorname{tr}(XY)=1$, and $\operatorname{tr}(X^l)=\operatorname{tr}(X^{l/2})^2$ has zero linear term in $\epsilon$. Substitute these identities into (4). Since $T_t$ is even,
$$
 t J_U/2\equiv B^2\big((l/2)T-vT_v-T_D\big)-vB^2T_v
 \equiv (l/2)B^2T\bmod2 .
$$
This gives the asserted nonvanishing.

## 5. Exact cycle test

The trace of the matrix commutator $XYX^{-1}Y^{-1}$ is $2+(v-2)(v+2-t^2)$ by Cayley–Hamilton. The commutator is nonscalar since the projective group is nonabelian. Indeed projectively commuting generators of nonzero trace would commute as matrices and lie in a common diagonal group, whose finite projective subgroups are cyclic. The commutator therefore has trace in $\mathcal T\cup\{0\}$.

For $v\ne0$, use the finite set
$$
 \mathcal S=\{(t,v)\in\mathcal T^2:2+(v-2)(v+2-t^2)\in\mathcal T\cup\{0\}\}.
$$
At each point compute (2) and its two-by-two Jacobian. If the target is not in the list, the transition cannot occur on a limiting cycle. If every cycle within the list has nonsingular derivative at each transition, the trace precision can increase by at most a bounded amount per step by the Taylor expansion with an invertible linear term. This is impossible by (1) and (3) since the positive integral traces are unbounded over the reals and thus never agree exactly with the bounded finite list for large $n$.

The [checker](cycles.py) carries out the ring calculations in the basis $1,\varphi$, with first derivatives. Multiplication on the right by $X$ and $Y$ uses $YX=t(X+Y)+(v-t^2)I-XY$ and $XYX=vX+Y-tI$. A failure reports a possible singular cycle, independent of whether the corresponding pair is realizable by the desired integer digit blocks.

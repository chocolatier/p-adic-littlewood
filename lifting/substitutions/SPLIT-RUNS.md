# Two-run substitutions with nonsingular counts at every prime

This draft gives two families with **one arbitrary initial row**. The smallest example here is
$$
 a\longmapsto ab,\qquad b\longmapsto b^3a .
$$
The argument uses [return depths](RETURNS.md) and the [analytic determinant test](NONSINGULAR.md). It adds a test on roots of unity for the fixed-line case and an adjoint calculation at finite noncyclic groups. It is independent of the remaining singular-count case in [RUNS](RUNS.md).

## 1. Result

Let $u,v,w,z$ be positive integers. Use
$$
 \sigma(a)=a^u b^v,\qquad \sigma(b)=b^w a^z,\qquad
 M=\begin{pmatrix}u&v\\z&w\end{pmatrix}.
$$
Take a fixed word and code $a,b$ by any two noncommuting nonempty blocks of positive continued-fraction digits. Each of the following sets of hypotheses suffices.

**A. Equal lengths on the $a$-runs.** Take $z=u$ and $v\ne w$. Require $M$ nilpotent modulo every prime dividing
$$
              2u\gcd(v,w).
\tag{A}
$$
If $p\equiv\pm1\bmod5$, exclude the ratios $\max(v,w)/\min(v,w)=q$ for $q=2$ or $3$ **only when** $q\nmid\min(v,w)$. The ratio restriction is waived when $u\equiv v\equiv1\bmod30$ and $w=3v$. At all other primes, including 5, there is no ratio restriction.

**B. Both diagonal runs longer.** Take $u>z,\ w>v$, with $uvwz$ coprime to 30. Require $u\equiv\pm z\bmod5$ or $w\equiv\pm v\bmod5$. Choose **one** of the following two integers and require $M$ nilpotent modulo each prime dividing the chosen integer.
$$
              2vz(u+z),\qquad 2vz(v+w).
\tag{B}
$$
There is no restriction on $p$.

**Conclusion.** For every word in the coded shift closure with prefix matrices $P_i$, and every primitive $p$-adic row $e$,
$$
 \inf_{i\ge0,\ 0\ne h\in\mathbb Z^2}
       \max(|h_1|,|h_2|)^2 |e P_i h|_p=0 .
$$
Thus every irrational with bounded continued-fraction digits sharing arbitrarily long factors with the coded word has $d(K)=C_p=L_p=0$, by [LIMITS §1](LIMITS.md#1-result) and [the projective comparison](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). Unbounded digits already imply $C_p=L_p=0$.

For either test the arithmetic modulo a prime is just divisibility of both $u+w$ and $uw-vz$, by Cayley–Hamilton.

* In A one may take $u=v=z=h$, $w=h(k+1)$ for **every** $h$ divisible by 6 and $k\ge1$, at all primes. The same holds for $h=1$ and every even $k\ge2$, including the opening example.
* In B take $(u,v,w,z)=(2^{4i+3}-1,1,30j+11,1)$ for $i,j\ge0$. The first test integer is a power of two. The smallest such example has $a\mapsto a^7b,\ b\mapsto b^{11}a$. A choice with four distinct run lengths is $(49,1,91,7)$. The first integer is $784$ and the trace and determinant are $140$ and $4452$.

These marked substitutions lie outside the positive elementary operations of [JACOBIAN §3](JACOBIAN.md#3-a-family-with-free-group-automorphisms-and-powers). Indeed the first concatenation in such a composition would create a common first or last letter, preserved thereafter.

All the uncoded words above are uniformly recurrent by primitivity and are aperiodic. In the decomposition into images, a run of $u+z$ copies of $a$ occurs precisely across a $ba$ tile boundary, with its cut $z$ letters from the start. Such markers occur arbitrarily late. If the word had least eventual period $d$, two sufficiently late markers spaced $d$ apart would give cuts with identical future letters. The tiles starting at the two cuts must then agree successively since their first letters distinguish them. The number of tiles between the cuts is positive and strictly smaller than $d$, furnishing a shorter eventual period of the same fixed word. The [prefix-code argument](LIMITS.md#2-word-and-return-properties) preserves nonperiodicity after coding.

## 2. Reduction to two derivative calculations

Suppose the conclusion fails. Uniform recurrence and compactness transport an admissible row to the coded fixed point. Both families have $\det M\ne0$ and $M$ nilpotent modulo 2. Apply [the return comparison](NONSINGULAR.md#2-reduction-to-a-common-fixed-line) up through the exclusion of cyclic quotients. The limiting projective group $R$ has a finite orbit $E$ of the row. Each limiting pair $X,Y$ generates $R$ topologically. So does each later pair under
$$
       U=X^uY^v,\qquad V=Y^w X^z .
\tag{1}
$$
For each prime at which nilpotence is assumed, $R$ has no continuous quotient of that prime order. In particular $|E|\ne2$. There cannot be arbitrarily late windows of unbounded length over which the depth of agreement of the two transfers with their permutations of $E$ increases by at most a fixed constant times the window length.

If $E$ is a singleton, let $\chi$ be the derivative character on $R$ at the fixed line. Split each value into a root of unity and a principal unit in $1+p^{b_p}\mathbb Z_p$, with $b_p=1$ for odd $p$ and $b_2=2$. For odd $p$ lift each residue to the unique root of $T^{p-1}=1$ in the residue class by successive simple-root lifting. At 2 take the sign given by reduction modulo 4. The roots form a finite cyclic character image. At each limiting pair their values $x,y$ generate that image and the next values $x^u y^v,x^z y^w$ do as well.

Write $[m]_x=1+x+\cdots+x^{m-1}$. The displacement determinant of [NONSINGULAR §3](NONSINGULAR.md#3-what-must-happen-to-the-derivative-determinant) for this substitution is
$$
 D(x,y)=x^z y^v [u]_x [w]_y - [z]_x [v]_y .
\tag{2}
$$
Indeed the two rows of the suffix-weight matrix are $([u]_x y^v,[v]_y)$ and $([z]_x,[w]_y x^z)$.

**Singleton test.** It suffices that (2) be nonzero at all the root-of-unity pairs just described. To see this, use the principal-unit parts for the logarithm in [NONSINGULAR §§4–5](NONSINGULAR.md#5-higher-rank-by-exponential-polynomials). The torsion pairs form a finite set mapped onto itself by the monomial map from $M$ and hence consist of cycles. Enlarge the interpolation period to a multiple of the cycle length. In each parameterized family the two principal units are then multiplied by the corresponding constant roots $x,y$. The formal exponential-polynomial proof of nonvanishing still works. The sum of the coefficients after grouping is now $D(x,y)$, so at least one exponent survives. The same finite-mean valuation argument rules out the singleton. This applies even if $p\nmid\det M$, since the higher-rank interpolation applies on the full logarithm lattice as well.

If $|E|\ge3$, $R$ is finite. It suffices that the differential of (1) be invertible at each limiting pair **on the two projective matrices**. Indeed the pairs form a finite set, and the nearest limiting pairs at successive late levels follow (1) by continuity. Use local projective charts. Invertibility over $\mathbb Q_p$ bounds the increase in entrywise agreement depth by a constant by Taylor expansion. Entrywise agreement is equivalent to agreement on three fixed lines up to a constant. In coordinates for their quotient near the identity, the displacement polynomial of degree two recovers the off-diagonal entries and diagonal difference by [three-line interpolation](LIMITS.md#4-two-alternatives). The scalar is immaterial in projective charts. This contradicts return depth growth.

Identify projective tangent vectors by right increments $X(I+tA),Y(I+tB)$ with $\operatorname{tr}A=\operatorname{tr}B=0$. This splitting is over a field of characteristic zero, even at 2. The increment in a product is the sum of the increments conjugated by the inverses of their suffixes. If $R$ is cyclic, choose a common eigenbasis over a splitting field. The adjoint action on the diagonal traceless line is trivial, and on the off-diagonal lines is by reciprocal eigenvalue ratios. Thus the three two-by-two determinants are $D(1,1)=\det M$, $D(x,y)$ and $D(x^{-1},y^{-1})$ for root-of-unity pairs as above, since each ratio character is a character of $R$. The singleton and finite cyclic cases therefore share the test in §3.

## 3. Torsion characters

Embed the roots in $\mathbb C$. The common character image has order coprime to every prime tested in §1. In A this gives $[u]_x=[z]_x\ne0$. In B we have $[v]_y[z]_x\ne0$. In A the two factors $[v]_y$ and $[w]_y$ cannot both vanish since the character order is coprime to $\gcd(v,w)$. Thus if $D(x,y)=0$ all four geometric sums are nonzero in both families.

Put $P=x^u y^v$ and $Q=x^z y^w$. Divide the equality of the two terms in (2) by its complex conjugate. Since $[m]_x/\overline{[m]_x}=x^{m-1}$ for a nonzero sum, this gives
$$
                 P Q=x^{u+z} y^{v+w}=1 .
\tag{3}
$$
If $x=y=1$ then $D=\det M\ne0$. If $x=1$ and $y\ne1$, (3) gives $y^v[w]_y=-[v]_y$, so $D=-(u+z)[v]_y\ne0$. If $y=1$ and $x\ne1$, the same calculation gives $D=-(v+w)[z]_x\ne0$.

Now $x,y\ne1$. Multiply (2) by $(x-1)(y-1)$ and use (3). The equation becomes
$$
             (1-P)(x^z-y^v/P)=0 .
$$
The first factor cannot vanish, since $P,Q$ must still generate the same nontrivial image. The second would force $x^{u+z}=y^{v+w}=1$. In A the image order is coprime to $2u=u+z$. In B it is coprime to one of $u+z,v+w$. Either conclusion contradicts $x,y\ne1$. This proves the test.

## 4. Setup at a finite noncyclic group

The [fixed-point count](CYCLIC.md#3-finite-noncyclic-possibilities) and absence of a quotient of order two leave signatures $(2,3,3)$ and $(2,3,5)$. The first gives the alternating group on four letters, in which every nonidentity commutator has order two. The second requires $p\equiv\pm1\bmod5$. All nonidentity elements have order 2, 3 or 5. Two involutions cannot generate $R$. Indeed their product generates a cyclic subgroup of index at most two, contrary to the exclusions. The group is nonabelian.

Use determinant-one lifts over a splitting field when taking traces. They lie in a finite group, so all traces are algebraic integers. A nonidentity projective element has trace $0,\pm1$ or one of $\pm\varphi,\pm(\varphi-1)$, where $\varphi=(1+\sqrt5)/2$, by the eigenvalue calculation in [RUN-JACOBIAN §3](RUN-JACOBIAN.md#3-orders-and-signs). All nonzero entries of this list are algebraic units.

For a projective matrix $T$, write
$$
 A_T=\operatorname{Ad}_{T^{-1}},\qquad S_j(T)=I+A_T+\cdots+A_T^{j-1}.
$$
Thus $S_j(T)$ is the right-increment differential of the $j$th power. Suppose $T$ has order $q>1$. On the traceless matrices the centralizing line is spanned by $T_0=T-\operatorname{tr}(T)I/2$ for a determinant-one lift. Its complementary plane is defined by $\operatorname{tr}(T_0 H)=0$. The eigenvalues of $A_T$ on the plane are $\omega,\omega^{-1}$ with $\omega$ primitive of order $q$.

To test nonsingularity we may embed the finitely generated characteristic-zero coefficient field into $\mathbb C$, choosing the image of any one primitive root as desired. For example, extend the chosen cyclotomic embedding via a transcendence basis and then algebraic extensions. An invariant positive Hermitian form on the traceless matrices is obtained by averaging over the finite group. In its norm, $S_j(T)$ multiplies lengths on the centralizing line by $j$ and on the orthogonal complementary plane by $|[j]_\omega|$. Indeed each $A_T$ is unitary, and the two plane eigenvalues give the same absolute value.

We will use one more fact. If $T,H$ generate $R$, the axis of $H$ cannot be in the complementary plane of $T$. Otherwise
$$
       2\operatorname{tr}(TH)=\operatorname{tr}T\operatorname{tr}H .
$$
When both traces on the right are nonzero the right side is an algebraic unit and the left is divisible by two. When one is zero, that generator and $TH$ are involutions generating $R$, also impossible. The product $TH$ cannot be scalar for generators of a noncyclic group.

## 5. Family A at a finite noncyclic group

Write $U=X^u Y^v$, $V=Y^w X^u$. The power $X^u$ is projectively nontrivial, since otherwise the output is cyclic. As $X$ has prime order, $S_u(X)$ is invertible and $U,Y$ generate $R$. Thus we may first change variables locally from $(X,Y)$ to $(U,Y)$. Now $V=Y^w U Y^{-v}$. Its derivative in $Y$ with $U$ held fixed has kernel
$$
       S_w(Y)H=\operatorname{Ad}_U S_v(Y)H .
\tag{4}
$$
This follows by expanding $Y^w(I+t S_w(Y)H)\,U\,(I-t S_v(Y)H)Y^{-v}$ to first order, with $S_j(Y)H$ denoting application to $H$.

Let $q$ be the order of $Y$. The two residues $v,w$ cannot both vanish modulo $q$, because the outputs would coincide.

**Both residues nonzero.** If the residues are not equal up to sign, then $q=5$. Choose the primitive root in §4 so that the larger integer among $v,w$ also has the larger plane multiplier. This is possible since the two unordered pairs of residues $\{\pm1\},\{\pm2\}$ give distinct values of $|1-\omega^j|$ interchanged by $\omega\mapsto\omega^2$. Both the axis and the plane now give strict inequality of the norms in (4) for every nonzero $H$.

For equal or opposite residues the plane multipliers are equal, but the axis multipliers are distinct. Equality of norms in (4) forces $H$ into the plane. Put $J=S_v(Y)H$, nonzero in that plane for nonzero $H$. For equal residues $S_w(Y)H=J$, so $J$ centralizes $U$, contrary to the axis observation in §4. For opposite residues
$$
 S_w(Y)H=-\operatorname{Ad}_{Y^v}J .
$$
This follows by summing geometric series on the plane. Thus $\operatorname{Ad}_{Y^{-v}U}$ has eigenvalue $-1$, forcing $Y^{-v}U$ and hence $X^u$ to be involutions projectively. But then $V=U^{-1}$ projectively and the output is cyclic.

**Exactly one residue zero.** Let $m$ be the multiple of $q$ and $n$ the other run length. Let $P$ be projection onto the centralizing line of $Y$ along its complementary plane. Then $S_m(Y)=mP$ and $S_n(Y)$ is invertible, with $P S_n(Y)^{-1}=P/n$. A nonzero solution of (4) would have $PH\ne0$ and force
$$
 P\operatorname{Ad}_{U^{\pm1}}P=(n/m)P .
$$
Indeed solve (4) for $H$ using $S_n(Y)^{-1}$ and apply $P$. The scalar is the same for either sign by invariance of the trace pairing.

Put $t=\operatorname{tr}Y$ and $\kappa=\operatorname{tr}(Y U Y^{-1} U^{-1})$. Projection by the trace pairing gives
$$
 \frac nm
   = \frac{\operatorname{tr}(Y_0 U Y_0 U^{-1})}{\operatorname{tr}(Y_0^2)}
   = \frac{t^2-2\kappa}{t^2-4} .
\tag{5}
$$
For the second equality use $Y+Y^{-1}=tI$. The commutator is projectively nontrivial since $Y,U$ generate a nonabelian group.

* At $q=5$ the algebraic integer $t^2-4$ in $\mathbb Q(\sqrt5)$ has norm 5. Equation (5) would make $(n/m)(t^2-4)$ an algebraic integer, but its norm $5n^2/m^2$ is not integral since $5\mid m$ and $5\nmid n$.
* At $q=2$ the scalar is $\kappa/2$. At $q=3$ it is $(2\kappa-1)/3$. In either case the trace list in §4 leaves only $\kappa=1$ for a positive rational value. Thus $m=q n$ and $q\nmid n$. The commutator has order three, impossible in the order-twelve group. The ratio restriction in A excludes exactly these possibilities in the remaining signature.

This proves invertibility under A.

### The ratio three for the smallest odd runs

When $u\equiv v\equiv1\bmod30$ and $w=3v$, the exceptional case at $q=3$ can also be removed. On the remaining finite group the map is projectively
$$
            (X,Y)\longmapsto(XY,Y^3 X)
$$
since all element orders divide 30. Each limiting pair is on a cycle, as the map is onto the finite set of limiting pairs by taking immediate predecessors.

Write $x=\operatorname{tr}X,\ y=\operatorname{tr}Y,\ r=\operatorname{tr}(XY)$ for determinant-one lifts. Here the commutator trace $\kappa$ is also that of $X,Y$ by substitution of $U=XY$. The exceptional case requires $y=\pm1$ and
$$
           1=\kappa=x^2+y^2+r^2-xyr-2 .
$$
Normalize the sign of $Y$ to give $y=1$. Then $x^2+r^2-xr=2$. In the trace list of §4 the solutions, up to simultaneously changing the signs of $x,r$, are
$$
        (1,1,T),\quad (T,1,1),\quad (T,1,T-1)
$$
in $(x,y,r)$ order, where $T$ is either root of $T^2=T+1$. Indeed $x=0$ would require $r^2=2$, $x=1$ gives $r^2-r=1$, and $x=T$ gives roots $1,T-1$.

Put $s_0=x,s_1=r,s_{i+1}=ys_i-s_{i-1}$, so $s_i=\operatorname{tr}(XY^i)$. The next triple is
$$
             (r,s_3,x s_4-y^4+4y^2-2)
$$
by Cayley–Hamilton. With $S=1-T$, the following transitions result, allowing arbitrary lift signs.

| Start | After one | After two | After three |
|---|---|---|---|
| $(1,1,T)$ | $(T,-1,S)$ | $(S,T,0)$ | $(0,1,1)$ |
| $(T,1,1)$ | $(1,-T,S)$ | $(S,-S,-S)$ | $(-S,0,0)$ |
| $(T,1,-S)$ | $(-S,-T,0)$ | $(0,1,1)$ | $(1,0,1)$ |

Two zero entries give two involutions generating the group, impossible. The triple $(0,1,1)$ lies on the cycle
$$
 (0,1,1)\ \to\ (1,0,1)\ \to\ (1,-1,-1)\ \to\ (-1,1,0)\ \to\ (0,1,1)
$$
up to lift signs, with commutator trace zero throughout. Thus none of the starting triples is periodic and the exceptional case does not occur.

## 6. Family B at a finite noncyclic group

Let $A,B$ be right increments of $X,Y$. The kernel equations are
$$
 \begin{aligned}
 S_u(X)A&=-\operatorname{Ad}_{Y^v} S_v(Y)B,\\
 S_w(Y)B&=-\operatorname{Ad}_{X^z} S_z(X)A .
 \end{aligned}
\tag{6}
$$
All four sums are invertible since the exponents are coprime to 30. The axis multipliers for $u,w$ are strictly larger than those for $z,v$, respectively. The plane multipliers within each pair are equal whenever the residues coincide up to sign modulo the corresponding order. A mismatch can occur only at order 5 and for at most one of the two pairs by hypothesis B. Choose the embedding as in §5 to make that mismatch favor the longer run. Thus
$$
 \|S_u(X)A\|\ \ge\ \|S_z(X)A\|
   =\|S_w(Y)B\|\ \ge\ \|S_v(Y)B\|
   =\|S_u(X)A\| .
$$
A nonzero kernel vector would require both increments nonzero and each in its corresponding plane, with both pairs of residues equal up to sign.

Put $H=S_z(X)A$ and $J=S_v(Y)B$. In (6) the first left side is $H$ for equal residues and $-\operatorname{Ad}_{X^z}H$ for opposite residues. The second is $J$ or $-\operatorname{Ad}_{Y^v}J$, respectively.

* For two equal-residue pairs, $H$ is fixed by $\operatorname{Ad}_{Y^v X^z}$. But $X$ and $Y^v X^z$ generate $R$, contradicting §4 since $H$ is in the plane for $X$.
* For two opposite-residue pairs the outputs are projectively inverse to one another, impossible.
* If only the first pair has opposite residues, (6) forces $\operatorname{Ad}_{Y^v}J=-J$. Then $Y$ has order two, so its pair of residues is also opposite, reducing to the preceding impossibility. Exchanging the roles gives the other mixed case.

Thus the differential is invertible throughout B. Together with §§2–3 and §5 this proves the claims.

## 7. Exact check and scope

The [standard-library checker](split_runs.py), run by the following command, tests the finite noncyclic calculation for A independently in the ring $\mathbb Z[\varphi]$. Its [output](split_runs.txt) reports the exceptional ratios. It allows a superset of the possible trace triples, and does not require a particular embedding into $\mathbb Q_p$.

~~~text
python -B split_runs.py
~~~

For clarity, with $t=\operatorname{tr}Y$, $a=\operatorname{tr}U$, $r=\operatorname{tr}(YU)$, the checker uses the basis
$$
 E=2Y-tI,\quad F=2U-aI,\quad H=EF-(2r-ta)I
$$
of the traceless matrices. Indeed $E^2=(t^2-4)I$, $F^2=(a^2-4)I$, $EF+FE=2(2r-ta)I$ and $(2r-ta)^2-(t^2-4)(a^2-4)=4(\kappa-2)\ne0$. These identities give both adjoint matrices. At fixed residues of $v,w$ modulo $q$ the determinant in (4) is a homogeneous linear form in $v,w$. After replacing $F$ by $F-((2r-ta)/(t^2-4))E$ in the basis, only the column for $E$ depends on the whole lengths, since on the plane the geometric sums are periodic. The determinant vanishes only at ratios read off from the two coefficients. The checker uses the power traces to exclude impossible inputs and then checks these ratios exactly.

The proof applies to stationary substitutions. It does not settle every choice of the four lengths, nor the singular determinant case $uw=vz$. A cancellation surviving the finite check is not an admissible trajectory. No claim is made that the continued fraction of the Lai–Sprang lift contains the required factors.

# Unequal runs at a finite noncyclic limit

This is the finite-group calculation for the substitutions
$$
 \sigma_{u,v}(a)=a^u b^v,\qquad \sigma_{u,v}(b)=b^v a^u,\qquad u,v\ge1.
$$
The result allows changing $u,v$ from any bounded list. It uses the full transfer matrices and covers every prime, including primes dividing a run length. It treats only the finite noncyclic case of the return argument.

## 1. Local statement and normalization

Let $L$ be a finite extension of $\mathbb Q_p$ and let $X,Y\in\mathrm{SL}_2(L)$ have the same trace $t$. Consider
$$
 U=X^u,\quad V=Y^v,\qquad X'=UV,\qquad Y'=VU .
$$
Assume that the projective images of $X,Y$ generate a finite noncyclic group $G$ and those of $X',Y'$ still generate $G$. **Claim.** Near this input pair, restricted to determinant-one pairs with equal traces, the map $(X,Y)\mapsto(X',Y')$ has a Lipschitz inverse on its image. The inverse can lose a bounded number of digits. The bound is uniform on any finite list of limiting transitions.

For integral transfer matrices the two determinants and the two traces agree after the first step because the two outputs are cyclically conjugate. At later levels multiply both matrices by the same $\lambda_n\in\{\pm1,\pm i\}$ to normalize determinants to one over $\mathbb Q_p(i)$. Having chosen the first scalar, take $\lambda_{n+1}=\lambda_n^{u_n+v_n}$ to keep the recursion exact. These scalars are units even at 2. A finite projective group has finite preimage in $\mathrm{SL}_2$ since the kernel has order two. Thus all matrices in the limiting calculation have finite order. The claim only uses equality of input traces, even if the two elements are known to be conjugate in $G$.

## 2. The trace map

Write $F_0=0$, $F_1=1$, $F_{j+1}=t F_j-F_{j-1}$ and $T_j=tF_j-2F_{j-1}$ for $j\ge1$. For a determinant-one matrix $X$ of trace $t$,
$$
 X^j=F_j X-F_{j-1}I,\qquad
 \operatorname{tr}(X^j)=T_j,\qquad
 \frac{d T_j}{dt}=jF_j .
$$
The derivative follows by setting $t=\lambda+\lambda^{-1}$ and using the resulting polynomial identity. Set
$$
 a=T_u(t),\quad b=T_v(t),\quad w=\operatorname{tr}(XY),\quad
 r=\operatorname{tr}(X')=\operatorname{tr}(Y'),\quad w'=\operatorname{tr}(X'Y').
$$
Cayley–Hamilton gives
$$
 \begin{aligned}
 r&=F_u F_v w-t(F_u F_{v-1}+F_{u-1}F_v)+2F_{u-1}F_{v-1},\\
 w'&=\operatorname{tr}(U^2 V^2)=ab r-a^2-b^2+2 .
 \end{aligned}
$$
For the coordinate order $(t,w)\mapsto(r,w')$ the Jacobian determinant is
$$
 F_u F_v D,\qquad
 D=uF_u(2a-br)+vF_v(2b-ar).
\tag{1}
$$
Indeed at fixed $r$ the derivative of the second formula with respect to $t$ is $-D$, and $\partial r/\partial w=F_u F_v$. Neither $F_u$ nor $F_v$ vanishes, since a scalar $U$ or $V$ would give $X'=Y'$ and a cyclic output.

## 3. Orders and signs

The common trace gives the two inputs the same projective order $q$, since finite-order matrices are semisimple in characteristic zero. Order one would generate a trivial group. For order two, a surviving power is a projective involution. The two outputs of a pair of involutions are inverse to each other projectively, again cyclic. This last observation also excludes $a=b=0$ at any $q$.

For completeness the [fixed-point count](CYCLIC.md#3-finite-noncyclic-possibilities) gives these possibilities for the three nontrivial stabilizer orders on the projective line over an algebraic closure,
$$
 (2,2,n),\qquad(2,3,3),\qquad(2,3,4),\qquad(2,3,5).
$$
Indeed each nonidentity element fixes two points, and point stabilizers are cyclic since the affine multiplier is injective on a finite affine group in characteristic zero. Thus the sum of $1-1/d$ over the special orbits of stabilizer order $d$ is $2-2/|G|$. Two orbits would force both stabilizers to be $G$, and four would give a sum at least two. Ordering three denominators gives the list. In the first case $G$ preserves a two-point orbit. Elements exchanging the two points have order two, so both our generators would fix both points and generate a cyclic group. This excludes the first case.

Consequently $q=3,4,5$, and orders four and five never occur together. An element of projective order $m$ has eigenvalues $\lambda,\lambda^{-1}$ with $\lambda^2$ primitive of order $m$. Its possible determinant-one traces are
$$
\begin{array}{c|c}
m&\text{trace}\\\hline
2&0\\
3&\pm1\\
4&\pm\sqrt2\\
5&\pm x,\ \pm(x-1),\quad x^2=x+1 .
\end{array}
$$
For $m=5$ this follows from $(\lambda^2+\lambda^{-2})^2+(\lambda^2+\lambda^{-2})=1$. The output trace $r$ belongs to the same table, because $X'$ is not scalar. We allow $r=0$ in the calculations even when a later transition would exclude it.

Write $u=kq+e$ and $v=lq+f$ with the nonzero residues represented by $\pm1$ for $q=3$, by $1,-1,2$ for $q=4$, and by $\pm1,\pm2$ for $q=5$. Put $X^q=Y^q=\omega I$, $\omega=\pm1$, using equality of the characteristic polynomials. Then
$$
 a=\omega^k T_e,\quad F_u=\omega^k F_e,\quad
 b=\omega^l T_f,\quad F_v=\omega^l F_f,\quad
 r=\omega^{k+l}R,\quad R=\operatorname{tr}(X^eY^f).
$$
Here $T_{-j}=T_j$ and $F_{-j}=-F_j$, as follows by inversion. The signs $\omega$ cancel in (1)'s bracket. In the following expressions the integer factors $u,v$ **retain their original positive values**.

### Equal absolute residues

For $|e|=|f|=j$ the bracket equals
$$
 F_j T_j(2-R)\,[u\operatorname{sgn}(e)+v\operatorname{sgn}(f)].
$$
The first two factors are nonzero by the exclusions above. Also $R\ne2$ since a finite determinant-one matrix of trace two is the identity. The last factor could vanish only for $u=v$ and opposite residue signs, impossible with the fixed representative convention.

### Mixed residues at order four

Exchange the roles if needed so $|e|=1$, $|f|=2$. Since $t^2=2$ we have $T_2=0$. Now
$$
 D=t\,[2eu-\operatorname{sgn}(f)tR\,v].
$$
Here $R\in\{0,\pm1,\pm\sqrt2\}$. For $R=0$ the bracket is nonzero. For $R=\pm1$ the ratio needed for cancellation is irrational over $\mathbb Q$. For $R=\pm\sqrt2$ cancellation would force $u=v$, impossible for the mixed residues.

### Mixed residues at order five

Again $|e|=1$ and $|f|=2$. Choose $\varepsilon=\pm1$ so $t=\varepsilon x$ with $x^2=x+1$. Either algebraic conjugate of $x$ is allowed. Then $T_2=x-1$. Put $S=\varepsilon R$. The bracket becomes
$$
 D=\varepsilon\,[eu A+\operatorname{sgn}(f)v B],\qquad
 A=2x-(x-1)S,\quad B=2-x^2 S .
$$
The table gives the determinant of the coefficient columns of $A,B$ in the basis $(1,x)$ over $\mathbb Q$.

| $S$ | $0$ | $1$ | $-1$ | $x$ | $-x$ | $x-1$ | $1-x$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| determinant | $-4$ | $-2$ | $-10$ | $0$ | $-4$ | $-4$ | $0$ |

For $S=x$ we have $A=-B=2x-1$. For $S=1-x$ we have $A=B=2+x$. Both cases would again require $u=v$. In all other cases the two coefficients are independent over $\mathbb Q$. This proves $D\ne0$ throughout the table, including embeddings where $x$ belongs to $\mathbb Q_p$ itself.

## 4. Recovering the input matrices

It is enough to solve a single scalar equation first. Given $r,w'$, recover $t$ from $w'=g_r(t)$ where
$$
 g_r(t)=T_u(t)T_v(t)r-T_u(t)^2-T_v(t)^2+2 .
$$
Its derivative at fixed $r$ is $-D\ne0$. For two nearby inputs, the divided difference of $g_{r_1}$ between $t_1,t_2$ is bounded away from zero by continuity. Since $g_r$ depends linearly on $r$ with locally bounded coefficient, this gives
$$
 |t_1-t_2|_p\ll\max\{|w'_1-w'_2|_p,|r_1-r_2|_p\}.
$$
This works on the image and requires no choice of a global polynomial branch. It recovers $a,b$ with bounded loss too.

The unknown $U$ solves linear equations
$$
 X'U=UY',\qquad
 \operatorname{tr}U=a,\qquad
 \operatorname{tr}(U X')=ar-b .
$$
The last identity follows from $U^2=aU-I$. At the limiting pair, the intertwiner space has basis $U,X'U$, since $U$ is invertible and the centralizer of nonscalar $X'$ is spanned by $I,X'$. On this basis the two trace functionals have determinant
$$
 \det\begin{pmatrix}a&ar-b\\ ar-b&r(ar-b)-a\end{pmatrix}
 =abr-a^2-b^2=w'-2 .
$$
This is nonzero. Otherwise $X'Y'$ has finite order and trace two, hence is the identity, and the output group is cyclic. The combined linear equations therefore have rank four at the limit. A fixed nonsingular four-row minor gives a Lipschitz solution nearby by the adjugate formula. Finally recover
$$
 V=U^{-1}X',\qquad
 X=(U+F_{u-1}I)/F_u,\qquad
 Y=(V+F_{v-1}I)/F_v .
$$
All denominators are nonzero at the limit. This proves the claim. In particular the trace calculation alone need not detect displacement along a simultaneous conjugacy orbit, but the intertwiner calculation does.

## 5. Changing directives and depths

Suppose the late limiting projective pairs and their next pairs all generate the same finite noncyclic group $G$. Normalize as in §1. The possible limiting lifts are finite, as is the list of run-length pairs. At each sufficiently late level take the nearest limiting pair. It is unique by separation, and its image under the current directive is the next nearest limiting pair. Indeed any infinite sequence of exceptions has a subsequence with fixed limiting pair and directive. Continuity makes the images converge to the corresponding limiting output, contradicting separation.

Writing $h_n$ for the minimum entry valuation of the differences from the chosen limiting lift, the local inverse gives $h_{n+1}\le h_n+O(1)$ uniformly. Here $v_p(p)=1$ even in the extension. At genuine levels these depths are finite for all large $n$. Indeed the minimum digit length at least doubles at each step. By the Fibonacci bound the positive integer traces tend to infinity, and multiplying by $\lambda_n$ preserves their complex absolute values. A finite-order lift has root-of-unity eigenvalues, so its trace has absolute value at most two under every complex embedding.

For a finite tracking orbit $E$ the noncyclic group in this calculation has $|E|\ge3$. A one-point stabilizer is cyclic, and the two-point possibility was excluded in §3. The [three-line interpolation argument](LIMITS.md#4-two-alternatives) now compares the two-letter displacement depth $\epsilon_n$ to $h_n$ up to $O(1)$. In detail, the quotient of a normalized lift by its target is near $I$ with determinant one. At three distinct lines the quadratic measuring displacement recovers its off-diagonal entries and diagonal difference up to fixed loss. The determinant recovers the remaining scalar up to the fixed loss $v_p(2)$ near 1. Thus $\epsilon_{n+1}\le\epsilon_n+O(1)$. If a return construction instead gives $\epsilon_n\le\delta_n\le\epsilon_{n+b}$ with fixed $b$, then $\delta_{n+1}-\delta_n\le\epsilon_{n+b+1}-\epsilon_n=O(1)$ as well. This contradicts [the branching estimate](RETURNS.md#4-what-growth-is-necessary) whenever its word hypotheses apply.

## Arithmetic check

Run the following from this directory.

~~~text
python -B run_jacobian.py
~~~

The [checker](run_jacobian.py) generates $F_j,T_j$ by recurrence modulo the two quadratic relations, tests all residue classes modulo $2q$ with nonscalar powers and all allowed output traces, and checks whether the ratio required for $u/v$ is a positive rational. Every such ratio equals one with incompatible residues. The [log](run_jacobian.txt) includes both possible trace fields for order three. This finite calculation is a check on §3, independent of the hand table.

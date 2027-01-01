# A trace identity beyond the two word symmetries

The key algebraic condition in [CYCLIC.md](CYCLIC.md) and [REVERSE.md](REVERSE.md) can hold without either word symmetry. This research draft gives a common sufficient condition and an infinite example. As throughout these notes, the conclusion is (1) of [LIMITS.md](LIMITS.md), with its application to $d(K)$ over real continued fractions containing arbitrarily long common factors.

## 1. An all-prime family

Use the binary substitution
$$
 a\mapsto W_n,\qquad b\mapsto\bar W_n,\qquad W_n=a(ab)^n baabbab,
$$
where the bar interchanges letters. Fix **any** $n\in\{1,2,3\}$ or $n\ge5$. Every pair of noncommuting positive digit blocks, every prime and every initial projective row satisfy the conclusion. The test leaves $n=0,4$ inconclusive as all-prime statements.

For $n\ge2$ the complement is neither a rotation nor a rotated reversal of $W_n$. Indeed its circular run lengths beginning with the first $aa$ are
$$
 2,\ (1,1)^{n-1},\ 2,2,2,\ 1,1 .
$$
The one isolated length-two run in $W_n$ consists of $a$'s. Its complement consists of $b$'s. Rotation and reversal preserve this distinction. The argument separates the word conditions only.

## 2. A general sufficient condition

Let $W$ be a nonempty balanced binary word, here meaning that each letter occurs $l$ times. Its length is $L=2l$. Require
$$
 \operatorname{tr} W(X,Y)=\operatorname{tr} W(Y,X)
\tag{1}
$$
as an identity of two-by-two matrix traces. For a test of this identity use
$$
 x=\operatorname{tr}X,\quad y=\operatorname{tr}Y,\quad v=\operatorname{tr}(XY),
 \quad D_1=\det X,\quad D_2=\det Y .
$$
Cayley–Hamilton and $YX=(v-xy)I+yX+xY-XY$ express the trace as a polynomial $F(x,y,v,D_1,D_2)$. We take (1) in the precise sense of invariance of this polynomial under $(x,D_1)\leftrightarrow(y,D_2)$. The five invariants are algebraically independent. For example choose $X$ diagonal with distinct eigenvalues over $\mathbb C$, fix the two diagonal entries of $Y$ by $y,v$, and its off-diagonal product by $D_2$. Varying the eigenvalues of $X$ gives all $x,D_1$ with nonzero discriminant.

It suffices to check symmetry in $x,y$ at $D_1=D_2=1$. Indeed each monomial $x^i y^j v^k D_1^r D_2^s$ has $i+k+2r=j+k+2s=l$ by scaling the two matrices separately. The three exponents $i,j,k$ therefore determine $r,s$. The [checker](trace_check.py) uses exact integer coefficients. For example its right multiplication formula uses $XYX=vX+D_1Y-yD_1I$.

Under (1) the proof in [CYCLIC.md, §§1–3](CYCLIC.md#1-the-fixed-direction) applies unchanged. Balance and distinct images give a primitive aperiodic fixed word after taking a square if necessary. Both substituted generators have equal trace, and from level two also determinant one. The argument from the fixed rational matrix $Z_2$ through exclusion of cyclic limiting groups uses only these facts and complementation. The order-12 quotient calculation uses equality of letter counts. Thus the [fourteen-state test](CYCLIC.md#5-exact-cycle-test) still suffices, with the same exclusion of $v=0$. So do the [density theorem](DENSITY.md) and the following coding-independent conditions.

* $p=2$.
* $l$ odd at every prime.
* $p=3$ if both coding blocks have odd lengths.
* $p=3,5$ or $p\equiv2,3\bmod5$, if either $3\mid L$ or $4\nmid l$.

The first and third conditions and the quotient obstruction for $3\mid L$ follow from [the finite group argument](CYCLIC.md#3-finite-noncyclic-possibilities). For the derivative assertions put $T(t,v,D)=F(t,t,v,D,D)$. Use the coefficient $B$ and the two-variable Jacobian determinant $J$ from [REVERSE.md, §3](REVERSE.md#3-a-derivative-check-for-both-lengths). Symmetry gives $T_D=2F_{D_1}$ on the diagonal. Hence
$$
 tJ/2\equiv B^2(lT-T_D)\equiv lB^2T\bmod2 .
$$
On any active cycle $t,B,T$ are units above 2. This proves the odd-$l$ case.

At an order-12 transition suppose $l$ is even. We have $t=\pm1,v=1$. Then $T_D/2\equiv T_v\bmod2$. To see this take $X=Y=Z=\left(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\right)$ over $\mathbb F_2$ and perturb only $X$ by $\epsilon E_{12}$, with $\epsilon^2=0$. Both $D_1$ and $v$ increase by $\epsilon$, while $x,y,D_2$ stay fixed. The trace has zero linear term by cyclicity, since each of the $l$ occurrences of $X$ contributes the same $\operatorname{tr}(E_{12}Z^{L-1})$. Thus $F_{D_1}+F_v\equiv0\bmod2$. Also $B_D\equiv0$ here by the common-matrix calculation in [REVERSE.md](REVERSE.md#3-a-derivative-check-for-both-lengths). Substitution into the expansion there gives $tJ/4\equiv(l/2)B^2T\bmod2$, proving the last length criterion.

**Coding-specific variant.** Even if (1) fails, the fourteen-state, prime-two and $3\mid L$ tests still apply once the coded generators at some level have equal trace and equal determinant. The two generators are then conjugate under interchange by $X+Y-tI$, whose square is $(v-2D)I$ for common determinant $D$. This is invertible for the positive noncommuting digit products. Thus the equality persists. For example $W=aaabbabb$ fails (1) but the equal-trace coding $a=12,b=21$ passes the fourteen-state test at every prime. The density assertion and the derivative shortcuts using (1) do not follow from this coding-specific variant alone.

## 3. Certifying infinitely many parameters by a finite calculation

More generally take $W_n=P(ab)^n Q$. Check balance and (1) at $n=0,1$. All subsequent trace identities follow since Cayley–Hamilton gives
$$
 F_{n+2}=v F_{n+1}-D_1D_2 F_n .
$$
For the example of §1 the first two words $abaabbab,aabbaabbab$ each have complement a rotation of their reversal, so (1) holds.

At common trace $t$ and determinant one, both $T_n$ and $B_n$ satisfy the same recurrence with coefficient $D_1D_2=1$. For $B_n$ apply it to the sum of the word and its complement minus $T_n I$, using that $XY$ and $YX$ have the same trace and determinant. For either polynomial $h_n=T_n$ or $B_n$ the column $(h_{n+1},h_n)^{\mathsf T}$ evolves by
$$
 C(v)=\begin{pmatrix}v&-1\\1&0\end{pmatrix}.
$$
At any of the fourteen states $C(v)^{30}=I$ since its two eigenvalues are distinct roots of unity of orders dividing $6$ or $10$. Consequently, for $n=r+30q$, the value of $h_n$ and its $t$ derivative at that state are independent of $q$. Its $v$ derivative is affine in $q$ by differentiating $(C(v)^{30})^q$ at the identity. Therefore the graph of the full trace map
$$
 (T_n,\,2+(v-2)B_n^2)
$$
is constant along the progression and the Jacobian determinant at every state is affine in $q$. Only its second column varies. It suffices to form the graph and evaluate determinants at $r,r+30$ for $0\le r<30$. Each affine function is zero identically, has one nonnegative integral root, or has no such root. The checker also verifies the predicted values at $r+60$.

For §1, odd $n$ already have odd half-length. The following table gives all periodic states at even $n$. Rows with overlapping parameter conditions are both used. Here $\varphi=(1+\sqrt5)/2$.

| Parameter $j\ge0$ | State $(t,v)$ | Jacobian determinant |
|---|---|---|
| $n=6j$ | $(-1,1)$ | $-4j$ |
| $n=6j+4$ | $(1,1)$ | $-4j$ |
| $n=10j+2$ | $(\varphi-1,1-\varphi)$ | $8+4\varphi+(28+24\varphi)j$ |
| $n=10j+2$ | $(-\varphi,\varphi)$ | Galois conjugate of the preceding value |

The last two rows cannot vanish since the first expression is positive in the displayed real embedding and conjugation is an automorphism. Thus the only possible singularities are $n=0$ and $n=4$. The table is an exact finite calculation in the basis $1,\varphi$, using the coefficient reduction in [cycles.py](cycles.py). Run the following commands from this directory.

~~~text
python -B trace_check.py --family a baabbab
python -B trace_check.py aababbaabbab
python -B trace_check.py aaabbabb --u 1,2 --v 2,1
~~~

The first invocation checks the two starting polynomials and every progression. The last invocation concerns just the given coding pair.

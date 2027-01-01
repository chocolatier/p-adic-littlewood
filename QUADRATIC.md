# The quadratic classes that survive both inverse doublings

**Research draft.** This note proposes answers to [Vitorino and Vukusic, Problems 3 and 4](https://arxiv.org/pdf/2506.04110#page=17). It gives a discriminant criterion, a finite counting formula for every period length, and constructions for every length at least three. I have not located a prior answer to these exact questions. The underlying norm equations and continued-fraction methods are classical. The deductions here require independent review and have not been formalized in Lean.

Write $\alpha\sim\beta$ when the two real irrationals have the same continued-fraction tail up to dropping finite prefixes, equivalently when they are related by $\mathrm{GL}_2(\mathbb Z)$ acting by fractional linear maps. Call a class **qualifying** if it has a representative satisfying
$$
\alpha\sim\frac{\alpha}{2}\sim\frac{\alpha+1}{2}. \tag{1}
$$
This is the phenomenon behind long finite windows of small tail digits for quadratic irrationals. Each fixed real quadratic irrational still satisfies the original Littlewood conjecture.

**Results.**

* A qualifying class is quadratic. If $Ax^2+Bx+C$ is a primitive polynomial of a representative with $A>0$, put $\Delta=B^2-4AC$. The criterion on the class is
  $$t^2-\Delta u^2=\pm8\quad\text{for odd }t,u\in\mathbb Z. \tag{2}$$
  A specified representative of that class satisfies (1) precisely when its own $A$ is odd.
* For shortest period length $\ell$, there are finitely many qualifying classes. Their largest possible partial quotient $M_\ell$ in the periodic part satisfies $M_\ell<2^{\lceil\ell/2\rceil+1}$. An explicit finite sum for their number is given in §3. The first two counts are zero. Every $\ell\ge3$ occurs, and $M_\ell^{1/\ell}\to\sqrt2$.
* [Enumeration through 24](results/period-counts.csv) gives 165 classes in total. The [period words and matrix witnesses](results/periods.csv) are small. See §5 for an accelerated enumeration and checks.

## 1. Two different sublattices of index two

Let $L=\mathbb Z\alpha+\mathbb Z\subset\mathbb R$. Two irrationals are equivalent precisely when their rank-two lattices are homothetic. This follows by changing integral bases and rescaling. Thus (1) says that the two distinct sublattices
$$
\langle\alpha,2\rangle,\qquad\langle\alpha+1,2\rangle
$$
are both of the form $\lambda L$. Each multiplier preserves $L$ and its integral matrix has determinant $\pm2$. A rational multiplier preserving $L$ must be an integer and has square determinant, impossible here. Writing $\lambda=c\alpha+d$ and $\lambda\alpha=a\alpha+b$ with $c\ne0$ now proves quadraticity. Compare [Vitorino and Vukusic, Lemma 4](https://arxiv.org/pdf/2506.04110#page=8).

The multiplier ring is $\mathbb Z+\mathbb Z A\alpha$. Indeed $\lambda=k+v\alpha$ with $k,v$ integers can multiply $\alpha$ back into $L$ exactly when $A\mid vB$ and $A\mid vC$, equivalent to $A\mid v$ by primitivity. In the ordered basis $(\alpha,1)$ multiplication by $k+uA\alpha$ has column matrix
$$
T=\begin{pmatrix}k-Bu&Au\\-Cu&k\end{pmatrix},\quad
t=\operatorname{tr}T=2k-Bu,\quad
t^2-4\det T=\Delta u^2. \tag{3}
$$
The discriminant is an invariant of the equivalence class, by unimodular substitution in the primitive binary quadratic form or by the invariance of the multiplier ring under homotheties.

A sublattice of index two is determined by its image line in $L/2L$. The matrices of the two multipliers commute. Their reductions modulo 2 have rank one and distinct images. Commutativity forces each product to have image in the intersection, hence to vanish. In particular the kernel of each matrix is the other image and differs from its own image. Each therefore has trace one modulo 2. By (3) this proves (2) with both $u$ and $B$ odd. The two image lines for (1) are those of $(1,0)$ and $(1,1)$. The third line, represented by the basis element $1$, is not an eigenline. By the second column of (3), $A$ must be odd.

Conversely (2) implies $\Delta\equiv1\bmod8$, so $B$ is odd. Take $k=(t+Bu)/2$. The multiplier in (3) has determinant $\pm2$ and odd trace. Its conjugate $tI-T$ is also a multiplier of determinant $\pm2$. Modulo 2 the two have complementary image lines, precisely their two eigenlines. These give both sublattices in (1) exactly when the line of the second basis vector is neither eigenline, or $A$ is odd. Finally one can always choose a basis whose second vector is on the third line modulo 2. Every choice of basis over $\mathbb F_2$ lifts to a unimodular integral basis by elementary operations. Divide both basis vectors by the second to recover an equivalent real slope. This proves the class criterion and the representative criterion.

## 2. A digit bound depending only on period length

Take a reduced representative $\xi=[\overline{w}]>1$ with conjugate $\xi'\in(-1,0)$ and primitive period $w$ of length $\ell$. Use $P=H(w)$ and $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. If (2) holds, transpose the matrix in (3) for this representative. The result $T$ fixes both real projective directions $\xi,\xi'$ and has determinant $\pm2$ and odd trace. It commutes with $P$, which has these same distinct eigenlines.

For a nonzero primitive column $v=(a,b)^{\mathsf T}$ define
$$
R(v)=\frac{|\xi-\xi'|}{|a-b\xi|\,|a-b\xi'|}.
$$
We count primitive columns up to sign and powers of $P$. The following two facts relate the size of $R$ to the period.

1. At most $\ell$ such classes have $R>2$. Indeed, $R(Pv)=R(v)$ by diagonalizing in the two fixed directions. For $v_i=(a_i,b_i)^{\mathsf T}=P^i v$ we have $|b_i|\to\infty$ and $a_i/b_i\to\xi$ by the hyperbolicity of $P$ and the irrationality of its other eigenline. Hence $|b_i|\,|a_i-b_i\xi|\to1/R(v)$. For $R(v)>2$, Legendre's criterion makes these rationals convergents for all sufficiently large $i$. The convergent columns of a purely periodic continued fraction lie in at most $\ell$ classes, since advancing one full period from any prefix multiplies the column on the left by $P$.
2. For every periodic digit $a_i$ there is a primitive column with $R>a_i$. Take $v$ to be the first column of the prefix matrix just before that digit, starting with the identity for the first digit. In those coordinates the forward complete quotient is $\xi_i=[\overline{\operatorname{rot}_i w}]$ and the conjugate is $\xi_i'\in(-1,0)$. Substituting the unimodular prefix in the formula gives $R(v)=\xi_i-\xi_i'>a_i$.

Act on primitive columns by $T$ and divide the result by its coordinate gcd. The gcd is 1 or 2, by the adjugate identity. Before division, $R(Tv)=R(v)/2$, since each of the two linear factors scales by one of the eigenvalues and the product scales by $|\det T|$. After division the value either halves or doubles. The inverse projective move uses $\operatorname{adj}(T)$ and obeys the same rule.

**All iterates of this move are distinct modulo sign and powers of $P$.** Otherwise $T^aP^b$ fixes a rational line for some $a>0$, $b\in\mathbb Z$. This matrix is diagonal in the same irrational directions, so it must be scalar. Its absolute determinant is $2^a$, so an integral scalar matrix would have even scalar. But $T\bmod2$ is a rank-one idempotent by odd trace and even determinant. No positive power of $T$ vanishes modulo 2, and $P$ is invertible there. This is a contradiction.

Set $m=\lceil\ell/2\rceil$. If some digit were at least $2^{m+1}$, take the column from fact 2. The iterates from $-m$ through $m$ have $R>2$, giving $2m+1>\ell$ different classes, contrary to fact 1. Thus
$$
\max_i w_i \le K_\ell=2^{\lceil\ell/2\rceil+1}-1. \tag{4}
$$

## 3. An exact finite counting formula

For a word $w$ let $P=H(w)=(p_{ij})$ and put
$$
g=\gcd(p_{21},p_{22}-p_{11},p_{12}),\qquad
\Delta(w)=\frac{(\operatorname{tr}P)^2-4\det P}{g^2}.
$$
This is the primitive discriminant, by the fixed-point equation of $P$. Define $J(w)$ to be one when there exist odd positive $t,u$ with
$$
t^2-\Delta(w)u^2=\pm8,\qquad
\Delta(w)u^2\le2\operatorname{tr}P+16,
$$
and zero otherwise. If $\mathcal W_\ell$ denotes the words of length $\ell$ on $1,\ldots,K_\ell$ that are not proper powers, the answer as a finite sum is
$$
\boxed{\quad N_\ell=\frac1\ell\sum_{w\in\mathcal W_\ell}J(w).\quad} \tag{5}
$$

To verify the cutoff, suppose (2) holds. The associated matrix $T$ in §2 is a rank-one projection modulo 2. Any commuting invertible matrix modulo 2 is the identity, being diagonal in the image and kernel basis over $\mathbb F_2$. In particular $P\equiv I\bmod2$. Let $\epsilon>1$ be its expanding eigenvalue. Replace $T$ by $TP^j$ for some integer $j$ so that its real eigenvalue on the expanding line has absolute value between $\sqrt{2/\epsilon}$ and $\sqrt{2\epsilon}$. The absolute determinant stays two, and the trace remains odd. The new matrix is also the transpose of an integral multiplier, as follows by acting on $(\xi,1)^{\mathsf T}$.

The two absolute eigenvalues have product two. Their sum is at most $\sqrt2(\sqrt\epsilon+1/\sqrt\epsilon)$, so the squared trace is bounded by $2(\epsilon+1/\epsilon+2)\le2\operatorname{tr}P+8$. Equation (3) gives the stated cutoff for $\Delta u^2$. This proves $J$ detects all the qualifying classes. Two primitive purely periodic expansions represent the same class exactly when their words are rotations. There are $\ell$ rotations, proving (5).

## 4. Existence at every length from three onward

Take $q=2^r$ and the positive root of
$$
\alpha^2-m\alpha-q=0,\qquad m=A_0q+B_0 .
$$
The letters $A_0,B_0$ here are parameters of $m$. The polynomial is monic. In the following families the period has the stated **least** length.

| $A_0$ | $B_0$ | Allowed $r$ | Length | Maximum digit |
|---:|---:|---|---:|---:|
| 1 | 1 | all $r\ge1$ | $2r+1$ | $q+1$ |
| 1 | 3 | odd $r\ge1$ | $2r+2$ | $q+3$ |
| 3 | 1 | odd $r\ge1$ | $2r+4$ | $3q+1$ |

The odd family uses the classical Shanks discriminants $(2^r+1)^2+4\cdot2^r$. Related long continued-fraction constructions have a substantial literature, including [Patterson, introduction](https://arxiv.org/pdf/math/0703519#page=7). We give direct calculations for the representative and property (1) here.

**Qualification.** In the first family $\Delta=(q+3)^2-8$, so (2) holds with $u=1$. In the last two families let $s=(r-1)/2$ and $b=1$ for $(1,3)$ or $b=3$ for $(3,1)$. Then $N(1+b\alpha)=1+bm-b^2q=4$ for the field norm $N$. The element
$$
\gamma=\frac{\alpha(1+b\alpha)^s}{4^s}
$$
belongs to $\mathbb Z[\alpha]$. Indeed $\alpha^2\equiv m\alpha\bmod q$ gives $\alpha(1+b\alpha)^s\equiv(1+bm)^s\alpha\bmod q$. For $s>0$, $1+bm=4+b^2q$ is divisible by 4, and $4^s=q/2$. For $s=0$ the claim is immediate. Thus $\gamma$ is a multiplier and $N(\gamma)=-q/4^s=-2$. Its trace must be odd. Otherwise (3) and odd discriminant imply even $u$, and division by 4 in $t^2-\Delta u^2=-8$ gives a difference of squares congruent to 2 modulo 4, impossible since $\Delta\equiv1\bmod4$. This proves (2), and the monic leading coefficient gives (1) itself.

**Period calculation.** Put $\delta=\alpha-m=q/\alpha$ and $\beta=B_0+\delta$. Then $0<\delta<1/A_0$ and $\alpha=A_0 q+\beta$. These identities also prove irrationality since a rational algebraic integer would be integral. The conjugate is $-\delta$. The integer part $m$ leaves the next complete quotient $\alpha/q$.

Let $c=1+A_0 B_0$, which is 2 or 4. At a divisor $d\mid q$ with $d\ge c$, the next two digits of $\alpha/d$ are $A_0 q/d$ and $A_0 d/c$, after which the complete quotient is $\alpha/(d/c)$. Indeed
$$
\frac{\alpha}{d}=\frac{A_0 q}{d}+\frac{\beta}{d},
\qquad
\frac{d}{\beta}=\frac{A_0d}{c}+\frac{d\delta}{cq}.
$$
The last identity follows from $\delta\alpha=q$. Both displayed remainders lie in $(0,1)$. For $c=2$ this returns to $\alpha$ after $r$ pairs, proving the odd-length formula.

For $c=4$, take $s$ pairs to reach $\alpha/2$. Set $h=(m-1)/2$. Starting at $\alpha/2$ the first digit is $h$, followed by 1 because the next quotient is $2/(1+\delta)$. The quotient now is $(1+\delta)/(1-\delta)$.

* For $(A_0,B_0)=(1,3)$ this equals $2q/(3+\delta)+1=h+\delta/2$. The middle block is $h,1,h$.
* For $(3,1)$ we have $\delta<1/3$. The quotient is between 1 and 2. Taking its digit 1 gives $(1-\delta)/(2\delta)=1+(1+\delta)/(2q)$. Taking a further digit 1 gives $2q/(1+\delta)=h+\delta/2$. The middle block is $h,1,1,1,h$.

In either case the next complete quotient is $2/\delta=\alpha/(q/2)$. A final $s$ pairs return to $\alpha$. This gives the two even-length formulas. All digits other than the first are strictly less than $m$, so the words are primitive. These families cover all odd lengths at least 3, all multiples of four at least 4, and all lengths congruent to 2 modulo 4 from 6 onward.

Together with (4) the constructions give $2^{\ell/2}/2\le M_\ell<2^{\lceil\ell/2\rceil+1}$ for $\ell\ge3$, hence the stated exponential growth rate.

## 5. Counting without enumerating every possible digit word

For a primitive period $w$, put $P=H(w)$. Use the five-state doubling table from the [second calculation](TAIL-BOUND.md#4-the-finite-computation-and-the-infinite-conclusion) with $V$ replaced by an extra output 1 and state $W$. On the cyclic word require the state to return and the output to be a rotation of the input. If the output is the rotation starting just after $i$ input digits, require additionally
$$
\operatorname{tr}(R M)\text{ odd},\qquad R=H(w_0\cdots w_{i-1})
$$
for the initial state matrix $M$, taking $R=I$ when $i=0$.

**Why the test is exact.** If it passes then $MP=R^{-1}PRM$, so $RM$ is a commuting matrix of absolute determinant two and odd trace. It preserves the expanding line of $P$. Transposing therefore gives a multiplier on $\mathbb Z\xi+\mathbb Z$, proving (2).

Conversely choose the odd-trace $T$ from §2. We know $P\equiv I\bmod2$. Start the five-state table on the cyclic input at the state having the same kernel as $T$ modulo 2 and consistent with the adjacent digits. For kernel $(1,0)$ choose $A$ if the preceding digit is 1 and $D$ otherwise. For $(0,1)$ choose $S$ if the next digit is 1 and $F$ otherwise. For $(1,1)$ choose $W$. This choice of $D,A$ agrees with the incoming transitions, since only a 1 can lead to $A$ and only a digit at least 2 can lead to $D$. The next digit determines $S,F$. At the end of the period the kernel is unchanged by the matrix identity and $P\equiv I\bmod 2$. Thus the final state equals the initial one.

The table produces a nonempty output $v$ with $MP=H(v)M$. Also $MT^{-1}$ is unimodular, as equality of kernels modulo 2 gives $M\operatorname{adj}(T)\equiv0\bmod2$. Therefore $M\xi\sim\xi$, and $v$ is a positive power of a rotation of $w$. The expanding eigenvalue of $H(v)$ equals that of $P$ by the matrix identity, forcing the power to be one. With its rotation prefix $R$, the integral unimodular matrix $RMT^{-1}$ commutes with $P$. All matrices commuting with $P$ are diagonal in its eigenbasis, so this matrix commutes with $T$ too. It is the identity modulo 2 by the argument in §3. In particular $RM$ has odd trace.

One can start this test at any cyclic cut of the state path. After consuming the prefix $L$ (here denoting its word matrix), the state kernel is $L^{-1}\ker(T\bmod2)$. The transported witness $L^{-1}TL$ commutes with the rotated period and has exactly that kernel. The preceding argument applies again.

**Enumeration.** The [C++ search](search/periods.cpp) lists cyclic sequences of transition types, up to rotation, with input and output lengths $\ell$. Each type either consumes a fixed digit 1 or 2, or consumes a variable digit $x$ and emits precisely one nonconstant expression $(a x+b)/d$ plus zero or more constant digits. Every output position must match a rotated input position. Thus variable dependencies form disjoint paths and cycles, with at most one incoming and one outgoing dependency per position.

* On a path, a constant output fixes the initial input digit. Propagate by integer arithmetic, checking positivity, parity and all fixed input constraints.
* On a cycle, one circuit has the form $(a x+b)/d$. If $a\ne d$ solve $(d-a)x=b$ and check all the constraints. If $a=d$ and $b\ne0$ there is no solution. A free cycle where $a=d$ and $b=0$ cannot contribute. If it had a valid assignment with the odd trace, adding sufficiently large multiples of $2^{\ell+1}$ to its initial input digit would preserve integrality, positivity, all prescribed parity conditions and the trace parity. All dependent digits increase and the cycle closes. This would give unbounded maximum digits among qualifying words of period at most $\ell$, contradicting (4), even if some resulting words became imprimitive.
* Check both matrix conditions modulo 2, reject proper powers, and identify cyclic rotations. Reversal alone is not an identification.

| Lengths in increasing order | Counts in the same order |
|---|---|
| 1–6 | 0, 0, 1, 1, 1, 1 |
| 7–12 | 3, 1, 4, 5, 3, 4 |
| 13–18 | 6, 7, 6, 13, 8, 12 |
| 19–24 | 16, 8, 11, 21, 16, 17 |

The displayed calculation uses signed 64-bit coefficients to compose at most 24 doublings or halvings per cycle and 32-bit digits. The absolute values of the composed coefficients are bounded by $2^{24}$ for the slope numerator and denominator and $2\cdot24\cdot2^{24}$ for the translation numerator. Before each propagation the implementation enforces (4), so the digit being transformed is below $2^{13}$ throughout the displayed range.

~~~sh
c++ -std=c++17 -O3 search/periods.cpp -o .work/periods
.work/periods 24 > .work/periods.csv 2> .work/counts.csv
python3 -B search/check_periods.py --file .work/periods.csv --brute 6
~~~

[Python verification](search/check_periods.py) checks every reported representative by the exact commuting identity, odd trace, absolute determinant two and the primitive discriminant equation. Through length 6 it independently enumerates every primitive necklace permitted by (4) and applies (5), without using the transducer. Through length 24 the positive certificates were checked individually. Completeness for lengths above 6 relies on the symbolic enumeration argument and implementation.

# Keeping vector equalities in the support count

This extends [the 13-state calculation](SparseMasks.md) for the original Lai–Sprang $0,2,3$ digit word at 5. Its local occupancy rule remembers which projected pairs $(\mu,\nu)$ vanish. We can also remember when several **nonzero** pairs agree up to sign. This rules out several branches with few active leaves. Section 4 then distinguishes occupied leaves from original summands.

Use $d=\sum_{i=1}^r c_i5^{e_i}>0$, $c_i\in\mathbb Z\setminus\{0\}$, $e_i\in\mathbb Z_{\ge0}$, $T_*=\sum_i(1+\lceil\log_5|c_i|\rceil)$, $N$ the least dyadic integer at least $T_*$, and $D=\log_5d$ as in [SPARSE5](SPARSE5.md). Write $X_s=\{5^sx\}$ for the real digit tail, $s\ge0$ integral.

* For $r\le213$ and $D\ge256N(8192+1/2)$ we obtain $\inf_s d\|dX_s\|\ge\frac12 5^{-16T_*}d^{1/16385}$ using the [rank certificate](SCALES5.md#the-certificate-on-the-original-digit-word). This permits $5\mid d$. For $T_*=o(\log d)$ it forces divergence.
* For $5\nmid d$ and $d\|dX_s\|<1/2$, the bound without any rank computation on the digit word improves to $\log d=O(T_*r^\alpha)$ with $\alpha=1.5204054045\ldots$. Bounded signed coefficients require $r\gg(\log d)^{0.3967615678\ldots}$.

The conclusions concern the support needed for a good multiplier. They leave open the existence of a sequence giving zero liminf.

## 1. The extra information

Use the same dyadic tree of residues and $A,B,C,D$ types as [SparseMasks §1](SparseMasks.md#1-what-to-count). The letters refer to a node and its two children. An inactive node with zero or two active children has type A or B, respectively. An active node with one or two active children has type C or D. In a state $iUV$, the bit records root activity and $U,V$ are its children's types.

To test a root at modulus $b/8$ with $8\le b\mid B$ at a dyadic scale $B$ under the small-error hypothesis of [SparseMasks §1](SparseMasks.md#1-what-to-count), use coordinates $(\mu,\nu/\rho)$ throughout the local calculation, where $\rho=4B/b$. Order its eight great-grandchildren cyclically, with antipodal positions $j,j+4$ paired under each grandchild. Let $(x_j,y_j)$ be the difference of the two entries in each pair in these coordinates. With $a=5/2$, [SPARSE5 (3)](SPARSE5.md#2-signed-sparsity-forces-a-divisor) gives
$$
 y_j=x_{j+1}-a x_{j+2},\qquad
 (x_{j+4},y_{j+4})=-(x_j,y_j).
\tag{1}
$$
Cyclic rotation is allowed. Crossing the end just changes the sign of that difference. A type C pair has difference equal up to sign to its parent's vector. A type A pair has zero difference. For a local test one level further down, $b$ doubles and the second coordinate **doubles** since $\rho$ halves.

Starred states record four additional restrictions.

* In $1AD^\ast$ the two active grandchildren agree up to sign.
* In $0DD^\ast$ and $1DD^\ast$ all four grandchildren agree up to sign.
* $1CD^\ast$ records that the transition to $(1AC,1CC)$ or $(1AC,1CD)$ is forbidden, with $1AC$ on the C side. Section 2 proves when this restriction holds.

The unstarred states impose no extra conditions. In the recurrence of [SparseMasks §2](SparseMasks.md#2-a-finite-recurrence), make the following replacements.
$$
\begin{array}{c|c|c}
\text{state}&\text{original child states}&\text{use instead}\\\hline
1AC &(0AA,1AD)&(0AA,1AD^\ast)\\
1AD^\ast &(0AA,1DD)&(0AA,1DD^\ast)\\
0AB &(0AA,0DD)&(0AA,0DD^\ast)
\end{array}
$$
In the first case only one antipodal pair is occupied, so its entries are equal. In the second, just two pairs are occupied, and their sums agree up to sign by the incoming star. In the third, just two pairs are occupied and their sums cancel because they are the active children of a B node. The local rule forces equal entries within each of these pairs. This proves all three replacements.

## 2. Four equal vectors up to sign

Take $0DD^\ast$ or $1DD^\ast$ with grandchild vectors $\pm P$ for $P=(m,n)\ne0$. In the next transition the four grandchildren have type C or D. The two grandchildren of each parity belong to the same child.

**Three C pairs are impossible.** Rotate them to positions $0,1,2$. Then $(x_j,y_j)$ there are $eP,fP,gP$ for signs $e,f,g$. The first three equations of (1) give
$$
 en=(f-ag)m,\qquad fn=gm-a x_3,\qquad gn=x_3+aem.
$$
If $m=0$ then $n=0$. Otherwise elimination gives $e(1-2a^2)=g$, impossible.

**Two C pairs of opposite parity force stars on both child states.** Rotate the C pairs to positions $0,1$, with differences $eP,fP$. Then (1) determines the other differences $D_i=(x_i,y_i)$ as linear functions of $P$,
$$
 x_2=(fm-en)/a,\qquad x_3=(x_2-fn)/a,\qquad
 y_2=x_3+aem,\qquad y_3=(-e+af)m.
\tag{2}
$$
Each child now has one C and one D pair. Suppose one child uses a transition $(1AC,1CC)$ or $(1AC,1CD)$. Within its own list, the C side has an A pair and a C pair. The D side has at least one C pair. Rotate the A pair to position 0. The opposite C pair at position 2 has parent $\pm P$ in the old coordinates. Write $u,v$ for the new differences in the **new** coordinates. Then $u_0=v_0=0$, and after an overall sign change $(u_2,v_2)=(m,2n)$. Thus
$$
 u_1=am,\quad u_3=2n,\quad v_1=m-2an,\quad v_3=a^2m.
$$
The C pair on the D side, at position 1 or 3, must have parent equal up to sign in the old coordinates to one of
$$
 M_1P=(am,m/2-an),\qquad M_3P=(2n,a^2m/2).
$$
But its parent is one of the two entries of a D pair from (2), hence up to sign $QP=(P\pm D_i)/2$ with $i=2$ or $3$.

These descriptions cannot agree for $P\ne0$. In fact (2) gives
$$
 |Q_{11}|,|Q_{22}|\le1,\qquad |Q_{12}|\le1/3,\qquad |Q_{21}|\le2.
$$
For $Q\pm M_1$ the diagonal product is at most $-9/4$ and the off-diagonal product has magnitude at most $5/6$. For $Q\pm M_3$ the diagonal product has magnitude at most 1 and the off-diagonal product is at least $(2-1/3)(25/8-2)=15/8$. Both determinants are strictly negative. This proves the forbidden transitions for either child.

Consequently in $0DD^\ast$ and $1DD^\ast$, keep every transition involving a $1DD$ child unchanged. Among transitions without such a child only $(1CD,1CD)$ survives, and we replace it by $(1CD^\ast,1CD^\ast)$. At depth two all starred states use the initial cost of their underlying state. In particular the second local equation is only used when the next level exists.

## 3. Growth and the numerical bounds

With these changes let $F_d$ be the minimum cost obtained by the same recurrence, $A_d$ the minimum over the active states, and
$$
 H_q=F_{q+2}(0BB)+\min\{F_{q+2}(0AB),F_{q+2}(0BB)\}.
$$
Induction gives lower bounds for actual supports, since each recorded condition was necessary. The first activation still has the two child states used here.

| $q$ | $H_q$ | $A_{q+7}$ | $J=32\cdot 2^q$ | Largest covered $r$ |
|---:|---:|---:|---:|---:|
| 0 | 6 | 11 | 32 | 5 |
| 1 | 8 | 18 | 64 | 7 |
| 2 | 12 | 28 | 128 | 11 |
| 3 | 17 | 43 | 256 | 16 |
| 4 | 27 | 68 | 512 | 26 |
| 5 | 42 | 108 | 1024 | 41 |
| 6 | 66 | 172 | 2048 | 65 |
| 7 | 103 | 271 | 4096 | 102 |
| 8 | 164 | 425 | 8192 | 163 |

Let $\lambda>1$ solve $\lambda^5-\lambda^4-\lambda-2=0$. It lies between $1.57$ and $1.58$, and the polynomial increases for $t>1$. Put
$$
 x=1,\quad y=\lambda,\quad z=1/(\lambda-1),\quad
 w=2z/\lambda,\quad u=w/\lambda,\quad
 t=(u+z)/\lambda,\quad e=\lambda^2 .
$$
The table gives weights $v$ and the minimum sum of child weights for each state.

| States | Weight | Minimum sum |
|---|---:|---:|
| $0AA$ | 0 | 0 |
| $1AC$ | $x$ | $y$ |
| $1AD$ | $u$ | $w$ |
| $0AB,1AD^\ast$ | $y$ | $e$ |
| $0CC,0CD,1BC,1CC,1CD$ | $z$ | $x+z$ |
| $1CD^\ast$ | $t$ | $u+z$ |
| $0BB,0DD,1BD,1DD$ | $w$ | $2z$ |
| $0DD^\ast,1DD^\ast$ | $e$ | $w+z$ |

These minima follow by enumeration of the indicated transitions. In particular for the last row the comparison is $w+z<2t$ since $\lambda<1.58$ implies $\lambda^3<4$. The last column is $\lambda v$ by $\lambda^3=w+z$. Since $v\le F_2\le2v$, monotonicity and homogeneity give
$$
 \lambda^{d-2}v\le F_d\le 2\lambda^{d-2}v,
 \qquad (y+w)\lambda^q\le H_q\le2(y+w)\lambda^q
 <\lambda^{q+5}\le A_{q+7}.
$$
Here $2(y+w)<\lambda^5$ follows already from $1.57<\lambda<1.58$.

Apply [SparseMasks §§4–5](SparseMasks.md#4-divisibility-and-the-unrestricted-term-count) with these bounds. For $r<H_q$, dyadic $B\ge512\cdot 2^q$ and $\|dX_s\|\le5^{-(4B+1)N}$, they give $5^{NB/2^q}-1\mid d$. Choosing $q$ least with $r<H_q$ gives $\alpha=\log 2/\log\lambda$ and the signed digit exponent $1/(1+\alpha)$ via the backward-gain lemma for $5\nmid d$. For each integer $0\le q\le8$, $r<H_q$ and $D\ge256N(J+1/2)$, the same rank argument gives
$$
 \inf_{s\ge0}d\|dX_s\|\ \ge\ \tfrac12\,5^{-16T_*}d^{1/(2J+1)} .
$$
The count makes no assertion of optimality.

## 4. Counting original terms at the endpoint

Two extra restrictions at finite depth improve the cutoff. The growth estimate in §3 does not need either of them.

### Cancellation at an inactive root

Suppose the root state is $0CC$ or $0CD$ and a C side leads to $1AC$. Rotate its two antipodal pairs to positions 0 and 2, with A at 0. Let $P\ne0$ be the parent of the C pair at 2. From (1), up to an overall sign the differences at 1 and 3 are $U_1P,U_3P$ with
$$
 U_1=\begin{pmatrix} a&0\\1&-a\end{pmatrix},\qquad
 U_3=\begin{pmatrix} 0&1\\a^2&0\end{pmatrix}.
$$
These are computed at the current level, so the second coordinate is still divided by $\rho$. Both matrices square to $a^2 I$.

* For $0CC$ exclude the transition to $1AC,1BC$ in either order. The B parent vanishes. Inactivity at the root requires $P\pm U_iP=0$, impossible since $a^2\ne1$.
* For $0CD$ exclude $(1AC,1CC)$. Inactivity requires $(I+eU_1+fU_3)P=0$ with signs $e,f$. The determinant is $1-2a^2-ef\ne0$.
* For $0CD$ replace $(1AC,1CD)$ by $(1AC,1CD^\ast)$. Indeed let $V=\pm U_iP$ be the other C parent and let $j$ be the unused index among $1,3$. The D parent equals $-P-V$ and its difference is $\pm U_jP$. Each of its two entries therefore equals, up to sign,
$$
 QV=\tfrac12(I+eU_i/a^2+fU_jU_i/a^2)V
$$
for some signs $e,f$, using $P=\pm U_iV/a^2$. Direct multiplication gives the same bounds on the four entries of $Q$ as in §2. The forbidden next transitions would require $QV=\pm M_1V$ or $\pm M_3V$ by exactly the calculation with $u,v$ in §2. The determinant bounds again exclude both.

### When a single summand cannot suffice

At **any** endpoint $b\mid B$, a residue containing just one original term has $|\nu_b|\le4|\mu_b|$ by the fixed boundary weight $|z_i|\le4$ of [SPARSE5 §1](SPARSE5.md#1-freely-placed-ordinary-digits). Take a local group of eight endpoint residues with at least one C pair and all pairs of type A or C. If every active residue in this group had just one term then
$$
 \|y\|_\infty\le (4/\rho)\|x\|_\infty\le\|x\|_\infty.
$$
Here $x,y$ are the normalized differences in (1). At least one C pair forces $x\ne0$ under the singleton assumption. But (1) and the reverse triangle inequality give $\|y\|_\infty\ge(a-1)\|x\|_\infty=\tfrac32\|x\|_\infty$. Thus the number of original terms in this group exceeds its number of active leaves by at least one.

Write $G_d$ for the recurrence with the extra cancellation rules above. Use $G_2=F_2$. In forming $G_3$ add one to the cost of each candidate transition for which the four grandchild types are all A or C and some C occurs. For every larger depth minimize the sum of the two child costs over allowed transitions. This charges **only the bottom groups of eight**. They are disjoint, and each original term has a unique endpoint residue, so induction gives a lower bound on the number of original terms. A residue with inactive sum can absorb additional terms without invalidating the lower bound.

Put $\widetilde H_q=G_{q+2}(0BB)+\min\{G_{q+2}(0AB),G_{q+2}(0BB)\}$ and $\widetilde A_d=\min_{s\text{ active}}G_d(s)$.

| $q$ | $G_{q+2}(0BB)$ | $G_{q+2}(0AB)$ | $\widetilde H_q$ | $\widetilde A_{q+7}$ | Largest covered $r$ |
|---:|---:|---:|---:|---:|---:|
| 0 | 4 | 2 | 6 | 14 | 5 |
| 1 | 5 | 4 | 9 | 22 | 8 |
| 2 | 8 | 6 | 14 | 36 | 13 |
| 3 | 12 | 8 | 20 | 56 | 19 |
| 4 | 20 | 14 | 34 | 86 | 33 |
| 5 | 32 | 22 | 54 | 136 | 53 |
| 6 | 48 | 36 | 84 | 216 | 83 |
| 7 | 80 | 56 | 136 | 344 | 135 |
| 8 | 128 | 86 | **214** | 542 | **213** |

In the first activation argument, use the endpoint $2^q b$ for a first activation at $8\le b\le B/2^q$. In the early case use $512\cdot 2^q$, starting at modulus 4. These endpoints divide $B$, and both tests use the original $z_i$ at scale $B$. The bounds now count terms directly. In particular the entry 214 need not represent 214 distinct occupied residues. The argument of §3 applies for each $0\le q\le8$ with $r<\widetilde H_q$. At $q=8$ this proves the stated power estimate through 213 terms.

## Verification

Run the [standard-library checker](vector_masks5.py) with the command below. The [log](vector_masks5.txt) contains both tables.

~~~text
python -B lifting/vector_masks5.py
~~~

It checks all 64 determinants in §2 and all 32 additional determinants in §4 over the rationals. Independently, it forms (1) directly, including all rotations and signs, and verifies full column rank modulo 37 for 144 one-level and 2,048 two-level systems. This proves full rank over the rationals because all denominators are units modulo 37. The 152 weight comparisons use integer polynomial reduction and a rational isolating interval for $\lambda$. An independent ordered recurrence considers 42 marked masks and all 256 bottom layers, reproducing the §3 counts through depth 40 and the §4 counts through depth 15. The checker assumes the original Fourier and carry identities and does not rerun the separate rank calculation on the digit word.

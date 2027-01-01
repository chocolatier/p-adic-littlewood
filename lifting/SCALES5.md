# Dyadic lattices for the original word at 5

This research draft uses the notation of [the witness calculation](WITNESS5.md). All products use the original ordinary digits $0,2,3$. In particular $A$ below is a block integer, not a signed lift.

## 1. A finite minimum converging to the exact liminf

For $N=2^k$, $Z=5^N$, $D=Z^4-1$, put $A=A_N=W(2N,4N)$. For $0\le t\le N$ use the rank-two lattice
$$
 \Lambda_{N,t}=\{(d,r)\in\mathbb Z^2:
   r\equiv Ad\bmod D,\quad r\equiv-2d\bmod 5^t\}.
$$
It has index $5^tD$ since the moduli are coprime. One can either vary $t$ or take $t=\min(N,v_5(r+2d))$ for each pair satisfying the first congruence. Define
$$
 m_N=\min_{\substack{0\le t\le N,\ (d,r)\in\Lambda_{N,t}\\1\le d\le 2Z^3,\ 5\nmid d}}
       \frac{d|r|}{5^t D}.
$$
This is finite to compute since one needs only the least absolute residue of $r$ for each $t,d$. The factor 2 at the upper cutoff includes the size of the original witness. Then
$$
 \boxed{\quad \lim_{k\to\infty} m_{2^k}=L_5(x).\quad}
\tag{6}
$$

The size restriction matters. [The inverse construction](INVERSE5.md#4-forcing-a-backward-gain-with-the-least-possible-remainder) gives rational scores tending to zero with $r=-3N$ outside this range. At those same vectors the true scores tend to infinity. [FINITE5](FINITE5.md) proves the uniform lower threshold $|r|\ge5^{(N+t)/2}\exp(-K\sqrt N)$ for bounded true scores.

**Proof.** In [equation (4) of the witness calculation](WITNESS5.md#4-the-256-digit-rational-block), the admissible $r$ correspond bijectively to all integer centers at shift $2N-t$. Replacing the rational product by the true product changes each value by at most $8Z^3/D$ at the stated height cutoff. Hence $m_N$ differs by at most this much from the actual minimum over shifts $[N,2N]$ and the same denominators. That actual minimum is at least $L_5(x)$ because each finite prefix recurs arbitrarily far out. More explicitly, the score at any fixed multiplier and shift is a limit of scores at cofinal shifts, so $L_5$ equals the infimum over all shifts and multipliers prime to 5.

Fix any such shift and multiplier and any precision. Its required finite digit block returns with a fixed step, hence inside $[N,2N]$ for **every** sufficiently large $N$. The multiplier is then below the cutoff. This bounds the limsup by each fixed product, proving (6). There is no independence or randomness assumption. In particular an upper bound on $m_N$ that tends to zero would suffice. The convergence is qualitative and a long finite run of decreases is insufficient.

### Evidence and how to reproduce it

The [search](seek5.rs) uses cuts $t_0=0,11,22,\ldots$ and the continued fractions of
$$
 y=\frac{A+D W(2N-t_0,t_0)}{5^{t_0}D}.
$$
The search tracks the preceding ten digits on each fraction and uses the backward congruence to recover the other cuts. Euclidean steps are batched from leading bits when their quotients agree for the entire uncertainty interval. Only positive hits are used. The [exact Python checker](lattice5.py) recomputes a selected convergent from its index, computes the maximal admissible depth capped by $N$, then verifies the strict bound twice. Once it uses the rational block with the analytic error. Separately it uses a fresh finite prefix and a closed interval containing every continuation. There is no assertion of exhaustive optimality in the large search.

| $N$ | $t_0$ | Convergent index | Extra depth | Final shift | Digits of $d$ | Floor of inverse score |
|---:|---:|---:|---:|---:|---:|---:|
| 64 | 0 | 263 | 7 | 121 | 193 | 21,696,637 |
| 2,048 | 693 | 3,993 | 9 | 3,394 | 2,956 | 45,036,095 |
| 2,048 | 1,485 | 4,230 | 7 | 2,604 | 3,176 | 61,536,689 |
| 4,096 | 1,837 | 7,303 | 6 | 6,349 | 5,341 | 76,039,002 |
| 8,192 | 1,837 | 28,161 | 9 | 14,538 | 20,766 | 132,253,763 |
| 16,384 | 3,795 | 73,146 | 5 | 28,968 | 53,969 | 491,695,192 |
| 16,384 | 8,371 | 1,347 | 2 | 24,395 | 957 | 2,933,279,097 |
| 32,768 | 17,292 | 49,219 | 7 | 48,237 | 36,090 | 3,400,686,747 |

These are selected vectors in the lattices. The 53,969-digit one lies above the convenient cutoff in (6) and uses the individual estimate in (4). The last one gives the infinite family
$$
 q_j=5^{48237+524288j}d,\quad j\ge0,\qquad
 \sup_j q_j |q_j|_5\|q_jx\|<1/3400686747.
$$
The [log](lattice5.txt) includes the widths and return steps. An independent [Lean kernel proof](LaiFive.lean) uses a longer prefix of 131,072 digits and the same multiplier. It proves the liminf inequality using a factorial return step, so it needs no assertion about the smallest return time. The stronger statement at the displayed smaller step follows from the digit check in Python.

The **957-digit case** is useful for comparing the walls. Its 969 raw columns contain 763 nonzero residues. Its carries run from 571 to 618. At shift 24,408 the same multiplier yields a convergent with next digit 1 and backward depth 13. At shift 24,395 the next partial quotient is 2,933,279,096. This differs by one from the floor of the inverse score.

There is no polynomial of degree at most 956 representing this multiplier with just one nonzero raw column modulo 5. Indeed the leading order-957 Hankel minor of the input is 1. The [stored relation](strong5.json) of length 963 annihilates the 1,925 input letters in every allowed position. Padding into each of six consecutive offsets gives six left-null rows for the $969\times957$ matrix. Every column of those six rows is nonzero in at least one row, excluding every one-place output. [The exact checker](compact5.py) verifies this directly. The [integer table](strong5.csv) and [cut log](compact5.txt) permit comparison with the original witness. The larger score gain cannot be explained by retaining its one-pulse representation.

The [complete four-column search](FOUR5.md) strengthens this to a classification at every power of 5. The [signed carry calculation](BALANCE5.md) includes a full integer trace for the 36,090-digit case as well.

## 2. The rational blocks are related across scales

The [integral descent](DESCENT5.md) uses this relation to remove a full layer, with explicit inverse maps. Its smaller continued fraction reproduces two of the large next digits in §1.

Define $K(Y)=-Y^3+3Y^2-2$. Then
$$
 A_{2N}\equiv (Z^4+1)Z^2 A_N+K(Z)\pmod{Z^8-1}.
\tag{7}
$$
The first half of the new block is the two-$N$ rotation of the old one. The last two comparisons needed for the rotation are $a(3)=a(7)$ and $a(4)=a(8)$. Subtract the first half from the second. Only the $N$-grid can contribute, where the differences are $-1,3,0,-2$. This gives (7).

In fact for all $k\ge2$,
$$
 \gcd(A_N,D)=3N.
\tag{8}
$$
Here are details, since forgetting this divisor changes the inverse lattice. From $A_1=65$, $K(Z)=-(Z-1)(Z^2-2Z-2)$ and $Z\equiv1\bmod4N$, (7) gives $A_N\equiv N\bmod2N$ by induction. The valuation of $D$ at 2 is $k+4$ by repeated squaring. For the odd part of $5^4-1=624$, $A_4\equiv33\cdot4\bmod39$ and $Z\equiv1\bmod39$ for $k\ge2$, so $A_N\equiv33N\bmod39$. This contributes just 3.

The other factors of $D$ are $E_i=Y^4+1$ with $Y=5^{2^i}$ and $0\le i<k$. Their odd parts are pairwise coprime and prime to 39. With $m=2^{k-i-1}$, (7) gives
$$
 A_N\equiv
 \begin{cases}
 P_2(Y)=-Y^3+3Y^2-2 & k-i=1,\\
 P_1(Y)=2Y^3-5Y^2-1 & k-i=2,\\
 (m/2)P_0(Y)=(m/2)Y^2(2Y-5) & k-i\ge3
 \end{cases}
 \pmod{E_i}.
\tag{9}
$$
For the first transition $Z=Y^2$, then $Z=Y^4\equiv-1$, then $Z\equiv1$ at all remaining transitions. The three inverse identities $P_j V_j\equiv Q_j\bmod(Y^4+1)$ use the following polynomials, listed in increasing powers.

| $j$ | $Q_j$ | Coefficients of $V_j$ |
|---:|---:|---|
| 0 | 641 | $(-20,-8,125,50)$ |
| 1 | 386 | $(-23,-14,67,24)$ |
| 2 | 146 | $(-23,-11,-37,-5)$ |

Among odd primes, only $641,193,73$ respectively can interfere. The orders of 5 are $64,192,72$ respectively, by direct powering. A prime dividing $E_i$ must have order $2^{i+3}$. This leaves only 641 at $i=3$, where $Y\equiv256\bmod641$ and $2Y-5$ is nonzero. This proves (8).

### A second, inverse description

Let $g=3N$, $L=D/g$, $I=(A/g)^{-1}\bmod L$ and $\beta_k=I/L$. Put $r=gR$. The relation $r\equiv dA\bmod D$ is exactly
$$
 d=IR-LP,\qquad d|r|/D=|R|\cdot|\beta_k R-P|.
$$
Keep $d>0$. For the extra depth the required congruence is
$$
 (g+2I)R-2LP\equiv0\bmod5^t.
$$
This reverses the roles of a small block remainder and the multiplier. The new rational slope has a bounded-denominator correction to a weighted sum of dyadic layers. For $j$ chosen by (9) let $b_0=b_1=36$, $b_2=18$. Then
$$
 \beta_k+\sum_{i=0}^{k-1}\frac{b_j4^i V_j(5^{2^i})}{Q_j E_i}
 \quad\in\quad\frac1{208\cdot641\cdot193\cdot73}\mathbb Z .
\tag{10}
$$
**The shared factor 641.** Write $F_i=E_i/2$ and $C=641\cdot193\cdot73$. Although the $F_i$ are pairwise coprime, $641\mid F_3$ and hence $641\mid L$ as soon as $k\ge4$. In the term with $i=3$ the denominator $Q_0=641$ first occurs at $k=6$. At $Y=5^8\equiv256\bmod641$ we have $P_0(Y)\equiv517\not\equiv0\bmod641$. Reducing $P_0(Y)V_0(Y)\equiv641\bmod E_3$ modulo 641 gives $641\mid V_0(5^8)$. This cancels the extra factor 641 in that term. No other odd factor of any $Q_j$ is shared with any $F_i$, by the order calculation above.

Here is the full congruence with the denominators cleared. We have $L=208\prod_{i<k}F_i$. Multiply the left side of (10) by $LC$, obtaining the integer
$$
 U=CI+\sum_{i<k} H_i V_j(Y)\frac{L}{E_i},
 \qquad H_i=\frac{C b_j4^i}{Q_j}\in\mathbb Z .
$$
Indeed $b_1,b_2$ are even and $L/E_i=104\prod_{a\ne i}F_a$. Fix $i$. All other summands vanish modulo $F_i$. Write $A\equiv a_jP_j(Y)\bmod E_i$ as in (9), with $a_0=m/2$ and $a_1=a_2=1$. Since $D/E_i\equiv-2m\bmod E_i$ and $2m a_j b_j4^i=g^2$, we get
$$
 g^2(A/g)U\equiv g^2 C+H_i V_j(Y)A(D/E_i)
 \equiv g^2 C-2m a_j H_i Q_j=0\pmod{F_i}.
$$
Both $g$ and $A/g$ are units modulo $F_i$ by $g=3N$, $F_i$ odd and prime to 3, and (8). Hence $F_i\mid U$, including at $i=3$. This calculation never divides by $C$ or $Q_j$ modulo $F_i$. Only the pairwise coprimality **among the $F_i$** is used to conclude $L/208\mid U$, proving (10).

This identifies the exact distribution of scales in the inverse rational. The weights $4^i$ matter. Convergence of a subsequence of $\beta_k$ modulo a fixed rational grid alone gives no bound at the resolution needed for (6).

## 3. Why stretching the whole witness fails

For every $m=2,4,8,\ldots$ one has
$$
 1\le d<5^{192m+1}\quad\Longrightarrow\quad
 \|dX_{121m}\|>5^{-202m}.
\tag{11}
$$
This allows the multiplier to be **completely redesigned** at the new scale. The original witness beats the target at $m=1$. The statement asks for all ten extra columns to scale too. It leaves open a growing gain of smaller order.

Here is the large-scale proof. Suppose the inequality fails, put $Z=5^m$ and use ordinary multiplier digits $q_i$ padded through index $192m$. Let $C_j$ be the integer carries toward the nearest center through column $202m$. The exact tail formula of [the witness note](WITNESS5.md#2-integer-carries-and-the-number-walls) gives
$$
 |C_j|\le B_m=3(192m+1)+1.
$$
Group $b_\ell=\sum_{r=0}^{m-1}q_{\ell m+r}5^r$ with missing digits set to zero. Define
$$
 g_i=a(121+i)-a(125+i),\quad
 G_{j\ell}=g_{j+\ell}\quad (1\le j\le198,\ 0\le\ell\le192),
 \qquad v_j=C_{jm}-C_{(j+4)m}\quad(0\le j\le198).
$$
Sum the carry recursion over the $m$ columns ending at $jm$, with weights $5^r$ on column $jm-r$, and subtract the analogous sum four blocks later. The input differences vanish off the $m$-grid. On it the multiplier digit must have index $\ell m+r$. Consequently
$$
 G b=Z V-W,\qquad V=(v_0,\ldots,v_{197})^t,\quad W=(v_1,\ldots,v_{198})^t .
\tag{12}
$$
This is an exact identity over the integers, including the boundary carries.

The leading order-194 Hankel determinant of $g$ is 2 modulo 5 by [the wall calculation](witness5.py). It follows that $G$ has column rank 193 and the extended $197\times194$ version has column rank 194. Pick 193 independent rows of $G$ and successively adjoin each unused row. Their signed order-193 minors give five integer left-null vectors spanning the entire left kernel over $\mathbb Q$. Each has at most 194 entries in its support. Every entry has absolute value at most $(9\cdot193)^{193/2}$ by Hadamard, since $|g_i|\le3$. For each such vector $h$, (12) gives
$$
 Z h^t V=h^t W,\qquad
 |h^t W|\le 194\cdot2 B_m(9\cdot193)^{193/2}<5^m
$$
for $m\ge512$. The last strict inequality is checked by squaring at 512, and the right side grows faster thereafter. Thus both $V,W$ lie in the image of $G$ over $\mathbb Q$.

Write $V=G u$, $W=G w$. The identity $V_{j+1}=W_j$ for $1\le j\le197$ says the extended matrix annihilates the coefficients of $T u(T)-w(T)$, with vectors read as polynomials in increasing order. Full rank gives $w(T)=T u(T)$. Now $b=Zu-w$, whence $d=b(Z)=0$. This contradiction proves the claim for the large scales.

For $m=2,4,\ldots,256$ take $B=5^{394m+5}$ and let $V/B$ be the exact prefix at shift $121m$. [The independent finite check](dilate5.py) finds adjacent convergents with denominators $q<5^{192m+1}\le q'$. It verifies determinant $\pm1$ and opposite signed residuals. Every positive denominator below $5^{192m+1}$ has absolute residual against $V/B$ at least that at $q$. Indeed the two convergent vectors form an integer basis. If the second coefficient is nonzero, the coefficients need opposite signs to meet the denominator cutoff, so the residuals add in absolute value. The first coefficient cannot vanish. Subtracting the worst possible continuation error $5^{192m+1}/B$ still gives a strict lower bound greater than $5^{-202m}$. [The log](dilate5.txt) includes a positive control at $m=1$.

The argument with (12) applies to other periodic-off-grid words whenever the two rectangular rank requirements hold, with the appropriate grid period and entry bound. It shows how exact bounded carries turn into simultaneous linear constraints after sampling at a dyadic spacing.

## 4. A more flexible obstruction for multipliers built out of separated blocks

**Extended certificate.** The [32768 run](filter5-32768.txt) checks 28,987,490,385 unit minors. Every occurrence of the cutoff 8192 in this section can be replaced by 32768, taking the coverage length $L=65536$ in the checker. The proof and constants are unchanged. The [projective count](ProjectiveMasks.md) uses the extended cutoff.

The next statement covers scaling the **digits** of the witness even when no linear improvement is requested. In particular, inserting increasingly long strings of zeros or constant digits between fixed blocks cannot preserve a bounded product at suitable dyadic spacings.

**Claim.** Let $m\to\infty$ through powers of two, $Z=5^m$, and suppose
$$
 hd=B(Z)>0,\qquad B(T)=\sum_{i=0}^{l} b_i T^i\in\mathbb Z[T],\qquad
 5\le l\le8192,\quad b_l\ne0,
 \quad H=\max_i |b_i|=o(Z^{1/8}).
$$
Here $d,h$ are positive integers and the coefficients may change with $m$. For every sufficiently large such $m$,
$$
 \boxed{\qquad \inf_{s\ge0}d\|dX_s\|\ \ge\ \frac{Z^{7/8}}{8h^2}.\qquad}
\tag{13}
$$
In particular a divisor $h=5^{o(m)}$ or even $o(Z^{7/16})$ cannot make this construction work. For $1\le l<5$ replace $m$ by $m/2^r$ and $B(T)$ by $B(T^{2^r})$ for the smallest $r$ with $2^rl\ge5$. This also excludes subexponential coefficient heights and divisors in these degrees. Forcing exact equality of every stretched digit or carry is unnecessary.

The numerical degree 8192 is from a **finite rank certificate**. The reduction works in any bounded range of degrees for which the indicated ranks are proved.

### The certificate on the original digit word

For every $u\ge0$ and $4\le l\le8192$ there is no nonzero rational polynomial $Q$ of degree at most $l$, divisible by $T^4-1$, for which the first $l-1$ strictly negative coefficients of
$$
 Q(T) F_u(T),\qquad F_u(T)=\sum_{j\ge1}a(u+j)T^{-j},
$$
are zero. Indeed write $Q=(1-T^4)P$, $\deg P\le l-4$. Put $v_i=a(u+i)-a(u+i+4)$. The matrix in question is $(v_{j+i})_{1\le j\le l-1,\ 0\le i\le l-4}$. Combine row $j$ with the next two rows with coefficients $1,10398781207223,1852709019568819$ for $1\le j\le l-3$. The result is square and Hankel.

[The modular checker](filter5.rs) verifies that the determinant of every resulting matrix is a unit modulo $2^{61}-1$. A unit after row combination proves full column rank for the original rectangular matrix over $\mathbb Q$. The constants for row combination only matter through the verified units. No probabilistic inference is used. The Hankel update is the determinant identity
$$
 H_{j+1}(i)H_{j-1}(i+2)=H_j(i)H_j(i+2)-H_j(i+1)^2
$$
with $H_0=1$. The code checks the inverse of the product of every row before batch inversion. Every divisor is therefore a unit. All multiplications before reduction use 128-bit integers. With $L=16384$ every needed input segment has length at most $L$. It contains at most one multiple of $L$. Center a $2L-1$ segment around the next multiple after the shift, using the four classes modulo $4L$ and the nine possible hole choices of [the prefix argument](WITNESS5.md#3-exact-optimum-at-the-size-of-the-witness). These segments include every required shift. The [full run](filter5.txt) checks 1,811,054,673 square minors.

### Why the low layers force the factor even after real evaluation

Assume the strict reverse of (13). Split $s=um+v$ with $-m/8<v\le7m/8$, $u\ge0$, and put $\eta=5^{\max(v,0)}$. Since $|B(Z)|\ge Z^l/2$ for large $m$, moving a possible negative shift to the integer center gives an integer $c$ with
$$
 |\eta B(Z)5^{um}x-c|<\tfrac14 Z^{1-l}.
\tag{14}
$$
In detail the left side is $h5^{\max(-v,0)}\|dX_s\|$ at that center. Put $D(T)=T^4-1$, $D=D(Z)$. The low layers with indices not divisible by $m$ have period $4m$. Hence
$$
 5^{um}x=I+\frac{A'}{D}+F_u(Z)
$$
for integers $I,A'$, using just the low layers in $A'$. Write $P(T)$ for the polynomial part of $D(T) B(T)F_u(T)$. The remaining tail at $Z$ is $O_l(H/Z)$. Since $\eta\le Z^{7/8}$ it contributes $o(1)$ after multiplication by $\eta$. Multiply (14) by $D$. The right side is at most $1/4$ for $l\ge5$, so the integer part must be exactly zero. As $5$ is a unit modulo $D$, this gives
$$
 D\mid B(Z)A'+P(Z).
\tag{15}
$$

For $r=1,2,3$, let $Y=5^{m/2^r}$ so $Z=Y^{2^r}$. Modulo $Y^4+1$ the numerator $A'$ is the reduction of a polynomial with bounded coefficients whose **odd-degree part** is
$$
 Z^u\,2^{r-1}Y^3\pmod{Y^4+1}.
$$
In fact use the layer series $H_0(T)=T^3(2T^4+3)/(T^8-1)$, so $A'$ is congruent modulo $D$ to $Z^u\sum_{2^i<m}D H_0(5^{2^i})$. Layers below $m/2^r$ have period dividing $4m/2^r$ and their terms vanish modulo $Y^4+1$. At that layer $D/(Y^8-1)$ reduces to $2^{r-1}$ and $2Y^4+3$ reduces to 1. All higher terms use only even powers of $Y$ and there are at most two of them. The exponent $u$ is immaterial to coefficient heights since powers reduce to monomials up to sign.

Reduce the expression in (15) formally modulo $Y^4+1$ before evaluation, to degree at most 3 in $Y$. Its coefficients are $O_l(H)=o(Y)$ uniformly in $u$. Its value is a multiple of $Y^4+1$, so must be zero, and then every coefficient vanishes by dominance of the highest nonzero term. The odd-degree part forces $B(Y^{2^r})$ to vanish in the quotient, since $Z^uY^3$ is a unit and $P(Z)$ has only even powers. For $r=1,2,3$ these identities respectively give
$$
 T^2+1\mid B(T),\qquad B(-1)=0,\qquad B(1)=0.
$$
Thus $T^4-1\mid B(T)$.

Now the periodic low part in (14) is already integral after multiplication. The fractional Laurent tail of $\eta B(Z)F_u(Z)$ is $O_l(\eta H/Z)=o(1)$, so (14) bounds that very tail. If its first nonzero coefficient before the factor $\eta$ were at an index $j\le l-1$, its integer magnitude would be at least one and the subsequent terms would contribute only $O_l(H/Z)$ relative to $Z^{-j}$. The tail would have magnitude at least $\tfrac12 Z^{1-l}$, impossible. The first $l-1$ coefficients therefore vanish, contradicting the rank certificate. This proves (13).

For instance both $Q(5^m)$ and $Q'(5^m)$ from [the original witness](WITNESS5.md) have degree 192 with bounded coefficients. The true products diverge uniformly over **all shifts** for either method of spacing the digits. The one field pulse survives at the corresponding location, while its integer approximation fails. The estimate leaves open dense, changing multipliers such as those in §1.

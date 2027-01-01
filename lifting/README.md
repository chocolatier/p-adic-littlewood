# What carries do to the function-field counterexamples

For the **ordinary $0,2,3$ lift at 5**, start with the [catalogue](../CATALOGUE.md#b-the-base-5-lift) and [definition](WITNESS5.md). [LaiLower](LaiLower.lean) proves $L_5(x)<1/231470270276$. [THREE-AGAIN5](THREE-AGAIN5.md) gives $L_5(x)<1/1244398355342$ by integer replay and a digit return. The zero question is open.

* [PARENT5 §6](PARENT5.md#6-a-test-on-denominators-only) reduces a sufficient condition to valuations inside a size window. [DOUBLING5](DOUBLING5.md) locates the endpoint hits outside it. [VISITS5](VISITS5.md) explains the additional recurrence needed in the middle.
* For the original witnesses use [SCALES5](SCALES5.md), [DESCENT5](DESCENT5.md) and [STREAM5](STREAM5.md). For failed transfer and sparsity arguments see [FINITE5](FINITE5.md), [SPARSE5](SPARSE5.md) and [DUAL-SPARSE5](DUAL-SPARSE5.md). The [pulse](PULSES5.md), [balancing](BALANCE5.md) and [wall](FOUR5.md) records preserve the computations.
* [Substitutions](substitutions/README.md), [directions](DIRECTIONS5.md) and [frames](FRAMES5.md) require their own coding or basis hypotheses. The base-5 digits alone supply no such continued-fraction coding.

**Research note.** The main example below is the very same signed automatic word on the two sides. For primes $p\equiv3\bmod 4$ it gives a counterexample over $\mathbb F_p((t^{-1}))$, yet its real base-$p$ evaluation satisfies the conjecture. For every odd characteristic we also give a construction with this contrast using ordinary digits $0,1,2$. This second example changes the word for $p\equiv1\bmod4$. For the original higher-order Lai–Sprang words we prove a limitation of the dyadic periodic approximation method.

**The part that transfers.** For all these words, even the unchanged higher-order examples, the field bound gives
$\inf_{u\ge0}d\|d\,p^u x_p\|\ge\exp(-K\sqrt{\log d})$
for large $d$. See the [transfer theorem and converse](TRANSFER.md). Carries can destroy a positive lower bound while leaving the irrationality exponent equal to 2 uniformly across the orbit. The [carry law](CARRIES.md) explains this distinction in regular paperfolding.

The elementary real theorem for regular paperfolding at odd primes is [checked in Lean](Paperfolding.lean). The generalizations and carry distribution below are mathematical arguments with [exact regression tests](check.py). No assertion of priority or of the general real conjecture is intended.

## 1. Which lift?

For a prime $p$, put $S_p(q,x)=q|q|_p\|qx\|$ for $q\ge1$. We ask whether $L_p(x)=\liminf_{q\to\infty}S_p(q,x)$ is zero. Take the polynomial prime $P(t)=t$ and use $b=p$ as the real base. This is the choice for which a multiplication by the prime shifts digits on both sides. For a bounded integer sequence $a$ compare
$$
F(t)=\sum_{j\ge1}(a_j\bmod p)t^{-j},\qquad x_b=\sum_{j\ge1}a_j b^{-j}.
$$
The normalization $|t|=2$ in the papers is immaterial for deciding positivity of the infimum. General $P$ in the function field follows by composition [Lai–Sprang, Lemma 2.1](https://arxiv.org/pdf/2606.00633#page=3). In real arithmetic $P(b)$ need not even be a power of the chosen prime. Composition before reducing coefficients and evaluation of a digit lift after reduction can differ.

There is no unital ring map from $\mathbb F_p$ to $\mathbb R$. The choice of representatives matters dramatically. Given **any** desired digit word $w$, set $w_0=a_0=0$ and replace $a_j$ by $a_j+p(w_{j-1}-a_{j-1})$. These bounded integers have the same residues and evaluate at $p$ to exactly $\sum w_j p^{-j}$. If both words are 2-automatic this construction even preserves 2-automaticity. Consequently a claim about all bounded lifts would cover every fractional part. We fix the representatives explicitly.

A rational affine change $y=(A x+B)/C$ with integers $A,B,C$ and $C>0$ preserves $L_p=0$ since $S_p(Cq,y)\le C|A|S_p(q,x)$, and conversely when $A\ne0$. Thus every two-symbol recoding of the signed paperfolding example works. For three symbols the distinction between signed and least nonnegative representatives can matter.

[Lai and Sprang, Theorem 1.2](https://arxiv.org/pdf/2606.00633#page=2) give counterexamples in every odd characteristic. Write $r=v_2(p-1)$, $h=2^r$ and $M=h/2$. At $P=t$ the sum of the powers $\zeta^j$ over the roots of $\zeta^M=-1$ is zero unless $M\mid j$, and otherwise equals $M(-1)^{j/M}$. Expanding their series gives
$$
\Lambda(t)=M\sum_{\ell\ge0}\frac{(t^{2^\ell})^{h-1}}{(t^{2^\ell})^h+1},
\qquad f_h(2^\ell u)=
\begin{cases}
(-1)^{(u-1)/h}& u\equiv1\bmod h,\\
0&\text{otherwise}
\end{cases}\quad(u\text{ odd}).
$$
The coefficients are $M f_h$. These words are 2-automatic. The base of the automaton is 2, regardless of the field characteristic. For $h=2$ this is regular paperfolding [Adiceam–Badziahin, §1.3](https://arxiv.org/pdf/2509.12826#page=5). The earlier characteristic-three example uses the alphabet $\{0,1\}$.

## 2. The approximation at the threshold

We use the following form of the reduced-period idea of [Blackman, Kristensen and Northey, Theorem 2.3](https://arxiv.org/pdf/2306.09853#page=4). It works with signed integers as well. Set $X=\sum_{j\ge1}a_{u+j} b^{-j}$, $D=b^n-1$ and $W=\sum_{i=1}^n a_{u+i} b^{n-i}$. If the first $m$ digits after this block match its beginning, with periodic continuation understood, then
$$
DX-W=\sum_{j\ge1}(a_{u+n+j}-a_{u+j})b^{-j},\qquad
|DX-W|\le\frac{R}{b-1}b^{-m},
$$
where $R$ bounds the diameter of the alphabet. For any positive $G\mid\gcd(D,W)$ the choice $q=b^u D/G$ gives, when $b=p$,
$$
S_p(q,x_b)\le\frac{R}{p-1}\frac{p^{n-m}}{G^2}.
\tag{1}
$$
One factor $G$ comes from decreasing the multiplier. The other comes from dividing the integer error. In particular $m=n-1$ suffices if $G$ grows. This is one letter *short* of a square. Equivalently the useful quantity for a search is $m-n+2\log_p G$. It must stay bounded above over all factors of an irrational counterexample. The same bound holds for $b=p^e$ with the corresponding base in (1).

### Regular paperfolding, every odd prime

Let $f=f_2$ and take the signed evaluation
$$
x_b=\sum_{j\ge1} f(j)b^{-j}=\sum_{i\ge0}\frac{b^{2^i}}{b^{2^{i+1}}+1}.
$$
Set $N=2^k$, $z=b^N$, $n=2N$, $u=N$. The low layers $i<k$ are periodic of period dividing $2N$. The remaining entries occur only at multiples of $N$ and read $f(1),f(2),\ldots=1,1,-1,1,1,\ldots$. Thus $a_{N+j}=a_{3N+j}$ for $1\le j<2N$, and the next comparison differs by 2.

For $b$ odd the integer $W$ of this block is divisible by $N$. Indeed $D=z^2-1$ is divisible by $2N$, each $b^{2^{i+1}}+1$ has exactly one factor of 2, and $z-1$ is divisible by $N$. The low layers contribute multiples of $N$ because their denominators divide $D$ and the upper two letters contribute $z-1$. Explicitly, modulo $D$,
$$
W\equiv z\sum_{i<k} \frac{D b^{2^i}}{b^{2^{i+1}}+1} + z-1.
\tag{2}
$$
Therefore
$$
\boxed{\quad q_k=p^N\frac{p^{2N}-1}{N},\qquad
 S_p(q_k,x_p)\le\frac{2p}{(p-1)N^2},\qquad N^2 S_p(q_k,x_p)\longrightarrow2.\quad}
$$
For the limit, all later discrepancies are at multiples of $N$, so $DX-W=2z^{-2}+O(z^{-3})$. For large $k$ the displayed center after division is the nearest integer. The unreduced denominator $p^ND$ instead has score tending to 2. The integer gcd is decisive.

For example, at $p=3$, $N=4$ the block is `+--+++--`, $D=6560$, $W=1328$ and $G=16$ gives $q=33\,210$. The exact error is controlled by the next discrepancies, without having to round the real number. See the [carry calculation](CARRIES.md) for the exact gcd, a distribution law for the carries and how to test a candidate.

In continued fractions these witnesses give partial quotients of size at least $(1/2-o(1))N^2$ at the shifted real $p^N x_p$. Indeed a reduced approximation with $d^2|p^N x_p-c/d|<1/2$ is a convergent and its next digit exceeds the reciprocal of this error minus 2. Reducing can only improve that error. The exponents change, so this does not assert unbounded partial quotients of $x_p$ itself.

### Where the extra factors of 2 come from

For odd $b$ put $\sigma=v_2(b^2-1)-1$. Then $v_2(b^{2^j}-1)=\sigma+j$ for $j\ge1$, by repeated factorization, since odd squares are $1\bmod 8$. The value at $b$ of the dyadic period denominator therefore has a growing power of 2, while each individual layer denominator has valuation only one. In the polynomial ring the distinct factors $t^{2^{i+1}}+1$ are pairwise coprime in odd characteristic. At an odd integer they all become even. This is the arithmetic source of the gain. Section 3 of the [companion note](CARRIES.md) makes the resulting propagation through the digit columns explicit.

## 3. The paperfolding argument survives arbitrary instructions, including at 2

Let $\epsilon_i\in\{-1,1\}$ be completely arbitrary, and put $a_{2^i v}=\epsilon_i(-1)^{(v-1)/2}$ for $v$ odd. Set $N=2^k$, $z=b^N$, $D=z^2-1$. For $w(j)=a_{Nj}$ the pattern
$$
w(s+1),w(s+2),w(s+3)=A,B,A
$$
can be prescribed with either sign for each of $A,B$ and some $1\le s\le23$. Here are sufficient choices. The middle sign is fixed by the residue class of $s$ modulo 4. The endpoint which is twice an odd number has the fixed sign shown. At the other endpoint the two candidate indices have the same 2-adic valuation and odd parts differing by 2, so precisely one choice works.

| $A$ | $B$ | Possible $s$ |
|---|---|---|
| $\epsilon_{k+1}$ | $-\epsilon_k$ | 1 or 9 |
| $-\epsilon_{k+1}$ | $\epsilon_k$ | 3 or 11 |
| $-\epsilon_{k+1}$ | $-\epsilon_k$ | 5 or 21 |
| $\epsilon_{k+1}$ | $\epsilon_k$ | 7 or 23 |

In (1) take $n=2N$, $u=sN$ and $m=2N-1$. Formula (2) becomes
$$
W\equiv z^s\sum_{i<k}\epsilon_i\frac{D b^{2^i}}{b^{2^{i+1}}+1}+A z+B\pmod D.
\tag{3}
$$
At every odd prime take $A=-B$, $G=N$ as before. We obtain $S_p=O_p(N^{-2})$ with $\log q\asymp_p N$ for every instruction sequence.

At $b=p=2$ all the previous layer denominators are odd, but a different common divisor works. Choose an integer $j\ge0$ and take
$$
k=j+1+2^j,\qquad G=2^{2^{j+1}}+1,\qquad A=B=-\epsilon_j.
$$
Then $z\equiv1\bmod G$. In (3) only the term $i=j$ and the upper letters survive, because the numbers $2^{2^{i+1}}+1$ are pairwise coprime (each earlier one divides the later one minus 2). With $v=2^{2^{j+1}}$ and $m'=2^{k-j}$,
$$
\frac{D}{G}=\frac{v^{m'}-1}{v+1}\equiv -m'\pmod G,\qquad
-m'2^{2^j}=-2\cdot 2^{2^{j+1}}\equiv 2\pmod G.
$$
This cancels $A+B=-2\epsilon_j$. Thus $G\mid W$ and (1) gives $S_2\le4/G^2$ on a cofinal sequence. For the regular instructions one may always use $s=21$. The actual binary paperfolding digits are $(1+a_j)/2$, covered by the rational affine argument. This base-2 calculation concerns the real problem only.

The same argument excludes *any* real number whose digits, with a fixed two-letter recoding, contain arbitrarily long prefixes of such a word, by using the indicated integer multiplier after shifting to the occurrence. In fact it suffices to contain the particular length-$4N-1$ factors with the divisibility above. No control on the starting position is needed for vanishing. A rate in terms of the total $q$ requires such control.

## 4. A word giving the contrast in every odd characteristic

We now vary the periodic pattern on each valuation layer. Here is a short proof that the field obstruction is stable under these variations. This is a variant of the descent in [Lai–Sprang, §§2–3](https://arxiv.org/pdf/2606.00633#page=4).

Choose an odd prime $p$, $r=v_2(p-1)$, $h=2^r$. Use polynomials $B_i$ with only odd powers, degree $<h$, and relatively prime to $t^h+1$ over $\mathbb F_p$. Define
$$
F_i(t)=\sum_{j\ge0}\frac{B_{i+j}(t^{2^j})}{t^{h2^j}+1}
      =\frac{B_i(t)}{t^h+1}+F_{i+1}(t^2).
$$

**Field lemma.** For every $i$, every $m\ge0$ and every nonzero $Q$ of degree $d$ divisible by $D_0=t^h-1$, the first nonzero negative-power term of $t^m Q F_i$ has index at most $d$.

**Proof.** Work over $\mathbb F_p$. Suppose that $R=t^m Q$, $R F_i=A+E$ with $A$ a polynomial and $E=O(t^{-d-1})$. Choose $d$ minimal over all $i,m,Q$. Subtract the equations at $t$ and $-t$ after cross-multiplying. Then
$$
\frac{2 B_i(t) R(t)R(-t)}{(t^h+1)t^m D_0}
=
\frac{A(t)R(-t)-A(-t)R(t)}{t^m D_0}+O(t^{-h-1}).
$$
The displayed term on the right is polynomial. On the left the denominator after cancellation divides $t^h+1$. A nonzero proper fraction with this denominator cannot start as late as index $h+1$. Hence $t^h+1$ divides $Q(t)Q(-t)$.

The polynomial $t^h+1$ splits into the distinct factors $t^2-\zeta$ for the primitive $h$-th roots $\zeta$ in $\mathbb F_p$. Each $\zeta$ is a nonsquare, since $h$ is the full 2-part of $p-1$. Each factor is therefore irreducible and fixed by $t\mapsto -t$. All divide $Q$ itself, so $t^{2h}-1\mid Q$. The first term in $R F_i$ is now polynomial. Split $Q=Q_0(t^2)+tQ_1(t^2)$, with each $Q_e$ divisible by $t^h-1$. Choose $e=d\bmod2$, so $\deg Q_e=\lfloor d/2\rfloor$. In $t^m Q F_{i+1}(t^2)$ take the parity class of $m+e$. Each fractional coefficient of
$$
t^{\lfloor(m+e)/2\rfloor} Q_e(t)F_{i+1}(t)
$$
at indices $1\le a\le\lfloor d/2\rfloor$ goes to index $2a-((m+e)\bmod2)$ of the old product, and is zero. This gives the contradiction at smaller degree. $\square$

The conclusion extends to field extensions by taking a coordinate over $\mathbb F_p$ in the finite-dimensional span of the multiplier coefficients, nonzero on the leading coefficient. For arbitrary $Q$ of degree $d$ prime to $t$, multiplication by $D_0$ costs $h$ degrees and at most $h$ fractional positions. Thus the first fractional index of $t^m Q F_i$ is at most $d+2h$. The mixed product is at least $2^{-2h}$ with $|t|=2$.

### Explicit masks

For $h=2$ use the original $B_i=t$. For $h\ge4$ repeat the following list of length $r+2$ from index 0.
$$
 B_0=t^{h-1},\qquad B_1=t^{h-1}+t^{h/2-1},\qquad
 B_2=\cdots=B_{r+1}=t.
$$
All satisfy the lemma. The only extra factor to check is $1+t^{h/2}$, whose roots have $t^h=1$. Read the fractions over the integers as well. A monomial $t^{h-v}$ contributes $+1$ at odd parts congruent to $v$ modulo $2h$ and $-1$ at $v+h$. There is no overlap, and all coefficients $a_j$ are in $\{-1,0,1\}$. This word is 2-automatic since one needs only the trailing-zero count modulo $r+2$ and the next $r+1$ bits. Equivalently one can read from the least significant bit and use closure of regular languages under reversal.

Take $k$ divisible by $r+2$, $N=2^k$, $n=hN$ and $u=N$. Layers $i<k$ have period dividing $n$. For $w(j)=a_{Nj}$ the two strings $w(2),\ldots,w(h)$ and $w(h+2),\ldots,w(2h)$ are both a single 1 followed by zeros. Indeed the odd layer contributes only at $1,h+1$ up to $2h$, the second layer at $2,h+2$, and all later layers require an odd part at least $h-1>h/2$. Also $w(h+1)=-1$. Thus the match has length at least $n-1$ and the top block polynomial is $z^{h-1}-1$ at $z=b^N$.

For odd prime base $b$, $D=b^{hN}-1$ has valuation at least $k+1$ at 2. Each denominator $b^{h2^i}+1$ in the low layers divides $D$ and has valuation one. Just as in (2), $N$ divides the low-layer contribution and the top block polynomial. Therefore
$$
q=b^N(b^{hN}-1)/N,\qquad S_b(q,x_b)\le 2b/((b-1)N^2)
$$
along these scales. The real base can be any odd prime, including the characteristic used in the field lemma.

**Ordinary digits on both sides.** Add 1 to every signed letter. This gives literal digits $0,1,2$ for every odd prime. It adds $1/(b-1)$ to the real value. Over the field it adds $1/(t-1)$, which preserves positivity of the infimum by clearing this fixed denominator. Specifically apply the old lower bound to $(t-1)Q$ and bound the new fractional error after multiplying by $t-1$ by twice the original new error. The resulting lower bound is $2^{-2h-2}$. We have produced the contrast for every odd characteristic using exactly the same ordinary digits on both sides.

The field proof used no periodicity in $i$. One can also prescribe these $r+2$ masks at infinitely many disjoint stretches of levels and choose other admissible single monomials elsewhere. Then the contrast persists, even for nonautomatic choices. Periodic scheduling just ensures an automatic example.

### Uniform estimates for each search cutoff and each shift

The repetition of the successful block gives a useful strengthening. Write
$$
\mathcal M_p(Q,y)=\min_{1\le q\le Q}q|q|_p\|qy\|.
$$
For arbitrary paperfolding instructions at odd primes, and for the periodic list of masks in §4 at any odd prime, the signed evaluation satisfies
$$
\sup_{a\ge0}\mathcal M_p(Q,p^a x_p)\ \ll_{p,h}\ \frac{1}{(\log Q)^2}
$$
for all sufficiently large $Q$. The same holds on the closed $p$-orbit by continuity of the finite minimum on the circle. For the paperfolding instructions at $p=2$ the corresponding upper bound is $O((\log\log Q/\log Q)^2)$. Fixed rational affine recodings preserve these orders of magnitude, with constants depending on the recoding.

For paperfolding the chosen factor of length $4N-1$ reappears with starting offsets $sN+32Nj$ for every $j\ge0$. At multiples of $N$ only the three specified high letters occur, and the table uses indices with 2-adic valuation at most 3. All other letters are periodic with period $2N$. For §4 the offsets $N+4h^2Nj$ work for the factor of length $2hN-1$. Its high indices run from 2 through $2h$, and their valuation is at most $r+1$. Thus every offset $a$ has an occurrence starting between $a$ and $a+C_hN$. Using its relative offset in (1) gives $q\le p^{(C_h+h)N}$. At odd primes choose the largest allowed $N$ with this upper bound at most $Q$. Consecutive allowed scales have a fixed ratio, giving $N\gg_{p,h}\log Q$.

At $p=2$ consecutive scales are $N_j=2^{j+1+2^j}$ and $N_{j+1}=2^{j+2}(G_j-1)$ with $G_j=2^{2^{j+1}}+1$. Choose the largest admissible $j$ as above. Then $\log Q\ll N_{j+1}$ and $2^j\ll\log\log Q$. Consequently $G_j^{-2}\ll(\log\log Q/\log Q)^2$. At the chosen denominators for the original unshifted word the stronger $S_2\ll(\log\log q/\log q)^4$ holds, since $G_j-1=(N_j/2^{j+1})^2$.

A continued-fraction version for odd primes follows from the same proof. Every interval of $O_{p,h}(\sqrt H)$ consecutive exponents contains an exponent $a$ at which $p^a x_p$ has a partial quotient exceeding $H$, for all large $H$. Choose the first allowed $N$ with the right side of (1) below $1/(H+2)$ and use a block occurrence as that exponent. This pertains to the largest digit anywhere in the expansion. It gives no lower bound for the limsup of the digits within one fixed expansion.

## 5. What fails for the unchanged higher-order words?

For the original $h\ge4$ word $f_h$, the same recipe runs into a genuine obstruction. We prove a stronger negative result for this method. At **every shift** and every sufficiently large power-of-two period, even reducing the entire periodic block to lowest terms does not give a competitive approximation.

Fix $b=p\equiv1\bmod4$, $h=2^{v_2(p-1)}$, and map $+1,-1,0$ to integers $A,B,0$, with the three distinct and the range $R<b-1$. This includes the normalized signed word and the least nonnegative representatives $A=h/2$, $B=p-h/2$ of the published word. Let $n=hN$, $N=2^k$, $D=b^n-1$. For any start $u$ consider $X,W$ as in §2.

* At positions $Nj$ with $j\equiv1\bmod h$ the letters flip sign after displacement $n$.
* At positions $Nj$ with $j\equiv2\bmod h$ the odd parts of $j,j+h$ have residues $1,1+h/2$ in some order modulo $h$. Exactly one letter is zero.

Thus a mismatch arrives at some index $a\le(h-1)N$ from every starting point. The first mismatch dominates the later digits, giving
$$
 |DX-W|\ \ge\ (1-R/(b-1))\,b^{-a}.
$$
Moreover $|DX-W|\le R/(b-1)<1$. For $G=\gcd(W,D)$ it follows that $\|(D/G)X\|\ge(1-R/(b-1))b^{-a}/G$, even if $W/G$ is not the nearest integer.

**Divisor bound.** Uniformly in the shift, $\log G=O_{b,h,A,B}(1+k^2)$. To see this, moving the shift $sN$ to $sN+t$ with $0\le t<N$ just rotates its block, since the layers below $k$ already have period dividing $n$ and no higher letter lies in the initial $t$ positions. This multiplies $W$ by a unit modulo $D$. Work at $sN$ and factor
$$
 D=(b^h-1)\prod_{i<k} E_i,\qquad E_i=b^{h2^i}+1.
$$
Fix $i<k$, set $y=b^{2^i}$ and $z=b^N=y^{2^{k-i}}$. Write the coding as $2a=(A-B)f_h+(A+B)|f_h|$. The low-layer fractions for $f_h, |f_h|$ at layer $\ell$ respectively have numerator $x^{h-1}$ and denominator $x^h+1,x^h-1$, for $x=b^{2^\ell}$. Multiply by $D z^s$ and reduce modulo $E_i$.

* For $f_h$ only layer $i$ survives, contributing $-2^{k-i}z^s y^{h-1}$. This follows from the same alternating geometric quotient as in (3).
* For $|f_h|$ only $\ell>i$ can contribute. The geometric quotient there evaluates to $2^{k-\ell}$ modulo $E_i$ and $x$ is an even power of $y$.
* The $h$ upper letters contribute a polynomial in $z$ of degree $<h$.

Consequently $2W\bmod E_i$ is represented by an integer polynomial $H_i(y)$ reduced modulo $Y^h+1$. Its coefficient sum in absolute value is $O_{h,A,B}(2^{k-i})$, even for unbounded $s$ since powers reduce up to sign. Its odd part is a single nonzero monomial with coefficient $\pm(A-B)2^{k-i}$. Everything else has even degree. The polynomial $Y^h+1$ is the irreducible cyclotomic polynomial $\Phi_{2h}$. Hence the nonzero integer resultant $\operatorname{Res}(Y^h+1,H_i)$ is a multiple of $\gcd(E_i,2W)$ by the integral Bézout identity. Its absolute value is at most $(C 2^{k-i})^h$ by taking the product at all $h$ unit roots. Multiplying these bounds proves the claim. For the signed coding **when the top block sum is zero**, $G=O_{b,h}(N)$. In fact $z\equiv1\bmod E_i$ for $k-i>r$, so in these factors the upper letters cancel and only a power of two times a unit remains. Each such $E_i$ has just one factor of 2. The remaining $r$ resultants are bounded.

Together these estimates give
$$
 \frac{D}{G}\left\|\frac{D}{G}X\right\|
 \ \ge\ (1-R/(b-1))\, D\, b^{-(h-1)N}/G^2
 \ \longrightarrow\infty .
$$
This conclusion also holds for the signed coding scaled by $M$. Only the case $2M=b-1$ needs another estimate. The first nonzero difference has magnitude at least $M\ge2$, hence $|DX-W|\ge (M-1)b^{-a}$. Among the first $h$ comparisons at least one has both letters zero, at an index congruent to $3\bmod h$ in the original word. Thus $|DX-W|\le 1-(b-1)b^{-h}$, which keeps it away from the other integer as well. None of this decides $L_p$ for the unchanged $h\ge4$ word. A non-dyadic period, a different integer denominator, or a different kind of approximant could behave differently.

### What actually happens at 5

There is a useful positive test for the **unchanged** word too. At $p=5$, $h=4$, let $x$ have digit 2 on odd parts $1\bmod8$, digit 3 on odd parts $5\bmod8$, and 0 elsewhere. The signed lift uses $-2$ in place of 3. The following are rigorous upper bounds for the liminf for these two specific real numbers. The denominators were found by continued fractions and checked against intervals.

| Encoding | Start $u$ | Width $w$ | Return step $T$ | Strict bound | Nonzero raw columns mod 5 |
|---|---:|---:|---:|---:|---:|
| $0,2,3$ | 121 | 600 | 4096 | $1/21696637$ | 154 of 202 |
| $0,2,-2$ | 6052 | 800 | 32768 | $1/728875$ | 309 of 395 |

Here is a short certificate rule. Let $V$ be the base-5 value of the indicated block and $D=5^w$. Each index $i=u+1,\ldots,u+w$ has $8\cdot 2^{v_2(i)}\mid T$, so all the same digits occur at every offset $u+mT$, $m\ge0$. The shifted fractional series $X_m$ lies within $1/D$ of $V/D$. For the integer pairs $d,c$ in [the log](checks.txt), the [exact checker](five.py) verifies $5\nmid d$ and
$$
 E=|dV-cD|+d,\qquad B\,d E<D
$$
where $B$ is the indicated bound denominator. Therefore $d\|d X_m\|\le dE/D<1/B$ uniformly, and $q_m=5^{u+mT}d$ tends to infinity. In particular the liminf is **strictly** below $1/B$. The column count uses the largest $l$ with $5^l E<D$ and the base-5 digits of $d$. In the ordinary-digit case the integer carries toward the chosen center range from 98 to 128. These are actual approximations with many nonzero field columns. The repetition makes a finite bound valid infinitely often. It does not make that bound tend to zero.

## 6. What to use in further work

1. **Keep two tests.** For a digit block measure the length of agreement and the gcd of its value with the period denominator. The latter is invariant under rotation of that block. In particular an apparent survivor with many near-squares must keep the gcd bounded on all near-squares with bounded deficit. At a proposed lower bound $\eta$, (1) immediately rejects a block if $G^2>R p^{n-m}/((p-1)\eta)$ for the uniform infimum. For the liminf, require cofinal witnesses or use a recurrent limit word.
2. **Look beyond a single period.** For a dyadic layer construction write $x_b=R_k+F_k(z)$, $z=b^{2^k}$, $(z^h-1)R_k\in\mathbb Z$. Search for $Q\in\mathbb Z[t]$ of degree $d$ divisible by $t^h-1$ with $t^s Q F_k=A+O(t^{-d})$ and $A(1)=0$. A fixed such pair repeated at arbitrarily large levels gives real witnesses, since $2^k$ divides both $Q(z)$ and $z^sQ(z)R_k+A(z)$ for odd $b$. Taking the absolute multiplier $b^{s2^k}|Q(z)|/2^k$ yields score $O(4^{-k})$ for uniformly bounded digits. This targets **equality** of orders. One more zero would be forbidden by the field lemma after primitive reduction. For the published stationary words a fixed search is a rational linear system. [The search script](seeds.py) tests this sufficient condition and records a bounded negative result for the higher orders. It makes no assertion about growing filters or all possible shifts and degrees outside the stated range.
3. **Account for the carries explicitly.** The linear coefficient test over the field is homogeneous. Integer multiplication in a base permits a nonzero right-hand side of the form $p C_j-C_{j+1}$. The [companion calculation](CARRIES.md) gives a fast residue test, an exact family with many such columns, and a necessary condition on the carry paths of any proposed real counterexample. Arbitrary digit words need not have a repeated dyadic structure. These tests constrain a family of candidates. The general conjecture remains open.

### Try a prefix

[blocks.py](blocks.py) checks any list of proposed periods against a finite digit string. It returns the best bound (1) with the exact $D$ in place of $b^n$, plus the prime-free multiplier and center. It uses a backward scan of each period, rotating the block without redoing the gcd when the outgoing and incoming letters agree. The certificate covers every continuation with letters in the specified range. This computes a finite witness, with no automatic liminf inference.

~~~sh
python lifting/blocks.py 3 ++-++--+++--+--+++- --signed --period 8
~~~

Running without arguments constructs the first 19 signed paperfolding digits and finds $u=4$, $n=8$, $m=7$, $G=16$, $q=33210$, with score at most $205/17496$. For an ordinary prefix use base-36 characters for single digits and omit `--signed`. The optional `--offset` specifies the number of digits before a known factor. The function `best_block` accepts integer arrays and explicit alphabet bounds.

### A bounded exclusion for more general filters

For the signed stationary word $f=f_h$ the script [seeds.py](seeds.py) excludes **all shifts** $s\ge0$ and all degrees $d\le96$ for $h=4,8,16,32$. Even without imposing $A(1)=0$, no nonzero rational polynomial in the filter test above works in that range. This refers only to filters divisible by $t^h-1$ with the stated contact order. It does not restrict arbitrary real denominators of comparable size.

Here is the exact test. Write $Q=(t^h-1)\sum_{i=0}^{d-h}c_i t^i$ and $g(j)=f(s+j+h)-f(s+j)$. The $d-1$ equations are $\sum_i c_i g(i+j)=0$ for $1\le j<d$. Clearing denominators and taking a primitive vector, any rational solution survives reduction modulo $1000003$. If its degree drops, say to $l$ in the quotient polynomial, it still satisfies all the equations for $d'=h+l$. Thus a solution requires a recurrence of length $\le l$ for the prefix of $g$ of length $2l+h-1$. The script bounds recurrence lengths with the discrepancy algorithm described in its docstring. Direct rectangular row reduction is used as a separate small-instance control. For each $h$ the largest observed value of prefix length minus twice recurrence length was $h-2$ where $h-1$ would be needed.

The word windows have length $2\cdot96-1=191$. Away from multiples of $256$ the word has period $256h$. There is at most one multiple of $256$ in each window. For a fixed starting residue modulo $256h$ this possible letter has index $256(w+ah)$ with $1\le w\le h$. If $h\nmid w$, its odd part modulo $2h$ cycles in at most $h$ choices of $a$. Otherwise all three letters occur by taking $(w+ah)/h=1,3,h+1$. Thus scanning the indicated representatives covers every shift. See [checks.txt](checks.txt) for counts.

## Verification

From the project root, run the following with Python 3.10+ and the project's Lean toolchain with Mathlib built.

~~~sh
python lifting/check.py
python lifting/five.py
python lifting/seeds.py
lake env lean lifting/Paperfolding.lean
lake env lean lifting/Comparison.lean
~~~

The Lean theorem defines the real value by the convergent layer sum and proves the bound $5/N^2$ and zero liminf for odd primes using [the project's definitions](../PadicLittlewood/Basic.lean). The two lemmas in [Comparison.lean](Comparison.lean) verify the divisor gain and the final rational comparison in the transfer argument under the stated numerical hypotheses. Printed axioms are in [lean.log](lean.log). The finite-field descent, the identification of the layer sum with the word, the general transfer proof and the other generalizations are in ordinary mathematics. The [test log](checks.txt) records exact finite checks. The infinite conclusions use the arguments above.

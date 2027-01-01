# Three projective rows and shrinking lower bounds

The later [short equations argument](SHORT-EQUATIONS.md) extends the range to all $a<1$ using these sampling estimates and a shorter recovery procedure.

**Research draft.** This note combines the [three real samples](THREE-REAL-SAMPLES.md) with three conditional samples of the projective row. The two samplings are used in separate entropy inequalities, so neither requires joint independence of the six probes. The iteration improves the exponent in [SHRINKING](SHRINKING.md) from $9/16$ to **every $a<9/10$**. It has not been formalized in Lean.

Write $m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|bx\|$ and $w(Q)=\log\log(e^e Q)$. The proposed finite conclusion is that for each fixed prime $p$, $c>0$ and $0\le a<9/10$, the set
$$
 \{x\in[0,1]: m_p(x,Q)\ge c/w(Q)^a\}
$$
is covered by $Q^{o(1)}$ intervals of length $Q^{-2}$. In particular $w(Q)^a m_p(x,Q)\to0$ off a Hausdorff-dimension-zero set, and the exceptional set for the weighted **liminf** has packing dimension zero. See §5 for the exact deduction.

## 1. The scale and the entropy deficit

Use the crossing words $\mathcal U(T)$, constants $C,\sigma,A,K,B_0$, digit depth $D$ and $q=p^D$ of [SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant). Here $0<C\le1/2$ is the finite cut lower bound, $2/C<q\le 2p/C$, and $B_0\ll\log(2p/C)$. For $d(T)=\log|\mathcal U(T)|$ use zero when the family is empty. The large height $T$ and small height $s$ below are real, and $M$ is a subdivision count.

Take any $0<\beta<4/9$. Choose an integer $L\ge1$, a real $0<\zeta<1/10$ and an integer $M\ge 100$ so that
$$
 \chi=(1+1/L)(\beta+2\zeta),\qquad
 c_0=3\chi\left(\frac34+\frac{40}{M}\right)<1.
$$
All are fixed in terms of $\beta$. Inequality (1) of [SHRINKING §1](SHRINKING.md#1-entropy-cost-of-a-translation) and its proof hold for **every $0<\beta<1/2$**. Indeed the proof uses $m^2\le q$ and $1-2\beta>0$ at the rank step, with no restriction to $1/9$. Retain the coefficient
$$
 A_*=10^6(L+1)(1+\log(1/\zeta))q^{2-2\beta}\log(2q).
$$

Assume
$$
 s\ge s_0=500(M+L+100)B_0,\qquad T=M s,\qquad t\ge100
$$
with $t$ an integer to be set later. Choose a uniform word in $\mathcal U(tT)$ when nonempty and one witnessing cut per word. Follow the chosen cut through $t$ successive first crossings at height $T$, with words $W_i$, input projective rows $Y_i$ and outputs $Y_{i+1}=Y_iP(W_i)$ for $0\le i<t$. The concatenation determines the original large crossing by the first passage rule, even if it overshoots. Thus
$$
 H(W_0,\ldots,W_{t-1})=d(tT),\qquad d(tT)\le t d(T)\le tM d(s).
$$
At each boundary the cut still passes the tests through logarithmic height $2tT$.

Use the following projective depths, where $k$ is for separation and $n$ is for recovery,
$$
 k=\left\lceil\frac{6s+50B_0}{\log p}\right\rceil,\qquad
 n=D\left\lceil\frac{T+3k\log p+5B_0}{D\log p}\right\rceil,\qquad h=n+LD .
$$
In particular $n$ is a multiple of $D$ larger than $(2L+1)D$, and
$$
 T\le h\log p\le T+18s+(159+L)B_0\le (1+19/M)T .
$$
Write $Y[j]$ for reduction to depth $j$. Put $E=B_0+\log(2+T)$. The support size of $Y_i[h]$ is at most $\exp(r)$, with $r=20d(T)+O_L(E)$ by [SHRINKING §3](SHRINKING.md#3-two-multiplicity-estimates), projecting from the larger depth there. The [three real samples estimate (1)](THREE-REAL-SAMPLES.md#1-parameters-and-statement) gives, for both $b=0,1$,
$$
 \frac1t\sum_{i<t} H(Y_{i+b}[h])
 \le\left(\frac34+\frac{40}{M}\right)d(T)
       +80M(\mathcal D+r/t)+O_{M,L}(E),
 \qquad \mathcal D=M d(s)-d(tT)/t.                              \tag{1}
$$

Define the history $\mathcal F_i=(Y_0[h],W_0,\ldots,W_{i-1})$. The deficits $e_i=d(T)-H(W_i\mid\mathcal F_i)$ are nonnegative, and
$$
 \sum_{i<t} I(W_i;Y_i[h])\le\sum_{i<t} e_i
 \le td(T)-d(tT)+r\le t\mathcal D+r.                            \tag{2}
$$
Here $Y_i[h]$ is a function of $\mathcal F_i$.

## 2. Three input rows usually separate

For fixed $i$ draw three independent copies of $Y_i[h]$ conditional on the **same** $W_i$, using the actual conditional law. Write $\pi_i$ for the probability that two agree projectively modulo $p^k$. We show
$$
 d(T)\sum_{i<t}\pi_i
 \le d(T)+ 9M(t\mathcal D+r)+O_M(tE).                            \tag{3}
$$

For $i=0$ use $\pi_0\le1$. For $i>0$ read $M-1$ successive smaller crossings of height $s$ from the start of $W_{i-1}$. Their combined continuant is at most $\exp((M-1)(s+B_0))<e^T$, so they form a prefix $V$ of $W_{i-1}$ and are determined by it. The remaining suffix $U$ is a prefix of a crossing word in $\mathcal U(s)$. Indeed the continuant of $V$ is at least $\exp((M-1)s)$, so a whole next crossing of height $s$ already reaches $e^T$. The tests at the start of the suffix suffice since only $T+B_0$ in log height is lost starting from $2tT$. Each crossing word has length $O(T+1)$ by the Fibonacci bound. There are at most $\exp(d(s)+O(\log(2+T)))$ possibilities for $U$ and its entries in matrix form are at most $(A+1)e^s$.

Let $\mathcal G_i=(\mathcal F_{i-1},V,W_i)$. The chain rule gives
$$
 \begin{aligned}
 H(U\mid\mathcal G_i)
 &\ge H(W_{i-1},W_i\mid\mathcal F_{i-1})-d(T)-(M-1)d(s)\\
 &=d(T)-(M-1)d(s)-e_{i-1}-e_i\\
 &\ge d(s)-\mathcal D-e_{i-1}-e_i .
 \end{aligned}                                                     \tag{4}
$$
Given $\mathcal G_i$, the entering residue of $U$ is fixed at depth $k$. Given also $Y_i[k]$, there are $O(1+T)$ possibilities for $U$. Apply the word multiplicity proof in [SHRINKING §3](SHRINKING.md#3-two-multiplicity-estimates) with height $s$ and depth $k$. The inequalities used there hold since $k\log p\ge6s+50B_0$, all cut tests needed at this suffix are available, and the matrices have the stated size. For variable suffix lengths the first column of the product determines the positive rational continued fraction up to at most two representations. This costs at most another factor two.

The entropy of $Y_i[k]$ given $\mathcal G_i$ is therefore at least the right side of (4) minus $O(\log(2+T))$. Its conditional support has log size at most $d(s)+O(\log(2+T))$ by counting suffixes. If $b_g$ is its greatest conditional mass at $\mathcal G_i=g$, splitting off a mode bounds this conditional entropy above by
$$
 \log2+(1-\mathbb E b_g)d(s)+O(\log(2+T)).
$$
It follows that
$$
 d(s)\mathbb E b_g\le\mathcal D+e_{i-1}+e_i+O(\log(2+T)).
$$
The mean greatest mass when conditioning only on $W_i$ is no larger, by convexity of the maximum. Two independent draws with the same conditioning agree with probability at most this greatest mass. Use the union bound over the three pairs, multiply by $d(T)\le M d(s)$ and sum using (2). This proves (3), also when $d(s)=0$.

## 3. Recovery from three projective images

Let the three input rows be $y_j=(a_j,b_j)$ with primitive lifts and assume the triple is good. Suppose two word matrices $P,P'$ of the same determinant sign give the same three output codes at depth $n$. The unimodular matrix $G=P(P')^{-1}$ projectively fixes all three inputs at depth $n$. For each $j$,
$$
 a_j^2 G_{12}+a_j b_j(G_{22}-G_{11})-b_j^2G_{21}
  =\det\begin{pmatrix}y_j\\ y_jG\end{pmatrix}
  \equiv0\bmod p^n .
$$
The matrix of the three quadratic monomials has determinant up to sign $\prod_{i<j}(a_i b_j-b_i a_j)$, of valuation less than $3k$ by goodness. Multiplication by its adjugate shows $G\equiv uI\bmod p^{n-3k}$. Since $\det G=1$, $u^2\equiv1$ to that precision. Hence $u\equiv\pm1\bmod p^{n-3k-1}$, including $p=2$ since $\gcd(u-1,u+1)$ divides two. Consequently
$$
 P\equiv\pm P'\pmod {p^{n-3k-1}},\qquad
 p^{n-3k-1}>2(A+1)e^T.
$$
The matrix entries are nonnegative and at most $(A+1)e^T$. This forces $P=P'$. A stopping word is determined by its matrix, since applying it to a fixed irrational complete quotient recovers its digits and distinct stopping words are prefix-free.

Write $X_{i,j}$ for the sampled input codes at depth $h$ and $Z_{i,j}$ for the corresponding outputs at depth $n$, with bold letters for the triples. By construction each pair has the actual single-path marginal. Conditional independence gives $I(W_i;\mathbf X_i)\le 3I(W_i;Y_i[h])$. The bad event is known from $\mathbf X_i$. On a good triple the remaining information after the outputs is at most the sign bit, while on a bad triple it is at most $d(T)$. Therefore
$$
 H(W_i)\le 3I(W_i;Y_i[h])+3H(Y_{i+1}[n]\mid Y_i[h])
                   +\log2+\pi_i d(T).                            \tag{5}
$$
In the second term we used ordinary subadditivity and discarded conditioning on the other sampled inputs. We have compared marginal entropies. No single real orbit is required to contain these conditionally sampled triples.

## 4. Combining the two samples

We use the decoding bound of [SHRINKING §4](SHRINKING.md#4-one-contraction-with-constants-independent-of-the-digit-cap) only up to the output term, before its single-word recovery. At our new and smaller depths the same hypotheses hold. The input at each block is known to depth $h=n+LD$. At parent depths $(L+1)D\le k'<n$ divisible by $D$, each $(L+1)D$-digit refinement is within this budget. The common real bin determined by $W_i$ costs $O(B_0)$ and yields all the required missing classes by [EFFECTIVE-ENTROPY §3](EFFECTIVE-ENTROPY.md#3-a-uniform-entropy-contraction). In fact $3p^{h/2}/C<e^{2tT}$. Averaging over the $L$ offsets, using the same cancellation of input and output information increments, gives
$$
 \begin{aligned}
 \sum_{i<t}H(Y_{i+1}[n]\mid Y_i[h])
 &\le \chi \max_{b=0,1}\sum_{i<t}H(Y_{i+b}[h])\\
 &\quad +A_*(1+1/L)(2t\mathcal D+3r)+O_L(t B_0).
 \end{aligned}                                                   \tag{6}
$$
Specifically, the two sums of input and output entropies have coefficients $(1+1/L)(\beta+\zeta)$ and $(1+1/L)\zeta$, respectively. The information cost before multiplying by $A_*$ is bounded using (2), with at most $(1+1/L)r$ extra for the terminal row.

Combine (1)–(3), (5) and (6) with $d(tT)\le\sum_i H(W_i)$. For instance with $K_*=1000 M A_*$ this yields
$$
 d(tT)/t\le c_0 d(T) + K_*(\mathcal D+r/t)+O_{M,L}(E).             \tag{7}
$$
To count the first bad sample in (3), take $r\ge d(T)$. For the other terms the coefficients of $\mathcal D+r/t$ sum to at most
$3+9M+240M\chi+18A_*$, within the displayed allowance. Now set
$$
 t=\left\lceil\frac{100K_*}{1-c_0}\right\rceil .
$$
Using $r=20d(T)+O_L(E)$ gives
$$
 \frac{d(tT)}t\le \frac{1+c_0}{2}d(T)
   +K_*\left(Md(s)-\frac{d(tT)}t\right)+O_{M,L}(E).
$$
With $f(s)=d(s)/s$ and $d(T)\le M d(s)$ this is
$$
 f(tM s)\le\omega f(s)+O_\beta((B_0+\log(2+s))/s),
 \qquad \omega=1-\frac{1-c_0}{2(1+K_*)}.                        \tag{8}
$$
If the large crossing family is empty, (8) follows directly by the zero convention.

All constants except $C,p$ now depend only on $\beta$, and $\log(tM)\ll_\beta \log(2q)$. Iterating at the ratio $tM$, as in [SHRINKING (7)–(8)](SHRINKING.md#summing-the-costs), yields for every real $u\ge s_0$
$$
 \boxed{\displaystyle
 d(u)\ll_\beta u(u/s_0)^{-\kappa},\qquad
 \kappa=\frac{-\log\omega}{\log(tM)}
 \gg_\beta\frac{q^{-2+2\beta}}{\log^2(2q)}.}                       \tag{9}
$$
Indeed the terminal argument $u_0$ in the iteration lies in $[s_0,tM s_0)$, with $f(u_0)$ bounded absolutely by counting rational convergents. The sum of the rescaled errors is bounded uniformly since $s_0\ge500 B_0$ and $\log(tM)\ll_\beta B_0$. Thus (9) is uniform even when $C$ decreases.

## 5. Metric consequences

Fix a prime $p$, $c>0$ and $0\le a<9/10$. Choose $\beta<4/9$ sufficiently close to $4/9$ that $a(2-2\beta)<1$. Take $C=\min(1/2,c/(2w(Q)^a))$ and $u=\sqrt{\log Q}$. Then $q=O_{p,c}(w(Q)^a)$, $s_0=O_{p,c,\beta}(1+\log w(Q))$, and $\kappa\log(u/s_0)\to\infty$ by (9). In particular $d(u)=o(u)$.

The [finite real cover argument](SHRINKING.md#5-from-finite-cuts-to-actual-denominators) now gives the claimed $Q^{o(1)}$ intervals of length $Q^{-2}$. Its slack for rational parameters is included in the factor two in $C$. For each $c=1/j$ sum the $s$-powers of the interval lengths over dyadic $Q$, for any $s>0$. Convergence excludes repeated membership off a set of Hausdorff dimension zero. Monotonicity between dyadic $Q$ and $w(2Q)/w(Q)\to1$ imply the uniform limit. An irrational has positive score at each fixed denominator, so the denominators realizing the successive minima tend to infinity. Monotonicity of $w$ proves the weighted liminf conclusion. Rationals have arbitrarily large zero scores.

A positive weighted liminf forces a positive lower bound valid at all denominators by decreasing the constant, since a rational cannot be exceptional. At each fixed such lower bound the full exceptional set has upper box dimension zero by the finite estimate at every $Q$. The union over reciprocal integer lower bounds has packing dimension zero. A common Hausdorff-zero set for the limit assertion, and a common packing-zero set for the liminf assertion, suffice simultaneously for all primes and the full range $0\le a<9/10$ by countable unions and monotonicity in $a$.

The argument says nothing about the emptiness of the exceptional sets. The weighted and unweighted conclusions are distinct from a proof for every real number.

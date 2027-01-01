# Short equations for continued-fraction matrices

**Research draft.** This sharpens the [three-sample argument](THREE-PADIC-SAMPLES.md). The new ingredient is an elementary way to recover a word from less than three full projective images. All heights below are finite. This proof has not been formalized in Lean.

For a prime $p$ and a real $x$, let
$$
 m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|bx\|,\qquad w(Q)=\log\log(e^e Q).
$$
Logs without subscripts are natural. For every fixed $p$ the proposed estimate is
$$
 \boxed{\quad
 \{x\in[0,1]:m_p(x,Q)\ge c(Q)\}
 \text{ is covered by } Q^{o(1)}\text{ intervals of length }Q^{-2}
 \quad}                                                     \tag{1}
$$
whenever $0<c(Q)\le1/2$ and $c(Q)w(Q)/\log^2(2/c(Q))\to\infty$. In particular $w(Q)^a m_p(x,Q)\to0$ off a set of Hausdorff dimension zero for **every $0\le a<1$**. The set where $\liminf_{b\to\infty}w(b)^a b|b|_p\|bx\|>0$ has packing dimension zero. Neither assertion excludes individual counterexamples.

The argument has three parts. First the matrix recovery is deterministic, except for two precisely described separation tests on the samples. Next the entropy estimates are localized to intervals of digits and to cases selected by the word. The final calculation leaves a strict margin of $1/100$ before small errors.

## 1. Scales and notation

Use the constants $C,\sigma,A,K,B_0,q=p^D$, the finite cut condition (2) and the crossing family $\mathcal U(T)$ of [SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant). Thus $0<C\le1/2$, $2/C<q\le2p/C$, $B_0\ll\log(2q)$ and $d(T)=\log|\mathcal U(T)|$ with zero for the empty family. A word $W$ at height $T$ has matrix $P=P(W)$ with nonnegative entries, determinant $\pm1$ and
$$
 e^T\le P_{11}=\|P\|_{\max}\le(A+1)e^T.
$$

Fix a large integer $L$ and a small $\zeta>0$, then a sufficiently large integer $M$. All three are absolute constants. Take
$$
 s\ge s_0=500(M+L+100)B_0,\qquad T=Ms,\qquad t\ge100.
$$
Here $t$ is an integer. As in [THREE-PADIC-SAMPLES §1](THREE-PADIC-SAMPLES.md#1-the-scale-and-the-entropy-deficit) choose a uniform word from $\mathcal U(tT)$ if nonempty, with one witness per word. Let $W_i$ be successive first crossings at $T$ and $Y_i$ the input rows, so $Y_{i+1}=Y_iP(W_i)$ projectively. Each boundary cut passes the tests through $2tT$. For a row $Y$, write $Y[j]$ for its projective residue modulo $p^j$ and treat depth zero as trivial. Put
$$
 \mathcal D=M d(s)-d(tT)/t,\quad
 E=B_0+\log(2+T),\quad r=20d(T)+O(E).
$$
The support of every boundary residue used below has log size at most $r$, by [THREE-REAL-SAMPLES §3](THREE-REAL-SAMPLES.md#3-a-canonical-basis-and-three-images). We may enlarge $r$ to ensure $r\ge d(T)$. In particular
$$
 d(tT)\le t d(T)\le tM d(s),\qquad \mathcal D\ge0 .
$$

Use the following integer depths and bounds. The letter $a_0$ here is a size parameter, unrelated to the exponent in (1).
$$
 \begin{gathered}
 k=\left\lceil (6s+50B_0)/\log p\right\rceil,\quad
 n=\left\lceil 0.88 T/\log p\right\rceil,\quad X=p^n,\\
 H=\left\lceil 2(A+1)e^T/X\right\rceil,\quad
 a_0=\left\lceil\log_p(16H)\right\rceil,\quad
 b_0=3k+2,\qquad h=n+b_0+(L+3)D .
 \end{gathered}                                                \tag{2}
$$
Thus $a_0\log p=0.12T+O(B_0)$, $n>6a_0+1$, $b_0\log p\le19s$ and $h\log p<T$ for sufficiently large $M$. We shall use $h$ for all sampled inputs. The extra $b_0$ allows for interpolation and for the two signs at the prime 2.

## 2. Recovery using short equations

For now fix a word matrix $P$ and write matrices as four-vectors in the same fixed order. Let
$$
 \mathcal N_j(P)=
 \{v\in\mathbb Z^4:\|v\|_\infty\le H,\quad v\cdot P\equiv0\bmod p^j\}.
$$
Rank means dimension of the rational linear span. The sets decrease as $j$ increases. Their ranks and the sets themselves depend only on the projective matrix modulo $p^j$, that is, the four entries up to multiplication by a common unit.

Take three primitive input rows $y_1,y_2,y_3$ known through depth $h$. For now assume they are distinct projectively modulo $p^k$. Knowing all three projective outputs through $j+b_0$ determines the projective matrix through $j$. Indeed two candidate matrices with the same determinant sign have quotient fixing all three rows. The quadratic interpolation in [THREE-PADIC-SAMPLES §3](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images) loses at most $3k$ digits. In fact the projective conclusion holds irrespective of determinant sign by the same calculation. Once a projective matrix is known to depth $v$ and the determinant sign is given, the actual matrix is determined modulo $p^{v-1}$ up to sign, since a unit with square one is $\pm1\bmod p^{v-1}$. We may always send the determinant sign separately.

### Rank at most one

Read all three outputs through $n+b_0$. Interpolation leaves at least $n+2$ digits of projective precision, so this gives the matrix modulo $X$ up to sign even for $p=2$. We can send the remaining sign bit separately after the samples. If another matrix $P'$ in that exact residue and of that determinant has $P'=P+XJ$, then $\|J\|_{\max}\le H$ and
$$
 \operatorname{tr}(\operatorname{adj}(P)J)=-X\det J .
$$
The coefficients of the linear form in $P$ on the left are a signed permutation of the entries of $J$. Hence if $\mathcal N_n(P)$ has rank at most one, the competing matrices lie on an affine line. It meets the given determinant locus in at most two points unless it lies in the locus.

Here a nonzero singular difference $J$ is impossible. Choose a primitive integer column $z$ in its kernel with $\|z\|_\infty\le H$ by using any nonzero row of $J$. Then $Pz=P'z$ is primitive and parallel to the image of $J$, since replacing the second vector of a basis beginning at $z$ preserves the image determinant. Thus $\|Pz\|_\infty\le H$ by using a nonzero column of $J$. But the witnessing real endpoint $\alpha$ has
$$
 \|(\alpha,-1)P\|_\infty\le e^{-T},\qquad
 \sigma\le \|Pz\|_\infty |(\alpha,-1)Pz|\le2H^2e^{-T}.
$$
The first bound follows from the two convergent errors, the second from the ordinary part of the cut test. This contradicts (2). A stopping matrix identifies its crossing word by prefix-freeness. This case therefore costs only a bounded extra number of bits.

### Rank at least two

Among independent pairs $v_1,v_2$ in $\mathcal N_n(P)$ take a pair minimizing
$$
 m=\min v_p(\text{the six two-row minors of }v_1,v_2).
$$
Zero minors have infinite valuation. Thus $0\le m\le2a_0$ by the height bound. Put
$$
 R=6a_0-2m,\qquad b=n-m,\qquad R<b .
$$
We will read the **first** output through $n+b_0$. For each of the other two outputs, we will read at most two intervals of total length at most $R+1+2b_0$. There will be a final cost of a short prefix of the word.

If $\mathcal N_R(P)$ has rank two, read all three outputs through $R+b_0$. We now know the plane
$$
 S=\operatorname{span}_{\mathbb Q}\mathcal N_n(P)
   =\operatorname{span}_{\mathbb Q}\mathcal N_R(P).
$$
For the remaining case, let $j$ be the first depth in $(R,b]$ at which the rank is two, or $b$ if it never falls to two there. In both cases there is a third vector $v_3\in\mathcal N_{j-1}(P)$ independent of the chosen pair. We only need the pair and this vector for the proof. They will not be included in the data.

Let $d$ be the smallest valuation of the four three-row minors of the triple. Then $m\le d\le3a_0$, by expansion along the last row and the height bound. The primitive integral normal $F$ to the three vectors has
$$
 0<\|F\|_\infty\le6H^3p^{-d},\qquad
 P\sim F\bmod p^g,\qquad g=j-1-(d-m).                          \tag{3}
$$
Here $\sim$ means equality up to a unit. For the congruence, append a coordinate row to the three vectors and use the resulting cofactor identities, or take the exterior product of $P$ with the vector of signed three-row minors. Each component is a sum of $v_i\cdot P$ times two-row minors of the other two vectors. The first two terms vanish modulo $p^n$. The last vanishes modulo $p^{j-1+m}$, and $j\le b=n-m$. Dividing out the common divisor of the minors loses exactly $d$ digits. Both $P$ and $F$ are primitive at $p$, which turns vanishing of the wedge into the asserted unit proportionality.

Read the initial interval through $u+b_0$ where $u=6a_0-2d$. We have $g\ge u$ since $j-1\ge R$ and $d\ge m$. Thus the recovered projective matrix at $u$ identifies $F$ up to sign. Indeed $2(6H^3 p^{-d})^2<p^u$ by (2), so any two eligible integral normals have vanishing pairwise cross products over the integers. They coincide up to sign by primitivity. Consequently the outputs through $g$ are predicted from the sampled inputs and $F$. We can now read just the interval from $g$ to $j+b_0$, charging at most
$$
 u+b_0+j+b_0-g=6a_0-d-m+1+2b_0
$$
digits. Since $d\ge m$ this is at most $R+1+2b_0$. Overlapping intervals need only be read once.

The three outputs determine the projective matrix at $j$. If $j=b$ we have reached the target depth $b$ directly. Otherwise the rank at $j$ is two and we know $S=\operatorname{span}_{\mathbb Q}\mathcal N_j(P)$. The next paragraph explains how to finish when $S$ is known.

### A single image on a known plane

The saturated lattice $S\cap\mathbb Z^4$ has rank two and extends to an integral basis of $\mathbb Z^4$. The index of the two chosen vectors in it has valuation $m$, by the gcd of the minors. Consequently every equation of this lattice vanishes on $P$ modulo $p^{n-m}=p^b$. Equivalently $P$ modulo $p^b$ is a linear combination of two integral matrices $U,V$ forming a basis of $S^\perp\cap\mathbb Z^4$. Such a basis can be chosen as a function of $S$ and is independent modulo $p$.

The polynomial $D(y)=\det(yU,yV)$ in the two entries of a row $y$ has at least one unit coefficient. In fact the pencil over $\mathbb F_p$ contains an invertible matrix, namely the reduction of $P$. Use that matrix as the first basis element. If the polynomial were identically zero, the second element times the inverse of the first would be scalar by the three coefficients, a contradiction to independence. This works at 2 as a polynomial identity. By the same quadratic interpolation as above, the primitive rows with $v_p(D(y))\ge3k$ occupy at most two projective classes modulo $p^k$.

Require that $y_1$ avoid these at most two classes. In this case the first output through $n+b_0$ determines $P$ projectively through $b-3k$ within the pencil. Indeed two possible coefficient pairs must have wedge times $D(y_1)$ zero modulo $p^b$, and both pairs are primitive. The same weaker conclusion holds in the case $j=b$ where the pencil was not needed.

Finally choose
$$
 l=\left\lceil
   \frac{T-(b-3k-1)\log p+4B_0}{s}
 \right\rceil .
$$
Record the first crossing at height $ls$, a prefix of $W$ since $ls<T$. Its cost is at most $l\,d(s)$ by [the splitting inequality](THREE-REAL-SAMPLES.md#2-splitting-at-real-valued-heights). The remaining suffix matrix has entries at most $(A+1)e^{T-ls}$ by supermultiplicativity, strictly smaller than $p^{b-3k-1}/2$. Removing the known prefix preserves congruence and the common sign ambiguity. Nonnegativity determines the suffix uniquely. In particular
$$
 \frac lM\le 0.12+\frac{m\log p}{T}+O(1/M).                    \tag{4}
$$

All choices above can be made deterministically as functions of $W$, using a fixed ordering whenever necessary. The branch, depths, determinant sign and bounded ambiguities have $O(E)$ log cost. The vectors defining the equations are not sent. Failure of the separation tests will be paid for separately.

## 3. Conditional estimates on intervals

Write $J_i=J(W_i)$ for the case, depths, determinant sign and other word-determined information in the recovery proof, with $H(J_i)=O(E)$. A conditional law given $J_i=j$ will be denoted by a subscript $ij$, and $p_{ij}$ denotes its probability before conditioning. We use the actual experiment of §1. Terms of zero probability are omitted. All cost bounds in this section are averaged over $i,j$ with weights $p_{ij}$. Any sign-lift bit or choice in a list of at most two matrices that depends on the sampled rows is sent separately at bounded cost. Conditional entropy within an individual case need not be well behaved.

### Information and bad samples

Let $\mathcal F_i=(Y_0[h],W_0,\ldots,W_{i-1})$. Define $e_i=d(T)-H(W_i\mid\mathcal F_i)$. By [the chain rule bound](THREE-PADIC-SAMPLES.md#1-the-scale-and-the-entropy-deficit),
$$
 \sum_i I(Y_i[h];W_i)\le\sum_i e_i\le t\mathcal D+r.            \tag{5}
$$
At each $i$ draw three independent input rows conditional on the same $W_i$, each with its actual conditional distribution at depth $h$. Write $\pi_i$ for the probability of a repeated depth-$k$ residue or, when the known plane is needed, the first sample lying in its two exceptional classes. By [the suffix proof](THREE-PADIC-SAMPLES.md#2-three-input-rows-usually-separate),
$$
 d(T)\sum_i\pi_i\ll_M t\mathcal D+r+tE.                        \tag{6}
$$
Indeed its estimate on the largest conditional mass of $Y_i[k]$ given $W_i$ pays for five classes or comparisons instead of three. Which classes are exceptional is a function of $W_i$. At $i=0$ use $d(T)\le r$. The information in the three inputs about $W_i$ is at most $3I(Y_i[h];W_i)$ by conditional independence. We can send an extra bit to announce failure and then use the full word on failure. Hence failure need not be detected from the observations alone.

### Real samples conditional on a parent

For each $i,j$ select an interval of depths $[a,b)$ with $0\le a\le b\le h$, possibly empty. Here and below these endpoints can depend on the case. We claim
$$
 \begin{aligned}
 &\sum_{i,j}p_{ij}H_{ij}(Y_i[b]\mid Y_i[a])\\
 &\qquad\le \sum_{i,j}p_{ij}
    \left(\frac{3(b-a)\log p}{4T}+O(1/M)\right)d(T)
        + O_M(t\mathcal D+r+tE).
 \end{aligned}                                                   \tag{7}
$$
The constant in $O(1/M)$ is absolute. We prove this explicitly since revealed intervals can start at large depths.

Use the [three real samples proof](THREE-REAL-SAMPLES.md#3-a-canonical-basis-and-three-images) at depth $b$, but condition on $J_i=j$ and on $Y_i[a]$ throughout. For $i<t-1$ the two-word record $U_i=(W_i,W_{i+1})$ determines the needed original prefixes. Take the real sampling height
$$
 R'=\left(\left\lceil\frac{(b-a)\log p}{4s}\right\rceil+5\right)s.
$$
The separation of three distinct first $s$-crossings is unchanged. For two competing deeper bases the same interpolation gives
$$
 \|U_b\mp\widetilde U_b\|_{\max}
 \le960 K^5 p^{b/2} e^{-2R'}/\Delta_0^2,
 \qquad \Delta_0=\sigma e^{-2s}/(4(A+1)^2).
$$
Every column of this difference belongs to the common depth-$a$ lattice. Every nonzero column in that lattice has height at least $\sqrt{\sigma}p^{a/2}$ by the cut test and $D_{\alpha,\rho}(z)\le2H(z)^2$. The test is available through this height. The right side above is strictly smaller, by $s\ge500B_0$. Consequently the deeper bases coincide up to sign. The three transformed words cost at most $3\lceil R'/s\rceil d(s)$ and the reductions cost $O(B_0)$.

For clarity, here are the averaged error terms in the conditioning argument. Let $V_i$ be the first $s$-crossing. The sum of the deficits
$$
 \sum_i\{d(s)-H(V_i\mid Y_i[h],J_i)\}
 \le t\mathcal D+r+\sum_i H(J_i)
$$
follows by splitting each $W_i$ into $M$ smaller crossings and applying (5). The conditioning on a particular depth $b$ instead of $h$ can only decrease the averaged deficit, since $b$ is a function of the case. The probability that two of the three real samples agree on $V_i$, multiplied by $d(s)$ and averaged, is bounded by three times this deficit plus $3\log2$ per block, by splitting off a mode. Multiplying instead by $r\le20M d(s)+O(E)$ gives a total cost $O_M(t\mathcal D+r+tE)$. If $d(s)=0$ use the support bound directly.

The information about the deeper residue contained in the three two-word records, averaged over cases and parents, is at most
$$
 3\sum_{i<t-1} I(Y_i[h];U_i\mid J_i)
 \le 3\sum_{i<t-1} I(Y_i[h];U_i)
 \le 6(t\mathcal D+r).
$$
The first inequality uses that $J_i$ is a function of $U_i$ and the last uses (5) with two consecutive words. Within each case we used conditional independence given the deeper residue, and the chain rule to discard the shallower conditioning. Finally $M d(s)\le d(T)+\mathcal D$, and the unused endpoint costs at most $r$. This proves (7).

### Projective outputs on selected intervals

Suppose that conditional on $J_i=j$ one output interval $[a,b)$ is requested, where $b\le n+b_0$. For one sampled pair, denote its cost by
$$
 H_{ij}(Y_{i+1}[b]\mid Y_i[h],Y_{i+1}[a]).
$$
We may price separately any bounded number of such intervals, even if the parent at their start is reconstructed from other data. Each sampled pair with the case has its original joint law.

Use [SHRINKING (1)](SHRINKING.md#1-entropy-cost-of-a-translation) with $\beta=1/2$. The proof includes equality, since $m^2\le q$ there and the term $(1-2\beta)\log q$ may be zero. Thus its coefficient satisfies
$$
 A_*=10^6(L+1)(1+\log(1/\zeta))q\log(2q).
$$
Set $\lambda=(1+1/L)/2$. We claim the sum of the above costs against $p_{ij}$ is at most
$$
 \begin{aligned}
 \sum_{i,j}p_{ij}
   \left(\lambda\frac{3(b-a)\log p}{4T}
       +O(1/M+\zeta)\right)d(T)
       +O_{M,L}\bigl(A_*(t\mathcal D+r)+tE\bigr).                 \tag{8}
 \end{aligned}
$$
The first implicit constant is absolute. In this formula the $tE$ term is **outside** the factor $A_*$. We give the argument because it would be costly to pay even one bit per block times $A_*$ at every stage of the iteration.

Exactly as in [SHRINKING §4](SHRINKING.md#decoding-a-block), send the short matrix and the common real bin. Adjoin $J_i$ to that record. Condition at every parent depth $v$ divisible by $D$, $v\ge(L+1)D$, on this record and both input and output parents. With $F_0=(L+1)D$ we obtain the affine relation on $F_0$ digits with the missing-class condition. The extra record is still a function of $W_i$.

Average over the $L$ offsets for groups of length $LD$. For each offset start with the first group boundary at least $\max(a,(L+1)D)$, sending any initial gap directly at cost $O_L(B_0)$. Stop on reaching $b$ or beyond and truncate the last decoded group. No group need start at or past $b$. Across offsets the charged input digits lie in $[a,b+F_0)$, each at most $L+1$ times. Thus their averaged conditional entropy term is bounded by $(1+1/L)H_{ij}(Y_i[b+F_0]\mid Y_i[a])$. Apply (7), with the extra $F_0$ digits contributing at most $O(1/M)$ to the coefficient. The two terms with coefficient $\zeta$ can be bounded by $2\zeta(1+1/L)r$ per block.

For the information terms, first extend the nonnegative sums to **all** groups up to the common endpoint $n+b_0$, irrespective of the requested interval. Average over the cases before using cancellation. This gives the full sum with $J_i$ in the record. With $Y=Y_i,Z=Y_{i+1},W=W_i$ the bound for one group, averaged over the record and both parents, is
$$
 e_{i,v}\le 2 I(Y[v+F_0];W\mid Y[v])
             +H(Z[v+F_0]\mid Z[v])-H(Y[v+F_0]\mid Y[v]).
$$
Indeed the affine offset and the record with both parents are functions of $(Y[v],W)$, and fixing the affine offset in the conditional experiment identifies the two refinements by a bijection. This is [the cancellation inequality](SHRINKING.md#summing-the-costs). The last two terms telescope over $i$ at each $v$. By (5) and the overlap count, the total is at most $(1+1/L)(2t\mathcal D+3r)$. In particular there is no information charge proportional to $A_*H(J_i)$. This proves (8).

## 4. Contraction and the finite cover

For each block send the information specifying its case, use the three sampled inputs and pay the requested output intervals as in (8). In the two-interval case the missing parent for the second interval is determined by the preceding outputs of all three samples through $u+b_0$ and (3). On failure we may still include the requested intervals in the entropy upper bound by allowing the extra observations on all trials. Formally, add the three inputs, the case and the failure bit, and then the records in decoding order. On successful trials earlier observations determine any needed parent. The weighted success cost is at most the unconditional cost given the appropriate input and parent, since conditioning on the failure bit reduces average entropy. The full word is sent on failure, with cost bounded by (6). The case and all discrete depth choices cost $O(E)$, and the input information is bounded by (5).

For a block let $u_*$ be the sum of requested output lengths times $\log p/T$. With $z=m\log p/T$ in the second case, (2) gives
$$
 \begin{array}{c|c|c}
 &u_*&\text{extra prefix cost divided by }M d(s)\\ \hline
 \operatorname{rank}\mathcal N_n(P)\le1&
   3(0.88)+O(1/M)&0\\
 \operatorname{rank}\mathcal N_n(P)\ge2&
   \le0.88+2(0.72-2z)+O(1/M)&
      \le0.12+z+O(1/M).
 \end{array}
$$
The last column means a coefficient multiplying $M d(s)$, also when this is zero. Use $M d(s)\le d(T)+\mathcal D$ and (8). There are at most five requested intervals per block. Up to $O(1/L+\zeta+1/M)$, the coefficients of $d(T)$ are bounded respectively by
$$
 \frac38\cdot 3\cdot0.88=0.99,\qquad
 \frac38(0.88+1.44-4z)+0.12+z=0.99-\frac z2 .
$$
This is why we kept track of the power of $p$ dividing the minors. Take $L,M$ sufficiently large and $\zeta$ sufficiently small to make both coefficients at most $c_0=0.995$. These choices are independent of $p,C,T$. With an absolute $K_*\asymp q\log(2q)$ sufficiently large, summing the word costs gives
$$
 \frac{d(tT)}t\le\frac1t\sum_i H(W_i)
 \le c_0d(T)+K_*(\mathcal D+r/t)+O(E).                         \tag{9}
$$

Now take $t=\lceil100K_* /(1-c_0)\rceil$. As in [THREE-PADIC-SAMPLES §4](THREE-PADIC-SAMPLES.md#4-combining-the-two-samples), $r=20d(T)+O(E)$ and $f(s)=d(s)/s$ give
$$
 f(tM s)\le\omega f(s)+O((B_0+\log(2+s))/s),\qquad
 \omega=1-\frac{1-c_0}{2(1+K_*)}.
$$
This is also true when the large crossing family is empty. Iterate down to $[s_0,tM s_0)$. The terminal $f$ is bounded by counting convergents, and after taking out the geometric factor the errors sum absolutely and uniformly since $s_0\ge500B_0$ and $\log(tM)\ll B_0$. More explicitly, at $u=(tM)^v u_0$ in the iteration, the scaled errors are bounded by a constant times
$\sum_{j\ge0}(\omega tM)^{-j}(B_0+\log(2+u_0)+j\log(tM))/u_0$.
We obtain
$$
 d(u)\ll u(u/s_0)^{-\kappa}\quad(u\ge s_0),
 \qquad \kappa=\frac{-\log\omega}{\log(tM)}
       \gg\frac{1}{q\log^2(2q)} .                               \tag{10}
$$
All implicit constants in (10) are absolute.

For (1) take $C=c(Q)/2$, allowing the continuity argument at rational parameters. For fixed $p$, $q\ll_p1/c(Q)$, $s_0\ll_p\log(2/c(Q))$ and with $u=\sqrt{\log Q}$ we have $\kappa\log(u/s_0)\to\infty$. Thus $d(u)=o(u)$. The [real covering argument](SHRINKING.md#5-from-finite-cuts-to-actual-denominators) proves (1). The [dyadic and packing arguments](THREE-PADIC-SAMPLES.md#5-metric-consequences) now apply to $c(Q)=c/w(Q)^a$ for every $a<1$ and $c>0$, eventually capping at $1/2$ if necessary. One common exceptional set suffices in each assertion for every prime and all the stated powers by monotonicity and countable unions.

The same reasoning gives, for example, the larger weight $w(Q)/(\log w(Q))^{2+\varepsilon}$ for any fixed $\varepsilon>0$, for large $Q$. The argument in this note by itself does not give the exact weight $w(Q)$.

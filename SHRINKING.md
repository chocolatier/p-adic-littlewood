# Shrinking lower bounds for the mixed Littlewood product

**Further developments.** The estimates in this note are used in [three projective samples](THREE-PADIC-SAMPLES.md) and [short equations](SHORT-EQUATIONS.md). The latter raises the range of exponents to all $a<1$ using the endpoint $\beta=1/2$ in §1.

**Research draft.** This combines the finite cut method with a count of nearly invariant translations. It is a mathematical argument awaiting independent verification. The [fixed-bound theorem in Lean](PadicLittlewood/TrackThree.lean) has different quantifiers. There is no claim of a proof of the conjecture or of publication priority.

For a prime $p$ put
$$
 m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|b x\|,\qquad
 w(Q)=\log\log(e^e Q).
$$
The minimum includes all positive integer denominators in the range. Logs are natural. The proposed conclusions, for **every fixed prime**, are as follows.

1. For $0\le a<9/16$ and any $c>0$, the set of $x\in[0,1]$ such that $m_p(x,Q)\ge c\, w(Q)^{-a}$ has a cover by $Q^{o(1)}$ intervals of length $Q^{-2}$, as $Q\to\infty$.
2. Off a set of Hausdorff dimension zero, $w(Q)^a m_p(x,Q)\to0$ as $Q\to\infty$. In particular $\liminf_{b\to\infty}w(b)^a b|b|_p\|bx\|=0$ there. By countable unions one can take a single exceptional set for all primes and all the indicated $a$.
3. The set where that last liminf is **positive** has packing dimension zero. At a fixed positive lower bound valid from $b=1$ it has upper box dimension zero.

The scale $9/16=0.5625$ is a convenient explicit choice. Its proof uses a stopping scale for continued fractions.

The essential inputs are the [shorter missing-class depth](EFFECTIVE-ENTROPY.md#3-a-uniform-entropy-contraction) and the [rank estimate](EFFECTIVE-ENTROPY.md#4-an-estimate-for-groups-of-nearby-translations). The improvement uses the **entropy cost to the input** of having even two nearby translates. To keep the constants uniform we stop a continued-fraction word by its continuant and save a matrix factor in each of two commutator arguments.

## 1. Entropy cost of a translation

Let $q=p^D$, $D\ge1$, fix $0<\beta\le1/2$, and fix a positive integer $L$. Let $X'=uX+B$ on $\mathbb Z/q^{L+1}\mathbb Z$, with fixed unit $u$. No independence is assumed. In each class modulo $p^d$, $0\le d<LD$, assume some refinement of relative depth $D$ is absent from the law of $X$. Write
$$
 b=B\bmod q^L,\qquad e_*=I(X;B)+I(X';B).
$$
For any $0<\zeta<1/10$ we claim
$$
 \begin{split}
 H(b)&\le(\beta+\zeta)H(X)+\zeta H(X')+A_* e_* ,\\
 A_*&=10^6(L+1)(1+\log(1/\zeta))q^{2-2\beta}\log(2q).
 \end{split}                                                       \tag{1}
$$

Use $\mu=\mathcal L(uX)$, $\nu=\mathcal L(X')$, and the squared Hellinger distance $\mathfrak h^2$ of [the rank estimate](EFFECTIVE-ENTROPY.md#4-an-estimate-for-groups-of-nearby-translations). The mean of $\mathfrak h^2(\tau_B\mu,\nu)$ is at most $2e_*$ by the conditional relative entropy argument there. Put
$$
 s=2^{-16}q^{-2+2\beta} .
$$
Call a residue modulo $q^L$ good if at least one lift has squared distance at most $s$. The probability $\pi$ of a bad residue is at most $2e_*/s$ by Markov's inequality.

### The cost of separating good translations

Choose one qualifying lift for every good residue and take any group of at least two of the chosen lifts. Let $d$ be the first digit of disagreement, numbering from zero, so all differences are divisible by $p^d$ and at least one has valuation exactly $d<LD$. Partition the group by the residues modulo $p^{d+D}$, obtaining $m\ge2$ children. We claim
$$
 \log m\le\beta H(X[d+D]\mid X[d]),
$$
where brackets denote reduction to the indicated number of digits. We can use $\mu$ in place of the law of $X$ since unit multiplication preserves both partitions.

Here are details of the estimate. Keep one lift per child. Subtract the first lift, divide by $p^d$ and reduce modulo $q$. The resulting $m$ distinct translations include zero and a unit. As in [EFFECTIVE-ENTROPY (11)–(12a)](EFFECTIVE-ENTROPY.md#sharper-rank-bound-by-addition-of-low-frequencies), write
$$
 f_r(x)^2=\Pr_\mu(Z\equiv r+p^dx\bmod p^{d+D}),\quad
 0\le r<p^d,\quad x\in\mathbb Z/q,\qquad f_r\ge0.
$$
Each $f_r$ has a zero. Each chosen translate is at squared distance at most $4s$ from the first, also after projection. The proof of (12a) uses only these facts on this projection. For the energy $\mathcal E$ and Fourier multipliers $\lambda_k$ defined there, it gives
$$
 \sum_r\mathcal E(f_r)\le8s,\quad
 \sum_{k\ne0}\lambda_k^{-1}\le60q^2/m^2+4q,\quad
 m\le44q\sqrt{s}\le q^\beta .
$$
Fourier inversion, subtracting the value at a zero of $f_r$, gives
$$
 \|f_r\|_\infty^2\le (4/q)\,\mathcal E(f_r)\sum_{k\ne0}\lambda_k^{-1}.
$$
This uses the unitary transform and the bound two for a difference of characters. Consequently $\sum_r\|f_r\|_\infty^2\le2048\,s q/m^2$, since $m^2\le q$. Conditional entropy dominates the mean negative log of the largest conditional mass. Jensen's inequality now gives
$$
 H(X[d+D]\mid X[d])\ge -\log\sum_r\|f_r\|_\infty^2
 \ge(1-2\beta)\log q+2\log m+\log32.
$$
Since $\log m\le\beta\log q$, this proves the claim, with the conditional entropy also greater than one.

Apply the partition recursively until each remaining group is a singleton. Along any path down this tree, the charged digit intervals $[d,d+D)$ are disjoint and contained in $[0,(L+1)D)$. Their conditional entropies sum to at most $H(X)$ by the chain rule. The product of the numbers of children along any path is therefore at most $\exp(\beta H(X))$. Giving equal weight to children at every node proves that the **total** number of good residues is at most $\exp(\beta H(X))$.

### The remaining translations

When at least two good residues exist we have $H(X)\ge1$. Recording the bad indicator, and then the residue, costs at most
$$
 H(b)\le H_2(\pi)+\beta H(X)+\pi L\log q
 \le \zeta+\beta H(X)+\pi\log(q^L/\zeta).
$$
Here $H_2$ is binary entropy and the last inequality uses the reference weights $1,\zeta$ normalized to sum to one. The $\zeta$ term is absorbed by $\zeta H(X)$.

If at most one good residue exists, let $z=1-\max_j\Pr(b=j)\le\pi$. For $z=0$ we are done. Otherwise let $v$ be the sum of the two off-mode probabilities of $X,X'$. Then $v\le H(X)+H(X')$ and
$$
 z\log(1/v)\le e_*+2z\log2 .
$$
Indeed if $v<1/2$ the two modes together determine the unique modal $b$. Conditional on missing that value of $b$, the off-mode probabilities of $X,X'$ sum to at least one. For each variable the mutual information with $B$ dominates $z$ times the relative entropy of this conditional law from its unconditional law. Projecting to its mode indicator bounds the latter below by the conditional off-mode probability times $\log(1/v)$ minus $\log2$. If $v\ge1/2$ the estimate is immediate. Therefore
$$
 H(b)\le z(\log(1/z)+1+L\log q)
 \le \zeta v+e_*+z\{2\log2+1+\log(q^L/\zeta)\},
$$
using $z\log(\zeta v/z)\le\zeta v$. Substitution of $\pi\le 2^{17} q^{2-2\beta}e_*$ proves (1) in both cases. The absence of an additive constant per depth is important.

## 2. Stopping at a continuant

Use the cut notation and explicit constant $K$ of [EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction). Thus $0<C\le1/2$, $\sigma=C/2$, $A=\lceil1/C\rceil$, $K$ is polynomial in $1/C$, and a cut consists of $0<\alpha<1$ irrational, $0<\rho<1$ and a primitive projective row $r$ over $\mathbb Z_p$. The finite test through logarithmic height $U$ is
$$
 D_{\alpha,\rho}(z)|rz|_p\ge C\quad(0<H(z)\le e^U),
 \qquad
 D_{\alpha,\rho}(z)=\frac{|(\alpha,-1)z|\ |(1,\rho)z|}{1+\alpha\rho}.       \tag{2}
$$
Here $z$ is an integer column and $H$ its maximum norm. One has $D_{\alpha,\rho}(z)\le2H(z)^2$. Continued-fraction shifts transport (2) exactly using the corresponding product of $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$. A word $W$ with product $P(W)$ has continuant $l(W)=P(W)_{11}$, its largest entry. All matrix indices here start at one.

Choose
$$
 D=\lfloor\log_p(2/C)\rfloor+1,\quad q=p^D,\quad
 B_0=\log(2p(A+1)K/\sigma),\quad T_0=500(L+100) B_0 .
$$
For real $T\ge T_0$ let $\mathcal U(T)$ be the family of shortest prefixes of $\alpha=[0;a_1,a_2,\ldots]$ for which $l(W)\ge e^T$, over all cuts good through $4T$. Put $d(T)=\log|\mathcal U(T)|$ when nonempty. All digits up to the crossing are at most $A$. At each earlier prefix the product has maximum row sum at most $2e^T$, so the transported unit test gives the digit bound. In particular
$$
 e^T\le l(W)\le M=(A+1)e^T,\qquad d(T)\ll T.                         \tag{3}
$$
The second estimate uses at most two finite continued fractions per rational convergent and $O(M^2)$ possible numerators and denominators.

For an integer $t\ge2$, follow a witnessing cut for a word of $\mathcal U(tT)$ through $t$ successive shortest crossings at the smaller threshold $e^T$. The word at each crossing costs at most $\log(2M)\le T+B_0$ in logarithmic height. Thus every boundary cut is good through $2tT$ and the $t$ small words all belong to $\mathcal U(T)$. Their concatenation determines the large word by stopping it at the first crossing of $e^{tT}$, since continuants are supermultiplicative. The concatenation may continue beyond that word. Fixing one witness per large word gives an injection, and
$$
 d(tT)\le t d(T).
$$
If a family is empty we use zero for its log count. Whenever the large family is nonempty all the required smaller families exist.

## 3. Two multiplicity estimates

Set
$$
 n=D\left\lceil\frac{6T+50B_0}{D\log p}\right\rceil,\qquad h=n+LD,\qquad N=p^h .
$$
In particular $6T+50B_0\le n\log p\le h\log p\le 6T+(51+L)B_0\le6.01T$ since $\log q\le B_0$. We use only $t\ge100$ in what follows.

**Word multiplicity.** For fixed input and output projective residues modulo $p^n$, $O(1+T)$ different words of $\mathcal U(T)$ can occur, when their actual input cut passes (2) through $2tT$. First separate the two determinant signs. Fix a reference $P_0$ and an actual input row $Y$ from the fiber. Then $G_i=P_i P_0^{-1}\in\mathrm{SL}_2(\mathbb Z)$ all preserve $Y$ projectively modulo $p^n$. The additive commutator $G_iG_j-G_jG_i$ vanishes against $Y$ modulo $p^n$. Use its product on the right by $P_0$,
$$
 P_iP_0^{-1}P_j-P_jP_0^{-1}P_i .
$$
Its columns have height at most $8M^3$, and $2(8M^3)^2<Cp^n$. Thus (2) forces them to vanish. Similarly if $\operatorname{tr}G_i=2s$ with $s=\pm1$, the eigenvalue $u\bmod p^n$ on $Y$ satisfies $(u-s)^2=0\bmod p^n$ by primitivity. Hence the columns of $P_i-sP_0$ vanish against $Y$ modulo $p^{\lceil n/2\rceil}$ and have height at most $2M$. Again they must vanish. All tests fit under $e^{2tT}$.

The resulting commuting, semisimple matrices have at most $O(1+T)$ possibilities by [the trace gap](SECTOR-REVIEW.md#8-audit-of-the-elementary-proof-and-quantitative-inputs). In brief, a nonscalar real split element fixes common real eigenlines. Ratios of eigenvalue moduli larger than one are at least $(3+\sqrt5)/2$ by integrality of the trace of the quotient. Both moduli are between $(4M^2)^{-1}$ and $4M^2$ and each determines at most two matrices. In the complex case all traces are integers of absolute value at most two, each giving at most two matrices. Finally a matrix determines the word, for instance by evaluating it on a fixed irrational complete quotient and reading successive digits. Two different stopping words cannot be proper prefixes of one another.

**Boundary residues.** Over all boundary cuts considered together the log number of row residues at depth $h$ is at most
$$
 r_T=18d(T)+O_L(B_0+\log T).                                           \tag{4}
$$
Use the short basis and reduction in [EFFECTIVE-ENTROPY, sections 1–2](EFFECTIVE-ENTROPY.md#2-explicit-count-at-one-depth). Put $R=9T+10(51+L)B_0$. Its height requirements hold because $2tT\ge 4R+\log(16K^4 N^2)$. Both original and reduced real slopes have crossing words in $\mathcal U(R)$. Group by these two words and the sign of the determinant. The diameter of each real interval is at most $\epsilon=e^{-2R}$. To see that this precision suffices, let $V_i$ denote the reducing basis of determinant $\pm N$, $A_i=V_i V_0^{-1}$ within a group, and $L_0=(\alpha_0,-1)$.

The entry bounds from §2 there are
$$
 \|V_i\|_{\max}\le K\sqrt N,\quad
 \|A_i\|_{\max}\le 2K^2,\quad \|L_0A_i-s_i L_0\|_\infty\le8K^2\epsilon,\quad |s_i|\le4K^2 .
$$
Use the integer matrix
$$
 N(A_iA_j-A_jA_i)V_0
 = \pm(V_i\operatorname{adj}(V_0)V_j-V_j\operatorname{adj}(V_0)V_i).
$$
Its columns have height at most $32K^5N^{3/2}$ and real evaluation at most $256K^5N^{3/2}\epsilon$. Thus the product of these bounds is at most $8192K^{10}N^3\epsilon<\sigma$. Condition (2) gives $H(z)|L_0z|\ge\sigma$ for nonzero columns in this height range, forcing commutation. For $\operatorname{tr} A_i=2s$, $s=\pm1$, the same Cayley–Hamilton calculation as in the cited §2 gives $|s_i-s|^2\le80K^4\epsilon$. The integral columns of $V_i-sV_0$ have height at most $2K\sqrt N$ and real evaluation at most $34K^3\sqrt{N\epsilon}$. These products are also below $\sigma$ and so $A_i=sI$.

The rational trace count of that section now gives at most $400K^4(h+1)$ possibilities including the sign, for each pair of words. Each basis determines the lattice and hence the residue. Each crossing word at $R$ consists of a crossing prefix at $9T$ and a suffix of continuant at most $\exp(R-9T+B_0)$ by (3). Thus $d(R)\le9d(T)+O_L(B_0)$ by counting suffix convergents, proving (4). More precisely, if the original prefix at $9T$ is supplied, the log count is at most $9d(T)+O_L(B_0+\log T)$. All product inequalities with powers of $K$ follow from $h\log p\le6T+(51+L)B_0$ and the choice of $R$. The saving from $N^4$ to $N^3$ in the precision requirement comes from multiplying on the right by $V_0$ before clearing denominators.

## 4. One contraction with constants independent of the digit cap

For this application choose $0<\beta<1/9$ and fix $L$ sufficiently large and $\zeta>0$ sufficiently small that
$$
 \chi=(1+1/L)(\beta+2\zeta)<1/9 .
$$
Choose a uniform word in $\mathcal U(tT)$, with its fixed witnessing chain. Write $W_i$ for the small crossing words, $Y_i$ for the entering rows and $Y_{i+1}=Y_iP(W_i)$, $0\le i<t$. Write $Y[k]$ for the projective code of a row modulo $p^k$. The joint entropy of the small words is $d(tT)$. Each $Y_i[h]$ has entropy at most $r_T$. Knowing $Y_0[h]$ and the preceding words determines $Y_i[h]$, so the chain rule gives
$$
 d(tT)\le r_T+\sum_{i<t}H(W_i\mid Y_i[h]),\qquad
 \sum_{i<t}I(W_i;Y_i[h])\le \Delta+r_T,\quad
 \Delta=t d(T)-d(tT).                                            \tag{5}
$$

### Charging only one of the two real words

For $0\le i\le t-9$, condition on $U_i=(W_i,\ldots,W_{i+8})$. These data already determine the original crossing prefix at $9T$. The counting argument after (4) gives
$$
 H(Y_i[h]\mid U_i)\le 9d(T)+O_L(B_0+\log T).
$$
Let $e_j=d(T)-H(W_j\mid Y_0[h],W_0,\ldots,W_{j-1})$. They are nonnegative with sum at most $\Delta+r_T$. Since $Y_i[h]$ is determined by the initial code and previous words, the chain rule gives $I(Y_i[h];U_i)\le\sum_{j=i}^{i+8}e_j$. Every $e_j$ is charged at most nine times. For the final eight entrances and the terminal row use $r_T$ directly. Hence
$$
 S=\sum_{i=0}^t H(Y_i[h])
 \le 9t d(T)+9\Delta+20r_T+O_L(t(B_0+\log T)).
$$

### Decoding a block

For one block abbreviate $Y=Y_i$, $Z=Y_{i+1}$, $W=W_i$. Along with the matrix $P(W)\bmod q^{L+1}$ record an index for a real interval of diameter $C^2/36$ containing $\alpha$. It must be a function of $W$. For example bin the convergent determined by $W$ in intervals of width $C^2/108$, enlarged on each side by $e^{-2T}$ to contain the continued-fraction cylinder. This costs $O_L(B_0)$ in total, including the matrix. Denote the pair of records by $V$.

For each starting offset $j=0,\ldots,L-1$ record $Z[(L+1+j)D]$ at cost $O_L(B_0)$. These are $L$ separate decodings whose entropy bounds we will average. For $k=(L+1+j)D,(2L+1+j)D,\ldots$ with $k<n$ condition on
$$
 \mathcal C_k=(Y[k],Z[k],V).
$$
In the unit coordinate charts let $X,X'$ be the next $(L+1)D$ digits of $Y,Z$. The projective action in these coordinates gives
$$
 X'=uX+B \pmod {q^{L+1}}
$$
where $u$ is a fixed unit given $\mathcal C_k$ and $B$ is determined by $Y[k],W$. Indeed the fractional linear denominator is a unit on the parent and the quadratic remainder vanishes since $2k\ge k+(L+1)D$. See [the affine identity](ENTROPY.md). Each positive-mass refinement of the input to depth $k+d$, $0\le d<LD$, retains a common $\alpha$-interval and has all tests up to $3p^{(k+d)/2}/C$. The [missing-class argument](EFFECTIVE-ENTROPY.md#3-a-uniform-entropy-contraction) therefore supplies the hypothesis of (1). Parents of zero mass satisfy it automatically.

Apply (1) conditionally and average. Given $Y[h],V$ and earlier output digits, the next $LD$ output digits are determined by $B\bmod q^L$. This allows the terms $H(B\bmod q^L\mid\mathcal C_k)$ to pay for $Z[n]$, truncating the last group as necessary. The remaining choice of $W$ costs $O(\log(2+T))$ by the first multiplicity estimate. In particular no data about the unobserved real endpoints are used by the decoder.

### Summing the costs

Write $E=(L+1)D$ and set
$$
 e_{i,k}=I(X;B\mid\mathcal C_k)+I(X';B\mid\mathcal C_k),\qquad
 J_{i,k}=I(Y[k+E];W\mid Y[k]).
$$
By conditioning on $B$, the conditional distributions of $X,X'$ agree up to a bijection. Also $\mathcal C_k,B$ are functions of $Y[k],W$. Thus
$$
 e_{i,k}\le 2J_{i,k}+ H(Z[k+E]\mid Z[k])-H(Y[k+E]\mid Y[k]).
$$
Indeed the cost of replacing $H(X\mid\mathcal C_k)$ by $H(X\mid Y[k])$ is absorbed by $J_{i,k}-I(X;B\mid\mathcal C_k)$. The two row terms cancel between successive blocks. Across all offsets each digit is counted at most $L+1$ times, and all lie within depth $h=n+LD$. Write $\sum^{\rm av}$ for the sum across all offsets divided by $L$. By (5),
$$
 \sum_{i,k}^{\rm av} e_{i,k}\le(1+1/L)(2\Delta+3r_T).
$$
The averaged sum of the conditional input entropies is at most $(1+1/L)S$, by dropping all conditioning except the input parent and using the same overlap count. The output obeys the same bound. Combining with (1) and (5) gives
$$
 \begin{aligned}
 d(tT)&\le r_T+\chi S + A_*(1+1/L)(2\Delta+3r_T)
              +O_L(t(B_0+\log T))\\
 &\le9\chi t d(T)+8A_* \Delta+16A_*r_T+O_L(t(B_0+\log T)).
 \end{aligned}                                                       \tag{6}
$$
Take $t=\lceil1000 A_* /(1-9\chi)\rceil$. By (4), $16\cdot18 A_*/t\le (1-9\chi)/2$. With $f(T)=d(T)/T$ it follows that
$$
 f(tT)\le \omega f(T)+O_L((B_0+\log T)/T),
 \qquad \omega=1-\frac{1-9\chi}{2(1+8A_*)}.                         \tag{7}
$$
Write $T=t^j T'$ with $T_0\le T'<tT_0$. By (3) the initial $f(T')$ is absolutely bounded. Iterating (7) gives $f(T)\ll_\beta\omega^j$, because
$$
 \sum_{i\ge0}\frac{B_0+\log T'+i\log t}{T'(t\omega)^i}
$$
is bounded in terms of $\beta$, using $\log t\ll_\beta B_0$ and $T'\ge500B_0$. Here $L,\zeta$ depend only on $\beta$. Thus
$$
 \boxed{\displaystyle
 d(T)\ll_\beta T(T/T_0)^{-\kappa},\qquad
 \kappa=\frac{-\log\omega}{\log t}
 \gg_\beta \frac{q^{-2+2\beta}}{\log^2(2q)}.}                          \tag{8}
$$
In particular the constants outside the power are uniform in $p,C$.

## 5. From finite cuts to actual denominators

Suppose $m_p(x,Q)\ge C$ with $x\in[0,1]$ irrational and set $T=\sqrt{\log Q}$. The argument below concerns sufficiently large $Q$ with $T\ge T_0$. Stop the continued-fraction expansion at the first convergent denominator $q_l\ge Q$. The $q_i$ here are ordinary denominators, unrelated to $q=p^D$. For $q_i<Q$, the ordinary convergent bound gives $q_{i+1}\le q_i/C$. Hence $q_l\le Q/C$.

At a prefix matrix $P_i$ with denominators on the first row, if
$$
 e^{5T}\le q_i\le Q e^{-5T}
$$
the cut is good through $4T$. Indeed write $(a,b)^{\mathsf T}=P_i z$ with $0<H(z)\le e^{4T}$. Then $|a|\le2q_i e^{4T}\le Q$, and $a\ne0$ since the first row has coprime entries $q_i,q_{i-1}$ and $H(z)<q_i$. With $\alpha=[0;a_{i+1},\ldots]$, $\rho=q_{i-1}/q_i$, and $r=(1,0)P_i$, the [convergent identity](QUANTITATIVE-DIMENSION.md#5-returning-to-the-sector-and-its-original-coordinates) gives
$$
 D_{\alpha,\rho}(z)|rz|_p=|a|\,|ax-b|\,|a|_p\ge C .
$$

Take the first prefix with $q_i\ge e^{5T}$, and then successive crossing blocks in $\mathcal U(T)$ while $q_i\le Qe^{-5T}$. A block multiplies the denominator by at least $e^T$ and at most $2M$, so it ends before $Q$. There are $O((\log Q)/T)$ blocks. The initial prefix has continuant at most $e^{5T}/C$ and the final suffix through $q_l$ has continuant at most $e^{5T}/C$ by supermultiplicativity. Each therefore costs $O(T+B_0)$ log choices, by counting rational convergents. The log count of stopping prefixes is at most
$$
 O\left(T+B_0+\frac{\log Q}{T}(d(T)+1)\right).                    \tag{9}
$$
Each corresponding cylinder has length at most $Q^{-2}$. For rational $x$ passing the finite test at $C$ use approximation by irrationals passing it at $C/2$ and take the closures of their finitely many intervals. This is possible by continuity of the finite minimum. The replacement of $C$ by $C/2$ affects the dimension statements only by absolute factors at a fixed prime.

For fixed $p$, take $C=c\,w(Q)^{-a}$, capped at $1/2$ if needed. We have $T_0=O_{c,p,\beta}(1+\log w(Q))$ and $q=O_{c,p}(w(Q)^a)$. Since $a<9/16$, choose $0<\beta<1/9$ with $(2-2\beta)a<1$. Then (8) gives $\kappa\log(T/T_0)\to\infty$. Thus (9) is $o(\log Q)$, proving the first claim.

At $Q=2^j$ the $s$-powers of these diameters sum to a finite quantity over $j$ for every $s>0$. The limsup of the bad sets therefore has Hausdorff dimension zero. Intersecting the full conclusions for $c=1,1/2,1/3,\ldots$ and interpolating between dyadic $Q$ by monotonicity gives $w(Q)^a m_p(x,Q)\to0$ outside a Hausdorff-zero set. For irrational $x$ the minimizing denominators escape every finite set, and $w$ is nondecreasing. Rationals have arbitrarily large zero scores. This proves the second claim, including the simultaneous version by letting a sequence of exponents increase to $9/16$.

If the weighted liminf is positive, $x$ must be irrational, and decreasing the lower constant to cover finitely many initial denominators gives a lower bound $w(b)^a b|b|_p\|bx\|\ge1/j$ for all $b\ge1$ for some integer $j$. Each fixed-$j$ set lies in every corresponding finite bad set, hence has upper box dimension zero by the first claim. Countable stability of packing dimension proves the third claim.

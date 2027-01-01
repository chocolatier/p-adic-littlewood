# Multiple scales in the shrinking-bound argument

**Research draft.** This is an extension of [the short equations method](SHORT-EQUATIONS.md) and [the many-hole estimate](MANY-HOLES.md). Its ingredients include [invariant sets of omitted classes](ANCHORS.md), conditional samples on a finite probability space and a sum over two scale parameters. The argument has not been formalized in Lean.

For a fixed prime $p$, put
$$
 m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|bx\|,\qquad
 w(Q)=\log\log(e^e Q).
$$
The proposed conclusion is that for every $0\le \xi<1000/997$ and $c>0$,
$$
 \boxed{\quad
 \{x\in[0,1]:m_p(x,Q)\ge c/w(Q)^\xi\}
 \text{ is covered by }Q^{o(1)}\text{ intervals of length }Q^{-2}.
 \quad}                                                     \tag{1}
$$
In particular, off a common set of Hausdorff dimension zero we have $w(Q)^\xi m_p(x,Q)\to0$ for every such exponent and every prime. This leaves open whether any individual $x$ violates the unweighted conjecture.

Here is the idea. Many common omitted classes at an input allow an improved Fourier estimate. If there are few such classes even over a much longer segment, the output has a class which we can usually predict from a short list built from the past. This also restricts the possible translations. The remaining case involves a substantial increase in the number of classes. It can occur at only a small fraction of scales. For the last step we also vary the depth of the initial change of basis. This lets us compare the same absolute lattice depths at different word lengths.

## 1. An experiment with two scale parameters

We use the [finite cut notation](SHRINKING.md#2-stopping-at-a-continuant). The cut has real forms $f=(\alpha,-1)/(1+\alpha\rho)$ and $g=(1,\rho)$, with $0<\alpha,\rho<1$ and $\alpha$ irrational, and a primitive projective row $Y$ over $\mathbb Z_p$. Write $D_{\alpha,\rho}(z)=|fz|\,|gz|$ for integer columns $z$. Goodness through $u$ means
$$
 D_{\alpha,\rho}(z)|Yz|_p\ge C\quad (0<\|z\|_\infty\le e^u).
$$
Write $\mathcal U(u)$ for first crossings at continuant $e^u$ from cuts good through $4u$ and $d(u)$ for the log count, zero for the empty family. Use the constants $0<C\le1/2$, $\sigma=C/2$, $A=\lceil1/C\rceil$, $K$ and $B_0=\log(2p(A+1)K/\sigma)$ there. Here take
$$
 D=\lfloor\log_p(256/C)\rfloor+1,\qquad q=p^D.
$$
Thus $B_0\asymp\log(2q)$ and $\log q\le B_0$ with the [reduction constants](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction). Use sufficiently large $q$ in the proof below. Estimates for bounded $q$ already follow from [SHORT-EQUATIONS (10)](SHORT-EQUATIONS.md#4-contraction-and-the-finite-cover).

Fix large absolute integers $L,M$, in that order. The two averaging parameters will be the scale index $j$ and the initial depth $b$. Put
$$
 \begin{gathered}
 s_{\min}\ge s_0=\max(q^3,500(M+L+100)B_0),\quad
 J=\lceil\log^2 q\rceil,\quad G=100M q^2,\\
 s_j=G^j s_{\min},\qquad T_j=M s_j \quad(0\le j<J),\\
 T_* = T_{J-1},\qquad U=q^4 T_*,\qquad t_j=U/T_j,\qquad
 B_*=\lceil T_*/\log p\rceil .
 \end{gathered}                                                 \tag{2}
$$
The exact integer ratio $U/s_{\min}=\mathcal R$ satisfies $\log\mathcal R\ll_M\log^3 q$ and is independent of $s_{\min}$. All splitting inequalities below apply to real heights.

Choose a uniform word from $\mathcal U(U)$ when nonempty, and one witnessing cut per word. Use this same finite source of randomness for every $j$ and every integer $0\le b<B_*$. At depth $b$ change to a reduced basis of $\ker(Y\bmod p^b)$ as in [ANCHORS](ANCHORS.md), using the identity at zero. Choose the initial short oriented basis as a function only of $Y[b]$. The further reducing matrix may depend on the cut. Fix a deterministic choice for it. From this changed cut follow $t=t_j$ successive first crossings at height $T=T_j$, writing $W_i$ for the words and $Y_i$ for the new input rows, with $Y_{i+1}=Y_iP(W_i)$ projectively. Here $P$ is the positive digit product. Write $s=s_j$ when the scale is understood.

The change costs at most $\log(2K)+b\log p/2$ of real log height, and the subsequent steps cost at most $t(T+B_0)$. All boundary cuts are therefore good through $2U=2tT$ for large $q$. Use the same depths $k,n,b_0,h$, height $H$ and size parameter $a_0$ as in [SHORT-EQUATIONS (2)](SHORT-EQUATIONS.md#1-scales-and-notation), with the present $D$. In particular $h\log p<T$ and $n+b_0+(L+1)D\le h$.

We record common bounds
$$
 \begin{aligned}
 E&=B_0+\log(2+U),\qquad r_*=20d(T_*)+O(E),\\
 H(W_0,\ldots,W_{t-1})&\ge d(U)-r_*,\\
 \log|\operatorname{supp}Y_i[h]|&\le r=20d(T)+O(E).
 \end{aligned}                                                  \tag{3}
$$
The support estimates follow from [the two real cylinder count](THREE-REAL-SAMPLES.md#3-a-canonical-basis-and-three-images), applied also to the original input at height $T_*$ and depth $b$. These counts just require the available test height. To prove the entropy lower bound, specify this original residue at $b$ and the further reducing matrix, at total log cost at most $20d(T_*)+O(E)$. The changed word list determines the changed real slope in an interval of length at most $e^{-2U}$. The bounded inverse of the normalized basis puts the original slope in an interval of diameter at most $4K^2e^{-2U}$ by the determinant calculation in [MANY-HOLES §2](MANY-HOLES.md#tiling-and-passage-back-to-the-original-slope). The original crossing cylinders have disjoint interiors and lengths at least $e^{-2U}/(2(A+1)^2)$. This costs another $O(B_0)$ in log count. Enlarge $r_*$ to include it.

Put $\mathcal F_i=(Y_0[h],W_0,\ldots,W_{i-1})$ and
$$
 \mathcal D=M d(s)-d(U)/t,\qquad
 \Delta=t\mathcal D+r+r_* .
$$
By [splitting](THREE-REAL-SAMPLES.md#2-splitting-at-real-valued-heights) and (3),
$$
 d(U)/t\le d(T)\le M d(s),\qquad
 \sum_{i<t} (d(T)-H(W_i\mid\mathcal F_i))\le\Delta .             \tag{4}
$$
The first inequalities hold in the original crossing families, independently of the basis change. In particular $\sum_i I(W_i;\mathcal F_i)\le\Delta$.

## 2. Omitted classes and a bound for exceptional blocks

### Common time coordinate

At an original depth $a\ge1$ put $N=p^a$. For a real interval $I$ use the set $S_a(I)$ of [ANCHORS](ANCHORS.md). It consists of the depth-$(a+D)$ projective classes annihilating a primitive-at-$p$ column $z$ in the depth-$a$ lattice with
$$
 D_{\alpha,\rho}(z)\le16N,\qquad
 \log(|gz|/\sqrt N)\in I .
$$
We use only heights for which the relevant test bounds hold. At depth $a'=a-b>0$ after the change of basis and $i$ crossings these same sets correspond bijectively after translating time by $\theta_i$. Here $\theta_0=O(B_0)$ and
$$
 T\le\theta_{i+1}-\theta_i\le T+B_0,\qquad
 |\theta_i|\le 2U .
$$
Indeed the initial translation is the logarithm of the factor in the reduced second form, and crossing a product $P$ translates by $\log(gP)_1$ in that current cut. The point of this coordinate is that the original $S_a$ does not depend on $b$ or $j$.

Use the fixed constants
$$
 \gamma=1/10,\qquad \gamma'=1/8,\qquad R_0=q .
$$
For each $i,a'$ call
$$
 \begin{array}{ll}
 I_i=[\theta_i+4,\ \theta_i+s-5B_0],&
 I_i^+=[\theta_i-3R_0 T,\ \theta_i+3R_0 T].
 \end{array}
$$
The following three observations are used.

1. Every member of $S_a(I_i)$ gives, in the current chart, a missing refinement over $Y_i[a']$ **for all** cuts with that same parent and the same first $s$-crossing. This is the robust omission estimate in [ANCHORS](ANCHORS.md). Thus the number of these classes is a lower bound on the number of holes after any further conditioning which fixes those data.
2. At the end of each $W_i$ choose one primitive-column class $A_{i+1,a'}$ above $Y_{i+1}[a']$ using only this last parent and a suffix of $W_i$ of log cost $O(B_0)$. In the original coordinates it belongs to $S_a$ at a time within $O(B_0)$ of $\theta_{i+1}$. The same suffix suffices at all depths. This is the terminal construction in [ANCHORS](ANCHORS.md).
3. The list of these classes at the preceding at most $R_0$ ends, transported to the current cut, is known from $\mathcal F_i$. Each earlier output parent is determined by that history. Transport uses multiplication by the intervening digit products. All these preceding classes and the new one correspond to members of $S_a(I_i^+)$.

For each pair $i,a'$ define an exception if $|S_a(I_i)|<q^\gamma$ and either
* $|S_a(I_i^+)|>q^{\gamma'}$, or
* the larger set has size at most $q^{\gamma'}$ but the new terminal class is absent from the preceding list, after transport to the same cut.

Let $P_{j,b,i,a'}$ be its probability in the original uniform experiment. Outside the exception we either have at least $q^\gamma$ common holes, or the new class is transported from a known list of size at most $q^{\gamma'}$.

### Counting the exceptions

For each $j,b$ define
$$
 E_{j,b}^{\rm cl}
 =\frac{\log p}{t_jT_j}\sum_{i<t_j}\sum_{a'=1}^{h}P_{j,b,i,a'} .
$$
We claim that
$$
 \operatorname{avg}_{j,b} E_{j,b}^{\rm cl}
       \ll M/J+q^{\gamma'-1}.                                  \tag{5}
$$

For the second exception, fix one original experiment outcome and $j,b,a'$. Split the blocks into successive groups of $R_0$ ends. Each new class absent from the preceding list is a first appearance within the group. At an index counted as the second exception, the whole group up to that end has contributed at most $q^{\gamma'}$ distinct classes, since those times lie in $I_i^+$. Use the last counted index of the group. This gives at most $q^{\gamma'}$ charged indices per group, hence the second term of (5).

For the first exception, fix again an original experiment outcome. For each original depth $a$ and time $x\in[-3U,3U]$ define the indicator $F_{j,a}(x)$ of the two inequalities
$$
 |S_a([x-s_j/4,x+s_j/4])|<q^\gamma,\qquad
 |S_a([x-4R_0 T_j,x+4R_0 T_j])|>q^{\gamma'} .
$$
The maximum required height lies below $e^{4U}$ by [the height estimate](ANCHORS.md), since the log height is at most $3U+4qT_*+T_*+O(\log p+1)$. For each $a,x$ at most one $j$ is possible, since $s_{j+1}/4\ge4R_0 T_j$. Only monotonicity under inclusion of intervals is used. If the first exception holds at $i,a'$, then $F_{j,b+a'}=1$ on $[\theta_i+s/3,\theta_i+2s/3]$. These subintervals are disjoint for different $i$ at fixed $j,b$. Thus the number of such $i$ divided by $t_j$ is at most
$$
 \frac{3M}{U}\int_{-3U}^{3U}F_{j,b+a'}(x)\,dx .
$$
For a fixed $j$ and original $a$, there are at most $h\le T_j/\log p$ pairs $b,a'$ with $b+a'=a$. All the original depths lie between 1 and $2B_*$. Therefore multiplying by $\log p/T_j$, averaging over $b,j$ and summing the integrals gives at most
$$
 \frac{3M}{U J B_*}
 \sum_{a=1}^{2B_*}\int_{-3U}^{3U}\sum_{j<J} F_{j,a}(x)\,dx
 \le \frac{36M}{J}.
$$
Taking expectations proves (5). The arbitrary initial depth is important. Averaging only over word heights would change the range of lattice depths being counted at every step.

## 3. The information estimate with the past available

In the [three-input sampling experiment](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images), draw three independent **histories** $\mathcal F_i$ conditional on the same $W_i$. Each history determines $Y_i[h]$ and the preceding lists of §2. The information in these three histories about $W_i$ is at most $3I(W_i;\mathcal F_i)$, whose sum is at most $3\Delta$ by (4). The sampled rows still have precisely their original conditional distribution given $W_i$. Thus the separation and bad-sample estimates from [SHORT-EQUATIONS §3](SHORT-EQUATIONS.md#information-and-bad-samples) are unchanged with $\Delta$ in place of $t\mathcal D+r$. In particular $d(T)$ times the sum of failure probabilities is $O_M(\Delta+tE)$.

For the interval estimates the relevant cost is now conditional on $\mathcal F_i$. We can use the history to restrict possible translations even though the Fourier estimate will **average over the histories**. Keeping this distinction avoids making the input a point mass in the Fourier calculation.

### A single group of digits

At block $i$ write $Y=Y_i$, $Z=Y_{i+1}$, $W=W_i$. Use the case $J_i=J(W)$ of [SHORT-EQUATIONS §3](SHORT-EQUATIONS.md#3-conditional-estimates-on-intervals). As before only word-determined data belong to $J_i$. Record, in addition, the first crossing at $s$, the short suffix of §2 and $P(W)\bmod q^{L+1}$. The extra charge is at most $d(s)+O_L(B_0)$ per interval. At a parent depth $v$ divisible by $D$ with $(L+1)D\le v<n+b_0$, let $\mathcal C$ be these records, the case and $Y[v],Z[v]$. Put $F_0=(L+1)D$. On each fixed context of positive probability the next $F_0$ digits satisfy
$$
 X'=uX+B\quad\bmod q^{L+1},\qquad B'=B\bmod q^L.
$$
Here $X,X'$ are the input and output refinements, $u$ is a fixed unit and $B$ is a function of $(Y[v],W)$. This is [the affine relation](SHRINKING.md#decoding-a-block). It holds for **every** row above this input parent, by the fractional linear identity, since $v\ge F_0$. In particular it applies also to the marked classes from the preceding list.

On this context let $e_*=I(X;B)+I(X';B)$, and let $H_d=H(X[d+D]\mid X[d])$ with brackets denoting reduction. Set
$$
 \tau=3/1000,\quad \eta=1/2000,\quad
 \beta=0.504,\qquad s_*=2^{-16}q^{-1+\tau}.
$$
For each $0\le d<LD$ call a class of $X[d]$ rich if at least $q^\gamma$ refinements to $X[d+D]$ are missing from its conditional support, given the context. Call $d$ rich if the mass of rich classes is at least $q^{-\eta}$. Mark an outcome as exceptional in this group if for some $d$ which is not rich, the actual class is rich or the exception of §2 occurs at $a'=v+d$. Write $\pi$ for the conditional probability of this mark. Averaging over contexts gives
$$
 \mathbb E\pi\le LD q^{-\eta}
          +\sum_{0\le d<LD}P_{j,b,i,v+d}.                        \tag{6}
$$
The first term comes from the definition of a depth which is not rich. In the second term we simply discard all other requirements. The depth range is within $h$.

We claim, still in the fixed context, that
$$
 H(B'\mid\mathcal F_i)
 \le \beta H(X)+A_*e_*+\log 2+\pi L\log q,
 \qquad A_*=2^{17}L q^{1-\tau}\log q .                           \tag{7}
$$

### Bounding the number of translations

Use $\mu=\mathcal L(uX)$ and $\nu=\mathcal L(X')$ on the fixed context. Accept an outcome if it is unmarked and its **actual full translation** $B$ has squared Hellinger distance $\mathfrak h^2(\tau_B\mu,\nu)\le s_*$. The probability that the distance test fails is at most $2e_*/s_*$ by the same conditional relative entropy calculation as in [SHRINKING §1](SHRINKING.md#1-entropy-cost-of-a-translation).

Now fix one history in the context. For every distinct $B'$ that occurs on an accepted outcome with this history, choose one such outcome and its actual full lift $B$. Keeping actual lifts matters when the digit interval used for splitting extends beyond $LD$. For any subset of at least two chosen lifts let $d<LD$ be their first digit of disagreement. Split them by their $m\ge2$ values modulo $p^{d+D}$.

Subtract one lift, divide by $p^d$ and reduce modulo $q$. Among the $m$ values are zero and a unit. The Fourier and variation estimates in [MANY-HOLES (6)–(8)](MANY-HOLES.md#entropy-on-every-fiber) give, with $x=\log m/\log q$,
$$
 H_d\ge
 \log q\max\{(1-\tau)/2,\ \min(1-\tau,2x-\tau)\}-O(1).           \tag{8}
$$
This part uses no zeros of the law. It uses the Hellinger distances of the selected lifts under the original fixed context, even though the list being counted may be further restricted by a history.

* If $d$ is rich, repeat the averaged Fourier inversion over omitted sites in [MANY-HOLES (7)](MANY-HOLES.md#using-all-the-missing-classes), with mass $q^{-\eta}$ in place of $1/2$. Unit multiplication by $u$ preserves the classes and their refinement counts. This gives
$$
 q^{-\eta}\le 8s_*(120q^2/m^2+4q^{1-\gamma}+4),
 \qquad m\le q^{(1+\tau+\eta)/2}.
$$
Here $\tau+\eta<\gamma$. The bound on $m$ holds for all sufficiently large $q$.

* If $d$ is not rich, all the representatives are unmarked. In particular the actual parent at $v+d$ is not rich. By the common omission property in §2 the short interval has fewer than $q^\gamma$ classes. There is no exception of §2, so the next anchor must come from the list of at most $q^{\gamma'}$ transported preceding classes. This input list is fixed by the history. The output parent $Z[v+d]$ is fixed as well because $B\bmod p^d$ is common to the subset and $X$ is fixed by the history. Hence the output anchor is fixed by the recorded suffix. Each preceding class has one prescribed coordinate modulo $p^{d+D}$ in the input chart at $v$. Under the common unit $u$ it can reach the prescribed output coordinate for only one $B\bmod p^{d+D}$. We conclude $m\le q^{\gamma'}$.

In both cases $x\le(1+\tau+\eta)/2$. The ratio of $x$ to the maximum in (8) is at most $(1+\tau+\eta)/(2(1-\tau))<0.504$. This follows by splitting at $(1+\tau)/4$ and $1/2$ as in MANY-HOLES. The strictly positive margin absorbs $O(1)$ for large $q$. Therefore $\log m\le\beta H_d$.

Recurse within each child. The successive charged depth intervals are disjoint on every path and lie within $F_0$ digits. Their entropies sum to at most $H(X)$ in the fixed context. Giving the same conditional weight to each child proves that at most $\exp(\beta H(X))$ different accepted residues occur for this history. The bound is also true if none or only one occurs. Send an acceptance bit and use the trivial $L\log q$ cost otherwise. Averaging over histories proves (7), including the stated coefficient of $e_*$.

## 4. Summation and contraction

We detail the summation first using the recovery in [SHORT-EQUATIONS §2](SHORT-EQUATIONS.md#2-recovery-using-short-equations). A later improvement can use the same summation with a different number of intervals and different lengths.

Consider one requested output interval $[a_1,a_2)$ per case, either of whose endpoints may depend on $J_i$. For clarity the $i,j$ conditional-law notation of SHORT-EQUATIONS is replaced here by a random pair of endpoints. Write $\operatorname{cost}$ for the sum over $i<t$ of
$$
 H(Y_{i+1}[a_2]\mid\mathcal F_i,J_i,Y_{i+1}[a_1]).
$$
The length of any variable-depth record is known under the conditioning. There is an upper bound
$$
 \begin{aligned}
 \operatorname{cost}
 &\le d(T)\sum_{i<t}\mathbb E\left[
     (1+1/L)\beta\,\frac{3(a_2-a_1)\log p}{4T}+O(1/M)
   \right]\\
 &\quad+O_{M,L}\bigl(A_*\Delta+tE\bigr)\\
 &\quad+O_L\left(tT\left\{\frac{1}{\log q}
            +(\log q)q^{-\eta}+(\log q)E_{j,b}^{\rm cl}\right\}\right).
 \end{aligned}                                                 \tag{9}
$$
All occurrences of $j,b$ here still refer to the chosen scale and basis. The first implicit constant is absolute.

Indeed use exactly the averaging over $L$ offsets in [SHORT-EQUATIONS §3](SHORT-EQUATIONS.md#projective-outputs-on-selected-intervals), replacing its local estimate by (7). Give the extra records before the group decoding, at cost $d(s)+O_L(B_0)$ per block. Since $M d(s)\le d(T)+\mathcal D$, this fits the first two lines of (9). The three-real-sample estimate [there, (7)](SHORT-EQUATIONS.md#real-samples-conditional-on-a-parent) still holds with $O_M(\Delta+tE)$ in the error, by (3)–(4). It bounds the input entropy term in (7) after dropping all conditioning except $J_i$ and the parent and enlarging the requested interval by $F_0$ at the right. Importantly, this term uses the law on the context, without the history. The information term in (7) also uses that law. Extend the sum of nonnegative information terms over all groups before averaging over $J_i$. The same cancellation as in SHORT-EQUATIONS bounds it, before multiplication by $A_*$, by $(1+1/L)(2\Delta+r)$. These arguments give the first two lines of (9).

There are $O(T/\log q)$ starting depths $v$ per block, even including all offsets. This bounds the contributions of $\log 2$ in (7) and $LDq^{-\eta}$ in (6) by the first two terms in braces in (9). Each $a'=v+d$ in the second term of (6) occurs at most $L$ times over the full list of groups because $v$ is divisible by $D$. Inserting the definition of $E_{j,b}^{\rm cl}$ proves the last term, using that $p$ is fixed. In all these error terms one can drop the requirement that the group is used by the current case, since the charges are nonnegative.

Apply (9) to each requested interval of the three sampled histories in decoding order. For each sampled history and the corresponding word the marginal law is the original one. As in [SHORT-EQUATIONS §4](SHORT-EQUATIONS.md#4-contraction-and-the-finite-cover), preceding observations supply the needed output parents on success, and the failure event and sign bits cost $O(1)$ extra per block besides the full cost on failures. The information in the histories is bounded by (4). The original recovery has at most five requested intervals and gives the following leading coefficients of $d(T)$, up to $O(1/L+1/M)$:
$$
 \frac34(0.504)(2.64)=0.99792,\qquad
 \frac34(0.504)(2.32-4z)+0.12+z=0.99696-0.512z .
$$
Here $z\ge0$ is the valuation loss divided by the height as in SHORT-EQUATIONS. Choose $L$ and then $M$ to make both coefficients at most $c_0=0.999$. These choices are absolute. With $K_*\asymp_{M,L} q^{1-\tau}\log q$ sufficiently large the result is
$$
 \begin{aligned}
 \frac{d(U)}{tT}
 &\le c_0\frac{d(T)}T+K_*\left(\frac{d(s)}s-\frac{d(U)}U
                  +\frac{r+r_*}{U}\right)+O_{M,L}(E/T)\\
 &\quad +O_L\left(\frac1{\log q}+(\log q) q^{-\eta}
                     +(\log q)E_{j,b}^{\rm cl}\right).
 \end{aligned}                                                  \tag{10}
$$
The entropy loss in (3) has been included in the $r_*$ term.

Put $f_0(u)=d(u)/u$. By the integer ratios in (2), $f_0(s),f_0(T)\le f_0(s_{\min})$, while $tT=U$ for every pair of parameters. Average (10) over $j,b$. The term in the last line is $o(1)$ as $q\to\infty$ by (5) and $J\ge\log^2 q$. The same is true of $E/T$, uniformly in $s_{\min}\ge s_0$, since $\log U=\log s_{\min}+O_M(\log^3 q)$. Also $r+r_*\ll T_*+E$ by counting rational convergents. Thus $K_*(r+r_*)/U=o(1)$ by (2). Altogether we obtain
$$
 f_0(\mathcal R s_{\min})
 \le c_0 f_0(s_{\min})
       + K_*\{f_0(s_{\min})-f_0(\mathcal R s_{\min})\}
       +\varepsilon_q,\qquad \varepsilon_q\longrightarrow0.     \tag{11}
$$
The same bound holds for an empty large family. The errors tend to zero **before** division by $1+K_*$. This uniformity is useful when iterating many times.

Rearranging and iterating down to $[s_0,\mathcal R s_0)$ yields
$$
 \begin{aligned}
 f_0(u)&\ll (u/s_0)^{-\kappa}+\frac{\varepsilon_q}{1-c_0}
                    \qquad(u\ge s_0),\\
 \kappa&=\frac{-\log(1-(1-c_0)/(1+K_*))}{\log\mathcal R}
          \gg \frac{q^{-1+\tau}}{\log^4 q}.
 \end{aligned}                                                   \tag{12}
$$
Indeed the initial $f_0$ is bounded absolutely and the additive term is the geometric sum of $\varepsilon_q/(1+K_*)$. No stationarity of the original source has been assumed.

For (1) take $C=\min(1/2,c/(2 w(Q)^\xi))$ and $u=\sqrt{\log Q}$. For $\xi>0$ we have $q\asymp_{c,p}w(Q)^\xi$, $\log s_0=O_{c,p}(1+\log w(Q))$ and $\log u\sim w(Q)/2$. Since $(1-\tau)\xi<1$, (12) gives $d(u)=o(u)$. The case $\xi=0$ follows by monotonicity. Use [the finite real cover argument](SHRINKING.md#5-from-finite-cuts-to-actual-denominators) to deduce (1). The same proof works if $\limsup\log(1/c(Q))/\log w(Q)<1/(1-\tau)$ in place of the stated power, dealing with bounded $q$ on subsequences by the fixed-constant estimate.

Finally [the dyadic argument](THREE-PADIC-SAMPLES.md#5-metric-consequences) gives the uniform limit off a set of Hausdorff dimension zero. The set where $\liminf_{b\to\infty}w(b)^\xi b|b|_p\|bx\|>0$ has packing dimension zero by taking countably many positive lower bounds valid from $b=1$. Each of the two exceptional sets can be chosen simultaneously for all primes and the indicated exponents by countable unions.

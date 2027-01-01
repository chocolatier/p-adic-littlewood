# Costs for a growing number of word lengths

**Research draft.** This note tracks the dependence on the number
of levels in [MATRIX-TILINGS](MATRIX-TILINGS.md). It gives a
comparison of conditional laws at an adaptively chosen depth
without a factor for the number of possible depths. It also
counts transport exceptions for a test averaged over a positive
proportion of the last digits. The local matrix estimate is a
separate input.

## 1. Parameters

Use the same finite cuts, first-crossing families, $C,A,K,B_0$,
$q=p^D>256/C$ minimal, and $d(x)=\log|\mathcal U(x)|$ with the
empty-family convention of MATRIX-TILINGS §1. Fix $p$, let
$D\to\infty$ and put
$$
 \begin{gathered}
 B=\log D,\qquad \theta=B^{-100},\qquad L=1000,\qquad
 M=\lceil B^2\rceil,\qquad F=(L+2)D,\\
 \rho=\lceil40\log_p B\rceil,\qquad
 m=\lceil10000\log_p B\rceil,\qquad
 r_1=\lceil20000\log_p B\rceil .
 \end{gathered}
$$
Use admission threshold $\theta$ for total variation in the
first-depth rule [MATRIX-TILINGS (5)](MATRIX-TILINGS.md#3-selection-of-parents-and-the-weight-at-each-length).
Increase the lengths by
$r_{j+1}=\min(\lfloor1.002 r_j\rfloor,\lfloor0.999D\rfloor)$
until the cap $r_J=\lfloor0.999D\rfloor$. Each uncapped step
increases the length by a factor at least $1.001$ for sufficiently
large $D$. Hence $J=O(B)$.

Take $u_0\ge q^3$ and
$$
 \begin{gathered}
 H=\lceil B^8\rceil,\qquad G=100M^{J+2}q^3,\qquad
 s=G^\ell u_0\quad (0\le\ell<H),\\
 T_{\max}=M^{J+1}G^{H-1}u_0,\qquad
 U=q^4 T_{\max},\qquad B_*=\lceil T_{\max}/\log p\rceil,\\
 0\le b_{\rm init}<B_*,\qquad E=B_0+\log(2+U).
 \end{gathered}                                                   \tag{1}
$$
In particular $U/u_0$ is an integer independent of $u_0$ and
$$
 \log(U/u_0)=O_p(DB^8),\qquad
 E=O_p(\log u_0+DB^8),\qquad M^J=\exp(O(B\log B)).
$$
All large-$D$ estimates are uniform over $u_0\ge q^3$.
Implied constants may depend on $p$ and fixed numerical choices,
and are independent of $D,M,J,u_0$ otherwise.

For each $(\ell,b_{\rm init})$ take precisely the common-start
experiment of [MATRIX-TILINGS §2](MATRIX-TILINGS.md#2-common-starting-positions-at-all-lengths).
It has
$$
 \begin{gathered}
 T_j=M^{j+1}s,\qquad m_j=M^j,\qquad
 s_j=T_j/M,\quad h_j=\lfloor2T_j/\log p\rfloor,\qquad
 \mathfrak d_j=M^{j+1}d(s),\\
 n=U/T_0-m_J,\quad t_j=n/m_j,\qquad
 \mathcal I_{j,e}=\{e+k m_j:0\le k<t_j\}\quad(0\le e<m_j).
 \end{gathered}
$$
Thus all offsets together cover each start $0\le i<n$
exactly once at every level $0\le j\le J$, and
$t_jT_j=U-T_J$. The largest overshoot of any tuple satisfies
$$
 \log l(W_i^j)\le T_j+m_jB_0,\qquad
 \frac{m_jB_0}{T_j}=\frac{B_0}{Ms}.
$$
Consequently the test-height bounds of MATRIX-TILINGS hold
uniformly, including the tests through $2U$ at all boundaries.

Write $f(x)=d(x)/x$ and use
$$
 \Delta=U(f(s)-f(U))+C_1(T_{\max}+E)                            \tag{2}
$$
with a sufficiently large absolute $C_1$. This is the same
nonnegative budget at every level and offset of the experiment.
Below fix a level and offset and abbreviate $t=t_j$, $T=T_j$,
$\mathfrak d=\mathfrak d_j$. All sums over $i$ are on this
tiling unless indicated otherwise.

## 2. Information sums with uniform constants

Keep the history $\mathcal F_i$ and notation of MATRIX-TILINGS,
in particular the next longer tuple $\Omega_i=W_i^{j+1}$ if
$j<J$. Use $W=W_i^j$, $Y=Y_i$, $Z=Y_{i+m_j}$. Write $B_i$
for the pair of the event bit and stopping depth, distinct
from the scalar parameter $B$. Write $\Lambda_i$ for this
pair together with the word case. As long as the case uses
a bounded number of integer endpoints of size $O(T)$ and a
bounded number of additional fixed choices, its entropy and
that of $\Lambda_i$ are $O(E)$. The other word records in
$J_i^*$ have log cost at most $\mathfrak d/M+O(B_0)$ by
[MATRIX-TILINGS §3](MATRIX-TILINGS.md#short-word-records).
No bound on their entropy is needed in the information sums.

Set $e_i=\mathfrak d-H(W_i^j\mid\mathcal F_i)$. Then
$$
 \begin{aligned}
 \sum_i I(W_i^j;\mathcal F_i)&\le\sum_i e_i\le\Delta,\\
 \sum_i I(Y_i[h_j];\Omega_i)&=O(M\Delta)\quad(j<J).
 \end{aligned}                                                   \tag{3}
$$
Indeed the costs of omitting the $m_J$ basic words and of
specifying the initial history in MATRIX-TILINGS (3) are
$O(T_J)$ by the projective count and $m_Jd(T_0)\ll T_J$.
The initial change of basis costs $O(T_{\max}+B_0)$ including
the original cylinder count. The implicit constants are
absolute. In the second line each deficit occurs at most $M$
times and the last at most $M-1$ starts cost at most
$M(2T+\log 2)$ together, by the proof of MATRIX-TILINGS (4).

For group starts $D\mid v$, $d_0+F\le v$ and $v+F\le h_j$
write
$$
 S=(J_i^*,Y[d_0],\mathcal M_v),\qquad
 \mathcal C=(S,Y[v]),\qquad A'=\mathcal M_{v+F}.
$$
Here $\mathcal M_v$ is the matrix action on the selected ball
through depth $v$. Fixing $\mathcal C$ fixes both parents.
Use the refinements $X=Y[v:v+F]$ and $X'=Z[v:v+F]$,
and write $\sum^{\rm av}$ for summation over starts and groups
averaged over the $L$ offsets of the depth grid, as in
[MATRIX-TILINGS §4](MATRIX-TILINGS.md#4-the-matrix-and-row-information-sums).
Charges on selected contexts are always weighted by their
original probabilities. The two bounds there give
$$
 \begin{aligned}
 \sum_{i,v}^{\rm av} I(A';\mathcal F_i\mid S)
   &\le(1+2/L)\left(\Delta+\sum_i H(B_i)\right),\\
 \sum_{i,v}^{\rm av}\{I(X;A'\mid\mathcal C)
               +I(X';A'\mid\mathcal C)\}&=O(\Delta+tE).
 \end{aligned}                                                   \tag{4}
$$
Only the overlap factor $1+2/L$, the terminal entropy
$2T+\log2$ and the label entropies enter in addition to (3).
In particular both implied constants are absolute. The
extension at unused contexts in MATRIX-TILINGS (10) precedes
restriction to any branch. By data processing the second
line also bounds the two informations for the translation
parameter determined by $\mathcal C,A'$. At level zero take
the coarser $\mathcal C=(J_i^*,Y[v],Z[v])$ and the word as
child in that line.

## 3. Conditional comparison at a selected depth

At $j<J$ put $r'=r_{j+1}$. For $0\le u\le F-r'$ define
$a=v+u$ and let $V_u$ be the total variation distance between
the laws of $Y[a:a+r']$ given respectively
$$
 (\mathcal C,Y[a])\qquad\text{and}\qquad (Y[a],\Omega_i)
$$
at the actual data. This includes $u=d+\rho$ for $0\le d<LD$,
and also $u=d$ at level zero. We have
$$
 \boxed{\displaystyle
 \sum_{i,v}^{\rm av}
 \mathbb E\!\left[\max_{0\le u\le F-r'}
               \mathbb E(V_u^2\mid\mathcal C)\right]
       \ll M\Delta+tE .}                                      \tag{5}
$$
This replaces the sum over shifts in MATRIX-TILINGS (11).
The maximum is over the conditional means. A maximum inside
the inner expectation would be a different assertion.

To prove (5), fix the data $\mathcal T=(Y[v],\Omega_i,B_i)$
and take the following laws of the **whole** refinement $X$
at these data,
$$
 \mu=\mathcal L(X\mid\mathcal T),\qquad
 \lambda=\mathcal L(X\mid\mathcal C),\qquad
 \nu=\mathcal L(X\mid Y[v],\Omega_i).
$$
The context $\mathcal C$ is determined by $\mathcal T$,
including on the unused extension of §2. In particular the
word records and both parents are known. For each fixed
$u$, conditioning $\lambda$ and $\nu$ on $X[u]$ gives the
two laws in $V_u$ after projection to the next $r'$ digits.
Insert the same conditional projection of $\mu$. By the
triangle inequality, $d_{\rm TV}^2\le{\rm KL}$ and the
chain rule for relative entropy,
$$
 \mathbb E(V_u^2\mid\mathcal T)
 \le2{\rm KL}(\mu\Vert\lambda)+2{\rm KL}(\mu\Vert\nu).
$$
For example the divergence of the conditional projection
from $\mu$ to $\lambda$, averaged over $X[u]$ under $\mu$,
is one of the nonnegative terms of $\mathrm{KL}(\mu\Vert\lambda)$
when the digits are split into the first $u$, the next $r'$
and the rest. The right side is independent of $u$. Thus it
also bounds the maximum of the conditional means at these
data. Averaging down to $\mathcal C$ proves the desired
pointwise comparison, and works equally for a maximum given
the coarser $S$ or a choice of $u$ determined by $\mathcal T$.

The unconditional expected divergences are bounded by
$$
 I(X;\Omega_i,B_i\mid Y[v]),\qquad
 I(X;B_i\mid Y[v],\Omega_i),
$$
respectively. For the first bound use that $\mathcal C$
contains $Y[v]$ and is determined by $\mathcal T$. By chaining
over the whole groups, the sum is at most $1+2/L$ times
$$
 \sum_i\{I(Y_i[h_j];\Omega_i)+2H(B_i)\}.
$$
This proves (5) by (3). In particular a comparison test
requiring every indicated conditional mean to be at most
$B^{-400}=\theta^4$ fails on total mass
$O(B^{400}(M\Delta+tE))$. Group replacement costs $O(D)$
per failure. There is no factor for the number of shifts.

## 4. Real recovery and failure costs

For any labels $\Lambda_i$ of entropy $O(E)$ and intervals
$[a_i,c_i)\subseteq[0,h_j)$ determined by them, we have the
following uniform version of MATRIX-TILINGS (13),
$$
 \begin{aligned}
 \sum_i H(Y_i[c_i]\mid Y_i[a_i],\Lambda_i)
 \ \le\ &\frac{3\mathfrak d}{5T}
             \sum_i \mathbb E[(c_i-a_i)\log p]\\
 &+O(t\mathfrak d/M)+O(M(\Delta+tE)).
 \end{aligned}                                                  \tag{6}
$$
This also holds with the output rows, by shifting the labels
one position forward and paying $2T+\log2$ at the last output.

Here is a way to avoid even the factor $m_j$ in the overshoot
error in that proof. At $j\ge1$ take the **entire first
subtuple** $W_i^{j-1}$ for the short observation $V'_i$.
Its log support is at most $\mathfrak d/M$ and $M$ such
consecutive observations specify $W_i^j$ exactly. At $j=0$
take the first crossing at $s$, using the ordinary splitting
argument. At every level this gives
$$
 \sum_i\{\mathfrak d/M-H(V'_i\mid Y_i[h_j],\Lambda_i)\}
       \le\Delta+\sum_i H(\Lambda_i).
$$
For the longer levels these candidate observations are
prefix-free, since each consists of the same number of
basic first crossings. Their cylinder endpoints have
denominators at most $2\exp(s_j+m_{j-1}B_0)$. The ordinary
finite test separates eligible slopes from distinct
observations by at least
$$
 \sigma e^{-2s_j-2m_{j-1}B_0}/4\ge e^{-3s_j},
$$
since $m_{j-1}B_0/s_j=B_0/(Ms)$.

This is all the original short observations need to give
in [REAL-EQUATIONS](REAL-EQUATIONS.md). In the interpolation
estimate (5) there use the lower bound $e^{-3s_j}$ itself
for the separation. In the exceptional quadratic test of §4
there exclude each subtuple containing an eligible original
slope with polynomial value at most $e^{-20s_j}$ in absolute
value. Three distinct such subtuples would again contradict
the coefficient bound by interpolation using precisely this
separation, so at most two are excluded. The transformed
slopes still use ordinary crossings at $s_j$, of log count
at most $\mathfrak d/M$.

The information in the three two-word observations costs
$O(\Delta+tE)$ by the two consecutive deficits and the
label entropy as in MATRIX-TILINGS §6. For the three draws
the mean failure probability times $\mathfrak d/M$, summed
over starts, is $O(\Delta+tE)$ by the short observation
deficit. The full row costs at most $20\mathfrak d+O(E)$
in log support even on failure. Hence the total failure
cost is $O(M(\Delta+tE))$. On success the deterministic
precision bound in REAL-EQUATIONS has absolute constants,
and its finitely many rounded endpoints have cost $O(E)$.
The unused terminal start costs $O(T)$, covered by $\Delta$.
This proves (6).

For completeness the word recovery failures in
[LOGLOG §2](LOGLOG.md#2-a-deterministic-decoder-with-two-prices)
also cost $O(M(\Delta+tE))$. Use
$$
 k_j=\left\lceil\frac{6s_j+50m_{j-1}B_0}{\log p}\right\rceil
    \quad (j\ge1),\qquad
 k_0=\left\lceil\frac{6s+50B_0}{\log p}\right\rceil .
$$
For $j\ge1$ the last subtuple of the preceding word has
matrix norm at most $\exp(s_j+m_{j-1}B_0)$ in maximum entry.
Thus the commutator and trace estimates in
[SHRINKING §3](SHRINKING.md#3-two-multiplicity-estimates)
give $O(1+T)$ possibilities at fixed endpoints. Indeed
$2(8\exp(3s_j+3m_{j-1}B_0))^2<Cp^{k_j}$ and
$2(2\exp(s_j+m_{j-1}B_0))^2<Cp^{k_j/2}$.
The conditional mode times $\mathfrak d/M$ is bounded in
mean by $e_{\rm prev}+e_i+O(E)$ as there. The first position
costs $\mathfrak d\ll T$, and multiplying the sum of the mode
bounds by $O(M)$ proves the claim. The same proof at level
zero uses the suffix and three-pair estimate of
[MATRIX-TILINGS (16)](MATRIX-TILINGS.md#decoding-the-basic-word).

## 5. Terminal transport averaged over depths

At $j=J$ keep the original absolute depths
$a=b_{\rm init}+a'$ of
[MATRIX-TILINGS §7](MATRIX-TILINGS.md#7-counting-the-exceptions-for-the-omitted-classes)
for $1\le a'\le h_J$, together with the same starting
times $\theta_i$. Use the original sets $S_a(I)$ of
[ANCHORS](ANCHORS.md) and replace the list length by
$R_0=q^2$. The two intervals are now
$$
 I_i=[\theta_i+4,\theta_i+T/M-5B_0],\qquad
 I_i^+=[\theta_i-3q^2 T,\theta_i+3q^2 T].
$$
The first crossing at $T/M$ fixes the common omissions at
this depth. The new output class is determined by the short
terminal suffix and the output parent. The list of preceding
at most $q^2$ classes is known to the history, and all these
classes including the new one are in $S_a(I_i^+)$ when
transported into the original coordinates.

Use thresholds
$$
 n_{\rm small}=q/B^{12000},\qquad n_{\rm large}=q/B^{11000}.
$$
Let $P_{i,a'}$ be the probability of the transport exception.
It requires $|S_a(I_i)|<n_{\rm small}$ together with either
$|S_a(I_i^+)|>n_{\rm large}$ or absence of the new class
from the preceding list. Outside this event there are at
least $n_{\rm small}$ common omissions or a valid previous
class from a list of at most $n_{\rm large}$ distinct classes.
One may truncate any longer list to the empty list.
We have
$$
 \operatorname{avg}_{\ell,b_{\rm init}}
 \frac{\log p}{tT}\sum_i\sum_{a'=1}^{h_J}P_{i,a'}
     =O(M/H+1/q).                                               \tag{7}
$$
Indeed the new classes absent from the preceding list when
the larger set is small count at most $n_{\rm large}$ first
appearances in each group of $q^2$ ends, by the last counted
end. Here $t\ge q^2$. For the increase in sizes use centered
radii $T/(4M)$ and $4q^2T$ in the integral argument of
MATRIX-TILINGS (15). At most one scale qualifies at a
fixed absolute depth and time since $G\ge16Mq^2$.
The maximum required log height is bounded by
$3U+4q^2T_{\max}+1.5T_{\max}+O(1+\log p)<4U$. The
$216M/H$ bound from that argument is unchanged.

To convert this count into group charges, let $R_{i,v,d'}$
indicate failure of **both** the common-omission and the
short-list alternatives at $a'=v+d'$, using the actual
joint law and conditioning on $S,Y[a']$ for the omissions.
The event is a subset of the exception counted above, since
the initial crossing is fixed by $S$. Write
$$
 Z_{i,v}=\frac1D\sum_{0\le d'<(L+1)D} R_{i,v,d'} .
$$
For each depth $a'$ there are at most $L+1$ choices of
$v$ over the entire grid. Therefore
$$
 \operatorname{avg}_{\ell,b_{\rm init}}
  \frac{D}{tT}\sum_{i,v}^{\rm av}\mathbb E Z_{i,v}
           \ll M/H+1/q = O(B^{-6}).                           \tag{8}
$$
Let $\mathcal V$ be the integers from $\rho$ through
$\lfloor D/2000\rfloor$. For every $0\le d<LD$ we have
$|\mathcal V|\ge D/3000$ for large $D$ and
$$
 \frac1{|\mathcal V|}\sum_{u\in\mathcal V}R_{i,v,d+u}
                 \le3000 Z_{i,v}.
$$
This is pointwise and simultaneous in $d$. In particular
it also controls the maximum over $d$ and then its
conditional mean given $S$. Charging $O(D)$ for each
context where this mean exceeds $B^{-4}$ costs
$O(B^{-2}tT)$ in the normalized averaging convention
of (8). The same conclusion holds with the test directly
on $\mathbb E(Z_{i,v}\mid S)$. In each case the estimate
is $o(tT/J)$ after averaging, with no factor $D$ left over.

For clarity, in the local argument let $N=D Z_{i,v}$ and
use the actual conditional law of the lift and history at
$S$. The information threshold $B^{-200000}$ changes the
mean of $N/D$ by $O_L(B^{-100000})$ upon replacing this law
by the product of its marginals, by Pinsker and $N/D\le L+1$.
Either of the following allocations suffices.

* Require $\mathbb E(N/D\mid S)\le B^{-4}$ and delete lifts
  of history mean above $B^{-2}$. This deletes $O(B^{-2})$
  conditional probability, with $O(tT/B^2)$ cost for both
  kinds of exceptions together after averaging.
* Require $\mathbb E(N/D\mid S)\le B^{-2}$ and delete lifts
  of history mean above $B^{-1}$. The averaged failed-context
  cost is $O(tT/B^4)$ by (8), while the restoration of
  deleted lifts costs $O(tT/B)$ at this one terminal level.

In both cases the mean of $N/D$ under any law on the
remaining lifts times the original history marginal is
$o(1)$, incompatible with failure of both alternatives with
probability $1-o(1)$ uniformly over $u\in\mathcal V$.

## 6. Total charges

There are $O(tT/D)$ groups in the full grid, even before
averaging over offsets. Consider a bounded number of matrix
and row intervals with endpoints prescribed by the light
labels $\Lambda_i$ as in
[LOGLOG §3](LOGLOG.md#3-charging-the-intervals). Suppose
the local matrix estimate on passing contexts at $j\ge1$
is
$$
 H(\mathcal M_{v+LD}\mid S=s_*)
 \le 2.04\,H(X\mid S=s_*,Y[v])+O(D/B^2).
$$
The arguments below also allow a uniform error $o(D/B)$
in place of $O(D/B^2)$, with $o(tT/B)$ in the conclusion.
If the second terminal allocation in §5 is used, allow
an additional $O(D/B)$ only at $j=J$.
At failed contexts use the trivial $O(D)$ replacement.
The following bounds hold per level and offset, with the
terminal term understood in the average of (8).

* The two information tests at threshold $B^{-200000}$ in
  (4) cost $O(DB^{200000}(\Delta+tE))$. The comparison
  test at $B^{-400}$ costs $O(DB^{400}(M\Delta+tE))$
  by (5).
* Before imposing $E_i^j$, the first-depth selection gives
  probe mass at most $|R|/p^{r_j}+\theta$ in any set $R$
  of residues, in every context specified by the word and
  the selected parent and in mixtures of such contexts.
  Impose the further event only when its conditional
  probability in the context without the event bit is at
  least $B^{-4}$. This multiplies the upper bound by at
  most $B^4$. The discarded contexts on the event have
  total probability at most $B^{-4}$ per group, so cost
  $O(tT/B^4)$. This uses predictability as in
  [MATRIX-TILINGS (7)](MATRIX-TILINGS.md#the-law-on-a-selected-ball).
* The terminal context test of §5 costs $O(tT/B^2)$
  after averaging. The local $O(D/B^2)$ errors together
  cost $O(tT/B^2)$. A bounded number of bits per group
  costs $O(tT/D)$.
* Use (6) on the input intervals after dropping all
  conditioning except the input parent and light labels,
  as in MATRIX-TILINGS §6. The overlap is $1+2/L$ after
  averaging. Use (6) on the output intervals with shifted
  labels. Besides the principal real cost the failure,
  entropy and record charges are
  $O(tT/M+M(\Delta+tE))$. Here $\mathfrak d=O(T)$ by
  the rational count at $s$. The extra lengths from
  interpolation, the selected ball and group boundaries
  cost $O(tT/M)$ since $d_0\log p\le2T/M$,
  $k_j\log p\le7T/M$ and $F\log p=O(D)$.

### The first level

In [MATRIX-TILINGS §8](MATRIX-TILINGS.md#8-the-initial-level-without-a-uniform-probe)
use the coarser context of (4) and the acceptance threshold
$B^{-100000}$ on squared Hellinger distance. The total
rejection cost is $O(DB^{100000}(\Delta+tE))$.
If two accepted translations disagree modulo $p^{LD}$,
their first differing digit $d$ gives conditional mean
total variation from uniform at depth $v+d$ of at most
$$
 2p^{r_1}B^{-50000}\le 2pB^{-30000}.
$$
This follows by averaging the powers of the difference
translation as in that section. On the selected branch
$E_i^0$ the law given $Y[v+d],\Omega_i$ is farther than
$\theta$ from uniform at every sample. The conditional
mean of $V_d^2$ must therefore exceed $\theta^4$ for large
$D$, by the triangle inequality and Cauchy–Schwarz.
Thus the ambiguity cost is covered by (5) at the same
threshold as above. Three independent histories given the
word and event bit cost $O(\Delta+tE)$ in information by
[MATRIX-TILINGS (14)](MATRIX-TILINGS.md#word-entropy-with-the-same-weight).
Their collision and initial record charges are covered by
§4 and the preceding list. This establishes the same error
bounds at level zero.

### Uniform error bound

Altogether the charges additional to the principal entropy
terms on each level are bounded by
$$
 O_p\!\left(DB^{200005}(\Delta+tE)\right)+O_p(tT/B^2)
                                                               \tag{9}
$$
with the terminal contribution averaged as in (8). In
particular the coefficient of $\Delta$ here is independent
of $m_j$. If the stated weaker local error is used, replace
the last term by $o(tT/B)$. The bound (9) holds for each
offset separately before taking the mean over offsets.
With the second allocation add $O(\mathbf1_{j=J}tT/B)$,
as in [STRETCHED (9)](STRETCHED.md#5-information-cost-as-the-parameters-change).

In normalized units the extra part involving $tE$ and
the additive part of (2) are negligible even compared to
$B^{-2}$. In fact for every fixed $c>0$,
$$
 D B^c\exp(O(B\log B))
 \left(\frac{T_{\max}+E}{U}+\frac{E}{T}\right)=o(B^{-2}).
$$
This follows from $T_{\max}/U=q^{-4}$, $T\ge M u_0$,
$u_0\ge q^3$, the bound for $E$ in (1) and monotonicity of
$(\log u_0)/u_0$ above $e$. Thus the only substantial
information term after division by $tT$ is at most
$$
 O_p(DB^{200005})\{f(s)-f(U)\},
$$
since $U/(tT)\le2$. All remaining normalized errors are
$o(1/J)$ with the first terminal allocation. The second
adds $O(1/B)$ at one level only. The common starting
positions still give total
event weight at least one over levels after averaging the
offsets of each, by [MATRIX-TILINGS (6)](MATRIX-TILINGS.md#3-selection-of-parents-and-the-weight-at-each-length).
Consequently the summed coefficient is $O_p(DB^{200006})$.
No factor counting possible depth choices, basic words in
a tuple or offsets is incurred in this coefficient.

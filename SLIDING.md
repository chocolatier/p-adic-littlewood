# A rate outside a set of dimension zero

**Research draft.** The proof below uses finite counting and entropy.
It has not been formally verified or independently peer reviewed.
The [Lean quantitative results](QUANTITATIVE-DIMENSION.md) concern
a fixed positive lower bound.

## 1. Statement

Let $p$ be a prime, $\|x\|$ distance to the nearest integer and
$|p|_p=p^{-1}$. Put
$$
 w(Q)=\log\log(e^e Q),\qquad m_p(x,Q)=\min_{1\le n\le Q}n|n|_p\|nx\|.
$$
We propose that for fixed $p$ and any $0<\xi<1$, the set
$$
 \{x\in[0,1]:m_p(x,Q)\ge\exp(-w(Q)^\xi)\}                       \tag{1}
$$
can be covered by $Q^{o(1)}$ intervals of length $Q^{-2}$.
In particular outside a single set of Hausdorff dimension zero,
$$
 \boxed{\qquad
    \exp(w(Q)^\xi)\,m_p(x,Q)\ \longrightarrow\ 0
   \quad\text{for every prime }p,\quad 0<\xi<1 .
 \qquad}                                                       \tag{2}
$$
The set where the single-denominator weighted liminf is positive for
some such $p,\xi$ has packing dimension zero. Equation (2) concerns
all large $Q$, with the minimizing denominator allowed to depend on
$Q$. Each weight eventually exceeds any fixed power of $\log\log Q$
and grows more slowly than every positive power of $\log Q$. We give
no assertion at $\xi=1$.

The full conjecture concerns every slope. A dimension-zero exceptional
set could still contain counterexamples. For comparison with
almost-everywhere theorems and the obstruction at weight
$\log n\log\log n$, see [the survey](SURVEY.md#how-quickly-can-one-lower-the-bound).

## 2. The two changes to the previous argument

In [STRETCHED](STRETCHED.md) a factor of order $D$ was lost twice,
where $D$ is proportional to $\log(1/C)$ and $C$ is the finite
lower bound. A group of $D$ digits could cost order $D$ if the
required approximate independence failed. In addition we compared
word heights separated by a factor at least $p^D$. We now use the
same list of basic crossings for many overlapping lengths of word.

* [SLIDING-ENTROPY](SLIDING-ENTROPY.md) measures the information in
  a finite past by the difference of two **actual** block entropies
  in this list. This difference telescopes over word lengths. A past
  of $R$ words costs only $O(1+\log R)$ terms of the telescoping sum.
  All estimates that need close agreement with the independent law
  use a short past.
* [SLIDING-ANCHORS](SLIDING-ANCHORS.md) treats the longer past needed
  to compare missing directions. At a common depth, the last subtuple
  of the word specifies a set of $F_i$ missing output directions
  amongst $q=p^D$ candidates. For a small set put
  $r\le\log(q/F_i)<2r$ in dyadic bins. A past of length
  $R=\lceil D^4 e^{4r}\rceil$ usually supplies at least half its
  members while offering at most $q e^{-0.95r}$ input directions.
  An unlikely alignment having probability $\exp(-c r)$ under the
  independent law is tested by **relative entropy at scale $r$**.
  The resulting factor $1/r$ pays for the long past.

In particular no long history is silently treated as independent.
At a single word length the relevant matrix and incoming row can
still be strongly correlated with the distant past.

## 3. Finite experiments and decoder

The [finite-cut condition](ANCHORS.md#1-definitions) at logarithmic
height $u$ requires a primitive projective row $Y$, an irrational
$0<\alpha<1$ and $0<\rho<1$ with
$$
 \frac{|(\alpha,-1)z|\,|(1,\rho)z|}{1+\alpha\rho}|Yz|_p\ge C
 \qquad(0<\|z\|_\infty\le e^u,\ z\in\mathbb Z^2).
$$
Let $\mathcal U(s)$ be the words of regular continued-fraction digits
stopped when the continuant first reaches $e^s$, from cuts good through
$4s$. Write $d(s)=\log|\mathcal U(s)|$, with zero for the empty family,
and $f(s)=d(s)/s$. The
[stopping rule](SHRINKING.md#2-stopping-at-a-continuant) gives
$f(ns)\le f(s)$ at positive integer multiples and $f(s)=O(1)$ at
all the large heights used here.

Use [SLIDING-ENTROPY (1)–(2)](SLIDING-ENTROPY.md#1-one-experiment-for-all-lengths).
Thus $q=p^D$ is the first power above $256/C$, $B=\log D$,
$M=\lceil B^2\rceil$, $L=1000$, $H=\lceil D B^{210000}\rceil$,
$J=O(B)$, $N=q^{12}M^{H+J}$ and $U=NS$, for any real $S\ge q^3$.
All limits are for fixed $p$ and $D\to\infty$, uniformly in
that choice of $S$. With a uniform word in $\mathcal U(U)$, one
fixed witness per word and a chosen initial lattice depth, take
$N$ consecutive first crossings at height $S$ in the changed basis.
If the family is empty the final entropy inequality is immediate.

At scale $0\le\ell<H$ and probe level $0\le j\le J$, a block $W$
has $n=M^{\ell+j+1}$ basic words and nominal log height $T=nS$.
For each offset use $t$ consecutive blocks, with
$tT=U-U/q^{12}$. All levels and scales have the same set of
starts after averaging over offsets. Write $\mathfrak d=n d(S)$
for the log support budget. Use the definitions of the branch
$E_i^j=G_i^j\setminus G_i^{j+1}$ from
[MATRIX-TILINGS §3](MATRIX-TILINGS.md#3-selection-of-parents-and-the-weight-at-each-length)
with the parameters of [MATRIX-COSTS §1](MATRIX-COSTS.md#1-parameters).
The entering row passes $G_i^j$ if at some depth in the specified
range its next $r_j$ digits given the word and the parent have
conditional distribution within total variation $B^{-100}$ of
uniform. Take $G_i^0$ certain and $G_i^{J+1}$ impossible. The event
bit and first selected depth are light labels. If $\pi_{j,e}$ is
the mean branch probability in the tiling with offset $e$, then
$$
 \sum_{j=0}^J n^{-1}\sum_{e<n}\pi_{j,e}\ge1                      \tag{3}
$$
for every initial depth and scale. In (3) the value of $n$ depends
on $j$. There is at least one transition from true to false at each
starting position and sample.

Use the [two-price decoder](LOGLOG.md#2-a-deterministic-decoder-with-two-prices)
at $j\ge1$. It counts an interval of the projective matrix at price
$\lambda=2.04(1+2/L)$ and an interval of a single actual output row
at price one. The case labels and interval endpoints are functions
of the word. The adaptive short equations bound, with the overshoot
and precision adjustments of
[SLIDING-ENTROPY §5](SLIDING-ENTROPY.md#precision-and-the-residual-entropy-difference),
gives
$$
 (\lambda D_{\rm mat}+D_{\rm row})\log p
        \le(0.8\lambda+O(1/M))T .                              \tag{4}
$$
The potential overshoot $nB_0$ has ratio $B_0/S=o(1/M)$ to the
nominal height. The complete first and last subtuples of $n/M$
basic words are given as short records, of total log cost at most
$2\mathfrak d/M$ and determined by $W$. We drop them when applying
the real interval entropy estimate.

## 4. The estimate inside one group of digits

For each starting depth $v$ on the grid of step $D$, take $F$ digits
for the test and $LD$ for the decoder. Average the $L$ possible offsets
modulo $LD$. At a positive level $j$, write $Y,Z=YP(W)$ for the two
projective rows of the word. Let $d_0$ be the selected depth. Take
$v\ge d_0+F$, $v+F\le h=\lfloor2T/\log p\rfloor$. The data
$\mathcal S$ comprise

* the branch, $d_0$, word case, first and last subtuples,
  $P(W)\bmod p^{F+1}$ and $Y[d_0]$,
* the function $\mathcal M_v$ on **all** inputs agreeing with $Y$
  through $d_0$, with values their images through $v$.

Write $A'=\mathcal M_{v+F}$, $y=Y[v]$, $\mathcal C=(\mathcal S,y)$,
$X=Y[v:v+F]$ and $X'=Z[v:v+F]$. With $\mathcal C$ fixed, the action
on the refinements is affine,
$$
 X'=u_y X+B_{A'}(y)\pmod {p^F},
$$
with a known unit $u_y$. The two parents are fixed in $\mathcal C$.
The point of $\mathcal S$ is that we can compare many possible $y$
using a **single** law of functions. The short matrix determines the
derivative on every such ball.

Here is the group bound, at a fixed value $\mathcal S=s$ of the data
on the selected branch outside the exceptions counted in §5.
$$
 \begin{aligned}
 H(\mathcal M_{v+LD}\mid\mathcal S=s)
 &\le 2.04\,H(X\mid\mathcal S=s,Y[v])\\
 &\quad+
 \begin{cases}
 O_p(1+DB^{-50000}) & (1\le j<J),\\
 O_p(1+D/B) & (j=J).
 \end{cases}                                                  \tag{5}
 \end{aligned}
$$
For clarity we give the assumptions and how the local lemmas fit
together. Throughout, probabilities, comparisons and informations
are computed for the actual experiment unless a change of law is
explicitly specified.

1. Before conditioning on the event, the law at the first successful
   probe is within $B^{-100}$ of uniform even after fixing any records
   determined by $W,Y[d_0]$. Whether an earlier depth passed is known
   from those data. Discard selected contexts where the event had
   conditional probability below $B^{-4}$ before fixing its bit.
   The retained probe then satisfies [STRETCHED (3)](STRETCHED.md#2-uniform-estimates-at-a-split).
2. Require $I(A';Y[h]\mid\mathcal S=s)\le B^{-200000}$ and the mean
   given $s$ of the two informations of $X,X'$ with the translation
   given $\mathcal C$ to sum to at most $B^{-200000}$. These suffice
   for the [individual Hellinger tests](MATRIX-GROUPS.md#passing-to-independent-histories):
   only the marginal of $y$ is used there. Delete lifts failing squared
   Hellinger distance $B^{-100000}$ on more than $B^{-50000}$ of that
   marginal. This loses $O(B^{-50000})$ mass. In particular the
   retained test applies to arbitrarily small subfamilies of lifts.
3. At an intermediate level require the maximum conditional mean square
   comparison of [SLIDING-ENTROPY (9)](SLIDING-ENTROPY.md#hellinger-information-and-transfer)
   to be at most $B^{-400}$, with the maximum taken **after** the
   conditional expectation at $s$. At the last level instead impose the
   history tests and the exception-count test of
   [SLIDING-ANCHORS §3](SLIDING-ANCHORS.md#3-when-the-history-is-correlated-with-the-lift).
   These require $I(A';\mathcal F_R\mid\mathcal S=s)\le r/B^{10}$
   for each dyadic bin and a mean count of exceptions at most $D/B^2$.
   The additional deletions cost $O_p(1/B)$ in probability.

Consider any subset of the remaining lifts whose functions still
disagree before $v+LD$. At their first disagreement $d$ measured
from $v$, the difference translations divided by $p^d$ have the form
$$
 c_y\left(a_0+a_1x+a_2\binom{x}{2}\right),\qquad
 Y=y_0+p^{d_0}x
$$
in the chosen chart, through $K$ more digits. Here $c_y$ is a common
unit and the coefficients belong to the lift. This is the
[finite-difference calculation](MATRIX-GROUPS.md#2-a-split-gives-polynomial-coefficients),
including at $p=2$. Put $\rho_*=\lceil40\log_p B\rceil$ and
$m=\lceil10000\log_p B\rceil$. Take $K=r_{j+1}+\rho_*$ at intermediate
levels and $K=D+\lfloor D/2000\rfloor$ at the last level.
In either case $K/r_j<1.005$ for large $D$.

If some probability distribution on the subset gives every coefficient
prefix of length $l$ mass at most $2p^{-2.016l}$ for $m\le l\le K$,
[the Fourier estimate and translation test](STRETCHED.md#2-uniform-estimates-at-a-split)
give approximate uniformity starting $\rho_*$ digits after the split.
They use $1/1.005-0.984>0.011$. The good parents have probability
$1-O_p(B^{-6})$ and the mean total variation error there is
$O_p(B^{-15000})$. For $j<J$ the comparison to the next word then
gives a successful probe on a set of positive probability, impossible
on $E_i^j$. The selected depth $v+d+\rho_*$ lies between $F$ and $h$.
The comparison is valid at this chosen split because the bound used
the divergence of the full refinement before selecting a subinterval.

For $j=J$ the contradiction uses the [list comparison](SLIDING-ANCHORS.md#4-excluding-diffuse-lifts-at-the-last-level).
For each $\rho_*\le u\le\lfloor D/2000\rfloor$ the parent at
$v+d+u$ either has many omitted output directions or its omissions
usually overlap a short list on the input. Approximate uniformity
excludes the first possibility. In a bin $r$ the second has probability
$O_p(B^{5000}e^{-0.475r})$ in the independent law, restricted to good
parents. The likelihood ratio can cost $e^{0.01 r}$. This still sums
to $o(1)$ since $r\ge12000\log B$. This comparison samples the lift
from the proposed distribution and the history from its **actual
conditional law given that lift**. The deletions in step 3 make it
valid uniformly over the proposed distributions. The expected count
of exceptions is therefore at least $(1/2000-o(1))D$, contradicting
the upper bound $D/B$ after deletion.

Finally [the median split](STRETCHED.md#4-splitting-at-a-median) now
applies at each node. By the first length at which half the mass has
a prefix with probability at least $p^{-2.016l}$, split off each
first such prefix separately, putting all remaining lifts in one
child. Just before that length at least half the original mass has
no such prefix, so its normalization satisfies the coefficient
bound through the preceding length. The resulting entropy lower
bound in the **original input marginal** pays for each prefix, up to
a loss of $\rho_*+1$ digits and a relative $O_p(B^{-6})$ error.
The remaining child charges no interval and is split anew. Along
each path the charged intervals are disjoint. Since $\rho_*/m\to0.004$,
the ratio including the cost of the extra child is below 2.04.
Restoring the deleted lifts and their flag proves (5).

## 5. Averaging the costs

We give the summation in some detail because a factor of $D$ applied
to the wrong information term would change the range of $\xi$.
Denote by $\langle\cdot\rangle$ averaging over the initial depth
$b$, exterior scale $\ell$ and the word offsets at a fixed level.
Divide sums over a tiling by $tT$ **before** averaging. Write
$\delta=f(S)-f(U)\ge0$ and $E=B_0+\log(2+U)$.

### Short and long histories

Let $\mathcal F_{i,R}$ consist of the preceding $R$ words of the
tiling and the entering row through $h$ at the start of this history.
Use the actual available past at the first starts. For the shortened
history at those starts one may include the initial incomplete word
as in [SLIDING-ENTROPY §2](SLIDING-ENTROPY.md#2-entropy-differences-control-a-finite-history).
At fixed $b$ the cyclic word entropies
$$
 h_b(a)=\frac1{NSM^a}\sum_{i<N} H(W^\circ(i,M^a))
$$
are nonincreasing in $a$ and lie in $[0,f(S)]$. Here the cyclic
extension counts entropies of words only. For $a=\ell+j+1$ and
$s_R=\lceil\log_M(2R)\rceil$, group $M^{s_R}$ words at a time and
charge their joint entering row once. Every interior position occurs
as one of the last $M^{s_R}-R$ words equally often. The chain rule
therefore bounds the normalized mean information of $W$ with
$\mathcal F_{i,R}$ by a constant times
$$
 h_b(a)-h_b(a+s_R)+1/R+M^{s_R}n/N.
$$
For all the histories used, $M^{s_R}n/N\ll q^{-7}$. Summing over
$\ell$ telescopes the actual entropy differences. Hence the cost is
$$
 O_p(\epsilon_R),\qquad
 \epsilon_R=s_R/H+R^{-1}+q^{-7}.                               \tag{6}
$$
In particular we have made **no** estimate of the full history by
(6). In this argument starts near the ends of the list incur the
last error in (6).

By the information sums [SLIDING-ENTROPY (7)–(9)](SLIDING-ENTROPY.md#matrix-information)
the first test of step 2 and the two Hellinger informations, before
thresholds, have total cost $O_p(\epsilon_{D^4}+E/S)$ in the same
normalized mean. The transfer test in step 3 costs
$O_p(M\epsilon_{D^4}+E/S)$ before its threshold. Its factor $M$
accounts for the next longer word. In these bounds all sums are
taken over the full grid with the average over the $L$ offsets.
The input and output entropy differences cancel between consecutive
words **before** restricting to any branch.

The trivial replacement cost at a failed group is $O_p(D)$.
Using Markov's inequality for all short tests therefore costs at
most
$$
 O_p\left(DB^{200005}
       \left[M(B/H+D^{-4}+q^{-7})+E/S\right]\right)
       =o_p(B^{-2})                                            \tag{7}
$$
at each level. For the separate long-history tests at $j=J$, use
(6) and the nested information sum at each $R=\lceil D^4 e^{4r}\rceil$.
Their total charge is at most
$$
 O_p\left(DB^{15}\sum_r
 \left[\frac{B+r}{rH}+\frac{D^{-4}+q^{-7}+E/S}{r}\right]\right)
 =o_p(B^{-2}).                                                 \tag{8}
$$
There are $O_p(B)$ dyadic bins and $\sum_r 1/r=O(1)$.
Crucially the threshold $r/B^{10}$ divides the long-history cost
by $r$. Both estimates are uniform in $S\ge q^3$.

For the final exception-count test, a depth belongs to at most $L+1$
groups on the grid when testing the first $(L+1)D$ positions. The
threshold on the mean count is $D/B^2$ and each failed group costs
$O_p(D)$. The resulting bound by [SLIDING-ANCHORS (2)](SLIDING-ANCHORS.md#2-the-overlap-estimate)
is
$$
 O_p\left(B^2\left[BD^{-4}+M(D+B^2)/H+q^{-7}\right]\right)
 =o_p(B^{-2}).                                                 \tag{9}
$$
Discarding the rare contexts in step 1 and paying the additive
error in (5) together cost $O_p(B^{-4}+1/D)$ per intermediate
level and $O_p(1/B)$ at the last. Indeed there are $O_p(tT/D)$
groups. The normalization of the exception **count** by $D$ in
(9) uses the full interval of terminal comparisons.

### The initial level

When $j=0$, condition on the short records, labels and both
parents, and use $W$ as the child. On $E_i^0$ there is no
successful input probe of length $r_1$. If two translations pass
the test of squared Hellinger distance $B^{-100000}$ and first
disagree at digit $d<LD$, their difference acts by a generator on
the next $r_1$ digits above $v+d$. Averaging all powers of this
translation gives mean total variation from uniform at most
$2p^{r_1}B^{-50000}=o(B^{-100})$. The conditional comparison
with the next word, with mean square at most $B^{-400}$, would
then contradict failure of the probe. Thus every accepted lift
specifies the same next $LD$ output digits given the input.
The replacement costs and the per-group flags are covered by
(7) and $O_p(1/D)$. See [MATRIX-COSTS §6](MATRIX-COSTS.md#the-first-level).

Use three independent draws of the full history conditional on the
word and event bit. Each has the correct marginal for those charges.
Their total information about the word given the bit is at most
three times the single-history cost given the bit, by conditional
independence and subadditivity. The three images through
$\lceil(T+3k_*\log p+5nB_0)/\log p\rceil$ recover the word on
separation of the inputs modulo $p^{k_*}$, where
$k_*=\lceil(6T/M+50(n/M)B_0)/\log p\rceil$. The
[collision and history costs](SLIDING-ENTROPY.md#short-observations-and-tuple-overshoot)
after division by $tT$ are $O_p(M(\delta+q^{-12}+E/S))$. This
includes the chance of a collision weighted by the probability
of the branch. The determinant sign is a separate bit.

### Full-history lower bound and cost on the selected branch

The actual full history $\mathcal H_i=(Y_0[h],V_0,\ldots,V_{i-1})$
gives the entering row. By [SLIDING-ENTROPY (12)](SLIDING-ENTROPY.md#5-the-remaining-costs-from-the-full-word-list),
$$
 \sum_i\{\mathfrak d-H(W_i\mid\mathcal H_i)\}
 \le U\delta+O_p(T_{\max}+E).
$$
Off the branch send the whole word at cost $\mathfrak d$. For
$j\ge1$ the selected branch instead uses (4). A matrix interval
$[a,c)$ is read in groups from its lower end, with raw digits at
the boundaries. The function through $c+3(d_0+2)$ determines the
matrix projectively through $c$ by interpolation at three chart
coordinates $0,1,2$. The overhead in log precision is $O_p(T/M)$,
since $d_0\log p\le2T/M$. The chain rule lets us drop conditioning
down to $\mathcal S$ for each group. In the input entropy on the
right of (5) keep the parent, event bit, word case and depth labels.
Averaging offsets covers each digit at most $1+2/L$ times. This
explains the price $\lambda$ in (4). For an output interval the row
is the next input, so shift the labels one position and use price
one. Pay the last position directly.

The [weighted real interval estimate](SLIDING-ENTROPY.md#short-observations-and-tuple-overshoot)
charges $3f(S)/5$ per unit of log precision in either row, with
the errors of (14) there. Take intervals of zero length off the
event. A separate failure bit permits dropping the success
restriction on each nonnegative entropy cost, as in
[LOGLOG §3](LOGLOG.md#expected-cost-for-one-matrix-interval).
Thus the principal term on this branch is at most
$$
 (3/5)\cdot0.8\lambda\,\pi_{j,e}\,t\mathfrak d
 <0.984\,\pi_{j,e}\,t\mathfrak d
$$
when the weight and $\mathfrak d$ are positive, and zero otherwise.
At level zero the previous paragraph on three histories gives no
principal term. The bounds for the raw endpoints, real recovery,
two exceptional input classes, ordinary records, full-history
deficits and the first-level failures are together
$$
 O_p\big(M^{-1}+M(\delta+q^{-12}+E/S)\big)
$$
in normalized units at each level. Unlike (7)–(8), these costs
use the full-history deficit. Their multiplier is $O_p(M)$.

Consequently, after dividing by $tT$, averaging, and summing over
$j$, (3) gives
$$
 \boxed{\quad 0.01 f(U)
 \ \le\ 0.01 f(S)\sum_{j=0}^J\langle\pi_{j,e}\rangle
 \ \le\ K_p B^3\{f(S)-f(U)\}+K_p/B .\quad}                     \tag{10}
$$
Here $J=O(B)$ and $M=\lceil B^2\rceil$. The constants can be taken
uniformly in $D,S$ once $D$ is sufficiently large at the fixed prime.
The inequality also holds if $\mathcal U(U)$ is empty.

## 6. Iteration and dimension

For the integer $N=U/S$ in §3, (10) rearranges to
$$
 f(NS)\le(1-\kappa)f(S)+\kappa\,100K_p/B,\qquad
 \kappa=\frac{0.01}{0.01+K_pB^3}.
$$
The same $N,\kappa$ work at **every** $S\ge q^3$. For a target
log height $u$ choose $i=\lfloor\log(u/q^3)/\log N\rfloor$
and start at $S=u/N^i$ in $[q^3,Nq^3)$. There $f(S)=O(1)$.
Since $\log N=O_p(DB^{210000}\log B)$, we have $i\kappa\to\infty$
and hence $d(u)=o(u)$ whenever $D\to\infty$ and
$$
 \frac{\log u}{D(\log D)^{210004}}\longrightarrow\infty .        \tag{11}
$$

Take $u=\sqrt{\log Q}$ and $C=\exp(-w(Q)^\xi)/2$. We have
$\log u\sim w(Q)/2$ and $D\asymp_p w(Q)^\xi$. For each fixed
$0<\xi<1$ these satisfy (11). The [finite cover argument](SHRINKING.md#5-from-finite-cuts-to-actual-denominators)
uses successive crossings at height $u$ between denominators
$e^{5u}$ and $Qe^{-5u}$. Every such cut is good through $4u$ by
the convergent identity. The log count of the cylinders with
last denominator first reaching $Q$ is at most
$$
 O_p\!\left(u+B_0+\frac{\log Q}{u}\{d(u)+1\}\right)=o(\log Q).
$$
Each has length at most $Q^{-2}$. The slack in $C$ lets us include
rationals by continuity of the finite minimum and closure of the
finite family. This proves the proposed covering bound (1).

For $Q=2^k$ the sum over $k$ of the $s$-powers of the covering
lengths converges for every $s>0$. Outside a Hausdorff-dimension-zero
set, (1) therefore fails eventually at these $Q$. Take the union
of the exceptional sets over primes and over a sequence of exponents
$\xi'\uparrow1$. Given $\xi<1$, choose $\xi'>\xi$. Monotonicity
of $m_p(x,Q)$ gives, for $2^k\le Q<2^{k+1}$,
$$
 e^{w(Q)^\xi}m_p(x,Q)
 \le \exp(w(2^{k+1})^\xi-w(2^k)^{\xi'})\longrightarrow0 .
$$
Integer translates cover the full real line.

Finally suppose the liminf of $e^{w(n)^\xi}n|n|_p\|nx\|$ is
positive. Then $x$ is irrational and a lower bound $1/j$ holds
for every $n\ge1$ for some integer $j>0$, after reducing the
constant for the initial terms. Hence for every $Q$ the finite
minimum is at least $e^{-w(Q)^\xi}/j$. At any larger exponent
$\xi'<1$ this puts $x$ in (1) for all sufficiently large $Q$.
For fixed $p,\xi'$ and a fixed starting index the intersection of
those sets over all later dyadic $Q$ has upper box dimension zero,
using (1) at successive scales of ratio four. The countable union
over the starting index, primes, integer translates and chosen
$\xi'$ has packing dimension zero. This last conclusion concerns
the weighted single-denominator liminf. The exceptional set for
the all-$Q$ minimum in (2) was estimated in Hausdorff dimension.

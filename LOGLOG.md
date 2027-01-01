# Arbitrary fixed powers of the iterated logarithm

**Research draft, under review.** This note combines the
[common matrix count](MATRIX-GROUPS.md) and [nested words](MATRIX-TILINGS.md).
The matrix count and the shrinking-constant result have not been
formalized. The [Lean fixed-constant theorem](PadicLittlewood/PairRate.lean)
is separate.

Fix a prime $p$ and put
$$
 m_p(x,Q)=\min_{1\le b\le Q} b|b|_p\|bx\|,
 \qquad w(Q)=\log\log(e^e Q).
$$
Here $\|\,\cdot\,\|$ is distance to the nearest integer. The proposed
finite estimate, for each fixed $c>0$ and $0\le\xi<\infty$, is
$$
 \boxed{\quad
 \{x\in[0,1]:m_p(x,Q)\ge c/w(Q)^\xi\}
 \text{ has a cover by } Q^{o(1)} \text{ intervals of length } Q^{-2}.
 \quad}                                                        \tag{1}
$$
Consequently outside a **single** set of Hausdorff dimension zero,
$$
 w(Q)^\xi m_p(x,Q)\longrightarrow0
 \quad\text{for every prime }p\text{ and every finite }\xi\ge0.
                                                                    \tag{2}
$$
The set on which $\liminf_{b\to\infty} w(b)^\xi b|b|_p\|bx\|>0$
for some such $p,\xi$ has packing dimension zero. These statements
would leave the unweighted question for individual exceptional
irrationals open.

## 1. Strategy and parameters

The finite cut condition and crossing language are those of
[MATRIX-TILINGS §1](MATRIX-TILINGS.md#1-parameters-and-finite-cuts).
Thus $d(s)$ counts in logarithms the words stopped when their
continuant first reaches $e^s$, at cuts passing the product test
through log height $4s$, with lower bound $C$. Put $f(s)=d(s)/s$.
We use $f(ns)\le f(s)$ for positive integers $n$, and $f(s)=O(1)$
at the heights considered, by counting rational convergents. Put
$q=p^D$ equal to the first power above $256/C$. Fix $0<\delta<1$.
Our goal is a contraction with information cost at most $q^\delta$
up to constants, for arbitrarily small fixed $\delta$.

Use the parameters $L,M,J,r_j,F,T_j,h_j,m_j,s,U,E,\Delta$ of
[MATRIX-TILINGS §§1–2](MATRIX-TILINGS.md). In particular $L$ and $M$
are large fixed integers, $T_j=M^{j+1}s$, $m_j=M^j$ and
$h_j=\lfloor 2T_j/\log p\rfloor$. We will take $M$ sufficiently
large for the positive rate being excluded. The number $J$ of
increases of probe length is bounded in terms of $\delta$ alone.
At each fixed level $j$ use the $m_j$ offsets of the tiling by
tuples of $m_j$ basic words. Each tiling has $t_j$ consecutive
blocks, with $t_jT_j=U-T_J$. Each block has log support at most
$\mathfrak d_j=T_j f(s)$.

At any start let $G^j$ mean that somewhere between depths $F$ and
$h_{j-1}$ the next $r_j$ input digits have conditional law within
total variation $q^{-\delta/1000}$ of uniform given the input parent
and the word of this level. Use $G^0$ certain and $G^{J+1}$ impossible.
Only the branch $E^j=G^j\setminus G^{j+1}$ will be used for a saving at
level $j$. If $\pi_{j,e}$ is its probability averaged over the starts
of offset $e$, then [the common starts give](MATRIX-TILINGS.md#3-selection-of-parents-and-the-weight-at-each-length)
$$
 \sum_{j=0}^J\frac1{m_j}\sum_{e<m_j}\pi_{j,e}\ge1 .              \tag{3}
$$
The proof does not require the events $G^j$ to be nested. It is
important to establish an estimate proportional to the **probability**
of the branch, since no particular level need give a saving on every
sample.

For a fixed tiling suppress subscripts where possible. Use $T=T_j$,
$t=t_j$, $\mathfrak d=\mathfrak d_j$, $W=W_i^j$, $Y=Y_i$,
$Z=Y_{i+m_j}$, and the actual history $\mathcal F_i$ of the tiling.
The sum over the tiling of
$\mathfrak d-H(W\mid\mathcal F_i)$ is at most $\Delta$.
A tuple has log continuant in $[T,T+m_j B_0]$. All boundary tests are
available through log height $2U$.

## 2. A deterministic decoder with two prices

For a matrix interval $[a,b)$ we supply the projective class of
$P=P(W)$ modulo $p^b$ given its projective class modulo $p^a$.
A class identifies matrices differing by multiplication by a common
unit. For a row interval we supply the actual output $Z[b]$ given
$Z[a]$. The entering row $Y[h_j]$ is already in the history.
For the entropy estimate set
$$
 \lambda=2.04(1+2/L),\qquad 2.04\le\lambda\le2.05
$$
by taking $L\ge 500$. We claim that for $j\ge1$ a bounded number of
intervals with total lengths $D_{\rm mat},D_{\rm row}$ suffice, with
$$
 (\lambda D_{\rm mat}+D_{\rm row})\log p
       \le(0.8\lambda+O(1/M))T.                               \tag{4}
$$
The exceptions are at most two input classes modulo $p^k$ depending
on $W$, with
$$
 k=\left\lceil(6T_{j-1}+50m_{j-1}B_0)/\log p\right\rceil .
$$
The case and all endpoints may be chosen as functions of the word.
Their entropy is $O(E)$. Bounded ambiguities depending on the
observations and the failure bit are sent separately.

Here are details of the accounting in [ADAPTIVE §§1–3](ADAPTIVE.md).
Use $H_*=\exp(T+m_jB_0)$ and
$n_0=\lceil(4T/5+100m_jB_0)/\log p\rceil$. For $v\ge n_0$ consider
the rational rank of the integer equations on the four-vector $P$
modulo $p^v$ with maximum coefficient at most
$H_v=\lfloor2H_*p^{-v}\rfloor$. Let $n$ be the first such depth
of rank at most one. Knowing $P$ projectively through $n$, and the
determinant sign, determines $P$ up to bounded ambiguity **if we
also supply the projective residue through $n+2$**. These two extra
digits may always be sent raw. Indeed a unit with square one is a
sign after losing at most one digit. The [affine-line argument](SHORT-EQUATIONS.md#rank-at-most-one)
then applies. It uses $\|(\alpha,-1)P\|_\infty\le e^{-T}$ and
$2H_n^2e^{-T}<C/2$, both valid here. The rational first column gives
at most two positive words, and the tuple boundaries are then recovered
by the crossing rule.

When $n=n_0$ just read the matrix through $n$. Otherwise put
$N=n-1$, $a=\lceil\log_p(16H_N)\rceil$ and use the fixed coefficient
bound $H_N$ even at smaller depths. Then $N>4a+1$ and
$a\log p\le T-N\log p+O(m_jB_0)$. Choose two independent equations at
$N$ with minimal valuation $m$ of the gcd of the two-row minors.
Write $R=4a-m$, $b_*=N-m$.

* If the rank at $R$ is two, read the matrix through $l_*=R$.
  Its two-dimensional equation space is now known.
* Otherwise take $l_*$ to be the first depth after $R$ of rank two,
  stopping at $b_*$ regardless of rank. As in
  [the three-row determinant argument](ADAPTIVE.md#2-two-equations-and-a-third-one-at-a-lower-precision)
  a third independent equation at $l_*-1$ gives a triple whose
  minor content has valuation $d\ge m$. Read the matrix through
  $4a-d$. The span of the equations there has rank three by the
  integer four-row determinant bound. Its primitive normal predicts
  the matrix projectively through $g=l_*-1-d+m$. Read only
  $[g,l_*)$ in addition. The total read length so far is $R+1$.

If $l_*<b_*$ we know the equation plane. Read the **one actual
output** from $l_*$ through $b_*$. The [pencil argument](SHORT-EQUATIONS.md#a-single-image-on-a-known-plane)
recovers the matrix projectively through $b_*-3k$, away from at most
two classes. Supply any missing digits through $b_*$ raw, at cost
$O(k)$ digits. If $l_*=b_*$ the matrix is already known there.
Finally read the matrix from $b_*$ through $n$. Hence
$$
 D_{\rm mat}\le4a+2,\qquad D_{\rm row}\le N-4a .
$$
In this case the weighted length times $\log p$ is at most
$$
 \{N+4(\lambda-1)a\}\log p+O(m_jB_0+k\log p)
 \le 0.8\lambda T+O(T/M).
$$
Indeed the coefficient of $N\log p$ after substituting the bound
for $a$ is $5-4\lambda<0$. The raw costs above are included in the
error. Since $m_jB_0/T=B_0/(Ms)$, the constants here are uniform
in $j$. This proves (4).

For the two possible exceptional input classes the total word cost
over the tiling is $O_M(\Delta+tE+\mathfrak d)$, also if only the
branch $E^j$ is used. To see this, condition on the preceding history,
the first $M-1$ subtuples of the preceding block, and $W$. The last
subtuple has log support at most $\mathfrak d/M$ and conditional
entropy at least $\mathfrak d/M-e_{\rm prev}-e_i$ by the chain rule,
where $e_i=\mathfrak d-H(W\mid\mathcal F_i)$. Its entering row is
known and its log continuant is at most $T_{j-1}+m_{j-1} B_0$.
The [fixed-endpoint multiplicity bound](SHRINKING.md#3-two-multiplicity-estimates)
then leaves $O(1+T)$ possibilities given $Y[k]$. The mean largest
conditional mass of $Y[k]$, times $\mathfrak d/M$, is at most
$e_{\rm prev}+e_i+O(E)$ by splitting off a mode, as in
[THREE-PADIC-SAMPLES §2](THREE-PADIC-SAMPLES.md#2-three-input-rows-usually-separate).
The bound remains valid conditioning only on $W$ by convexity.
Use twice this greatest mass, send the full word on failure and at
the first position, and sum. This calculation discards the branch
restriction only for the nonnegative failure charge.

## 3. Charging the intervals

Fix a level $j\ge1$ and one offset. Give the decoder the event bit, the
chosen $d_0$, the word case and the short records of
[MATRIX-TILINGS §3](MATRIX-TILINGS.md#short-word-records).
Together they cost at most $\mathfrak d/M+O_L(E)$ per word. Off $E^j$
send the word directly at cost $\mathfrak d$. On $E^j$ the history gives
$Y[d_0]$. On that ball use the functions $M_v$ of
[MATRIX-GROUPS §1](MATRIX-GROUPS.md#1-parameters-and-laws).

### Relating two notions of matrix precision

Given the projective matrix through $a$, we have $M_a$. Conversely
$M_{b+3(d_0+2)}$ determines the projective matrix through $b$.
Indeed evaluate the map at the three inputs $y_0+p^{d_0}x$ with
$x=0,1,2$. Their pairwise projective differences have valuation at
most $d_0+1$. Two candidate matrices give a quotient fixing all three,
so [quadratic interpolation](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images)
makes the quotient scalar modulo $p^b$. These need only be points in
the domain of the function. They need not be input samples. A trivial
bound for specifying $M_{v+h}$ above $M_v$ for $h\le F-1$ is
$3h\log p$, by [the binomial coefficients](MATRIX-GROUPS.md#2-a-split-gives-polynomial-coefficients)
and the short matrix. Alternatively a bounded number of extra end
intervals of total length $O(d_0+F)$ can always be filled by the
actual matrix entries, starting from a projective class using a
normalized unit entry.

For an interval $[a,b)$ of the decoder, fix an offset modulo $LD$
that is a multiple of $D$. Start from the first $v\ge\max(a,d_0+F)$
of this offset, filling the skipped digits directly. Read successive
$M_{v+LD}$ given $M_v$ until the requested precision, including
interpolation overhead, is reached. If the first group would start
too late, fill the interval directly. The total extra length at both
ends including the enlarged groups is $O(T/(M\log p)+F)$, since
$d_0\le h_{j-1}$. All group refinements through $v+F$ lie within $h_j$
for sufficiently large $M,q$, as the largest requested endpoint times
$\log p$ is at most $T+m_jB_0+O(\log p)$. The same bounds hold for the
extra depths of the next event test. Cases involving the $O(k)$ raw
digits in §2 satisfy these estimates as well.

### Expected cost for one matrix interval

Use the chain rule and then drop any conditioning beyond
$S=(J_i^*,Y[d_0],M_v)$ in the charge for $M_{v+LD}$. The event bit
and endpoints are known in $S$. As the offset was arbitrary we can
average the upper bounds over all $L$ offsets. By
[MATRIX-GROUPS (12)](MATRIX-GROUPS.md#6-a-variable-length-prefix-code)
we need to count $2.04$ times
$$
 H(Y[v+F]\mid S,Y[v]).
$$
Here and below variable-length entropies are computed conditionally on
the labels giving their lengths. Retain just $Y[v]$, the word case,
the event bit and $d_0$ in this expression. Every digit is counted
at most $1+2/L$ times after averaging. The chain rule bounds the result
by $\lambda$ times the input entropy of the whole interval, enlarged
at the upper end by $O(T/(M\log p)+F)$ digits. The added digits can
be paid for raw. The [real recovery estimate](REAL-EQUATIONS.md#6-conditional-entropy-consequence)
with the weighted labels of [MATRIX-TILINGS](MATRIX-TILINGS.md) gives
the following principal charge, summed over starts of this tiling,
$$
 \frac{3\lambda}{5}\,\mathfrak d\,
  \sum_i\mathbb E\left[{\bf1}_{E_i^j}\frac{(b-a)\log p}{T}\right]
      +O(tT/M).                                                \tag{5}
$$
The constant in the raw and $1/M$ costs is independent of $M$ after
fixing $L$. Only the light labels, of entropy $O(E)$ per word, remain
in the real estimate. The longer short record is dropped before that
step.

For the actual row interval the principal charge is (5) with
$\lambda$ replaced by $1$. Indeed its left parent is already known
by the decoder and the row is the entering row of the next tuple.
Use the same real estimate shifted by one position, with the same
light interval labels. Their possible dependence on an earlier or
later word costs at most their entropy in the conditional information
bounds. Pay $O(T)$ for a missing end position.

In applying these estimates the true parent for each interval can be
used in its conditional entropy, even in the presence of a failure
test. Send the failure bit first. On success, preceding observations
supply all required parents. For a fixed interval, its conditional
entropy weighted by success is bounded by that with the true parent
without the success restriction, by dropping the bit after averaging.
Use the full word on failure as in §2. No sampled failure is made
part of a word-determined case.

### Costs omitted in (5)

We give the bounds before summing the levels. Throughout, constants in
the following error estimates can depend on $\delta,p,L,M$. The number
of requested intervals is bounded absolutely. All error charges are
nonnegative so they can be extended over the available groups before
summing.

* The summed real recovery, failure and light record errors are
  $O_{M,L}(\Delta+tE+T)$. This includes the information costs for
  using arbitrary light labels.
* The two information tests [MATRIX-GROUPS (4)](MATRIX-GROUPS.md#passing-to-independent-histories)
  cost $O_{M,L}(q^{3\delta/4}\log q\,(\Delta+tE))$ by
  [MATRIX-TILINGS (8)–(10)](MATRIX-TILINGS.md#4-the-matrix-and-row-information-sums).
  Indeed the two translations are functions of the matrix child and
  the corresponding parent context. The trivial replacement cost for
  a failed group is $O_L(\log q)$.
* At intermediate levels the comparison with the longer word costs
  $O_{M,L}(q^{4\delta/1000}D\log q\,(\Delta+tE))$ by
  [MATRIX-TILINGS (11)](MATRIX-TILINGS.md#5-transfer-to-the-next-longer-tuple).
  Each possible $d$ is included, without selecting a preferred one
  after averaging. At every level (2) of MATRIX-GROUPS fails on at
  most $q^{-\alpha}$ probability due to the last restriction to
  $E_i^j$, as explained there. This charge is $o(tT)$, since there
  are $O_L(T/\log q)$ group starts per block.
* At the terminal level use the exception count of
  [MULTISCALE (5)](MULTISCALE.md#counting-the-exceptions) with
  $\gamma=1-\delta/256,\ \gamma'=1-\delta/512$. Section 5 below
  gives the scale average. The fixed-context deletion bound and
  all other uniform $o(\log q)$ terms in the common matrix count
  cost $o(tT)$ once the scale average is taken.

Apart from the last scale average these bounds are at most
$O_{\delta,p,L,M}(q^\delta(\Delta+tE))+o(tT)$ since $\delta>0$
is fixed. This absorption uses no factor depending on $T$.

Combining (4) and (5), the leading coefficient on the selected branch
is at most
$$
 \frac35\cdot0.8\lambda\le0.984.
$$
After subtracting the bound for $H(W\mid\mathcal F_i)$ from
$\mathfrak d$, the deficit bound in §1 gives, with the terminal
exception charge temporarily denoted by $\mathcal X_{j,e}$,
$$
 0.01\,\pi_{j,e}\, t\mathfrak d
 \le O_L(tT/M)+O_{\delta,p,L,M}(q^\delta(\Delta+tE))
           +o(tT)+\mathcal X_{j,e}.                            \tag{6}
$$
Thus the gain is weighted by the probability of the branch. The
raw boundary costs need no such weight.

## 4. Starting the argument without a uniform input interval

At $j=0$ use the simpler context $(J_i^*,Y[v],Z[v])$ and the full
word as child. The proof of [MATRIX-TILINGS (9)–(11)](MATRIX-TILINGS.md#hellinger-estimate-with-both-parents-known)
applies directly to these data. In particular the entropy terms with
opposite signs telescope over the tiling before restricting to the
branch. Formula (3) of MATRIX-GROUPS applies with translation determined
by the entering parent and the word. In the context let the actual
lift be accepted if the squared Hellinger distance in §1 there is at
most $q^{-\delta/2}$. The total probability of rejections summed over
groups is $O_L(q^{\delta/2}(\Delta+tE))$.

On $E_i^0$ there is no near-uniform interval of length $r_1$ as in
the definition of $G_i^1$. If two accepted lifts in a context differ
modulo $p^{LD}$, let $d<LD$ be their first disagreement. The squared
Hellinger distance of the input law from its translate by the
difference is at most $4q^{-\delta/2}$. Above depth $d$ the difference
acts by translation by a unit on the next $r_1$ digits. The smallest
nonconstant Fourier multiplier for its squared difference is at least
$16p^{-2r_1}$. Projection onto constants on each such fiber, as in
[MATRIX-GROUPS §4](MATRIX-GROUPS.md#4-how-a-small-fourier-sum-forces-uniform-digits),
therefore gives mean total variation $O(p^{r_1}q^{-\delta/4})=o(q^{-b})$
from uniform. Here $b=\delta/1000$. The comparison test of §5 there
applies at $a=v+d$ with no $\rho$ shift. At contexts with mean squared
distance at most $q^{-4b}$ it contradicts failure of $G_i^1$.
The same summed charges as in §3 handle all other contexts.

Thus at the good contexts all accepted lifts give just one value for
the translation through $LD$. Given an actual history, the input is
known. One bit and $LD\log p$ on rejection suffice to give the next
output group. Starting at the first full group costs $O_L(D)$ digits.
Use this up to depth
$$
 n'=\left\lceil(T+3k_0\log p+5B_0)/\log p\right\rceil,\qquad
 k_0=\left\lceil(6s+50B_0)/\log p\right\rceil .
$$
The enlarged groups lie within $h_0$ for large $M$. The cost of the
bits is $O_L(tT/\log q)$. We need only a fixed offset here.

Draw three independent histories given the same word and event bit,
with the original conditional law. Each has the correct joint marginal
for the preceding charges. Their information about the word, summed
over starts, is at most $3(\Delta+t\log 2)$ conditional on the bit.
Indeed use conditional independence given the word and subadditivity
without it. We can therefore bound the word entropy on this branch by
the charges for the three outputs, the information just stated and
the cost on failures. By the [three-image argument](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images)
the three outputs through $n'$ recover the word whenever the three
inputs are pairwise distinct modulo $p^{k_0}$. The determinant sign
costs one bit. The finite precision and nonnegative entries remove
the sign ambiguity.

For each pair on this branch the probability of a collision, weighted
by the probability of the branch, is at most the mean greatest mass
at depth $k_0$ conditional only on the word. In fact for each word the
conditional collision probability is at most the greatest mass given
the event, and multiplication by the event probability bounds this
by the greatest mass without the event. As in §2, the
[preceding short suffix](THREE-PADIC-SAMPLES.md#2-three-input-rows-usually-separate)
bounds the total cost by $O_M(\Delta+tE+T)$. In this case a preceding
basic word has a prefix of $M-1$ exact $s$-crossings, with a remaining
suffix that is a prefix of one such crossing. The harmless log count
$O(E)$ for the suffix length is already included. Thus (6) holds at
$j=0$ as well, with $\mathcal X_{0,e}=0$.

## 5. Averaging and iteration

We make the common scale choice explicit. Fix any sufficiently large
$u_0\ge\max(q^3,500(M+L+J+100)B_0)$ and put
$$
 \begin{gathered}
 H=\lceil\log^2 q\rceil,\qquad G=100M^{J+2}q^2,\qquad
 s_\ell=G^\ell u_0\quad(0\le\ell<H),\\
 T_{\max}=M^{J+1}s_{H-1},\qquad U=q^4 T_{\max},
 \qquad B_*=\lceil T_{\max}/\log p\rceil .
 \end{gathered}                                                 \tag{7}
$$
At every $\ell$ take $s=s_\ell$ and average also over the initial
lattice depths $0\le b_{\rm init}<B_*$. Thus the same uniform source
of words at height $U$ is used throughout. We have
$\log(U/u_0)=O_{\delta,M}(\log^3 q)$. In particular all the estimates
involving $E/T$ tend to zero uniformly in this choice of $u_0$,
even with a fixed power of $\log q$ and factor $q^\delta$.

For clarity, here are the details giving a negligible average
$\mathcal X_{J,e}/(tT)$ in (6). Work at the last level $j=J$.
Use the sets of [ANCHORS](ANCHORS.md) in the original coordinates.
At an original depth $a=b_{\rm init}+a'$ they keep the same meaning
after translating real time by the initial reduction and all completed
blocks. For a fixed offset, successive block times $\theta_i$ differ by
$T$ to $T+O(m_J B_0)$, hence lie at distance at most $2T$ and at least
$T$. Unused initial words shift the first time by $O(T+B_0)$.
Use the first crossing at $T/M$ in the forward omission test, and the
short suffix in the terminal test. The larger time interval has radius
$3qT$. As in [MULTISCALE §2](MULTISCALE.md#common-time-coordinate)
compare the new terminal class with the preceding at most $q$ ends in
this tiling. The history determines their transports to the input.
There are two possible transport exceptions.

* If at most $q^{\gamma'}$ classes occur on the enlarged time interval,
  a new terminal class absent from the preceding list is a first
  appearance in its group of $q$ consecutive ends. Up to the last
  such exception in that group there are at most $q^{\gamma'}$ first
  appearances. Thus the proportion is $O(q^{\gamma'-1})$ including a
  final shorter group, as $t\gg q^4$.
* If the short interval gives fewer than $q^\gamma$ classes and the
  enlarged one more than $q^{\gamma'}$, every time in
  $[\theta_i+T/(3M),\theta_i+2T/(3M)]$ sees those two size tests
  with centered radii $T/(4M)$ and $4qT$. The former interval lies
  inside the forward omission region and the latter contains the
  enlarged interval. At fixed original depth and time this can occur
  for at most one $\ell$, by inclusion of intervals and the ratio $G$.
  The indicated time ranges are disjoint at fixed tiling and cover
  length $T/(3M)$ per counted start. The time integral lies inside
  $[-3U,3U]$. All column heights needed in the comparison lie below
  $e^{4U}$ by [the height bound](ANCHORS.md), since
  $3U+4qT_{\max}+O(T_{\max}+B_0)<4U$.

For a fixed original depth the number of pairs $(b_{\rm init},a')$
at this scale is at most $h_J\le2T/\log p$. Original depths are at
most $3B_*$. Consequently, counting over depths $1\le a'\le h_J$
and starts, dividing by $tT/\log p$, then averaging over
$\ell,b_{\rm init}$, the mean exception count is
$O(M/H+q^{\gamma'-1})$. This is the same integral count as
[MULTISCALE (5)](MULTISCALE.md#counting-the-exceptions).
We may average over offsets too, since the centered test at fixed
original depth and time is independent of the offset.

Each $a'$ occurs in at most $L+1$ of the group exception tests, before
averaging over offsets of the groups of digits. A failed group costs
$O_L(\log q)$, so the averaged cost divided by $tT$ is at most
$$
 O_{M,L}\left(\frac{\log q}{\epsilon_0}
       (H^{-1}+q^{\gamma'-1})\right)+o(1).
$$
This tends to zero on choosing
$\epsilon_0=(\log q)^{-1/3}$ in MATRIX-GROUPS §5. In particular
this loss carries no multiplier $q^\delta$.

### Contraction

Divide (6) by $tT=U-T_J$, average over each set of offsets, sum over
$j$, and apply (3). All heights $s_\ell$ are integer multiples of
$u_0$, and $U$ is an integer multiple of each. Thus
$f(U)\le f(s_\ell)\le f(u_0)$. In
$\Delta=U(f(s_\ell)-f(U))+O(T_{\max}+E)$, the last error divided by
$U$ is $o(q^{-\delta})$. After averaging over (7) we obtain
$$
 0.01 f(U)\le O_{\delta,L}(1/M)+
    K_0 q^\delta\{f(u_0)-f(U)\}+o(1),                           \tag{8}
$$
where $K_0$ may depend on $p,\delta,M,L$. This also holds if the
large family is empty. All terms tending to zero here do so for
fixed $p,\delta,M,L$, uniformly in $u_0$.

Fix $\varepsilon>0$. Choose $L\ge500$ then $M$ sufficiently large
that the first error is below $0.005\varepsilon$. For large $q$
the sum of errors is at most $0.01\varepsilon$. With
$\mathcal R=U/u_0$, rearrangement gives
$$
 f(\mathcal R u_0)\le (1-\kappa) f(u_0)+\kappa\varepsilon,\qquad
 \kappa=\frac{0.01}{0.01+K_0q^\delta}.
$$
Iterate down from $u$ to the interval $[q^3,\mathcal R q^3)$,
where $f$ is bounded by an absolute constant. Here $q$ is sufficiently
large that $q^3$ meets the other lower bounds. It follows that
$f(u)\le\varepsilon+o(1)$ whenever $q\to\infty$ and
$$
 \frac{\log u}{q^\delta\log^3 q}\ \longrightarrow\ \infty .
                                                                    \tag{9}
$$
Since $\varepsilon$ was arbitrary, $d(u)=o(u)$ in this regime.

## 6. The real cover

For $\xi>0$ choose $0<\delta<1$ with $\delta\xi<1$, take
$u=\sqrt{\log Q}$ and $C=\min(1/2,c/(2w(Q)^\xi))$.
Then $q\asymp_{c,p}w(Q)^\xi$ and $\log u\sim w(Q)/2$.
Condition (9) holds, and [the real covering argument](SHRINKING.md#5-from-finite-cuts-to-actual-denominators)
gives (1). For $\xi=0$ use inclusion in a positive-power family.
The argument also gives (1) for lower bounds eventually at least
one such $c/w^\xi$.

For each fixed choice of parameters, apply (1) along dyadic $Q$.
For any positive Hausdorff exponent the resulting costs form a
summable sequence. The set of points in infinitely many of these
families therefore has Hausdorff dimension zero. Take a countable
union over primes, reciprocal positive integer constants and
positive integer $\xi$, and use monotonicity of the minimum between
dyadic values and $w(2Q)/w(Q)\to1$. This proves (2), also for all real
finite nonnegative powers. Integer translates handle the full line.

For a positive weighted liminf over individual denominators, an
irrational slope has a lower bound $c/w(b)^\xi$ for **every** $b$
after reducing $c$ to handle finitely many initial values. Rationals
have zero liminf. Each set with such an all-denominator bound has
upper box dimension zero by (1) at all large scales. Countable
stability of packing dimension gives the claimed packing result.
We use this stronger covering conclusion only for the all-denominator
condition.

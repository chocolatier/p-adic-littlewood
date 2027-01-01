# Entropy over overlapping word lengths

**Research draft.** We use a single finite list of continued-fraction
crossings at each initial change of basis. Averaging over all starting
positions gives a separate information estimate for each length of
past observation. The estimates with large information multipliers
will use this finite past. The global entropy deficit is still used
for the weighted real recovery and the failure probabilities of the
word decoder.

## 1. One experiment for all lengths

Use the cuts, crossing families and constants $C,A,K,B_0,p,q=p^D$
of [MATRIX-TILINGS §1](MATRIX-TILINGS.md#1-parameters-and-finite-cuts).
Keep $p$ fixed and let $D\to\infty$. Write $d(x)$ for the logarithm
of the number of first crossings at log continuant $x$ in cuts good
through $4x$, with zero for the empty family. Set $f(x)=d(x)/x$.
Use the lengths $r_j$ and the admission rule of
[MATRIX-COSTS §1](MATRIX-COSTS.md#1-parameters), in particular
$$
 B=\log D,\quad L=1000,\quad M=\lceil B^2\rceil,\quad
 F=(L+2)D,\quad J=O(B).
$$
For $S\ge q^3$ put
$$
 \begin{gathered}
 H=\lceil D B^{210000}\rceil,\qquad n_{\max}=M^{H+J},\qquad
 N=q^{12}n_{\max},\qquad U=NS,\qquad T_{\max}=n_{\max}S,\\
 B_*=\lceil T_{\max}/\log p\rceil,\qquad
 0\le b<B_*,\qquad E=B_0+\log(2+U).
 \end{gathered}                                                   \tag{1}
$$
Here $b$ denotes the initial depth. The integer ratio $U/S$
is independent of $S$ and
$$
 \log(U/S)=O_p(D B^{210000}\log B),\qquad
 E=O_p(\log S+D B^{210000}\log B).
$$
In particular $(E/S)D^c=o(1)$ for every fixed $c>0$ uniformly
over $S\ge q^3$. The common constants below may depend on the
fixed prime and numerical parameters.

Choose a uniform word of height $U$ when the family is nonempty
and one witnessing cut per word. At each $b$ apply the initial
change of basis of [MATRIX-TILINGS §2](MATRIX-TILINGS.md#2-common-starting-positions-at-all-lengths),
using the identity at zero and deterministic choices throughout.
From that changed cut take **one** list of $N$ successive first
crossings at height $S$. Denote the basic words by $V_i$ and
their entering projective rows by $Y_i$, with final row $Y_N$.
All boundaries are good through log height $2U$. The initial
change costs at most $T_{\max}/2+\log(2K)$ and the steps cost at
most $N(S+B_0)$ in total from an initial allowance $4U$.

Write $W(i,n)=(V_i,\ldots,V_{i+n-1})$ for a tuple fitting in
this list. Its digit concatenation recovers the tuple by the
first-crossing rule. For $0\le\ell<H$ and $0\le j\le J$ set
$$
 \begin{gathered}
 a=\ell+j+1,\quad n=M^a,\quad T=T_{\ell,j}=nS,\quad
 h=\lfloor2T/\log p\rfloor,\quad
 \mathfrak d=n d(S)=T f(S),\\
 N_*=N-n_{\max},\qquad t=N_*/n,\qquad
 \mathcal I_e=\{e+kn:0\le k<t\},\quad 0\le e<n .
 \end{gathered}                                                   \tag{2}
$$
The bounds on each tuple are
$$
 T\le\log l(W(i,n))\le T+nB_0,\qquad
 \log|\operatorname{supp}W(i,n)|\le\mathfrak d .
$$
The offsets partition the same starts $0\le i<N_*$ at every
length. At each offset the blocks are consecutive, their
output rows are $Y_{i+n}$, and $tT=U-T_{\max}$. For $j<J$,
the next tuple $\Omega_i=W(i,Mn)$ fits at every such start.
The selected events $E_i^j=G_i^j\setminus G_i^{j+1}$ and their
mean probabilities $\pi_{j,e}$ therefore satisfy
$$
 \sum_{j=0}^J\frac1n\sum_{e<n}\pi_{j,e}\ge1                    \tag{3}
$$
at each $\ell,b$, using the corresponding $n$ for each $j$.
This is the same pointwise transition argument as in
[MATRIX-TILINGS (6)](MATRIX-TILINGS.md#3-selection-of-parents-and-the-weight-at-each-length).

## 2. Entropy differences control a finite history

Fix $b$ for this section. Only to count entropies of word
tuples, extend the random list periodically and denote the
resulting tuples by $W^\circ(i,n)$. Define for every integer
$a\ge0$
$$
 h_b(a)=\frac{1}{N S M^a}\sum_{i=0}^{N-1}
                      H(W^\circ(i,M^a)).
$$
This sequence is nonincreasing and lies in $[0,f(S)]$.
Indeed partition a tuple of length $M^{a+1}$ into $M$
tuples of length $M^a$, apply subadditivity and sum over
the cyclic starts, each translation permuting the starts.
The bound at zero follows from the basic word supports.
Also $f(S)=O(1)$ by the rational convergent count.
No row, cut, transport or test is extended periodically.

For an integer $R\ge1$ let $r=\lceil\log_M(2R)\rceil$,
$k=M^r$, so $2R\le k\le2MR$. At each actual start of a
word of length $n=M^a$ put $z=\max(0,i-nR)$ and use the
finite history
$$
 \mathcal F_{i,R}=(Y_z[h],W(z,i-z)).
$$
It determines $Y_i[h]$ and all row parents through this
depth at preceding boundaries in the history. In particular
it contains the preceding $R$ ends in a fixed offset
whenever all those ends exist. The first few may simply
be omitted if a computation requires the full $R$.

For $kn\le N/2$ the basic estimate is
$$
 \boxed{\displaystyle
 \frac{1}{N_*T}\sum_{i<N_*} I(W(i,n);\mathcal F_{i,R})
  \ll h_b(a)-h_b(a+r)+\frac1R+\frac{kn}{N}.}                    \tag{4}
$$
The left side is exactly the mean over $e$ of the sum over
$\mathcal I_e$ divided by $tT$. In particular there is no
factor for the number of offsets.

To prove (4) take a nonwrapping interval of length $kn$
beginning at an integer $x$ with $0\le x\le N-kn$.
Write $W_l=W(x+ln,n)$ for $0\le l<k$. For $l\ge R$
the data $Y_x[h], W_0,\ldots,W_{l-1}$ determine
$\mathcal F_{x+ln,R}$. By data processing and the chain rule
$$
 \begin{aligned}
 \sum_{l=R}^{k-1} I(W_l;\mathcal F_{x+ln,R})
 &\le \sum_{l=0}^{k-1} I(W_l;Y_x[h],W_0,\ldots,W_{l-1})\\
 &\le \sum_{l=0}^{k-1} H(W_l)-H(W(x,kn))+2T+\log2.
 \end{aligned}
$$
The last term bounds the entropy of the single row at $x$,
since the projective line at depth $h$ has at most $2p^h$
points. Sum over these $x$. Every start $kn\le i\le N-kn$
in the desired range is counted $k-R$ times, once for each
$l$ from $R$ to $k-1$. For the entropy differences on the
right one may extend the sum over $x$ to **all** cyclic
starts by nonnegativity. Their sum is exactly
$$
 N kT\{h_b(a)-h_b(a+r)\}.
$$
The initial row charges sum to $O(NT)$. The at most $2kn$
other starts cost at most $\mathfrak d=O(T)$ each in the
original sum, by the word support bound. Division using
$k-R\ge k/2$, $N_*\ge N/2$ proves (4).

For any fixed $j$ the range $a=\ell+j+1$ is consecutive
in $\ell$. The **same** sequence $h_b$ occurs at all of
these scales. Thus
$$
 \frac1H\sum_{\ell=0}^{H-1}
   \{h_b(\ell+j+1)-h_b(\ell+j+1+r)\}
 \le \frac{r f(S)}H .                                          \tag{5}
$$
This uses subadditivity for the cyclic word counts only.
The finite-history inequality was applied inside the actual
experiment.

## 3. Applying the finite-history bound to the group tests

Use the following list lengths,
$$
 R_{\rm short}=D^4,\qquad
 u=12000(\log B)\,2^\nu\le\log q\quad(\nu\ge0\text{ integral}),
 \qquad R_u=\lceil D^4 e^{4u}\rceil .
$$
There are $O_p(B)$ values of $u$. For all these $R$ and all
actual tuple lengths, $kn/N\le 2MR/q^{12}=O_p(q^{-7})$.
Put
$$
 \epsilon_R=\frac{\lceil\log_M(2R)\rceil}{H}
                    +\frac1R+q^{-7}.
$$
Let $\langle\cdot\rangle$ mean first averaging over the word
offsets $e$ at each $\ell$, then over $\ell$, at fixed $j,b$.
For quantities summed over a tiling always divide by $tT$
inside the average. By (4)–(5),
$$
 \begin{aligned}
 \left\langle\frac1{tT}\sum_{i\in\mathcal I_e}
      I(W(i,n);\mathcal F_{i,R})\right\rangle
     &\ll\epsilon_R,\\
 \left\langle\frac1{tT}\sum_{i\in\mathcal I_e}
      I(Y_i[h];\Omega_i)\right\rangle
     &\ll M\epsilon_{R_{\rm short}}\qquad(j<J).
 \end{aligned}                                                   \tag{6}
$$
For the second line use the first at the **next** level,
whose row depth is at least $h$. Its history determines this
row. The population of starts is identical at the two levels
and the larger word costs $MT$ in the normalization.

### Matrix information

At a group write $W=W(i,n)$, $Y=Y_i$, $Z=Y_{i+n}$. Use
the light labels $\Lambda_i$ of [MATRIX-COSTS §2](MATRIX-COSTS.md#2-information-sums-with-uniform-constants),
with $B_i$ the event bit and selected depth, of entropy $O(E)$.
The records $J_i^*$ include the labels, the short matrix and
additional word records as specified below. Use the notation
$$
 \mathcal S_v=(J_i^*,Y[d_0],\mathcal M_v),\qquad
 \mathcal C_v=(\mathcal S_v,Y[v]),\qquad A'=\mathcal M_{v+F}
$$
for the matrix context, context including the two row parents
and matrix child. The script $\mathcal S_v$ distinguishes
the context from the basic height $S$. Sum over the group
starts of MATRIX-TILINGS §4, averaging over the $L$ depth
offsets and writing this as $\sum_{i,v}^{\rm av}$.
For every indicated $R$,
$$
 \left\langle\frac1{tT}\sum_{i,v}^{\rm av}
 I(A';\mathcal F_{i,R}\mid\mathcal S_v)\right\rangle
       \ll \epsilon_R+E/S .                                    \tag{7}
$$
Indeed the nested chain in
[MATRIX-TILINGS (8)](MATRIX-TILINGS.md#matrix-child-against-the-history)
uses only that the history determines $Y[h]$. For each start
its sum is at most $1+2/L$ times
$I(W;\mathcal F_{i,R})+H(B_i)$. Given $B_i$, all word records
are functions of $W$ and the selected parent is a function of
the history. This proves (7) by (6). It also bounds the same
sum with $Y[h]$ alone in place of $\mathcal F_{i,R}$.

The indices $R$ in (7) are fixed before taking the average.
The nonnegative sums permit restriction to any specified
subcollection of the tested contexts for that $R$. In
particular one can use separate upper bounds for all dyadic
bins before choosing a bin.

### Hellinger information and transfer

Write $X=Y[v:v+F]$ and $X'=Z[v:v+F]$. The averaged
information bound is
$$
 \left\langle\frac1{tT}\sum_{i,v}^{\rm av}
 \{I(X;A'\mid\mathcal C_v)+I(X';A'\mid\mathcal C_v)\}
 \right\rangle
       \ll\epsilon_{R_{\rm short}}+E/S .                       \tag{8}
$$
First extend unused contexts as in
[MATRIX-TILINGS (10)](MATRIX-TILINGS.md#hellinger-estimate-with-both-parents-known).
The information with the input parent alone sums to at most
$1+2/L$ times
$$
 \sum_{i\in\mathcal I_e}
       \{I(Y_i[h];W(i,n))+H(B_i)\}.
$$
Apply (6) at $R_{\rm short}$ to this expression. The
row-entropy differences telescope within each offset, leaving
at most $(1+2/L)(2T+\log2)$, negligible since $1/t\ll q^{-12}$.
This proves (8), also for the translation in place of $A'$ by
data processing. At $j=0$ the same proof uses the coarser
$\mathcal C_v=(J_i^*,Y[v],Z[v])$ and the word as child.

For $j<J$ and $0\le d\le F-r_{j+1}$ let $V_d^*$ denote
the total variation distance between the two conditional laws
of $Y[v+d:v+d+r_{j+1}]$ given respectively
$(\mathcal C_v,Y[v+d])$ and $(\Omega_i,Y[v+d])$ at the
actual data. Then
$$
 \left\langle\frac1{tT}\sum_{i,v}^{\rm av}
    \mathbb E\!\left[\max_d\mathbb E((V_d^*)^2\mid\mathcal C_v)\right]
 \right\rangle
       \ll M\epsilon_{R_{\rm short}}+E/S .                     \tag{9}
$$
Indeed [MATRIX-COSTS (5)](MATRIX-COSTS.md#3-conditional-comparison-at-a-selected-depth)
bounds the unnormalized sum by an absolute constant times
$\sum_{i\in\mathcal I_e}\{I(Y_i[h];\Omega_i)+2H(B_i)\}$,
using the full-group relative entropy before choosing the
subinterval. Now use the second line of (6). This holds also
for the maximum given the coarser $\mathcal S_v$, and for
the level-zero comparison. All information in (7)–(9)
uses a finite history or just the current parent row.

## 4. Cost of the large multipliers

The short history has
$\lceil\log_M(2R_{\rm short})\rceil=O(B)$.
Consequently the combined cost at each level of (7) at the
short length, (8), and (9), each with multiplier at most
$O_p(D B^{200005})$, in the normalized average is
$$
 \begin{aligned}
 &O_p\left(D B^{200005}
       \{M(B/H+D^{-4}+q^{-7})+E/S\}\right)
       = o_p(B^{-2}).
 \end{aligned}                                                  \tag{10}
$$
Indeed $M\ll B^2$, $H\ge D B^{210000}$, and the factor
$D^{-3}$ dominates any fixed power of $B$. This allowance
includes the $O(D)$ replacement cost when the two information
tests use threshold $B^{-200000}$, the conditional comparison
uses $B^{-400}$, and the level-zero squared Hellinger
threshold is $B^{-100000}$ as in MATRIX-COSTS §6.

For the longer histories $\lceil\log_M(2R_u)\rceil=O(B+u)$.
Thus summing (7) with coefficient $O_p(D B^{15}/u)$ for each
dyadic $u$ costs at most
$$
 \begin{aligned}
 &O_p\left(D B^{15}\sum_u
   \left\{\frac{B+u}{uH}
       +\frac{D^{-4}+q^{-7}+E/S}{u}\right\}\right)\\
 &\qquad\ll_p D B^{15}
        \{B/H+D^{-4}+q^{-7}+E/S\}=o_p(B^{-2}).
 \end{aligned}                                                  \tag{11}
$$
Here $\sum_u1/u\le2/(12000\log B)$ and the number of bins
is $O_p(B)$. These bounds are uniform in $b$ and remain
negligible after summing over $J+1=O(B)$ levels. In
particular neither (10) nor (11) multiplies the difference
$f(S)-f(U)$ by any power of $D$.

## 5. The remaining costs from the full word list

Return to a fixed $\ell,j,b,e$. For the ordinary entropy
lower bound use the full history
$$
 \mathcal H_i=(Y_0[h],W(0,i)),\qquad
 \Delta=U\{f(S)-f(U)\}+C_1(T_{\max}+E)
$$
with a sufficiently large absolute $C_1$. The same argument
as in [MATRIX-TILINGS (3)](MATRIX-TILINGS.md#2-common-starting-positions-at-all-lengths)
gives
$$
 \sum_{i\in\mathcal I_e}
       \{\mathfrak d-H(W(i,n)\mid\mathcal H_i)\}
       \le\Delta .                                             \tag{12}
$$
Indeed the basic words have total entropy at least
$d(U)-O(T_{\max}+B_0)$ by the slope comparison after
the initial change of basis. The unused $n_{\max}$ basic
words cost at most $n_{\max}d(S)=O(T_{\max})$. The first
row costs $O(T)$ and the words before the offset cost
at most $O(T)$ as well. The conditional deficits in (12)
are individually nonnegative. The full history determines
each finite one at this same depth. It may be used for
decoding and for the lower bound, even when a group test
uses only a finite history.

### Short observations and tuple overshoot

For every $j$, **including zero**, the word consists of
$M$ consecutive subtuples of length $n/M$ at the basic
scale $S$. The first and last of these have log support
at most $\mathfrak d/M$ each. They may both be included
in the word records in (7)–(9). Together their cost per
word is at most $2\mathfrak d/M=O(T/M)$. The initial
subtuple gives the ordinary first crossing at $T/M$.
The last subtuple supplies the short suffix of
[ANCHORS §5](ANCHORS.md#5-the-anchor-near-the-end-of-a-word)
and any shorter terminal record determined by that subtuple.

Use the first full subtuple as short observation in the
real recovery of
[MATRIX-COSTS §4](MATRIX-COSTS.md#4-real-recovery-and-failure-costs).
Each has log continuant at most $T/M+(n/M)B_0$. They
are prefix-free, and two eligible original slopes in
different such cylinders are separated by at least
$$
 \frac{\sigma}{4}\exp(-2T/M-2(n/M)B_0)
                    \ge\exp(-3T/M)
$$
since $B_0/S=o(1)$. The observation deficit with labels
of entropy $O(E)$ is at most $\Delta+O(tE)$ by the exact
split into $M$ subtuples and (12). For the transformed
real slopes the ordinary crossing at $T/M$ has log support
at most $(n/M)d(S)$ by integer splitting. Thus for each
label-determined interval $[a_i,c_i)$ of input digits,
$$
 \begin{aligned}
 \sum_{i\in\mathcal I_e}
 H(Y_i[c_i]\mid Y_i[a_i],\Lambda_i)
 &\le\frac{3\mathfrak d}{5T}
         \sum_{i\in\mathcal I_e}\mathbb E[(c_i-a_i)\log p]\\
 &\quad+O_p(tT/M+M(\Delta+tE)).
 \end{aligned}                                                  \tag{13}
$$
The proof is exactly the three-real-observation calculation
of MATRIX-COSTS (6), including the two excluded classes.
It applies to the output intervals too by shifting the
labels one position. The short word records of cost
$O(\mathfrak d/M)$ are dropped before this step.

Use the last subtuple of the preceding word in the
projective collision estimate at depth
$$
 k_*=\left\lceil\frac{6T/M+50(n/M)B_0}{\log p}\right\rceil.
$$
The same commutator and trace bounds in MATRIX-COSTS §4
apply with $m_{j-1}$ there replaced by $n/M$ at every
level. In particular the conditional mode cost times
$\mathfrak d/M$ is bounded in mean by the two consecutive
deficits plus $O(E)$. The two exceptional pencil classes
at $j\ge1$ and the three pair collisions at level zero
therefore each cost $O_p(M(\Delta+tE))$ in total. For
the latter use the event-weighted collision bound of
[MATRIX-TILINGS (16)](MATRIX-TILINGS.md#decoding-the-basic-word).
The information in three sampled full histories on that
level costs only $O(\Delta+tE)$ by (12) and conditional
independence given the word and event bit.

### Precision and the residual entropy difference

For $j\ge1$ in [the two-price decoder](LOGLOG.md#2-a-deterministic-decoder-with-two-prices)
use the entry bound $\exp(T+nB_0)$, the initial precision
$\lceil(4T/5+100nB_0)/\log p\rceil$ and $k_*$ above. The
first precision sufficient for rank at most one is no greater
than $(T+nB_0+O_p(1))/\log p$ rounded up, since beyond the
entry size the coefficient cutoff vanishes. All affected
error terms in logarithmic precision are $O(nB_0+k_*\log p)$,
which is $O(T/M)$ uniformly over $n$, since
$nB_0/T=B_0/S$ and $k_*\log p\le7T/M$. Interpolation from
the selected ball costs $O(T/M)$ as $d_0\log p\le2T/M$.
At $j=0$ use three outputs through
$$
 \left\lceil (T+3k_*\log p+5nB_0)/\log p\right\rceil .
$$
This replaces the single-crossing precision in
MATRIX-TILINGS §8. The resulting residue modulus after
interpolation and the one-digit sign loss exceeds twice
the full entry bound for the tuple. All enlarged groups
fit under $h$ for large $D$. Distinct tuples at this
length have disjoint continued-fraction cylinder interiors,
so the matrix identifies the tuple.

After normalization by $tT$ the total of the errors from
(12)–(13), collisions, raw boundaries and short records
for a bounded number of intervals per word is at most
$$
 O_p\!\left(\frac1M+M\{f(S)-f(U)\}
            +M\left\{q^{-12}+\frac{E}{S}\right\}\right).
                                                               \tag{14}
$$
This follows from $tT=U-T_{\max}$, $T_{\max}/U=q^{-12}$
and $T\ge S$. It is valid separately at each offset and
initial depth. Adding the costs (10)–(11), then summing
over $j$ after the offset and scale averages, yields the
following contribution to the normalized inequality,
$$
 O_p(B^3)\{f(S)-f(U)\}+O_p(B^{-1}).                            \tag{15}
$$
The term $O_p(B^{-1})$ here includes only the errors under
discussion. A local error $O(D/B^2)$ per group also fits
this allowance, since there are $O(tT/D)$ groups at each
level. The same holds for $O(D/B)$ at the single terminal
level. Transport exceptions and the local estimate itself
require separate bounds. Equation (15) uses no estimates
on the full-history information with a multiplier growing
like $D$.

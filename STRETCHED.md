# A stretched exponential in the iterated logarithm

**Research draft.** The following uses the matrix method of
[LOGLOG](LOGLOG.md) with parameters changing with the height. A
probability split at the median and a test at many terminal depths
keep the losses small enough. The result has not been formalized.

Fix a prime $p$ and write
$$
 w(Q)=\log\log(e^e Q),\qquad
 m_p(x,Q)=\min_{1\le n\le Q} n|n|_p\|nx\|.
$$
The proposed strengthening is that for every $0<\xi<1/2$,
$$
 \boxed{\quad
 \{x\in[0,1]:m_p(x,Q)\ge \exp(-w(Q)^\xi)\}
 \text{ has a cover by }Q^{o(1)}
 \text{ intervals of length }Q^{-2}.
 \quad}                                                        \tag{1}
$$
Consequently $\exp(w(Q)^\xi)m_p(x,Q)\to0$ off a single
Hausdorff-dimension-zero set for all such $\xi$ and all primes.
The set where the corresponding single-denominator weighted liminf
is positive for some such prime and exponent has packing dimension
zero. A bound for any positive power of $\log Q$ would require a
faster rate still. Nor does (1) exclude individual counterexamples.

The main dependency is the fixed numerical gap in
[the variable-length reconstruction](LOGLOG.md#2-a-deterministic-decoder-with-two-prices).
At most $0.8$ times the logarithmic word height is spent at the
matrix price in the most expensive case. On each depth interval
the real calculation charges $3/5$ times its relative length and
the matrix charge including overlaps is below $2.05$. We need to
retain this gap while the number of lengths in the experiment tends
to infinity.

## 1. Parameter changes

Use $D,q=p^D,C,s,T_j,\mathfrak d_j,\Delta,t_j$ as in
[MATRIX-TILINGS](MATRIX-TILINGS.md), with $q$ the first power above
$256/C$. Take $D$ sufficiently large depending on the fixed prime.
The following choices replace those involving $\delta$:
$$
 \begin{gathered}
 B=\log D,\qquad m=\lceil 10000\log_p B\rceil,\qquad
 \rho=\lceil40\log_p B\rceil,\qquad
 r_1=\lceil20000\log_p B\rceil,\\
 r_{j+1}=\min(\lfloor1.002r_j\rfloor,\lfloor0.999D\rfloor)
 \quad\text{until }r_J=\lfloor0.999D\rfloor,\qquad
 L=1000,\quad M=\lceil B^2\rceil,\quad F=(L+2)D .
 \end{gathered}                                                  \tag{2}
$$
Here $J=O(B)$, and $m$ is the minimum length of a split, unrelated
to the tuple lengths $m_j=M^j$. The total variation criterion for
selecting a probe interval is $B^{-100}$. At an intermediate step
of [MATRIX-GROUPS](MATRIX-GROUPS.md) use $r=r_j$ and $K=r_{j+1}+\rho$.
At the last step use $r=r_J$ and
$$
 K=D+\lfloor D/2000\rfloor .
$$
Thus $K/r<1.005$ in both cases. There is room for all these digits
even at a disagreement just before $LD$.

The [information and tiling estimates](MATRIX-COSTS.md) are used
with the common initial experiment of LOGLOG. In its formula (7)
replace $H$ by $\lceil B^8\rceil$ and $G$ by $100 M^{J+2} q^3$.
Use $q^2$ preceding ends in the transport test, with proportion
thresholds for missing classes and the list respectively
$B^{-12000}$ and $B^{-11000}$. Thus the number of required holes
is $q/B^{12000}$ and the list has at most $q/B^{11000}$ entries.
The logarithm of the ratio of the largest height $U$ to the starting
height $u_0\ge q^3$ is $O_p(DB^8)$.

## 2. Uniform estimates at a split

In this section references to equations of MATRIX-GROUPS are to the
[local proof](MATRIX-GROUPS.md), with the following changes. Its
common data $S$ include the matrix action on a residue ball through
the current depth $v$. Conditioning only on the input and output
parents would not give the same three-variable Fourier estimate.
Write $y=Y[v]$, and $x$ for the coordinate inside the selected
ball. We require for each set $A$ of probe residues that
$$
 \Pr(x[r]\in A\mid S)\le B^4(|A|/p^r+B^{-100}).                  \tag{3}
$$
This costs at most $B^{-4}$ probability by conditioning last on the
branch as in MATRIX-GROUPS (2). Both information tests in its (4)
use threshold $B^{-200000}$. Their total cost is considered in §6.
Take the squared Hellinger distance threshold $B^{-100000}$.
As in §1 there, the failure probability after passing to independent
lifts and histories is $O(B^{-100000})$. Delete lifts failing for
more than $B^{-50000}$ of the histories. The cost is
$O(B^{-50000})$ of the probability. The extra terminal deletion is
given below.

The [binomial coordinate formula](MATRIX-GROUPS.md#2-a-split-gives-polynomial-coefficients)
is unchanged. At the first disagreement $d$ in any node, two fixed
differing lifts have difference of valuation $\ell<\rho$ relative
to $d$ outside a set of inputs of probability
$$
 B^4(2p^{-\lfloor\rho/4\rfloor}+B^{-100})=O_p(B^{-6}).
$$
Let $\pi$ be any probability law supported on the node. For
$m-1\le h\le K$ suppose the polynomial coefficient prefixes satisfy
$$
 \max_a\pi\{a_A[j]=a\}\le 2p^{-2.016j}
       \qquad(m\le j\le h).                                    \tag{4}
$$
The factor two here is essential. The previous factor $1/\zeta$
would grow too quickly for our new $m$.

Apply [MATRIX-GROUPS (8)](MATRIX-GROUPS.md#3-the-fourier-estimate)
with exponent $0.011$ since $1/1.005-0.984>0.011$. Outside an
additional set of $y$ of probability
$O_p(B^4(p^{-0.011m}+B^{-100}))=O_p(B^{-96})$ the total squared
Fourier mass of the displacement law on conductors $p^m$ through
$p^h$ is at most $1/4$. Require also that the fixed lifts pass the
Hellinger test and the failing $\pi$-mass is at most $B^{-30000}$.
The latter loses at most $B^{-20000}$ in probability by Markov's
inequality. The energy calculation of
[MATRIX-GROUPS §4](MATRIX-GROUPS.md#4-how-a-small-fourier-sum-forces-uniform-digits)
now bounds the squared discarded norm by
$$
 O(B^{-30000}+p^{2m}B^{-100000})=O_p(B^{-30000}).
$$
Thus on the good $y$, the refinements from $d+\ell$ to $d+h$ are
within **mean** total variation $O_p(B^{-15000})$ of uniform given
their parent. The same holds starting at any later depth in this
interval by projecting and restoring that parent. For each
$m-1\le j\le h$ this implies, after averaging over the original $y$,
$$
 H(X[d+j]\mid X[d],S=s,Y[v])
 \ge (j-\rho)\log p-O_p(1+B^{-6}j\log p).                      \tag{5}
$$
The factor $j$ instead of $D$ in the last error is important for
short splits. It follows by applying the coupling bound to this
$j$-digit projection alone. These estimates are uniform in the
node and its probability relative to the original experiment.

## 3. Excluding a diffuse law through the full interval

As in MATRIX-GROUPS we show that (4) cannot hold through $h=K$.

At an intermediate level the comparison test uses the **maximum**
over candidate depths $a=v+d+\rho$ of the conditional mean square
of the total variation distance in
[MATRIX-TILINGS (11)](MATRIX-TILINGS.md#5-transfer-to-the-next-longer-tuple).
The maximum is taken at fixed $S$, before averaging over those
contexts. Use threshold $B^{-400}$. The [whole-group relative
entropy bound](MATRIX-COSTS.md) controls the average of this maximum.
To see why it applies, choose a maximizing $d(S)$ in each context.
After fixing $Y[v],\Omega$ and the branch labels, $d(S)$ is fixed.
The chain rule for relative entropy on the **full** refinement $X$
then bounds the conditional divergence on the chosen subinterval,
given its preceding digits, by the full divergence. The same holds
for both laws compared via their common refinement. Consequently
there is no cost counting candidate depths. With this test passed,
(4) through $K$ contradicts the failure of the next probe event by
the triangle inequality, since
$O_p(B^{-15000})+B^{-200}=o(B^{-100})$ and the usable $y$ have
probability $1-O_p(B^{-6})$.

At the terminal level use the two alternatives of
[MATRIX-GROUPS §5](MATRIX-GROUPS.md#terminal-stage) with the new
number of holes and list size in §1. For a lift and history let $N$
count the depths $a=v+d'$ with $0\le d'<(L+1)D$ at which **both**
alternatives fail. This is a count of failed relations determined by
the lift and history. Require
$$
 \mathbb E(N/D\mid S)\le B^{-2}.                               \tag{6}
$$
The division by $D$ in (6) is possible because we gain an interval
of usable depths. The test has averaged exceptional probability
$O_L(B^2(M/H+1/q))$ when averaged over the groups, starts, offsets,
initial depths and exterior scales, as detailed in §6 below.

Since $0\le N/D\le L+1$, passing to independent lifts and histories
changes its expectation by $O_L(B^{-100000})$. Delete lifts with
$\omega$-mean of $N/D$ above $B^{-1}$. This deletes $O_L(B^{-1})$
mass at this last level. For **any** probability law $\pi$ on the
remaining node,
$$
 \mathbb E_{\pi\otimes\omega}N/D\le B^{-1}.                     \tag{7}
$$

If (4) holds through $K$, fix any
$\rho\le u\le\lfloor D/2000\rfloor$ and take $d'=d+u$. The law
over the next $D$ digits above this parent has mean total variation
$O_p(B^{-15000})$ from uniform on the good $y$, since $u\ge\ell$
and $u+D\le K$. Thus the probability of at least $q/B^{12000}$
holes is $O_p(B^{-3})$ including the bad $y$. On each good history
the list alternative restricts the displacement to at most
$p^u q/B^{11000}$ values through $u+D$ digits. Its Fourier mass
at higher conductors is bounded by $1/4$ as in §2, with at most
$p^m$ other frequencies. As in the terminal Cauchy–Schwarz bound
in MATRIX-GROUPS, its probability is at most
$$
 \left((p^m+1)B^{-11000}\right)^{1/2}=O_p(B^{-500}).
$$
The probability of both alternatives failing therefore tends to
one uniformly over the indicated $u$. Summing over this interval
gives $\mathbb E_{\pi\otimes\omega}N/D\ge 1/2000-o(1)$,
contradicting (7). This is why a single terminal depth would be
insufficient for the new bookkeeping.

## 4. Splitting at a median

Use the remaining full lifts with their actual marginal probabilities
renormalized. At a node with conditional law $\lambda_0$ which still
needs a split, take the first disagreement $d$ and the polynomial
coordinates of MATRIX-GROUPS (5). For $j\in[m,K]$ a prefix of length
$j$ is heavy when its probability under $\lambda_0$ is at least
$p^{-2.016j}$. Let $J_*$ be the first depth by which **at least half**
the mass has some heavy prefix. If it did not exist, normalizing
the other mass would give (4) through $K$, impossible by §3.
Normalize instead the mass with no heavy prefix through $J_*-1$.
This has probability at least $1/2$ before normalization, so (4)
holds through $J_*-1$ for this law. Hence the entropy bound (5)
holds in the original marginal for every $m\le j\le J_*$, losing
at most one extra digit of entropy when $j=J_*$.

Split the node as follows.

* For each member with a heavy prefix through $J_*$ give its first
  such prefix. These children are prefix-free. Charge the digit
  interval $[d,d+j)$ for a child of length $j$.
* All remaining members form **one child**, with no digits charged.
  Restart the same argument on that child with its own conditional
  law and first disagreement.

This is a finite tree because the supports are finite. In fact if the
only child is a single heavy prefix, the first disagreement would not
be a disagreement. Other nonterminal steps strictly reduce the support.
The child with no charge need not have a common prefix beyond the one
already known. Along every path, intervals charged to nonempty prefixes
remain disjoint and inside $[0,F)$.

For the heavy children $C$ let $p_C$ denote their probabilities and
$\bar j=\sum_C p_C j_C\ge m/2$. The entropy of the split is at most
$2.016\bar j\log p+1$, since the one leftover child contributes at most
$1/e$. By (5) the averaged charge on those same children is at least
$$
 \sum_C p_C(j_C-\rho-1)\log p
       -O_p(1+B^{-6}\bar j\log p)
 \ge (1-\rho/m-o(1))\bar j\log p .
$$
The ratio is below $2.04$ since $\rho/m\to0.004$. The argument sums
over paths exactly as in [MATRIX-GROUPS §6](MATRIX-GROUPS.md#6-a-variable-length-prefix-code),
using the fixed marginal on the right. It does not charge a bit per
possible depth or per observed input. Restoring deleted lifts and the
flag costs $O(1+DB^{-50000})$ in each good intermediate context, and
$O_L(1+D/B)$ at the terminal level. We have proved
$$
 H(M_{v+LD}\mid S=s)
 \le 2.04 H(X\mid S=s,Y[v])+
 \begin{cases}
 O_L(1+DB^{-50000}),&1\le j<J,\\
 O_L(1+D/B),&j=J .
 \end{cases}                                                   \tag{8}
$$
The first line is summed over $O(B)$ levels and the second over only
one. The potentially much larger cost of a long prefix on the leftover
child never arises.

## 5. Information cost as the parameters change

We spell out the dependencies needed for (8). The global estimates are
proved in [MATRIX-COSTS](MATRIX-COSTS.md). Constants here may depend on
the fixed prime and $L$. They are independent of $D,s$ and the level.
At a fixed tiling write $T=T_j,t=t_j$, $\mathfrak d=T f(s)$ and keep
the common deficit
$$
 \Delta=U(f(s)-f(U))+O(T_{\max}+E),\qquad
 E=B_0+\log(2+U).
$$
The error denotes a sufficiently large positive allowance as in
[MATRIX-TILINGS (2)](MATRIX-TILINGS.md#2-common-starting-positions-at-all-lengths).
All extra factors $M^{O(J+1)}$ below multiply only the additive
short records and end costs. They satisfy
$$
 M^{O(J+1)}=\exp(O(B\log B))=q^{o(1)}.
$$

Use the decoder [LOGLOG §2](LOGLOG.md#2-a-deterministic-decoder-with-two-prices)
for $j\ge1$, including its enlarged sample separation depth for tuples
and the raw end intervals. The constants in the deterministic error are
independent of $M,j$ because $m_jB_0/T=B_0/(Ms)$ and $s\ge q^3$.
The principal coefficient is at most
$0.8\cdot2.04(1+2/L)\cdot(3/5)<0.984$. For bookkeeping use the following
allowances in the estimate for each tiling.

1. The probabilities of failed group information tests sum to
   $O(B^{200000}(\Delta+tE))$ by the nested information sums.
   For the intermediate comparison, using the maximum over conditional
   contexts as in §3 costs $O(B^{400}(M\Delta+tE))$. The trivial
   cost per failed group is $O_L(D)$. These bounds are for the
   *sums*, without division by the number of groups.
2. Loss from (3) and the additive term in (8), divided by $tT$, is
   $O_L(B^{-4}+D^{-1})$ on intermediate levels and
   $O_L(B^{-1}+D^{-1})$ on the terminal level. Indeed there are
   $O_L(T/D)$ groups per word, counting even the possible offsets.
3. The proof of the weighted real estimate
   [MATRIX-TILINGS (13)](MATRIX-TILINGS.md#6-entropy-on-selected-intervals)
   gives errors $O(tT/M)+O(M\Delta)+O(M^{O(J+1)}tE)$.
   The interval endpoints and event labels have entropy $O(E)$.
   A tuple overshooting its nominal crossing incurs an additional
   $O(m_jB_0+E)$ in counting, paid as a short record. The modal
   failure costs at the real and projective steps lose a factor
   $M$ because the initial smaller crossing or last smaller tuple
   has budget $\mathfrak d/M$. The early and final raw readings
   incur $O_L(tT/M)$ in total.
4. At $j=0$ use [LOGLOG §4](LOGLOG.md#4-starting-the-argument-without-a-uniform-input-interval).
   If two translations pass in the same context at their first
   disagreement, the projected mean total variation on the following
   $r_1$ digits is $O(p^{r_1}B^{-50000})=o(B^{-100})$. This contradicts
   failure of the first probe test whenever the conditional comparison
   test of §3 passes. Here the depth is chosen at the first disagreement
   itself. There is only one tested pair per context. The three histories,
   collisions and raw end groups have the same cost allowances as in
   items 1–3, with an extra $O_L(tT/D)$ for the bits.

Thus, apart from the terminal transport exception, the single-tiling
inequality has the form
$$
 \begin{aligned}
 0.01\,\pi_{j,e}\,t\mathfrak d
 \le {}& O_L(tT/M)+O_L(tT(B^{-4}+1/D))\\
       &+O_L({\bf1}_{j=J}tT/B)
       +O_p(D B^{200005}\Delta)+q^{o(1)}tE .
 \end{aligned}                                                   \tag{9}
$$
Here $\pi_{j,e}$ is the proportion using that level in (3) of LOGLOG.
The last allowance absorbs all fixed powers of $D$ and powers of $M$
with exponents $O(J+1)$. In particular it contains no unknown constant
depending on the number of levels in front of $\Delta$.

## 6. Terminal average and iteration

We summarize why the transport cost in (6) is small enough. In the
[original time coordinate](MATRIX-TILINGS.md#7-counting-the-exceptions-for-the-omitted-classes)
use the radius $3q^2 T_J$ at the terminal level. A group of $q^2$
ends has at most $q/B^{11000}$ first appearances up to the last counted
index with a small enlarged list. The resulting proportion is $O(1/q)$.
For the other exception use the centered radii
$T_J/(4M)$ and $4q^2 T_J$. The larger interval at one exterior scale
fits into the smaller one at the next by the value of $G$. Thus at
fixed original depth and time only one exterior scale contributes.
All tested heights fit since $T_{\max}\le U/q^4$.
As in [LOGLOG §5](LOGLOG.md#5-averaging-and-iteration), the exception
count divided by $tT/\log p$ and averaged over scales and initial
depths is $O(M/H+1/q)$.

Each depth is tested at most $L+1$ times, and each failed group costs
$O_L(D)$. By (6), Markov's inequality now gives total transport cost
after averaging and dividing by $tT$ of at most
$$
 O_L\big(B^2(M/H+1/q)\big)=o(1).
$$
Indeed a depth contributes $1/D$ to the tested quantity. This cancels
the group cost. This step is the reason for testing an interval of
depths at the end.

Divide (9) by $tT=U-T_J$, average over offsets, sum over $j$ and
average over exterior scales and initial depths. The weighted saving
sums to at least $0.01 f(U)$ by (3) of LOGLOG and integer splitting.
All the first three errors in (9) tend to zero after summation since
$J=O(B)$ and $M\ge B^2$. The final term is negligible uniformly in
$u_0\ge q^3$ since
$$
 E\ll_p D+\log u_0+D B^8,\qquad T\ge u_0 .
$$
The end costs in $\Delta$ contribute $o(1)$ by $T_{\max}\le U/q^4$.
Using $f(s)\le f(u_0)$ gives
$$
 0.01 f(U)
 \le K_p D B^{200006}\big(f(u_0)-f(U)\big)+o(1),                \tag{10}
$$
where $K_p$ is independent of $D,u_0$. This also holds for an empty
large family.

The ratio $\mathcal R=U/u_0$ is an integer independent of $u_0$,
with $\log\mathcal R=O_p(D B^8)$. Rearranging (10) gives
$$
 f(\mathcal R u_0)\le (1-\kappa)f(u_0)+\kappa\,o(1),\qquad
 \kappa=\frac{0.01}{0.01+K_p D B^{200006}} .
$$
Iterating down to $[q^3,\mathcal R q^3)$, where $f$ is bounded,
proves $d(u)=o(u)$ when $D\to\infty$ and
$$
 \frac{\log u}{D^2(\log D)^{200014}}\longrightarrow\infty.        \tag{11}
$$
The large logarithmic exponent merely records the safety margins in
the probability estimates.

Finally set $u=\sqrt{\log Q}$ and $C=\exp(-w(Q)^\xi)/2$.
Then $\log u\sim w(Q)/2$, $D\asymp_p w(Q)^\xi$, and (11) holds
for every fixed $0<\xi<1/2$. Apply
[the finite real cover](SHRINKING.md#5-from-finite-cuts-to-actual-denominators)
to get (1). The [dyadic and all-denominator arguments](LOGLOG.md#6-the-real-cover)
give the dimension conclusions by taking a countable set of exponents
increasing to $1/2$. To get the limit zero for a specified exponent,
apply the bound at a strictly larger one. No estimate at the exponent
$1/2$ is asserted.

# A list of missing directions at a word boundary

**Research draft.** In the terminal test of [STRETCHED](STRETCHED.md)
we used one direction above the output parent and a list from a long
history. Here we use an entire set of output directions. The logarithm
of the history length needed to see a substantial overlap is proportional
to the information gained from the overlap, up to a short baseline.
This will permit an average over [nearby word lengths](SLIDING-ENTROPY.md).
All the statements in this note concern finite experiments.

## 1. A common list from a suffix

Use $q=p^D$, $B=\log D$ and the finite product condition with lower
bound $C$ in [ANCHORS](ANCHORS.md), with $q>256/C$. For a positive
depth $a$ and $N_a=p^a$ use the real forms
$$
 f=(\alpha,-1)/(1+\alpha\rho),\qquad g=(1,\rho),
 \qquad t(z)=\log (|gz|/\sqrt{N_a}) .
$$
Write $S_a^c(I)$ for the set in ANCHORS with the constant $16$
replaced by $c$. Thus it consists of the projective annihilators to
depth $a+D$ of columns $z$ primitive at $p$ such that
$$
 Yz=0\bmod p^a,\qquad |fz|\,|gz|\le cN_a,\qquad t(z)\in I .
$$
All real-time and depth transport rules there hold for each $c$
separately. We use the notation $a'$ for the relative depth after
the initial change of basis.

Let $\ell$ be an exterior scale with $0\le\ell<H$. Put
$$
 c_\ell=10+\ell/H,\qquad c_\ell^+=c_\ell+1/(2H).
$$
Use a word of nominal height $T$ and its last subtuple $V$, of nominal
height $\tau=T/M$. It is a concatenation of basic words with continuants
first reaching $e^S$, where $S\ge q^3$. Hence $\log l(V)$ lies in
$[\tau,(1+B_0/S)\tau]$. In this note $H=\lceil D B^{210000}\rceil$
so $H\exp(-S/2)\to0$.

We specify a set $\mathcal C$ of refinements at the **output** of
the word, using only $V$ and the output parent at relative depth
$a'$. Pull the parent back by $P(V)^{-1}$. At this suffix start
take the union of
$$
 S_{a'}^{c_\ell}([\tau/4,3\tau/4])
$$
over all real representatives with this prefix $V$ and with
$0<\rho<1$. The row through $a'$ is fixed. Then transport the union
forward to the output by $P(V)$. This is a well-defined finite set
of projective classes, with no algorithmic selection required.

### Stability in the interior of a cylinder

For every actual cut in the cylinder this union **before** transport
is between that cut's sets with constants $c_\ell,c_\ell^+$ and
intervals $[\tau/4,3\tau/4]$, $[\tau/5,4\tau/5]$ respectively.
The first inclusion follows by definition. To verify the second,
write $N=p^{a'}$. At a representative contributing $z$ we have
$|gz|\ge\sqrt N e^{\tau/4}$, $|fz|\le11\sqrt N e^{-\tau/4}$
and $H(z)\le |gz|+|fz|\le 2\sqrt N e^{3\tau/4}$, with $H(z)$
the maximum norm. On changing just $\rho$ to $\rho'$,
$$
 g'z=(\rho-\rho')fz+
          \frac{1+\alpha\rho'}{1+\alpha\rho}gz .
$$
Consequently the signed product $(fz)(gz)$ changes by at most
$2|fz|^2$, and the time changes by less than $2$ for large $q$.
Changing $\alpha$ as well costs at most $O(H(z)^2 e^{-2\tau})$
in that product because the cylinder length is at most
$e^{-2\tau}$. The combined product error is
$O(Ne^{-\tau/2})<N/(2H)$. This proves the claim.

Every member of $\mathcal C$ is therefore missing from the output
refinements for every eligible cut with the same output parent and
suffix. Indeed its pullback would give product at most $12/q<C$
at a column of tested height. The set is nonempty. Move from the
suffix start to the first crossing at $\tau/3$, then use the
[primitive column construction](ANCHORS.md#4-a-single-canonical-anchor-for-every-representative)
there. The column before comparison across representatives has real
product at most $N$ and time between $3B_0$ and $6B_0$ at that cut.
Transport back. Its time lies in the inner interval since
$\tau\gg B_0$, and this one representative already contributes
the class. In particular all these conclusions hold for the actual
suffix cut even if its past continued fraction is finite.

## 2. The overlap estimate

Use the terminal tiling at exterior scale $\ell$ from
[SLIDING-ENTROPY §1](SLIDING-ENTROPY.md#1-one-experiment-for-all-lengths),
with $n=M^{\ell+J+1}$ basic words in each block, $T=nS$ and block
start $i$. Let $\mathcal C_i$ be the preceding set at relative
depth $a'\le\lfloor2T/\log p\rfloor$. The dependence on $a'$ will be
suppressed. Identify directions at different cuts by transport back to
one origin. Equivalently, at the input to $i$ transport earlier sets
forward by the intervening digit products. All the transports preserve
equality and cardinality.

Write $F_i=|\mathcal C_i|$. Call the set large if $F_i\ge q/B^{12000}$.
Otherwise choose the unique dyadic bin
$$
 r\le\log(q/F_i)<2r,\qquad
 r=2^k\,12000\log B,\quad k\ge0 .
$$
In particular $r\le\log q$. This $r$ is a bin parameter, distinct from
the probe lengths in the matrix calculation. Use
$$
 R=R(r)=\lceil D^4\exp(4r)\rceil .
$$
Then $R\le q^5$ for large $D$. Let $\mathcal L_{i,r}$ be the union
from the preceding $R$ whole blocks of this tiling, transported to
the current input. The history of those $R$ blocks, including the
entering row through $h=\lfloor2T/\log p\rfloor$ at their start,
determines the **entire** list. Only the parent at depth $a'$ and the
digits in each block are required. We can omit the first $\max R$
blocks of the tiling, at normalized cost $O(q^{-7})$.

For nonlarge sets we claim that, with the averaged exception below,
$$
 \boxed{\qquad |\mathcal L_{i,r}|\le q e^{-0.95r},\qquad
  |\mathcal C_i\cap\mathcal L_{i,r}|\ge F_i/2 .\qquad}            \tag{1}
$$
In the second comparison the two sets are in common coordinates.
The first set on the left of the intersection is transported back
through the block. The bin itself will not have to be specified in
advance.

Let $t$ be the number of blocks at the chosen offset. Count exceptions
to (1) over starts of this tiling and depths $1\le a'\le h$, then
multiply by $\log p/(tT)$. Averaged over exterior scales, initial
depths, offsets and the experiment, the resulting quantity is
$$
 O_p\left(BD^{-4}+\frac{M(D+B^2)}{H}+q^{-7}\right).             \tag{2}
$$
Here $H=\lceil D B^{210000}\rceil$ and $M=\lceil B^2\rceil$.
The large-set case is not counted as an exception.

### Failure of overlap

Fix the origin, tiling, depth and bin. Partition the successive ends
into groups of $R$ ends. Every failure of the second inequality
introduces at least $F_i/2>q e^{-2r}/2$ new classes relative to that
group. There are only $q$ classes. At most $2e^{2r}$ failures occur
per group. Since $t\gg q^{12}$ this gives $O(D^{-4})$ in proportion
per bin including the last group. There are $O(B)$ bins.

### An overlarge preceding list

Fix the original outcome before changing basis and put $a=b+a'$,
where $b$ is the initial depth. Work in the **original** real time of
[ANCHORS (2)](ANCHORS.md#absolute-time-after-a-change-of-depth).
Let $t_i$ be the time at the start of the final subtuple in block $i$,
including the initial change and all preceding words. The stability
calculation gives
$$
 |S_a^{c_\ell}([t_i+\tau/4,t_i+3\tau/4])|\le F_i,\qquad
 |\mathcal L_{i,r}|\le
 |S_a^{c_\ell^+}([t_i-3RT,t_i+3RT])|.
$$
The second inequality uses the same upper inclusion for each earlier
set, and successive suffix starts are separated by times in
$[T,T(1+B_0/S)]$. If the first inequality in (1) fails, every
$x\in[t_i+0.4\tau,t_i+0.6\tau]$ satisfies
$$
 \begin{split}
 |S_a^{c_\ell}([x-\tau/10,x+\tau/10])|&\le q e^{-r},\\
 |S_a^{c_\ell^+}([x-4RT,x+4RT])|&>q e^{-0.95r}.
 \end{split}                                                     \tag{3}
$$
All time intervals used for counting lie inside $[-3U,3U]$ for large
$D$. The additional radii $4RT$ are at most $4q^5T_{\max}$, and the
column height bound in ANCHORS is within $e^{4U}$.

For fixed original $a,x,r$, (3) can occur at most
$1+\lceil\log_M(40RM)\rceil$ times as $\ell$ varies.
Indeed if the scales are further apart, the larger interval at the
earlier scale fits inside the smaller one at the later scale, and
$c_\ell^+\le c_{\ell+1}$. The two counts would then contradict
monotonicity. This argument uses a single original set of columns.
The small change of the product cutoff with $\ell$ allows the set
computed from the suffix to be compared across different initial bases.

For completeness write $I_{\ell,a,r}(x)$ for the indicator of (3).
At a fixed offset the intervals of $x$ just counted for the different
starts are disjoint. Their length is $T/(5M)$, so at this depth the
fraction of failing starts in this bin is at most
$$
 \frac{5M}{tT}\int_{-3U}^{3U} I_{\ell,b+a',r}(x)\,dx .
$$
We have $tT\asymp U$ uniformly. For each original depth at most
$2T/\log p$ pairs $(b,a')$ occur, and original depths lie between
1 and $3B_*$. Summing with the normalization stated before (2) and
averaging over $b,\ell$ therefore gives
$O(M(1+\log_M(40RM))/H)$ for this bin. The same bound holds after
averaging offsets since the indicator is independent of the offset.
Finally $\log R=O(B+r)$ and $\sum_r r\le2\log q$. Summing gives (2).

## 3. When the history is correlated with the lift

The terminal step now uses a different information budget for each
history length. Fix a group at this level with common data $\mathcal B$
as in [MATRIX-GROUPS](MATRIX-GROUPS.md). These data include the final
subtuple $V$ in place of the previously used suffix. Write $A$ for the
full lift of the matrix function, $\lambda$ for its law given
$\mathcal B$, and $Y[h]$ for the entering row. We work at a fixed value
of $\mathcal B$. For every bin also write $\mathcal F_R$ for the
corresponding history and $\omega_R$ for its marginal in this context.
We need
$$
 I(A;Y[h])\le B^{-200000},\qquad
 I(A;\mathcal F_R)\le r/B^{10}\quad\text{for each bin}.          \tag{4}
$$
The ordinary Hellinger information test of
[STRETCHED §2](STRETCHED.md#2-uniform-estimates-at-a-split) is
unchanged. The first test in (4) is sufficient for all uses of a
product law with the **row** in that calculation. The second test
need not even tend to zero for the longest histories.

For a full lift of positive mass let $L_R(A,f)$ be the likelihood
ratio of $\mathcal F_R=f$ conditional on this lift to its mass in
$\omega_R$. Under their actual joint law,
$$
 \Pr(\log L_R>r/100)
      \le\frac{I(A;\mathcal F_R)}{r/100-1}.                    \tag{5}
$$
Indeed the mutual information is the integral of the nonnegative
quantity $L_R\log L_R-L_R+1$ against the product law. On the stated
event the integrand is at least $(r/100-1)L_R$. All denominators
in (5) are positive for sufficiently large $D$. The sum of the
failure probabilities is $O_p(B^{-9})$ by (4) and the $O_p(B)$ bins.
Discard lifts for which the conditional probability of **any**
failure exceeds $B^{-4}$, losing $O_p(B^{-5})$ mass. Also discard lifts for
which the actual conditional law of $Y[h]$ differs from its original
marginal by more than $B^{-100}$ in total variation. This costs $O(B^{-199800})$
by (4) and Pinsker. Both deletions are at the terminal level only.

Use the number of failures of (1) at the depths
$a'=v+d'$, $0\le d'<(L+1)D$, including no failure at large sets.
As in [STRETCHED (6)–(7)](STRETCHED.md#3-excluding-a-diffuse-law-through-the-full-interval)
require that the **actual** mean count divided by $D$ is at most
$B^{-2}$ at this context. By (2) and the bounded overlap in group
starts, the normalized cost of failed contexts is
$$
 O_L\left(B^2(BD^{-4}+M(D+B^2)/H+q^{-7})\right)=o(1).
$$
Discard lifts on which the actual conditional mean count divided
by $D$ exceeds $B^{-1}$. This loses at most $B^{-1}$ mass.

Now take **any** probability law $\pi$ on the remaining lifts.
Sample $A$ from $\pi$, then draw everything else with its actual
conditional law given the lift and common data. In this experiment
the mean count divided by $D$ is at most $B^{-1}$. The good likelihood
bounds and the marginal row comparison still hold up to $o(1)$
mass, since the deletion was individual to each lift.

## 4. Excluding diffuse lifts at the last level

Assume the diffuseness condition [STRETCHED (4)](STRETCHED.md#2-uniform-estimates-at-a-split)
through $K=D+\lfloor D/2000\rfloor$ in a node with first disagreement
$d$. Use that proof's original input marginal and good $y=Y[v]$.
For each $\rho\le u\le\lfloor D/2000\rfloor$ put $a'=v+d+u$, where
$\rho$ now denotes the short **digit depth** of STRETCHED (2).
For good $y$ the input refinements from $a'$ through $a'+D$ are
within mean total variation $O_p(B^{-15000})$ of uniform given
their parent. The same conclusion holds for the **original output
law conditional on $\mathcal B,y$**. Indeed use one fixed lift of
the node passing the Hellinger test for this $y$. Its affine action
preserves the mean uniformity estimate on refinements and the
translated law is at total variation distance at most $B^{-50000}$
from that output law. Comparing with uniform after restoring parent
masses costs at most twice the latter distance. Such a fixed lift
is included among the tests defining good $y$.

A large set of holes at a particular output parent consequently has
small probability under the original output law. Extra care is needed
for the new law $\pi$: its distribution of output parents may differ.
Here is an estimate that applies under arbitrary $\pi$.

For each remaining lift $A$, start with the original law of $Y[h]$
and apply this fixed map to its input refinements. The induced joint
law of $y,Z[v+F]$ differs from the original one by $o(1)$ in total
variation. Indeed $Z[v]$ is already fixed given $y$, and except for at
most $B^{-50000}$ of $y$ the individual test of §2 of STRETCHED puts
the conditional laws within $B^{-50000}$ in total variation. Now
replace $Y[h]$ by its actual law given this $A$, costing at most
$B^{-100}$ by the deletion in §3. The resulting joint law is exactly
the actual conditional one given the lift, since the action of the lift
is specified. Averaging over $\pi$ keeps this bound. Thus the probability
of a large $\mathcal C_i$ in the new law is $o(1)$ uniformly over $u$.
For the original law this follows from $O_p(B^{-15000})$ divided by
the missing fraction $B^{-12000}$, plus the probability of bad $y$.
The event is determined by $Z[a']$ and the suffix in the common data.

Consider instead a nonlarge set in a particular bin, with both
inequalities (1) holding. First use the product law
$\pi\otimes\omega_R$. Fix a history with good $y$. There are at most
$p^u$ possible output parents through $a'$ since $d$ digits of the
translations are common. For each such parent the output set
$\mathcal C_i$ is fixed. By (1) at least $F_i/2$ of its members must
be images of the fixed input list. For every pair consisting of one
input list member and one output member, the multiplier in the affine
map is fixed and there is just one translation through $d+u+D$
digits sending the first to the second. By double counting pairs,
at most $2|\mathcal L_{i,r}|$ translations work for that parent.
Here it does not matter whether a lift might change its bin for
another output parent.

It follows that through $u+D$ digits the displacement in the node must
lie in a set of size at most $2p^u q e^{-0.95r}$. By Plancherel and
the good-$y$ bound on the Fourier mass in
[STRETCHED §2](STRETCHED.md#2-uniform-estimates-at-a-split), the product
probability, **restricted to good $y$**, is at most
$$
 \big(2(p^m+1)e^{-0.95 r}\big)^{1/2}
       \ll_p B^{5000}e^{-0.475r}.
$$
On the good likelihood event of (5) the actual conditional history
law for each $A$ costs at most $e^{0.01r}$ times this product bound.
The sum over bins is $o(1)$ since $r\ge12000\log B$ and
$0.465\cdot12000>5000$. Discard bad $y$ and failures of the likelihood
event **once** in the actual law, using the deletion properties in §3.
In total, for every $u$ in the specified interval, the probability of
a large set or success of (1) is $o(1)$.

Summing over $u$ shows that the actual mean number of exceptions
divided by $D$ is at least $1/2000-o(1)$. This contradicts the upper
bound $B^{-1}$ in §3. Thus the diffuseness condition through the full
interval is impossible for **any** law on the remaining node. The
median recursion of [STRETCHED §4](STRETCHED.md#4-splitting-at-a-median)
applies without change. The deletion cost at this single last level
is $O_p(1+D/B)$ per group. In particular there is no need for independence
of a lift from the entire past at small information cost.

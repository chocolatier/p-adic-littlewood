# Return lengths and row agreement in a continued-fraction past

Fix a prime $p$ and an irrational $x$ with $C=\inf_{j\ge0}c(p^jx)>0$. Let $L$ be a simultaneous limit of regular cuts and $q$ its primitive denominator row. The digit alphabet is finite. Throughout this note a word is written in reading order, $P(w)$ is its digit-matrix product, and $\tau(w)=P(w)\bmod p^2$.

The main quantitative conclusion is a lower bound on how much precision is gained as a suffix is extended. The number of iterations measures the gain. The length in digits depends on the recurrence of the past. The [algebraic test](RETURN-ALGEBRA.md) expresses the same obstruction using finite lists of words.

## 1. Visits and their radii

Write $s\mid L$ if $s$ ends the past at all sufficiently late cuts along the defining subsequence of $L$. A full past has such a suffix of each length. Define
$$
 \mathcal S_L(s)=\{v:s v\mid L,\ \tau(v)=I\}.
$$
A visit has offset $|v|$ measured backwards from the cut. The empty word belongs when $s\mid L$. A radius $D(m)$ means that for every $|w|\le m$ with $\mathcal S_L(w)\ne\varnothing$, each interval of integer offsets $[a,a+D(m)]$ contains a visit. This is [Radius](PadicLittlewood/ReturnRadius.lean). A plain radius $R$ omits the label condition.

Under $C>0$ the [minimal past construction](PadicLittlewood/MinimalPast.lean) supplies one full past with a nondecreasing radius $D$. The construction uses a minimal invariant set for backward shifts with the finite matrix label, and the bounded-gap return property of that set. The conclusion does not require linear growth of $D$. For any fixed $L$ and fixed depth $H$, even without recurrence, [past_fixation](PadicLittlewood/PastFixation.lean) gives a length after which every visit to a terminal suffix fixes $[q]_H$. This last assertion has a cutoff that can depend on $L$ and $H$.

A plain radius suffices to construct a labelled one. Set $j_0=0$ and
$$
 j_{i+1}=j_i+R(m+j_i)+1,\qquad D(m)=j_{p^8}.
$$
For fixed $w$ with $|w|\le m$ consider the set of labels following occurrences of $w$ in a window of offsets. Suppose some window of width $j_i$ has at least $i+1$ labels. Plain recurrence copies the underlying length-$(m+j_i)$ block into every window of width $j_i+R(m+j_i)$. The labels are translated on the right by a common invertible matrix, so each of those windows now contains at least $i+1$ labels. Either every such window contains the identity, or widening by one somewhere gives at least $i+2$ labels. Indeed, in the absence of growth, consecutive windows would have identical label sets by inclusion in their union, which would place the identity everywhere as soon as it appeared once. The induction begins at one and there are at most $p^8$ labels. For $R(m)=B(m+1)$ this gives $D(m)\le (B+2)^{p^8}(m+1)$. See [label_radius and linear_radius](PadicLittlewood/LabelRadius.lean).

## 2. A finite list for all depths

Let $s\mid L$, $m=|s|$, $d=D(m)$ and $e=D(m+d+1)$. A visit interval is a nonempty $u$ with $v,uv\in\mathcal S_L(s)$ for some $v$. Its label is the identity. Use two lists.

* $A_s$ consists of visit intervals of length at most $d+1$.
* $B_s$ consists of the actual terminal shifts $v\in\mathcal S_L(s)$ with $|v|\le d+1+e$.

All shifts split into elements of $A_s$ by following successive visits from offset zero. To recover $u\in A_s$ use the radius at $s u$ to find a visit $v$ there with $|v|\le e$. Then both $v$ and $uv$ belong to $B_s$. Consequently either list determines exactly which primitive rows are fixed by all shifts at every depth. The same statement holds for the mixed-minor tests and the index of the **generated algebra**, by right cancellation and finite congruences. See [VisitTiles](PadicLittlewood/VisitTiles.lean), [VisitFold](PadicLittlewood/VisitFold.lean) and [OrderSpectrum](PadicLittlewood/OrderSpectrum.lean).

## 3. A deterministic schedule

Put
$$
 F(m)=m+D(m)+1+D(m+D(m)+1).
$$
For $s\mid L$ write $d(s)$ for the largest $k$ at which $[qP(v)]_k=[q]_k$ for all $v\in\mathcal S_L(s)$. Under $C>0$ and the radius assumption, the [quadratic exclusion](QUADRATIC-ROWS.md) makes $d(s)$ finite. Each shift fixes at least the first two digits. A shortest shift moving the next digit belongs to $B_s$, by Section 2. Appending that shift produces a longer terminal suffix of length at most $F(m)$. See [shortest_greedy](PadicLittlewood/GreedyRadius.lean).

For a nondecreasing $D$ there are constants $q_0\in\mathbb N_{>0}$, $\gamma>1$, $K>0$ independent of the cut, the radius and the starting suffix such that
$$
 |t|\ge F^{\circ(nq_0)}(|s|),\qquad s,t\mid L,\qquad n\ge 1
 \quad\Longrightarrow\quad
 d(t)-d(s)\ge\lfloor(n/K)^\gamma\rfloor .
$$
The superscript denotes iteration. To see this, use the shortest policy for $nq_0$ stages. All its intermediate suffixes end $t$, so every return to $t$ is among the returns to the last selected suffix. The bound follows from the [greedy chain estimate](PadicLittlewood/GreedyEndpoint.lean) and [visit_power](PadicLittlewood/VisitRate.lean). The stride may be taken as $p^{2a+1}$ when $2p^{-a-1}<C$. The [finite index version](RETURN-ALGEBRA.md#5-a-finite-obstruction-at-two-suffixes) needs no computation of $q$ or $d(s)$.

## 4. Linear recurrence and the literal transition bound

If the plain radius is linear, so is $D$. In that case $F(m)+1$ is at most a constant times $m+1$. By transporting the argument to earlier cuts on the same past, there is a base $b>1$ such that for $|s|\ge b^n$, $su,sv\mid L$ and $\tau(u)=\tau(v)$,
$$
 [qP(u)^{-1}]_k=[qP(v)^{-1}]_k
 \qquad\left(1\le k\le 2+\lfloor(n/K)^\gamma\rfloor\right).
$$
Every such past block admits at most $p^8$ row codes at this depth along the history. See [PastTransport](PadicLittlewood/PastTransport.lean) and [linear_past_modulus](PadicLittlewood/PastModulus.lean).

For the [tower construction](TOWER-RATE.md), bounded powers give a separation constant $c$ with $|s|<c|u|$ whenever a nonempty $u$ gives an overlap $s$ at the end of $s u$. Choose $s_0$ arbitrarily and take successive terminal suffixes of lengths
$$
 |s_{i+1}|=m+1+c\big(2(D(m)+1)+D(m+D(m)+1)\big),\qquad m=|s_i|.
$$
Use $A_{s_i}$ as tiles. Every higher visit interval splits over the lower list. For each lower tile $u$, use the return $v$ in Section 2 and one more visit to get a terminal witness $w u v$ of length at most $2(d+1)+e$, with $w$ a lower tile. Every higher visit interval ends in this witness by the separation inequality. This proves the needed common terminal condition. The [automatic_tower theorem](PadicLittlewood/VisitTower.lean) gives one rich past and one radius working for all starting suffixes.

The distinction between two boundedness statements matters.

* A bound on the number of lower tiles in every literal transition already implies linear recurrence of the past if there is one nonempty initial tile. The [converse theorem](PadicLittlewood/TowerConverse.lean) proves this implication independently of $C$. Under $C>0$, existence of such a tower at $L$ is equivalent to linear recurrence at $L$, and one can arrange bounded numbers of tiles as well. For the schedule just displayed, the two bounds are equivalent to linear growth of the **supplied** nondecreasing radius, by [visit_bounds_iff_linear](PadicLittlewood/TowerRadius.lean). An inflated radius can destroy the bounds.
* A bound on the dimension of the matrix tests holds with arbitrary radii. The three representatives in [RETURN-ALGEBRA](RETURN-ALGEBRA.md) generate a module modulo scalars and preserve the tests. The coefficients expressing later representatives can be large. Their denominators after reversing the transition are the remaining arithmetic issue.

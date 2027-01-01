# How many different projective denominator residues are necessary?

Research draft using the notation of [PROJECTIVE](../../PROJECTIVE.md).
The combinatorial and measure arguments here are outside the current Lean
proof. The bound for whole residue graphs does not need the cut formula.

Let $x$ have non-eventually-periodic continued-fraction digits bounded
by $A$ after the integer part. Write

$$
K_k=K\bmod p^k,\qquad N(k)=|K_k|,\qquad
\lambda=(A+\sqrt{A^2+4})/2.
$$

For every $k\ge1$,

$$
\boxed{\quad N(k)\ \ge\ \frac{k\log p-\log 4}{2\log\lambda}-1.\quad} \tag{1}
$$

There is a local strengthening under $d(K)>0$. For **every** invariant
probability on the simultaneous cut limits, its projective marginal
$\mu$ satisfies

$$
\sup_{r}\mu(B(r,p^{-k}))=O_{A,p,d(K)}(1/k). \tag{2}
$$

Thus $K$ has positive Hausdorff measure for the gauge
$h(t)=1/\log(1/t)$ near zero. In particular, any cover by residue
balls of sufficiently large possibly varying depths $k_j$ must satisfy
$\sum_j 1/k_j\gg_{A,p,d(K)}1$. The previously derived zero Assouad
dimension does allow this amount of growth.

## 1. Two paths back to one vertex

For a word $U$ let $H(U)$ be its positive-digit matrix in reading order,
with identity for the empty word. Its Euclidean operator norm is at most
$\lambda^{|U|}$ since this holds for each symmetric letter matrix. Write
$P,Q,R$ for both words and their matrices in the following test.

Suppose a primitive row modulo $p^k$ is preserved projectively by
$PQ$ and $RQ$, both nonempty. Then

$$
p^k\mid \det(PQ\,RQ-RQ\,PQ)=\det(PQR-RQP)\det Q.
$$

Indeed the row annihilates the difference on the left modulo $p^k$.
A primitive row can be completed to an invertible matrix over the residue
ring. This also explains why one divides out the shared return path $Q$
before making any Archimedean estimate. The determinant is nonzero
unless the words $PQ,RQ$ are powers of a common word. To see this,
diagonalize the first matrix over the reals. Its two eigenvalues are
distinct and its eigenlines are conjugate irrational quadratic lines.
The additive commutator has zero diagonal and determinant zero only
if an off-diagonal entry of the second matrix vanishes in this basis.
The second matrix therefore preserves one of the eigenlines. Since
it has rational entries, it preserves both. The positive fixed column
line of each matrix is the purely periodic continued fraction of its
word. Equality of these infinite digit strings gives the assertion
about powers, by taking the least period.

Consequently if the words are not powers of a common word, then

$$
p^k\le |\det(PQR-RQP)|
\le 4\lambda^{2(|P|+|Q|+|R|)}. \tag{3}
$$

For a finite computation one may replace the last bound by the exact
determinant or simply use its valuation. The per-letter operator norms
can also be multiplied individually.

Form the directed graph with vertices $K_k$ and precisely the labeled
edges appearing infinitely often along the original expansion. These
vertices are exactly the residues appearing infinitely often by
compactness. After finitely many cuts the trajectory uses only these
edges, so the graph is strongly connected. A given vertex and digit
determine the target. Some vertex has two distinct outgoing digits,
since otherwise the tail would be periodic.

Take a simple directed cycle through that vertex and depart by a
different edge there. Follow a shortest path back to the cycle after
that edge, stopping at the first intersection. Write $R$ for this
detour, $P$ for the original cycle segment between the same vertices,
and $Q$ for the rest back to the start. If the detour returns to the
start then $P$ is the entire cycle and $Q$ empty. The starting digits
of $P$ and $R$ differ. There are $|P|+|Q|+|R|-1$ distinct vertices in
the union, so (3) gives (1). The argument applies also to any finite
strongly connected graph of such residues with distinct outgoing
digits at some vertex, regardless of whether it comes from a true
infinite expansion.

## 2. A short cluster of repeated residues

Take $m$ consecutive cuts in a trajectory with

$$4\lambda^{2(m-1)}<p^k. \tag{4}$$

For any one residue, list its occurrences in these cuts and take the
words between successive listed occurrences. **All these first-return
words are identical.** Two consecutive ones have total length at most
$m-1$. With $Q$ empty, (3) makes them powers of a common word. If
one were shorter, its prefix in the longer one would already return
to the same residue because both start with that residue. This
contradicts being a first return. Apply this to each adjacent pair.

In an $E$-power-free language, each residue therefore occurs at most
$E$ times in the cluster. In particular each such cluster contains at
least $\lceil m/E\rceil$ distinct residues. The same conclusion holds
when one merely forbids the relevant powers in this particular window.
This is a finite rejection rule, without a minimality assumption.

## 3. Why uniform bounded powers hold under positive $d(K)$

Here are details isolating the arithmetic input to (2). They avoid
the general simultaneous-approximation theorem about quadratics.
Write $d=d(K)>0$. The argument uses the [cut comparison](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone)
and two elementary calculations in the local notes.

First, a limiting row fixed by a positive word matrix $P$ forces its
two real cut endpoints $\theta,-\rho$ to be the fixed lines of $P$.
Use [REPETITIONS §4](../../REPETITIONS.md#4-a-row-which-is-an-eigenline)
up to its irrational rotation calculation. In that calculation the
bounded bases, commuting matrix and irrational rotation depend only
on the fixed row and $P$, without any hypothesis on the real endpoints.
For some progression $k=r+js$ the normalized lattices are

$$p^{-k/2}\Lambda_k=g_{ju}L,\qquad g_T L=L,\qquad u/T\notin\mathbb Q,$$

where $g_t$ has eigenvalues $e^t,e^{-t}$ in the real eigenbasis of $P$.
If either endpoint is not an eigenline, choose a nonzero vector
$v\in L$ with its two eigenbasis coordinates in the same open
quadrants as a vector on that endpoint. Every open cone contains a
lattice point, by approximating a sufficiently large multiple with a
lattice point. Then $g_t v$ lies on that endpoint for some $t$ since
the coordinate ratio runs through the entire sign interval. Approximate
$t$ modulo $T$ by $ju$ and subtract the integer multiples of $T$
inside the action, using $g_T L=L$. This supplies nonzero vectors in
the normalized lattices approaching $g_t v$. Their $D_{\theta,\rho}$
tends to zero. On each normalized lattice this form is at least
$C_p(x)\ge d/(A+2)^2$ on nonzero vectors by the cut formula and
homogeneity, a contradiction.

In fact no periodic two-sided limit is possible. Otherwise take
arbitrarily long stretches of that period in the original expansion,
extend to the first mismatch to the right, fix a phase, and take a
simultaneous limit at the mismatch. The backward endpoint is periodic
but the forward endpoint disagrees with the periodic continuation. If
the row is fixed by the corresponding period matrix, this contradicts
the preceding paragraph. If it is not fixed, all backwards powers of
that matrix acting on the row belong to $K$ by invariance. Their
closure contains a ball by [REPETITIONS §3](../../REPETITIONS.md#3-a-row-which-is-not-an-eigenline),
hence a rational direction, contrary to $d>0$. This uses
non-eventual periodicity of the original input to obtain the mismatch.
It follows as well that no row in a simultaneous limit can be fixed by
any positive word matrix, since the two endpoints then prescribe a
periodic bi-infinite word.

Now put $r_0=\lfloor\log_p(1/d)\rfloor$, $a=2r_0+1$ and
$M=p^4(p^2-1)$. By the
[uniform hole argument](../../RETURNS.md#a-finite-bound-on-time-spent-at-one-depth)
with $c=d$, every residue ball about $K$ misses at least one relative
depth-$a$ subball. A power $W^E$ with
$E=M(p^a-1)$ in any simultaneous limit would give $p^a$ rows sampled
every $M$ copies, including the starting and ending cuts. The matrix
$H(W)^M$ is projectively trivial modulo $p^2$ and does not fix the
starting row. By the same binomial estimate as in REPETITIONS §3,
the samples exhaust all relative depth-$a$ subballs of a single ball,
contradicting the hole. Thus this $E$ works uniformly in §2 on the
whole limit set. No bound on transient powers at early cuts is used.

## 4. Measure consequence

Choose $m=\lfloor(k\log p-\log 4)/(2\log\lambda)\rfloor$ for
sufficiently large $k$. This satisfies (4). Integrating the count in
§2 against any shift-invariant probability gives
$m\,\mu(B(r,p^{-k}))\le E$ by invariance. Such probabilities exist by
averaging on the compact limit system. This proves (2). Every subset
of positive diameter in the projective space lies in a ball of the
same diameter by the ultrametric inequality. Singletons have zero mass
by (2). Summing the mass estimates over fine covers proves the claimed
positive logarithmic Hausdorff measure.

Neither (1) nor (2) excludes growth of order $k$ or faster
subexponential growth. A single long congruent return can occur
without any second independent return. Applying (3) in that situation
would be unjustified.

## 5. A small exact computation

[ears.py](ears.py) minimizes the number of vertices of an abstract
branching strongly connected graph over residues, up to an input
limit. For $p=A=2$ and a limit of 12 vertices it gives

| Depth $k$ | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11–14 | ≥15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| No filter | 2 | 4 | 4 | 5 | 7 | 7 | 7 | 7 | 7 | 7 | 9 | ≥13 |
| Height-one filter, $r_0=4$ | 2 | 4 | 4 | 5 | 7 | 8 | 8 | 9 | 10 | 11 | ≥13 | ≥13 |

Run with arguments **2 2 12** and then **2 2 12 --valuation-cap 4**.
The second run discards any vertex $(u,v)$ where a known residue of
$u,v,u+v,u-v$ vanishes modulo $2^5$. For $k\le4$ no restriction is
imposed. This tests just the height-one necessary conditions for
$d(K)\ge1/16$. The minima concern these finite graph conditions only.

The enumeration tries the cycle and detour of §1, with total length
at most 13. Exchange the diverging paths to order their first digits.
Their last digits must differ since a given digit acts bijectively
on residues and their interiors are disjoint. For each triple of words
the nonzero determinant bounds all possible depths. Lift every common
fixed row one digit at a time in the two charts $(1,v)$ and $(u,1)$
with $p\mid u$ in the second. Test the two complete loops and count
the union of vertices. Every minimum is realized by such a configuration
since any larger branching graph contains one. Conversely the two
loops already supply a branching strongly connected graph. No
assumption that all syntactically admissible loops occur in a given
continued fraction is made.

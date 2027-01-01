# A complexity gap for power-free limit words

**Research draft.** Section 5 now has an elementary Lean proof for all recurrent factors. The remaining graph and complexity deductions are separate. The argument applies to arbitrary words.

For an irrational $x$ and a fixed prime $p$ put
$$
C_p(x)=\inf_{k\ge0}\liminf_{q\to\infty} q\|q p^k x\|.
$$
Let $P_x(n)$ count distinct blocks of $n$ partial quotients after the integer part. A language is $E$-power-free if it contains no $W^E$ with $W$ nonempty, for a fixed integer $E\ge2$.

**Claim.** If $C_p(x)>0$ and the digit expansion is $E$-power-free, then for some explicit $\delta=\delta(p,C_p(x),E)>0$,
$$
\liminf_{n\to\infty}\frac{P_x(n)}n\ \ge\ 1+\delta,\qquad
\limsup_{n\to\infty}\frac{P_x(n)}n\ \ge\ 1+\frac1E. \tag{1}
$$
In fact it suffices that there be **one** $E$-power-free minimal subsystem of the two-sided limit words. Even its own factor complexity satisfies (1). The result applies, in particular, to the original one-prime problem since $L_p(x)\le C_p(x)$.

Section 5 below removes the extra hypothesis of bounded powers for the **strict gap above 1**. It obtains a bound on powers inside a minimal limit language. This is enough even if the original one-sided expansion contains additional transient words.

For instance, unbounded common factors with an infinite uniformly recurrent cube-free word of complexity limsup strictly below $4/3$ suffice to give $C_p(x)=0$. More generally, if a uniformly recurrent $E$-power-free word shares arbitrarily long factors with the expansion, its entire language occurs in the two-sided limits. Indeed every sufficiently long common factor contains each prescribed shorter block, with arbitrarily large margins by using the middle part. None of this requires recurrence of $x$ itself.

The known restriction $P(n)-n\to\infty$ on limit words is [Badziahin, Theorem 2](https://arxiv.org/pdf/1406.3594#page=5). The proof of the two bounds for a power-free language uses the cut inequality, compactness, congruences and elementary graph arguments. It is independent of the BBEK dimension theorem. For comparison, the more detailed two-block structure when the slope is below $3/2$ is developed in [Creutz–Pavlov, §3](https://arxiv.org/pdf/2308.14901#page=9).

## 1. The finite information at a cut

Suppose $C_p(x)>0$. The digits are bounded. Let $X$ be a minimal subshift of the two-sided limits, with coordinates indexed so the next digit is $w_0$. For (1) take one that is $E$-power-free. Such a subshift exists under the initial hypothesis by compactness and minimality under inclusion. All its words are nonperiodic because a periodic sequence contains all powers of its period. Every factor of $X$ occurs in $x$, so it suffices to prove the claim on $X$.

Use the compact set of simultaneous cut limits over $X$, keeping the primitive projective row of consecutive denominators. At each cut the shift acts as
$$
(w,[u])\longmapsto (Tw,[uH(w_0)]),\qquad
H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix}.
$$
The set is invariant in **both** directions, since one may move the original cut a fixed number of steps before passing to the limit. It projects onto all of $X$. Every limiting row satisfies the [cut inequality](TRACK3.md#checking-the-chart-at-the-continued-fraction-cut), so their union $K$ is compact and contains no rational direction.

For $j\ge1$ write $F_j(w)$ for the nonempty finite set of possible row residues modulo $p^j$ above $w$. Two elementary observations are useful.

1. $|F_j(w)|$ is constant on $X$. It is upper semicontinuous since each residue has closed support, and invariant since the matrices act bijectively. A nonempty open invariant set in a minimal system is the whole system. Apply this to the set where the minimum cardinality is attained. Constant cardinality and closed supports also give local constancy of $F_j$.
2. $F_j(w)$ is determined by a finite block on **either** side of the cut separately. Some window $[-r,r]$ determines it by compactness. If the next $2r+1$ digits agree, shift $r$ steps to the right and pull the identical sets back by the same invertible matrix. The proof for the preceding $2r+1$ digits uses a shift $r+1$ steps to the left.

The full fibers $F(w)$ are recovered by intersecting these residue tests, by nested compactness. In particular they agree for words having the same infinite past and also for words having the same infinite future.

## 2. Disconnections are necessary at arbitrarily large lengths

For a word $W$ in the language, form its extension graph. Left vertices are letters $a$ with $aW$ allowed, right vertices are letters $b$ with $Wb$ allowed. Join $a$ to $b$ exactly when $aWb$ is allowed. Use separate copies of an alphabet letter on the two sides.

Suppose all these graphs are connected from some length $N$ on. If $F_j$ depends on $n+1$ future digits and $n\ge N$, it in fact depends on just $n$. To see this, take $|W|=n$. At the start of $W$, the possible sets for $Wb$ coincide for all $b$ adjacent to the same $a$. Each is obtained by applying $H(a)$ to the set for $aW$ at the preceding cut. Connectivity gives equality across all $b$. Descending to $N$ works for each $j$, with the **same** $N$. Thus the full fiber $F(w)$ depends only on the first $N$ digits.

Fix an $N$-block, and follow its successive occurrences in a point of $X$. The products of all its return words preserve the same nonempty closed fiber. Each such matrix must fix every row of that fiber. Otherwise take a power congruent to $I$ modulo $p^2$, which cannot introduce a new projective fixed point for a positive digit word. Its powers fill a ball by [the binomial calculation (6)](RETURNS.md#the-boundary-and-its-possible-rows). Closedness would put rational rows in $K$. Return words sharing a fixed row are powers of a common primitive word, by the quadratic fixed-point argument in the same note. This makes the forward expansion periodic from an occurrence onwards, impossible for a nonperiodic minimal system. Therefore there are disconnected extension graphs at arbitrarily large lengths.

This argument also rules out every aperiodic minimal language whose extension graphs are eventually connected, regardless of its complexity or critical exponent.

## 3. The numerical gap

Let $P(n)$ be the complexity on $X$ and $d(n)=P(n+1)-P(n)$. Since all words extend in both directions and $X$ is infinite, $d(n)\ge1$. Indeed equality of consecutive complexities would force a permutation on the finite set of blocks. In particular $P(n)\ge n+1$. Call a word right-special if it has at least two possible next letters, left-special for preceding letters, and bispecial if both.

Writing $L(W),R(W)$ for the two vertex sets and $e(W)$ for the edge count, double counting gives
$$
d(n)=\sum_{|W|=n}(|R(W)|-1)
    =\sum_{|W|=n}(|L(W)|-1),
$$
$$
d(n+1)-d(n)=\sum_{|W|=n}
\big(e(W)-|L(W)|-|R(W)|+1\big). \tag{2}
$$
Only bispecial words contribute to the last sum.

If $d(n)=1$ eventually, then at each large $n$ there is exactly one right-special and one left-special word. Each has two extensions on its special side. If these two words coincide, (2) forces three edges in a two-by-two graph, which is connected. Every other extension graph is a star or a single edge. This contradicts §2. If $d(n)\ge2$ eventually, (1) is immediate. In the remaining case there are arbitrarily late gaps of the form
$$
d(n)=d(m)=1,\qquad m\ge n+2,\qquad d(t)\ge2\quad(n<t<m).
$$

Let $L,R$ be the unique left- and right-special words at length $n$. By (2) there is a bispecial word at length $n$ and another at length $m-1$, since $d$ rises just after $n$ and falls at $m$. In particular **$L=R$**. The longer bispecial word begins with $L$ and ends with $R$, by truncation. Put $s=m-1-n$. Its prefix and suffix of length $n$ are identical, so it has period $s$ and length $n+s$. Freedom from $E$-th powers gives
$$
n+s<Es,\qquad s>\frac n{E-1}.
$$
The $s$ intermediate differences contribute at least one extra factor each, hence
$$
P(m)\ge m+1+s,\qquad
\frac{P(m)}m \ge 1+\frac{s+1}{n+s+1}>1+\frac1E .
$$
The gaps occur arbitrarily late, proving the limsup part of (1). In fact any sequence with $d(n)=1$ infinitely often and $d(n)\ge2$ infinitely often obeys this combinatorial argument in a two-sided $E$-power-free language. The arithmetic is needed to eliminate the eventual value 1.

## 4. A positive gap in the liminf

Set $c=C_p(x)/2$, $r=\lfloor\log_p(1/c)\rfloor$, and
$$
B=p^4(p^2-1)p^{2r+1},\qquad D=(E-1)(2E+3)+1,\qquad
\delta=\frac1{2E D^B}.
$$
These bounds are intended to be elementary and are extremely small. We prove that the following stretch is impossible for any $n\ge1$:
$$
P(n)\le 2n,\qquad d(t)=1\quad(n\le t\le D^B n). \tag{3}
$$

### Two return words with the same generated group

Suppose (3) holds. Throughout the stretch, $P(t)\le2t$. Let $R_t$ be the unique right-special word of length $t$. They are nested as suffixes, so choose one point in $X$ ending at the cut in the longest such word and keep the **same cut and row** for all shorter lengths. At length $t$, mark cuts immediately after every occurrence of $R_t$ in this point. The words between consecutive marks form two tile types.

Indeed in the directed graph of length-$t$ blocks, with edges given by length-$(t+1)$ blocks, only $R_t$ has two exits. From either exit, continuation is forced until returning to $R_t$. Both exits occur. No intermediate vertex can repeat, as a forced cycle avoiding $R_t$ would contradict minimality. The lengths of the two tiles therefore lie in
$$
\left(\frac{t}{E-1},P(t)\right]\subset \left(\frac{t}{E-1},2t\right].
$$
The lower bound follows by the identical prefix and suffix argument of §3 for two successive occurrences. The tiles start with different digits and thus cannot commute.

Let $G_t$ be the compact group generated by their projective matrices. For adjacent lengths in (3), $G_t=G_{t+1}$.

* If $R_t$ has one left extension, all its marks are retained at length $t+1$.
* Otherwise $R_t$ is also the unique left-special word. The two loops enter it by distinct edges, since all other vertices have indegree one. The preceding letter of $R_t$ identifies the loop just read. There are three allowed preceding/following pairs by (2). In the two-loop alphabet both cross transitions occur, by recurrence of both letters. Thus exactly one self-transition is missing. Write $A$ for the loop allowed to follow itself and $F$ for the other. The right-special word at length $t+1$ marks the ends of $A$, with returns $A,FA$. Both occur. These generate precisely the same group as $A,F$.

All marks at a longer length are marks at every shorter length in the stretch, by suffix nesting. This gives consistent decompositions on the left of the chosen cut.

### A uniformly bounded number of scales

Keep just the lengths $t=n,Dn,\ldots,D^Bn$. At two successive retained lengths $t,Dt$, every long tile ends in the same list of at least $E+1$ short tiles. To verify this, the long tile ends in the last $(2E+3)t$ digits of $R_{Dt}$, since both its own length and $Dt$ are at least this large. Counting backwards from the terminal mark, the previous $E+1$ short tiles use at most $2(E+1)t$ digits. Another $t$ digits detect the mark at their start. Hence the last $E+1$ tiles can be read in this fixed suffix independently of the long tile. The last $E$ among them contain both types, since $E$ identical tiles in succession would violate the power bound.

There are now $B+1$ levels with **identical** generated group, hence identical value of $\kappa$ in the [finite bound for nested returns](RETURNS.md#a-finite-bound-on-time-spent-at-one-depth). The common-suffix condition holds with $b=1$. All boundary rows satisfy the required lower bound with $c=C_p(x)/2$. That finite argument permits at most $B$ levels. This disproves (3).

Finally take large $N$ and $n=\lfloor N/(2D^B)\rfloor$. If $P(n)>2n$ then $P(N)-N\ge n$ by monotonicity of the excess. Otherwise some $n\le t\le N/2$ has $d(t)\ge2$. If there is a preceding and a following value 1 within indices $1,\ldots,N$, take the closest such indices $i,j$. Then $s=j-1-i$ is at least $t-i$ and by §3 is greater than $i/(E-1)$. Thus $s>t/E$, and $P(N)-N\ge s$. If one of the two indices is absent, the excess is at least $\min(t,N-t)\ge n$. Dividing by $N$ proves the liminf bound of (1).

## 5. Why a survivor would supply a power-free minimal language

It suffices to control the two-sided limits. We give the elementary route from [RESIDUE-GROWTH §3](coordination/A/RESIDUE-GROWTH.md#3-why-uniform-bounded-powers-hold-under-positive-dk) and [the quadratic endpoint theorem](QUADRATIC-ROWS.md#genuine-cut-limits). It uses the full cut inequality. The proof uses short column pairs, transfer on the kernel lattice and a finite crossing estimate.

An eventually periodic input returns the rational row at its period boundary modulo each $p^j$ at arbitrarily late cuts, so $d(K)=0$. Otherwise, if a periodic point occurs in the limit system, extend longer and longer periodic stretches to the first right mismatch. Fix the phase and take a cut limit there. The periodic past lets us move back by arbitrary whole periods. If the period matrix moves this row, those backward powers have a ball in their closure by (6) of [RETURNS](RETURNS.md). This puts a rational row in $K$. If the period matrix fixes the row, the [elementary real-line argument](QUADRATIC-ROWS.md#crossing-an-endpoint) forces the forward endpoint to lie on its positive eigenline, contradicting the next mismatching digit. Thus no periodic point occurs. In fact no limiting row is quadratic, since the same real-line argument for an arbitrary quadratic fixed row forces an eventually periodic real expansion and hence a periodic point.

This proof of the exclusion, and the uniform power count that follows, use neither the BBEK dimension theorem nor an external simultaneous-approximation theorem about quadratics.

Write $M_0=p^2(p^2-1)$. For every nonempty positive word $W$, the matrix $P(W)^{M_0}$ is the identity modulo $p^2$. The exponent follows from Cayley–Hamilton modulo $p$ and a lift by a further $p$-th power, as proved in [PeriodMatrixOrder](PadicLittlewood/PeriodMatrixOrder.lean). Its lower left entry is positive over the integers. Hence the matrix fixes no limiting row by the preceding paragraph.

For every $h\ge0$, if
$$
 W^N \text{ occurs arbitrarily late},\qquad N\ge M_0(p^{2h+1}-1),
$$
then starting at a limit of its initial cuts the $p^{2h+1}$ rows spaced by $M_0$ copies fill every class at relative depth $2h+1$ of a single ball. The [finite orbit bound](PadicLittlewood/OrbitBall.lean) and the [missing residue class](PadicLittlewood/DirectionHoles.lean) give
$$
 d(K)\le p^{-(h+1)},\qquad C_p(x)\le 2p^{-(h+1)}.
$$
Putting $h=r$ as in §4 contradicts $C_p(x)>0$ with this choice of $r$, since $p^{-(r+1)}< C_p(x)/2$. Thus (1) applies with $E=E_0=M_0(p^{2r+1}-1)$ to every minimal limit language and hence to $P_x$. The same conclusion holds for the factor count of any one-sided limit word, by passing to a minimal subsystem in its orbit closure.

**Lean verification.** [PeriodExclusion](PadicLittlewood/PeriodExclusion.lean) proves the fixed-word assertion even with just one occurrence per exponent. Its quadratic-row theorem includes all integral quadratic relations on the actual primitive limiting row and both chart orientations. [PowerBound](PadicLittlewood/PowerBound.lean) proves the displayed quantitative implication and the simultaneous cap for all recurrent words. The exponent is uniform in $W$. The [sharper draft estimate](lifting/substitutions/POWERS.md) uses projective orders and a separate finite-witness argument.

This last step does not assert a bound on powers appearing only transiently in $x$. For the complexity conclusion a lower bound on the number of **recurrent** factors suffices.

## 6. Two fillings of the same gap

In the minimal language suppose there are two two-sided sequences of the form $LUR$ and $LVR$, where $L$ is the same left-infinite past, $R$ the same right-infinite future and $U,V$ finite. They may have different lengths. The same argument applies if the two versions occur with matching margins tending to infinity, by compactness. At the two starts the full fibers agree by the past, and at the ends they agree by the future. Hence the initial fiber is preserved by
$$
A=P(U)P(V)^{-1},
$$
where $P$ here denotes the product of digit matrices, in reading order.

For a one-letter change $U=a,V=b$ with $a\ne b$, $A=\left(\begin{smallmatrix}1&a-b\\0&1\end{smallmatrix}\right)$. Its only fixed row is rational, and (6) of [RETURNS](RETURNS.md) applied to a sufficiently high power gives a contradiction. Thus even a single such pair of sequences rules out a survivor at **every** prime.

More generally an infinite-order projective $A$ forces a rational or quadratic fixed row. Take a positive power in the projective kernel modulo $p^2$. If it moves any row of the fiber, the binomial calculation puts a ball in $K$. Otherwise that nonscalar power fixes a row, contradicting the [elementary exclusion for arbitrary quadratic matrices](QUADRATIC-ROWS.md#genuine-cut-limits). This proves the obstruction for every projectively infinite $A$. For finite-order differences see the [disjoint changes argument](coordination/C/DISJOINT.md).

**Example.** In the period-doubling word $w_n=v_2(n+1)\bmod2$ for $n\ge0$, code 0 and 1 by two different positive digits. Center successive windows at $2^k-1$. At every fixed nonzero offset $t$ with $|t|<2^k$, the symbol is $v_2(t)\bmod2$ independently of $k$, whereas the center alternates. This gives exactly the two required sequences. The word is uniformly recurrent since any fixed finite block repeats with a period $2^s$ larger than every $2$-power dividing the indices plus one in that block. Its orbit closure is minimal. Thus unbounded shared factors with this digit coding imply $C_p(x)=0$ for every prime, even if $x$ has no recurrent tail.

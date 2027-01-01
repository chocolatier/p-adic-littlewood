# How fast the return matrices must agree

Let $C=C_p(x)>0$, let $L$ be a simultaneous limit of regular cuts and write $q$ for its primitive denominator row. Write $P(w)$ for the product of the digit matrices in reading order and $\tau(w)=P(w)\bmod p^2$. A row at depth $k$ means its projective class modulo $p^k$.

## The test

Take a sequence of tile sets $W_0,W_1,\ldots$ with these properties.

* There is one nonempty tile at level zero. Every next-level tile is a concatenation of tiles at the previous level.
* Every next-level tile ends in a previous-level tile. For each $u\in W_i$ there is a **fixed** concatenation $z$ of $W_i$-tiles, possibly empty, such that every $w\in W_{i+1}$ ends in $vuz$ for some $v\in W_i$. The predecessor $v$ can depend on $w$.
* At each fixed level $i$, all sufficiently late cuts in the sequence defining $L$ have some $W_i$-tile immediately on their left.

Define $d_i$ to be the largest $k$ for which
$$
 \tau(u)=\tau(v)\quad\Longrightarrow\quad
 [qP(u)^{-1}]_k=[qP(v)^{-1}]_k,\qquad u,v\in W_i^* .
 \tag{1}
$$
The star includes **all formal products**, even ones absent from the language. The empty product is included. The numbers $d_i$ are finite, nondecreasing, and at least two. There are $A>0$ and $0<\sigma<1$ such that
$$
 N\le A(d_{s+N}+1-d_s)^{1-\sigma}\qquad(s,N\ge0).
 \tag{2}
$$
The gain in depth is superlinear. **The same constants work for every starting level, cut and tower of the given expansion.** See [tower_uniform](PadicLittlewood/TowerUniform.lean). Every tile is recurrent because it occurs in a fixed terminal list in every tile one level up. Positivity follows from the digits of the expansion, and the nonempty starting tile forces positive lengths from level one onward. See [Tower.recurrent_tile](PadicLittlewood/ReturnRank.lean) and [Tower.positive_levels](PadicLittlewood/TagRank.lean).

The [construction from a recurrent past](PAST-RATE.md) supplies these towers under $C>0$. The [finite determinant tests](RETURN-ALGEBRA.md) use at most three representative products at each level. They apply even when the number of tiles per level and the lengths of the literal transitions have no common bound.

For a concrete test take **any two products** $u,v\in W_{s+N}^*$, write $U=P(u), V=P(v)$, and let $T=UV-VU$. For a matrix $G$ choose an exponent $e$ with $G^e\equiv I\bmod p^2$ and put
$$
 G^e=c_e(G)G+b_e(G)I,\qquad a(G)=v_p(c_e(G)),
$$
using the Cayley–Hamilton recurrence. One can use $e=p^2(p^2-1)$ for nonempty positive words. The coefficient is then nonzero by positivity of the lower left entry. An identity label allows $e=1$ with zero loss. Let $m$ be the median of $a(U),a(V),a(UV)$. For matching labels one may instead take the smaller of $a(U),a(V)$. Whenever $h\le d_s$ and
$$
 \max(0,k+m-h)<(N/A)^{1/(1-\sigma)}
$$
one has
$$
 p^k c\mid\det T\qquad \text{for every integer }c\text{ dividing every entry of }T .
 \tag{3}
$$
This includes $p\mid c$. With $\det T\ne0$, take $c$ to be the positive gcd of the entries. Then $k=v_p(\det T)-v_p(c)+1$ violates (3). A cost $k+m=O(N\log(N+1))$ for unbounded $N$, with $s$ allowed to vary, suffices to rule out a positive $C$. One may always take $h=2$.

For (3), apply (1) with an identity-labelled power and the empty word. Taking a wedge with $q$ shows that $q$ is fixed by $G$ through depth $k$ after paying its coefficient loss. For the three matrices $U,V,UV$ any two such agreements give the third. Matching labels need just one agreement. Thus $qT=0$ modulo $p^k$. Multiply by the adjugate of $T/c$ and use primitivity. The case $c=0$ is immediate. See [TileContent](PadicLittlewood/TileContent.lean), [ReturnDivisor](PadicLittlewood/ReturnDivisor.lean) and [Tower.triple_divisor](PadicLittlewood/TowerContent.lean).

## Why actual suffixes control formal products

At precision $K$, keep the set $S_i(K)$ of classes $[qP(w)^{-1}]_K$ for $w\in W_i^*$ that actually occur as terminal suffixes with a preceding $W_i$-tile along the cut sequence. Each element is a genuine limiting cut code by extracting a subsequence at the beginning of the suffix. The sets are nested, contain $[q]_K$ and stabilize at every fixed $K$.

If $S_i(K)=S_{i+1}(K)$, use a higher-level witness for each member. Both $z$ and $uz$ from the terminal condition can be prepended to its suffix, leaving room for a predecessor. These inverse actions preserve the finite set. They are permutations, so cancellation gives invariance under $P(u)$ and its inverse for every $u\in W_i$. At sufficiently high levels every formal product is realized at precision $K$ with a preceding tile. No simultaneous infinite realization is needed. See [Tower.realize](PadicLittlewood/TileTower.lean).

Choose $a$ with $2p^{-a-1}<C$. The [projective rigidity lemma](PadicLittlewood/PalettePlateau.lean) says a matrix congruent to $I$ modulo $p^2$ preserving a set of genuine codes at $k+2a$ fixes each of them at $k$. At $k=d_i+1$, failure of (1) gives such a matrix $P(u)^{-1}P(v)$ moving $[q]_k$ if the sets are equal. Thus $S_i(k+2a)$ must strictly decrease. Throughout a plateau $d_i=d$, all these sets lie over at most $p^8$ labels at depth $d$ with at most $p^{1+2a}$ children per label. Consequently $d_{i+b}>d_i$ for $b=p^8p^{1+2a}$. Finiteness of each $d_i$ follows from the [quadratic exclusion](PadicLittlewood/PeriodExclusion.lean) applied to an identity-labelled power of a positive tile. See [TileDepths](PadicLittlewood/TileDepths.lean).

## Turning the increase into independent choices

Let $A_i$ contain the labels of actual suffixes tiled at level $i$ with a preceding tile at that level along all sufficiently late cuts. The $A_i$ decrease and contain the identity. If $A_i=A_j$ with $i<j$, the same two prependings as above, followed by cancellation in the finite label set, give closure under left multiplication by every level-$i$ tile label. Hence $A_i=\tau(W_i^*)$. This gives a local replacement for waiting until the entire sequence stabilizes.

On an interval $[s,b]$ with $A_s=A_{b+1}$ choose one actual suffix per label at level $b+1$, using the empty suffix for the identity. Extract at the beginning of each suffix. These at most $p^8$ cuts work at every level of the interval and at every precision. They retain room for a tile at level $b$. Distinct labels may give identical rows. This is [Tower.local_frame_all](PadicLittlewood/ActualTags.lean).

Reading a suffix backwards permutes the labels by left multiplication. At depth $d_i$ the representative rows follow this permutation by (1). At $d_i+1$ some single tile must violate this rule, since agreement for all tiles implies agreement for every product starting at the identity. At least one of the two allowed suffixes $z,uz$ at that tile violates it too. Compensate the chosen suffix by the inverse permutation. This gives a choice fixing the tuple through $d_i$ and changing it at $d_i+1$.

Divide a window of $N$ transitions into $p^8+1$ blocks of equal integer length, discarding any leftover transitions. At least one block has no decrease in $A_i$. Within that block take levels spaced by the plateau bound, leaving the extra endpoint for the common representatives. Their depths strictly increase. The spare predecessor makes **every subconcatenation** an actual suffix at every cut in the tuple. The [relative row estimate](TRACK3-RATE.md#5-consequences-for-aperiodic-inputs) bounds the number of independent choices by a constant times $(d_{s+N}+1-d_s)^{1-\sigma}$. Since this number is at least $\lfloor N/((p^8+1)(p^8p^{1+2a}+1))\rfloor$, (2) follows even for windows before the last label change. See [TileTransport](PadicLittlewood/TileTransport.lean) and [Tower.window_chain](PadicLittlewood/TowerUniform.lean).

The unresolved arithmetic issue is to force a sufficiently cheap pair or some other obstruction for an arbitrary input. A bound on how long a depth stays constant alone gives no upper bound on the jumps.

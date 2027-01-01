# Nested returns in the power-free case

**Research draft.** The arguments below are proposed deductions, without a claim of priority or independent review. They apply to the *limit words* of a continued fraction. They do not settle every word of zero entropy and bounded powers.

Write $c(y)=\liminf_{q\to\infty}q\|qy\|$ and $C_p(x)=\inf_{k\ge0}c(p^kx)$. If $C_p(x)=0$, then $\sup_k B(p^kx)=\infty$ and $L_p(x)=0$. Here $B$ is the limsup of the continued-fraction digits and $L_p(x)=\liminf_q q|q|_p\|qx\|$. Indeed $L_p(x)\le c(p^kx)$ for every fixed $k$ by taking denominators $p^k q$.

The [formal return results](TRACK3.md#what-a-single-exceptional-input-would-force) prove the finite choice estimate by tracking ordered tuples, with an explicit legality hypothesis. They also construct an extendible cut from an arbitrary positive tail constant. Applying the estimate to a specific hierarchy still requires the corresponding legal suffixes and depth bounds.

## A concrete consequence

The [general tower criterion](TOWER-RATE.md) also allows more than two tile types, variable labels modulo $p^2$ and tests on formal products.

For a recurrent limit past, [the radius construction](PAST-RATE.md) supplies such towers without assuming linear recurrence. The [two finite lists test](RETURN-ALGEBRA.md#5-a-finite-obstruction-at-two-suffixes) uses three scalar-quotient coordinates and applies to arbitrarily long return words.

Let $V_0,U_0$ be two nonempty words of positive continued-fraction digits with $V_0U_0\ne U_0V_0$. For example one can take the single digits 1 and 2. Form
$$
V_{i+1}=V_i^{m_i-1}U_i,\qquad U_{i+1}=V_i^{m_i+d_i-1}U_i. \tag{1}
$$
Suppose the $m_i$ are even and at least 2 and the $d_i$ belong to $\{2,4,\ldots,2^D\}$ and are powers of 2, for some fixed $D$. The $m_i$ need not be bounded or periodic.

**Claim.** If the continued fraction of $x$ contains $V_i$ for unbounded $i$, then $C_p(x)=0$ for **every** prime $p$. Equivalently, for each prime, a tail counterexample must miss some level of this construction. Even a nonrecurrent input $x$ is covered. For the stationary example
$$
0\longmapsto 01,\qquad 1\longmapsto 0001 \tag{2}
$$
with the two symbols replaced by $V_0,U_0$, it is enough that the digits of $x$ and the resulting infinite word share factors of unbounded length. A proof and a larger class follow below.

The distinction between a tail and a limit word is important. If the expansion of $x$ itself has a recurrent tail, [BBEK, Theorems 2.3 and 3.3](https://arxiv.org/pdf/1405.5545#page=7) already apply. Recurrent words extracted as limits carry an extra $p$-adic row, as in [Badziahin, §2](https://arxiv.org/pdf/1406.3594#page=4). The argument below keeps that row. It uses no occurrence of arbitrarily large powers.

## 1. A test for a hierarchy of blocks

At level $i$ let there be finitely many nonempty digit words called tiles. Each level-$(i+1)$ tile is given as a concatenation of level-$i$ tiles, with the decomposition part of the data. Assume the following.

* The shortest tile length tends to infinity. Every level has two noncommuting tiles.
* There is a fixed $b$ such that all level-$(i+b)$ tiles end in the **same list** of level-$i$ tiles containing every type, each at least once in a position other than the first. Increasing $b$ or discarding initial levels is allowed.
* The original expansion contains tiles of arbitrarily high levels.

Suppose $C=C_p(x)>0$. The alphabet of $x$ is bounded. Use the projective class of $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ and multiply in reading order, acting on rows on the right. Denote the matrix product of a word $W$ by $P(W)$. In $G=\mathrm{PGL}_2(\mathbb Z_p)$ form the descending compact subgroups
$$
G_i=\overline{\langle P(W): W\text{ is a level-}i\text{ tile}\rangle},
\qquad G_*=\bigcap_i G_i.
$$
For each fixed residue depth, their images eventually equal the image of $G_*$, by finiteness and nested compactness.

There is a finite, nonempty set $S$ of projective rows permuted transitively by $G_*$. For the **same** $S$ at every level define
$$
k_i=\max\{k\ge 0:\ G_i\text{ preserves }S\bmod p^k\text{ as a set}\}, \tag{3}
$$
where depth zero is trivial. The $k_i$ are finite, nondecreasing and tend to infinity. The restriction we will prove is
$$
\boxed{\displaystyle
\lim_{J\to\infty}\ \sup_{h\ge0}
\frac{\#\big(\{k_i:i\ge0\}\cap[h,h+J)\big)}{J}=0.} \tag{4}
$$
Here we count **distinct** depths. In particular $k_{i+1}-k_i$ must be unbounded. The uniformity in $h$ also excludes arbitrarily long stretches of distinct depths with bounded gaps, however late they start.

In fact, for this hierarchy the times spent at one depth are uniformly bounded, even for a changing substitution. Consequently
$$
\lim_{L\to\infty}\inf_i\frac{k_{i+L}-k_i}{L}=+\infty. \tag{4a}
$$
For a related approach to forward words see the parallel [legal-prefix argument](lifting/substitutions/RETURNS.md), which uses a different rule for choosing cuts, and [its rescaling argument](lifting/substitutions/ZOOM.md). Below the common suffix is used directly, including for finite strings of levels.

### The boundary and its possible rows

Cut the expansion immediately after an occurrence of a tile whose level tends to infinity. Pass to a simultaneous limit of the digits on both sides, the denominator row and the specified tilings to the left. This last step uses only finite alphabets at each fixed level, followed by a diagonal subsequence. The limiting left-infinite word ends at a boundary of every level. At every fixed distance to the left, all these rows are ordinary simultaneous cut limits, by taking the distance fixed first. They belong to the compact set $K$ of limiting rows and satisfy [(1) of the dimension note](TRACK3.md#checking-the-chart-at-the-continued-fraction-cut). Write $q$ for the row at the terminal cut.

Here is the reason a *group* can be used despite the restriction to actual factors. Fix a depth $a\ge1$. Let $F_i$ be the set of products modulo $p^a$ of all finite suffixes starting at level-$i$ boundaries and ending at the terminal cut, including the empty suffix. They decrease and stabilize to a finite set $F$.

* $F$ is a group. To multiply $f,g\in F$, choose a suffix realizing $f$ at a stabilized level $i$. Its entire level-$i$ list is the end of every sufficiently high tile, since a common suffix can be taken to contain an arbitrarily long terminal tile of an intermediate level. Choose a suffix for $g$ starting at such a high boundary. There is a tile just to the left of that boundary. Append the $g$ suffix to the copy of the $f$ suffix there. Thus $fg\in F$. A finite submonoid of a group is a group.
* For every sufficiently large $i$, every level-$i$ tile occurs in the limiting past. The products of the suffixes at its two endpoints belong to $F$, so its matrix belongs to $F$. Conversely $F_i$ is contained in the reduction of $G_i$. Thus $F$ is the reduction of $G_*$.

It follows that $S=qG_*$ consists of possible rows for the very same limiting past. Indeed, to get $qg$ use suffix products tending to $g^{-1}$ at boundaries of levels tending to infinity. Their starting rows tend to $qg$ and their preceding digit strings agree with the original past on intervals tending to infinity. In particular, for **every** finite suffix $W$ of this past,
$$
S P(W)^{-1}\subset K. \tag{5}
$$
This inclusion does not assert that arbitrary products from $G_i$ are legal paths.

The orbit $S$ is finite. For a representative $T\equiv I\bmod p^2$, if $sT\ne s$ and $l=v_p\det(s,sT)$ for a primitive row $s$, then
$$
v_p\det(s,sT^j)=l+v_p(j)\qquad(j\ge1). \tag{6}
$$
Indeed put $E=T-I$. The coefficient of $E$ in $E^r$ after Cayley–Hamilton reduction is divisible by $p^{2(r-1)}$ for $r\ge1$. In the binomial expansion the linear term has coefficient $j$ and all higher terms have larger valuation since $v_p\binom{j}{r}\ge v_p(j)-v_p(r)$. The first $p^a$ iterates therefore fill the depth-$(l+a)$ subballs of the depth-$l$ ball. A moving element of the projective kernel modulo $p^2$ in $G_*$ would put an entire ball in $K$ by closedness, contradicting the absence of rational rows from (1) of [TRACK3](TRACK3.md). Thus this finite-index kernel fixes every point of $S$. This argument is related to [Peronvuo, Lemma 3 and Corollary 4](https://hexagonmath.org/pdf/2612.10101v1#page=2).

The eventual image property gives $k_i\to\infty$. No $G_i$ preserves $S$ exactly. Otherwise powers of its two noncommuting tile matrices would fix the same row. A positive word matrix has two real quadratic eigenlines with eigenvalues of different absolute values, so taking a power cannot add an eigenline. The rational fixed polynomials share their $p$-adic root and hence both conjugates. For rows, transposition gives the periodic continued fraction of the reversed word at the positive fixed point. Equality forces the two reversed words to be powers of one word, a contradiction. See also [Badziahin, Lemma 7](https://arxiv.org/pdf/1406.3594#page=18). This proves finiteness in (3).

### Independent choices of suffixes

At level $i$ take the common terminal list from the second assumption. A tile fails to preserve $S$ modulo $p^{k_i+1}$. Choose an occurrence with a predecessor. The suffixes beginning just before and just after that tile cannot both preserve $S$ at that depth. Choose one that fails, denoted $W_i$. It has a preceding level-$i$ tile and is an ending of **every** level-$(i+b)$ tile. Its inverse matrix $D_i$ preserves $S$ modulo $p^{k_i}$ and fails at the next depth.

Choose levels $i_1<\cdots<i_N$ separated by at least $b$, with strictly increasing $k_{i_j}$. All $2^N$ concatenations
$$
W_{i_1}^{e_1}\cdots W_{i_N}^{e_N},\qquad e_j\in\{0,1\},
$$
are suffixes of the limiting past. Construct them from right to left. At each choice there is a preceding tile of a sufficiently high level. Taking the empty suffix still leaves a boundary of that level. Taking the nonempty one leaves a preceding tile of the chosen level. This proves the assertion without any free-concatenation assumption on the language.

Let $t=|S|$ and choose $a_0\ge1$ separating its points modulo $p^{a_0}$. Use only depths in $[h,h+J)$ with $h\ge a_0$. Take $s$ uniform on $S$ and the bits independent and fair. By (5)
$$
Y=sD_{i_N}^{e_N}\cdots D_{i_1}^{e_1}\bmod p^{h+J}
$$
is a residue of $K$ in one of the $t$ depth-$h$ balls about $S$. The number of possible outputs is at least $2^{N/t}$. To see this, reveal the bits in order $1,\ldots,N$. Given earlier bits, undo their matrices and reduce $Y$ modulo $p^{k_{i_j}+1}$. All later matrices permute the reduced $S$, so for the two values of $e_j$ the observed row is uniform on $S$ or on $SD_{i_j}$ at this precision. These two sets have $t$ elements each and differ. With probability at least $1/t$ the observation determines the bit. Hence the conditional entropy of the bit given $Y$ and earlier bits is at most $1-1/t$ in bits. The entropy chain rule gives $H(Y)\ge I(Y;e_1,\ldots,e_N)\ge N/t$, proving the count. For $t=1$ this is just the first differing bit argument.

From any set of distinct depths in the interval take one index for each and then every $b$-th index in order. This retains at least a $1/b$ fraction. The local bound [(2) of TRACK3](TRACK3.md#a-stronger-local-bound-for-limiting-rows) gives at most $t\exp(o(J))$ possible outputs, uniformly in $h$. Comparing proves (4), also for $h<a_0$ by dropping finitely many depths. For the conclusion about unbounded gaps alone, the global upper box dimension bound would suffice.

### A quantitative strengthening

The [relative rate](TRACK3-RATE.md#5-consequences-for-aperiodic-inputs) improves the count of distinct depths in (4) to $O(J^{1-\sigma})$ for some $0<\sigma<1$, uniformly over the starting depth. Instead of the random component above one may carry all $t$ components at once. For each inverse product permute the input components to compensate its action modulo its last preserved depth. Then every bit string stays over the original tuple at that depth or below. Two strings differing for the first time at one step are distinguished on at least one component at the following digit after the common earlier actions are undone. The Lean proof is in [ReturnDepths](PadicLittlewood/ReturnDepths.lean) and [ReturnRate](PadicLittlewood/ReturnRate.lean).

With the finite plateau bound below this gives $k_{i+L}-k_i+1\gg L^{1/(1-\sigma)}$. In particular an upper bound $O(L\log(L+1))$ on arbitrarily long spans would already give a contradiction. See [the two-component valuation test](PadicLittlewood/CountWindows.lean) and [the proposed structural application](coordination/C/SLOPE-AUDIT.md#10-quantitative-depths-exclude-infinite-limits). The application requires bounded numbers of elementary operations per level.

### A finite bound on time spent at one depth

The following argument also works for a **finite** chain of levels in a left-infinite past. All levels end at the same cut with row $q$. At every boundary suppose the actual row $s$ satisfies
$$
\|z\|_\infty^2|sz|_p\ge c \quad (0\ne z\in\mathbb Z^2).
$$
In our setting take $c=C/2$ by (1) of [TRACK3](TRACK3.md). Write $r=\lfloor\log_p(1/c)\rfloor$, $a=2r+1$, $M=|\mathrm{PGL}_2(\mathbb Z/p^2\mathbb Z)|=p^4(p^2-1)$, and $B=M p^a$. These deliberately loose constants suffice.

**There is a missing class at relative depth $a$ in every depth-$l$ ball about an allowed row.** Pigeonhole the integer square $[0,\lfloor p^{(l+r)/2}\rfloor]^2$ modulo the linear form $s$ at depth $l+r$. The difference gives $z=p^t z_0\ne0$, $z_0$ primitive at $p$, with $\|z\|_\infty^2\le p^{l+r}$ and $|sz|_p\le p^{-l-r}$. Hence $c\le\|z_0\|_\infty^2|sz_0|_p\le p^{-t}$ and $t\le r$. The rational row orthogonal to $z_0$ is in the ball of depth $l$. Every row in its class at depth $l+a$ has product at most $p^{r-a}<c$ using $z_0$. This is the uniform hole argument of [Peronvuo, Lemma 2](https://hexagonmath.org/pdf/2612.10101v1#page=2) with explicit constants.

Write $N_2$ for the projective kernel modulo $p^2$. Define
$$
\kappa_i=\min_{T\in G_i\cap N_2}v_p\det(q,qT).
$$
Use primitive row and invertible integral matrix representatives. These integers are nondecreasing and finite. Otherwise powers of two noncommuting generators would fix $q$. They can be used without any limiting group.

**At most $B$ consecutive levels have the same $\kappa_i$ when $b=1$**, and $bB$ is a bound for general $b$. Suppose the common value is $l$. Work at depth $l+a$. The $G_i$-orbit of $q$ at depth $l$ has at most $M$ elements, since $G_i\cap N_2$ fixes $q$ there. Thus at depth $l+a$ there are at most $B$ elements. On the other hand this orbit contains every subball of the depth-$l$ ball of $q$, by (6) applied to a minimizer. In particular it contains a forbidden class.

Let $A_i$ be the set of residues at depth $l+a$ of **actual rows** at level-$i$ boundaries in the past, including the terminal cut. These nonempty sets are nested, and lie in the $G_i$-orbit just bounded, by transport back from $q$. If $A_i=A_{i+b}$, then each suffix product of the common terminal list, acting inversely, sends $A_{i+b}$ into $A_i$, since that list precedes every level-$(i+b)$ boundary. It is a bijection on the equal finite sets. Quotients of these suffix products supply every tile matrix. Thus $G_i$ preserves $A_i$, impossible because its orbit of $q$ contains a forbidden class. The strict decrease every $b$ levels proves the bound. This reasoning never assumes that all products of a group occur in a word.

In the infinite hierarchy $\kappa_i=k_i$ eventually. Indeed take $a_0\ge2$ separating $S$ and $i$ so large that the image of $G_i$ at this depth equals that of $G_*$. Each $T\in G_i\cap N_2$ agrees at this depth with a member of $G_*\cap N_2$ which fixes $S$ pointwise. Therefore $T$ fixes the individual points modulo $p^{k_i}$ and $\kappa_i\ge k_i$. For the reverse inequality choose $g\in G_i$ moving some $s\in S$ outside the prescribed set at depth $k_i+1$. Choose $h\in G_*$ agreeing with $g$ at depth $a_0$. Then $gh^{-1}\in G_i\cap N_2$ moves $s$ at exactly depth $k_i$. Conjugate by an element of $G_*$ carrying $q$ to $s$. This proves equality. Now any $L+1$ successive levels visit at least $(L+1)/(bB)$ distinct depths once $i$ is sufficiently large. Combining with (4) gives (4a), since a finite initial segment does not affect the limit.

## 2. A test involving only two-by-two integer counts

Consider two tile types at each level. Allow each transition to be a composition of a bounded number of the following operations on the ordered pair:

1. interchange the two words, or multiply either one on the left or right by the other;
2. replace one word by its $d$-th power with $d$ from a fixed finite set of positive integers.

Use the same mixing and common-suffix assumption as in §1. Let $M_i$ have as rows the counts of the old types in each new type. Thus counts of an additive quantity on the two words are updated by left multiplication of a column by $M_i$. Let $\mathcal L$ be the primes dividing any allowed exponent $d$ used infinitely often.

**Sufficient condition for exclusion.** For each $\ell\in\mathcal L$ and every starting index $j$, suppose there is a $k>j$ with
$$
M_{k-1}M_{k-2}\cdots M_j=0\bmod\ell. \tag{7}
$$
Then $C_p(x)=0$ for every prime $p$. At a specified $p$ it suffices to check (7) for the $\ell$ that divide $p(p^2-1)$, and one can omit $\ell=p$ when $p\ge5$.

**Proof.** Insert the intermediate pairs in the nested chain of compact groups. The intersection is unchanged. Swaps and multiplications preserve the generated group exactly, since inverses are allowed in a subgroup. By (4) some individual power steps have unbounded depth increases. Pass to a subsequence on which a fixed power $d>1$ changes the generators $(A_j,B_j)$ to $(A_j^d,B_j)$ and $A_j\to A$, $B_j\to B$. Then
$$
G_*=\overline{\langle A,B\rangle}=\overline{\langle A^d,B\rangle}. \tag{8}
$$
Indeed at every fixed depth both pairs eventually generate exactly the stabilized image and agree with their limits there. Write $l_j$ for the old depth, $L_j$ for the new one, with $L_j-l_j\to\infty$.

We claim that $A$ is nonidentity and $A^d$ is the identity in the projective group. Here are the details needed for possible permutations of $S$. For all sufficiently large $j$, the permutation induced by $A_j$ at depth $l_j$ is that of $A$ on $S$, and likewise for $A_j^d$ at depth $L_j$ with $A^d$. This uses separation at the fixed depth $a_0$.

* If $A$ fixes every point of $S$, use converging matrix representatives. Write $T^d=c_d(T)T+b_d(T)I$ by Cayley–Hamilton. If $A^d$ is nonscalar, $c_d(A)\ne0$. If $A$ is scalar, $c_d(A)=d\lambda^{d-1}\ne0$ for $A=\lambda I$. In either case $v_p(c_d(A_j))$ stays bounded. The determinant of $s,sA_j^d$ equals $c_d(A_j)$ times that of $s,sA_j$. Thus $A_j$ fixes $S$ to depth at least $L_j-O(1)$, a contradiction since $B_j$ already preserves it there.
* If $A$ acts nontrivially on two points and $|S|=2$, it interchanges them and is a projective involution. If $d$ is odd, $A_j^2$ fixes both points to depth $l_j$ and converges projectively to the identity. Apply the preceding determinant argument to $A_j^2$ using $(A_j^2)^d$. Then $A_j^2$ fixes them to depth $L_j-O(1)$. Bézout applied to $2,d$ gives the same preservation depth for $A_j$. So $d$ is even.
* If $|S|\ge3$ and $A$ induces a nontrivial permutation, $A$ has finite projective order since a power fixes three points. Assume $A^d$ nonscalar. Agreement of $A_j^d$ and $A^d$ on three fixed distinct lines modulo $p^{L_j}$ gives agreement in the projective group modulo $p^{L_j-O(1)}$. Indeed in the fixed basis sending the lines to $0,1,\infty$ a matrix fixing them to that precision is scalar to that precision, up to a bounded loss for the basis change. The power map has invertible differential at $A$ over $\mathbb Q_p$. In translated tangent coordinates the differential is a sum of the first $d$ powers starting with the identity of the adjoint action (or its inverse). Over a splitting field its eigenvalues are $d,\sum_{i<d}\lambda^i,\sum_{i<d}\lambda^{-i}$ where $\lambda$ is the eigenvalue ratio of $A$. All are nonzero since $\lambda^d\ne1$. In a local matrix chart the linear term is bounded below by a fixed positive constant times the input distance, and the quadratic remainder is smaller near $A$. Hence $A_j$ agrees with $A$ to depth $L_j-O(1)$, again impossible.

The claim follows. By (8), $G_*$ is topologically generated by $B$ alone and contains a nontrivial element of finite order dividing $d$. Choose a prime $\ell$ dividing the order. Some finite reduction separates that element from all its distinct powers. This reduction of $G_*$ is cyclic of order divisible by $\ell$ and has a quotient $\mathbb Z/\ell\mathbb Z$. All sufficiently late pairs of tiles generate the same finite group at that fixed depth, so their images in the quotient are columns $v_i\ne0$ with $v_{i+1}=M_i v_i$. This contradicts (7).

For the prime-specific refinement, $|\mathrm{PGL}_2(\mathbb F_p)|=p(p^2-1)$ and further reduction kernels are $p$-groups. A projective element of order $p$ would have eigenvalue ratio a primitive $p$-th root of unity in an extension of $\mathbb Q_p$ of degree at most 2. For $p\ge5$ this contradicts the degree $p-1$ by Eisenstein on the shifted cyclotomic polynomial. $\square$

### Application to (1)

The transition factors into replacing $U$ by $V^{m_i-1}U$, powering the old $V$ by $d_i$, then multiplying and swapping. When $m_i$ is unbounded, the first replacement can be done in one step for this proof, since *any* number of elementary multiplications leaves the group unchanged. The number of power steps stays one per level. The common suffix is available after three levels since both images contain both types and end in the same type. Noncommutation persists since if $V^{d_i}$ commuted with $V^{m_i-1}U$, then $V$ and $U$ would commute by the common primitive root property. The lengths grow at least geometrically for $m_i\ge2$.

The matrices are
$$
M_i=\begin{pmatrix}m_i-1&1\\m_i+d_i-1&1\end{pmatrix}.
$$
If $d_i$ is always even and $m_i$ even, the reductions modulo 2 are all the all-ones matrix, whose square vanishes. More generally, when some $d_i=1$ one must check (7) for 2 if even $d_i$ occur infinitely often. Two consecutive even $d_i$ occurring arbitrarily late suffice.

For (2) the single matrix has square zero modulo 2. Its fixed point beginning at 0 exists by prefix nesting. Every fixed block of the coded word belongs to some $V_i$ and thus occurs with bounded gaps because both tiles at the next level contain $V_i$. Consequently an arbitrarily long shared factor suffices. This proof makes no assertion of a computable first missing level.

### Why this example is in the requested class

Already with distinct single digits, (2) gives an aperiodic zero-entropy word with a uniform bound on powers. Its incidence matrix has dominant eigenvalue $1+\sqrt3$ and the other eigenvalue $1-\sqrt3$. The limiting ratio of the numbers of zeros to ones in the nested prefixes is $\sqrt3$ by diagonalizing the two-by-two matrix, ruling out eventual periodicity. Each level has a unique concrete concatenation in the fixed point from the substitution. For a word of length $n$ use the first level at which both tiles have length at least $n$. The longer one has length $O(n)$ since the length ratio is at most 3 and each step uses at most four tiles. The word lies in two adjacent tiles. The only pairs of tile types are $00,01,10$, and all three occur in the third substitute of each symbol. Hence for an absolute constant $K$ every interval of $Kn$ digits contains every length-$n$ factor. This gives at most $Kn$ factors. If a block $W^K$ occurred, there would be at most $|W|$ factors of length $|W|$ in the whole word, contradicting aperiodicity by Morse–Hedlund. Increase $K$ to an integer if necessary.

Even the nonstationary construction with bounded $m_i,d_i$ as above, on distinct single digits, has the same linear recurrence bound with a parameter-dependent $K$. In the type sequence at each level the runs of zeros between ones have exactly two possible lengths, $m_i-1$ and $m_i+d_i-1$. Both occur. If the sequence were eventually periodic, the sequence of these run lengths would be eventually periodic with a strictly shorter period, since every period contains a zero. This gives an impossible descent through the successive level sequences. The pair argument for linear recurrence is uniform, since each image contains $01$, the longer one contains $00$, and each junction contains $10$.

# How sparse can an integer multiplier be?

**Stronger bounds.** The [projective count modulo 11](ProjectiveMasks.md) gives $\log d=O(S w^{1.446005})$ in §3 and covers up to 674 signed terms in the divergence test. Its elementary predecessor, including the three remaining levels in (5), is retained below.

This is a research draft for the original $0,2,3$ real lift at 5. Use $a,x,X_s$ from [the witness calculation](WITNESS5.md). Sections 1 and 2 are elementary. Section 3 combines them with the field lemma to exclude zero for every bounded signed weight. Section 4 gives the stronger divergence for at most 95 signed terms and uses the finite rational rank certificate in [the scaling note](SCALES5.md#4-a-more-flexible-obstruction-for-multipliers-built-out-of-separated-blocks).

The [13-state count](SparseMasks.md) sharpens §3 and raises the cutoff in §4 to **143 signed terms**. The [17-state refinement](VectorMasks.md) gives $\log d=O(T_*r^\alpha)$ with $\alpha=1.5204054\ldots$ and covers **213 signed terms** with the same rank certificate. These refinements use the same local rule and separate exact finite checks.

The [integer checks](sparse5.py) verify the signed Fourier identity in cyclotomic rings, enumerate the three- and four-level support masks, check the scale count in §3 and test actual signed carry windows. See the [run log](sparse5.txt).

The [Lean kernel proof](SparseGrowth.lean) starts from the signed-shift relation (3) and addition under projection. It proves the local support rule, the three- and four-level growth inequalities, the bound of six at a first activation and the full exclusion at $B=2^{9+k}16^h$ for every $k,h\ge0$. It uses pairs of rational entries, so an array given only through modulus $B$ extends by assigning half of each entry to each child thereafter. Every new difference is then zero. [Axiom output](lean-growth.log) is recorded separately. The Fourier identity and the Diophantine estimates below are mathematical proofs.

## 1. Freely placed ordinary digits

For the notation throughout this note, write $d=\sum_{i=1}^r c_i5^{e_i}>0$ using nonzero integer coefficients and nonnegative integer exponents. Set
$$
 M=\sum_i |c_i|,\qquad t_i=\lceil\log_5|c_i|\rceil,\qquad T_*=\sum_i(1+t_i)\le M .
$$
For (1) take the **ordinary digits**, so $1\le c_i\le4$ and the $r$ positions are distinct. Let $N$ be the least power of two at least $T_*$, and $B$ the least power of two strictly larger than $11r/2$. Then
$$
 \boxed{\quad \inf_{s\ge0}\|dX_s\|\ \ge\ 5^{-(4B+1)N}>5^{-180r^2}.\quad}
\tag{1}
$$
In fact the first inequality holds for any positive integer coefficients at $r$ distinct nonnegative exponents with the displayed choice of $N$. The second uses the ordinary digit bound. In particular any sequence of growing multipliers with bounded products $d\|dX_s\|$ needs at least order $\sqrt{\log d}$ nonzero ordinary digits. Even permitting arbitrary spacings, no fixed list of positive digits can work. The constants in this proof are loose.

### The integer carries force an exact weighted period

Write $d=\sum_{i=1}^r c_i5^{e_i}$, with integral coefficients of **either sign** for now, and let $M=\sum |c_i|$. Suppose $\|dX_s\|\le5^{-L}$ with $L\ge(4B+1)N$, $N\ge T_*$ dyadic and $B\ge8$ dyadic. We use the ordinary integer carry identity with these coefficients. In particular, for a nearest center $c$,
$$
 C_j=\sum_i c_i X_{s+e_i+j}-5^j(dX_s-c)\in\mathbb Z .
$$
For $j_0\in[0,N-1]$ write $s+e_i+j_0=Nv_i+b_i$ with $0\le b_i<N$, and set $w_i=c_i5^{b_i}$. Choose $j_0$ so that
$$
 W_*=\sum_i |w_i|\le (5^N-1)/4.
$$
For each $i$ discard cuts with $b_i\ge N-t_i$. At most $\sum_i t_i$ cuts are discarded, so at least $r$ remain. The sum of $|w_i|$ for a given $i$ over the remaining cuts is at most $|c_i|(5^{N-t_i}-1)/4\le(5^N-1)/4$. Averaging gives the asserted choice. Set $R=4B$, $Z=5^N$, and define
$$
 F(t)=\sum_i w_i a(v_i+t),\qquad t\ge1.
$$
Then $F(1),\ldots,F(R)$ is **exactly 4-periodic over the integers**.

Indeed compare $C_j$ and $C_{j+4N}$ for $j=j_0+kN$ and $0\le k\le R-4$. Off the $N$-grid all digit differences vanish. The difference of the two sums of shifted tails is
$$
 \sum_{t\ge1} [F(k+t)-F(k+t+4)] Z^{-t},
$$
of magnitude at most $3W_* /(Z-1)\le3/4$. The correction from $dX_s-c$ has magnitude at most $5^{j+4N-L}\le1/5$. Integrality forces $C_j-C_{j+4N}=0$. Subtracting the next such equality from $Z$ times this one cancels the correction and leaves $F(k+1)=F(k+5)$ for $0\le k<R-4$.

### A finite Fourier calculation with the four boundary letters retained

For each $i$ define
$$
 z_i=\sum_{\substack{1\le j\le R\\B\mid v_i+j}} a((v_i+j)/B)-5 .
$$
There are four consecutive letters here. Of the two odd arguments one contributes 2 or 3 and the other 0, so $|z_i|\le4$. For every $b\mid B$ put two measures on $\mathbb Z/b\mathbb Z$,
$$
 \mu_b(u)=\sum_{v_i\equiv u\bmod b} w_i,\qquad
 \nu_b(u)=\sum_{v_i\equiv u\bmod b} w_i z_i .
$$
They project by summation at smaller moduli. Use $\widehat\mu_b(h)=\sum_u\mu_b(u)e^{-2\pi ihu/b}$, and similarly for $\nu$. For $8\le b\mid B$, $h$ odd, $\zeta=e^{2\pi i/8}$, exact periodicity gives
$$
 0=\frac Rb\gamma_h\widehat\mu_b(h)+\widehat\nu_b(h),
 \qquad \gamma_h=-\zeta^h+\tfrac52\zeta^{2h}.
\tag{2}
$$
To check it, multiply the $R$ entries of $F$ by $e^{2\pi iht/b}$ and sum. For each shift $v_i$ factor out $e^{-2\pi ihv_i/b}$. A layer of arguments with exact 2-part $D<B$ has letters 2 and 3 at residues $D,5D\bmod 8D$. All these periods divide $R$. Layers $D<b/8$ sum to zero. At $D=b/8,b/4,b/2$ the contributions in units of $R/b$ are $-\zeta^h,(5/2)\zeta^{2h},-5/4$. The remaining layers have phase 1. Giving each argument divisible by $b$ the average $5/4$ cancels the last term exactly. The discrepancy from this average comes solely from the four multiples of $B$, and is precisely $z_i$. This proves (2) without discarding an end effect.

For positive weights, $|\nu_B(u)|\le4\mu_B(u)$. All frequencies on $\mathbb Z/B\mathbb Z$ except the four of order dividing 4 obey (2) at their reduced conductor $b$. Since
$$
 |\gamma_h|^2\ge29/4-5/\sqrt2>11/3,\qquad R/b\ge4,
$$
Parseval bounds their total squared Fourier mass for $\mu_B$ by $3/11$ times the total over **all** frequencies. The four others contribute at most $4W_*^2$. Therefore
$$
 \frac8{11} B\sum_u\mu_B(u)^2\le4W_*^2 .
$$
Cauchy gives $W_*^2\le r\sum_u\mu_B(u)^2$, forcing $B\le11r/2$. Taking $B$ as in (1) proves that claim since $N<2T_*\le4r$ and $B\le11r$.

## 2. Signed sparsity forces a divisor

Here the unweighted error alone cannot obey (1). At $s=2m$ for dyadic $m$ the two-term multiplier $5^{4m}-1$ has error $<2\cdot5^{-3m}$ by [the block identity](WITNESS5.md#4-the-256-digit-rational-block).

The replacement uses **both** projected measures in (2). Say a residue is active if the pair $(\mu,\nu)$ at it is nonzero. Each active residue has an active child on doubling the modulus. An inactive residue may have two active children cancelling one another.

**Local rule.** Within a class modulo $b/8$ look at its eight residues modulo $b$ in cyclic order. Write $x_j=\mu_j-\mu_{j+4}$ and $y_j=\nu_j-\nu_{j+4}$ for $0\le j<4$ inside this list. Then
$$
 y=(R/b)(S-\tfrac52 S^2)x,
\tag{3}
$$
where $S$ moves one position backwards and changes sign on crossing the end. Indeed (2) holds at every odd frequency modulo $b$. These are exactly the frequencies detecting the difference between antipodal entries. Multiplying a transform by $\zeta^h$ is translation backwards by $b/8$. This gives (3) separately in each class. Equivalently reduce the generating polynomial of the measures modulo $T^{b/2}+1$.

If either difference vector is nonzero, their union of supports has size at least three. One entry of $x$ produces two other entries of $y$. For two adjacent entries of $x$ there is an outside entry of $y$ from the two-step shift of the earlier entry, with no cancellation. For two opposite entries the one-step shifts both lie outside. This exhausts the cases. In particular, whenever at most two of the four antipodal **pairs** contain active residues, each such pair must have equal entries on its two sides.

**Growth rules.** Every active residue has at least **two** active descendants three levels later, whenever those levels are available. Projection by summation ensures at least one. A single active descendant would occupy just one antipodal pair with unequal entries, which the local rule forbids.

Every active residue has at least **four** active descendants four levels later. To see this, suppose at most three exist. At the third level there can be at most three.
* If there are at most two at the third level, they must be one antipodal pair by the local rule, with equal entries. Both belong to the same first-level child. A new pair descending from an inactive third-level residue would already give at least four. Thus only those two third-level residues can contribute at the fourth level. Applying the local rule inside their common first-level child forces both to split, also giving four.
* If there are three at the third level, each would have just one active child. The fourth-level rule applied inside each first-level child forces all three to lie in the same first-level child, since a group of one or two could not remain unsplit. But these three third-level residues now have the same parity in their list of eight. They occupy at most two antipodal pairs, so must come in equal pairs. This contradicts the odd count.

In addition, if the first modulus with **any** active residue is $b\ge8$, it has at least six. Each active pair has zero sum since its parent was inactive. It therefore has nonzero difference, and at least three pairs are required by (3).

Choose $B$ the largest power of two with $(4B+1)N\le L$. Given an integer $h\ge0$ with $r<6\cdot4^h$, assume $B\ge512\cdot16^h$. Then every class modulo $b_0=B/16^h$ is inactive. Indeed a first activation at $8\le b\le b_0$ would imply at least $6\cdot4^h$ active classes modulo $B$ by the four-level rule. There are at most $r$ since the support comes from the $r$ terms. An activation at $1,2,4$ is excluded by the count in (5) below. In particular $\mu_{b_0}=0$, and
$$
 5^{s+j_0} d=\sum_i w_i Z^{v_i}
 \quad\Longrightarrow\quad
 \boxed{\quad 5^{m}-1\mid d,\qquad m=NB/16^h,\qquad L<8\cdot16^h m+N .\quad}
\tag{4}
$$
Here $5$ is coprime to $Z^{b_0}-1$. This allows arbitrary spacings and signed coefficients. It is a divisibility condition on the multiplier itself, uniform in the shift. For example $h=2$ applies to every $r\le95$, and $B\ge 2^{17}$ suffices in that range.

For the small moduli, any activation at $1,2,4$ gives at least one active residue modulo 4. Put $B_*=512\cdot16^h$. The scale count is
$$
 \frac{B_*}{4}=16^{h+1}\cdot8,\qquad
 \#\{\text{active residues modulo }B_*\}\ \ge\ 4^{h+1}\cdot2
 =8\cdot4^h>r.
\tag{5}
$$
Indeed there are $h+1$ complete groups of four levels followed by **three** more levels. Apply the four-level rule for each complete group and the three-level rule for the last three levels. Distinct residues have disjoint descendants. This is impossible since $B_*\mid B$ and the support at every modulus is bounded by $r$.

## 3. A uniform obstruction for any number of signed terms

Here is the central consequence for zero liminf. There is **no finite rank computation** in this part. Allow arbitrary nonzero integer coefficients $c_i$, assume $5\nmid d$, and put
$$
 h=\min\{j\ge0:r<6\cdot4^j\},\qquad
 B=512\cdot16^h,\qquad N=\text{least dyadic integer at least }T_*.
$$
Then for every shift,
$$
 \boxed{\quad d\|dX_s\|<\tfrac12\quad\Longrightarrow\quad
 \log_5 d<(4B+1)N .\quad}
\tag{6}
$$
Consequently, with balanced base-5 digits in $[-2,2]$, any growing sequence of prime-to-5 multipliers giving scores below $1/2$ needs $\gg(\log d)^{1/3}$ nonzero digits. In fact (6) requires $\log d=O(r^2T_*)$. A bounded number of signed blocks whose total length is $o(\log d)$ cannot work, even if every spacing and all digits inside each block can change. The prime-to-5 restriction is natural because the 5-part of a denominator belongs to the shift.

If $\log_5d\ge(4B+1)N$ and the product is below $1/2$, we may take $L=(4B+1)N$ in (4). At $B=512\cdot16^h$ the three leftover levels in (5) supply the factor of two needed to exclude activation at a modulus $\le4$. Thus
$$
 5^{4n}-1\mid d,\qquad n=128N .
$$
The following lemma proves the contradiction. It is useful separately, with no bound on $\log d$.

### Why a large period divisor blocks the backward gain

**Lemma.** Let $n$ be dyadic, $n\ge128T_*$. If $5^{4n}-1\mid d$ and $5\nmid d$, then $d\|dX_s\|\ge1/2$ for all $s\ge0$.

Put $Z=5^n$. We may choose an integer $c$ in **either** of
$$
 0\le c<n/16,\qquad n/8\le c<n/4
$$
such that $5^c d=P(Z)$, where $P$ is an integer polynomial with $\ell^1$-norm of the coefficients at most $Z/32$. Indeed group each $c_i5^{e_i+c}$ into coefficient $c_i5^{(e_i+c)\bmod n}$ at index $\lfloor(e_i+c)/n\rfloor$. In **any interval of $8T_*$ consecutive choices** in $[0,n)$, discard shifts placing a term $i$ in the last $t_i$ positions of a block. At least $8r$ choices remain. As in §1, their total coefficient norm is at most $r(Z-1)/4$, proving the assertion.

Necessarily $T^4-1\mid P$. Reduce $P$ modulo that polynomial. The remainder still has coefficient norm at most $Z/32$, so its value at $Z$ has magnitude $<Z^4-1$ and is divisible by $Z^4-1$. It is zero, and reduction modulo $Z$ successively gives zero coefficients. Write $l=\deg P$, so $l\ge4$. Leading-term dominance gives
$$
 d\ge(31/32)Z^l5^{-c}.
\tag{7}
$$

For $u\ge0$ use the formal series $F(T)=\sum_{j\ge1}a(j)T^{-j}$. Write
$$
 T^u P(T) F(T)=A(T)+\sum_{j\ge1}E_j T^{-j},\qquad A\in\mathbb Z[T].
$$
There is an integer $I$ with
$$
 P(Z)5^{un}x=I+E,\qquad E=\sum_{j\ge1}E_j Z^{-j}.
$$
Indeed the part of $x$ off multiples of $n$ is $W/(Z^4-1)$ with integral $W$, so $I=A(Z)+Z^u W P(Z)/(Z^4-1)$. Each $|E_j|\le3Z/32$. Hence $|E|<1/8$ and at the first nonzero index $k$,
$$
 |E|\ge(7/8)|E_k| Z^{-k}.
\tag{8}
$$

By the [field lemma](README.md#4-a-word-giving-the-contrast-in-every-odd-characteristic) for the original residues, $k\le l$. More precisely divide $P$ by the largest power $5^t$ dividing all coefficients, and write $Q=P/5^t$. Its reduction is a nonzero multiple of $T^4-1$ in $\mathbb F_5[T]$. The field lemma says that the first negative index for $T^u Q F$ modulo 5 is at most $\deg\bar Q-\operatorname{ord}_T\bar Q$, by transferring any powers of $T$ to the shift. Here the odd part of the word supplies $2T^3/(T^4+1)$ modulo 5, exactly the required coprime numerator.

In the borderline case $k=l$ it follows that $\bar Q$ has full degree, nonzero constant term and nonzero error coefficient at $l$. Therefore $Q(Z)$ is a 5-adic unit and $t=c$, since $5\nmid d$. In particular $I$ is divisible by $5^c$ and $|E_k|\ge5^c$. If $u\ge1$ then **$I/5^c$ is a unit too**. Otherwise the polynomial part of $T^u Q F$ would have zero constant modulo 5, since the off-grid term is divisible by $Z^u$ after normalization. Dividing the series by $T$ would give a first negative index at least $l+1$ at the nonnegative shift $u-1$, contradicting the field lemma. This is exactly the one-step obstruction to backward division.

Write $s=an+v$, $0\le v<n$.

* For $v\le n/8$, use $c$ in the second interval and $u=a$. Then $P(Z)5^{un}x=5^{c-v}d5^sx$. Nearest-integer distances increase by at most the multiplier, so the product is at least $d5^{v-c}|E|$. For $k<l$, (7) and (8) bound this below by $(31/32)(7/8)5^{n+v-2c}>1/2$. For $k=l$ the stronger estimate $d=Q(Z)\ge(31/32)Z^l$ and $|E_k|\ge5^c$ give at least $(31/32)(7/8)5^v>1/2$.
* For $v>n/8$, use $c$ in the first interval and $u=a+1$. The product is at least $d5^{v-n-c}|E|$. For $k<l$ this gives $(31/32)(7/8)5^{v-2c}>1/2$. For $k=l$, the actual number $d5^s x$ is $(I/5^c+E/5^c)/5^{n-v}$. Its numerator is within $1/8$ of an integer prime to 5. Its distance from the nearest integer after division is at least $(7/8)5^{v-n}$, more than sufficient since $d\ge Z^4-1$.

This proves the lemma and (6). The important point is that an equality case of the field bound cannot pay for a long backward shift. Without keeping the preceding numerator the field bound alone would lose that information.

## 4. A power lower bound for up to 95 signed blocks

Let $h=2$ and $J=32\cdot16^h=8192$. This uses the [finite rational rank certificate](SCALES5.md#4-a-more-flexible-obstruction-for-multipliers-built-out-of-separated-blocks) through degree $J$. The argument applies more generally for any $h$ with that certificate through the corresponding $J$. For $r<6\cdot4^h$, $D=\log_5d$ and $D\ge256N(J+1/2)$, we have
$$
 \boxed{\quad
 \inf_{s\ge0}d\|dX_s\|\ \ge\ \tfrac12\,5^{-16T_*}\,d^{1/(2J+1)} .
 \quad}
\tag{9}
$$
This part allows $5\mid d$. In particular for up to 95 signed terms even with varying exponent gaps and $T_*=o(\log d)$ the products **diverge**, at least as $d^{1/16385-o(1)}$. The numerical cutoff for this stronger conclusion is from the rank calculation.

**Proof.** Choose $n$ the least dyadic integer with
$$
 (J+1/2)n\ge D+8T_*+1 .
$$
Thus $n\ge256N$. Put $B=4\cdot16^h n/N$ and $L=(4B+1)N=Jn/2+N$. If $\|dX_s\|>5^{-L}$ then
$$
 D-L>D/(2J+1)-8T_*-1-N\ge D/(2J+1)-16T_*
$$
by minimality of $n$ and $N<2T_*$. This proves (9) in that case. Otherwise (4) gives $5^{4n}-1\mid d$ since $B\ge4\cdot16^{h+2}$, sufficient also for the first activation test.

Use the polynomial construction from §3 with $s=an+v$, $0\le v<n$. For $v\le n/2$ choose $c\in[v,v+8T_*)$ and $u=a$. For $v>n/2$ choose $c\in[0,8T_*)$ and $u=a+1$. In either case
$$
 5^c d\le 5^{D+n/2+8T_*}\le 5^{(J+1)n-1}.
$$
By (7) this forces $l\le J$. As $T^4-1\mid P$, the rank certificate now gives $k\le l-1$ without the borderline case. Apply (7) and (8) with the same shift comparison as before. For $v\le n/2$ the lower bound is $(31/32)(7/8)5^{n+v-2c}$, and for $v>n/2$ it is $(31/32)(7/8)5^{v-2c}$. Both exponents are at least $n/2-16T_*\ge D/(2J+1)-16T_*$. This proves (9).

For example, if $h'd$ has such an expansion with $h'=d^{o(1)}$ a positive integer and $T_*=o(\log d)$, then $d\|dX_s\|\ge(h'd)\|(h'd)X_s\|/(h')^2$ gives the same asymptotic power bound. This also rules out fixed numbers of long repeated digit blocks within the term limit whenever clearing the short period denominators gives the indicated sparse expansion.

The argument separates two failures. Positive digits need many places even for a small unweighted error. Signed digits can give a small error cheaply. The resulting divisor and the preceding numerator then prevent the desired backward gain.

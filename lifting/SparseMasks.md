# A 13-state count for the signed multiplier obstruction

This supplement to [SPARSE5](SPARSE5.md) concerns the same original $0,2,3$ real lift at 5. The local support rule there yields two improvements.

* With the same size hypothesis and rank certificate as [SPARSE5 §4](SPARSE5.md), the exponent $1/16385$ works through **143 signed terms**.
* For $5\nmid d$ and $d\|dX_s\|<1/2$, we get $\log d=O(T_*r^\alpha)$ with $\alpha=1.5964695276\ldots$. For bounded signed digits the required number is therefore $\gg(\log d)^{0.3851383539\ldots}$.

The first assertion uses the rational rank certificate through degree 8192. The second uses the field lemma and no finite rank computation. The counting argument also independently checks the remaining three levels in [SPARSE5 (5)](SPARSE5.md#2-signed-sparsity-forces-a-divisor).

The [17-state refinement](VectorMasks.md) keeps vector equalities up to sign and counts original terms at the endpoint. It extends the first assertion to 213 terms and raises the bounded signed digit exponent to $0.3967615678\ldots$.

## 1. What to count

Write $d=\sum_{i=1}^r c_i5^{e_i}>0$ with nonzero integer $c_i$, nonnegative integer $e_i$, and
$$
 T_*=\sum_i(1+\lceil\log_5|c_i|\rceil),\qquad
 N=\text{least power of two at least }T_* .
$$
For a dyadic $B\ge8$ and $\|dX_s\|\le5^{-(4B+1)N}$, take the fixed weights and the two projected measures $\mu_b,\nu_b$ of [SPARSE5 §§1–2](SPARSE5.md) for dyadic $b\mid B$. Mark a residue active if its pair of integer values is nonzero. At most $r$ residues are active at any one level. Under doubling, each pair of siblings sums to its parent's vector. Thus the only types of a parent with its two children are

| Type | Parent active | Number of active children |
|---|---:|---:|
| A | 0 | 0 |
| B | 0 | 2 |
| C | 1 | 1 |
| D | 1 | 2 |

The local rule looks three levels down from a node. The four grandchildren are parents of the four antipodal pairs in its list of eight descendants. If at most two pairs are occupied, the entries on each occupied pair are equal and nonzero. Their parent is active since the sums are over the integers. Hence either **at least three** of the four types differ from A, or all four are A or D.

Keep just these necessary conditions. The following minima are exact for this relaxed binary problem. They are lower bounds for genuine projected measures. We do not claim that every permitted pattern is realizable.

## 2. A finite recurrence

A state $s=iUV$ records the root's activity bit $i$ and the unordered types $U,V$ of its two children, sorted alphabetically. Its own type $\pi(s)$ has bit $i$ and child count equal to the sum of the bits of $U,V$. Keep only states for which this type exists. There are 13, listed below. Put $F_d(s)$ equal to the minimum number of active leaves at depth $d\ge2$, with the state $s$ at the root. Initially $F_2(iUV)$ is the sum of the two child counts of $U,V$. Then
$$
 F_{d+1}(iUV)=
 \min_{\pi(s)=U,\ \pi(t)=V}
       \big(F_d(s)+F_d(t)\big),
\tag{1}
$$
where the four letters after the bits in $s,t$ must obey the local rule above. Indeed every allowed tree splits this way. Conversely the only additional check when joining two trees is the local rule at their new root. Sibling order does not enter these relaxed conditions.

Let $A_d$ be the minimum $F_d$ over states with root bit one. If the **first** activation of the whole system occurs at modulus $b\ge8$, at least one class modulo $b/8$ has nonempty descendants at modulus $b$. Its first three rows, counting the root, are entirely inactive. Among its four grandchildren at least three must have type B, with the others A. Its two child states are therefore $0BB$ and either $0AB$ or $0BB$. For each nonnegative integer $q$ with $2^q b\le B$, the count at modulus $2^q b$ is at least
$$
 H_q=F_{q+2}(0BB)+\min\{F_{q+2}(0AB),F_{q+2}(0BB)\}.
\tag{2}
$$

| $q$ | $H_q$ | $A_{q+7}$ | $J=32\cdot2^q$ | Largest $r$ in §5 |
|---:|---:|---:|---:|---:|
| 0 | 6 | 10 | 32 | 5 |
| 1 | 8 | 16 | 64 | 7 |
| 2 | 10 | 24 | 128 | 9 |
| 3 | 16 | 36 | 256 | 15 |
| 4 | 26 | 56 | 512 | 25 |
| 5 | 40 | 88 | 1024 | 39 |
| 6 | 60 | 136 | 2048 | 59 |
| 7 | 92 | 208 | 4096 | 91 |
| 8 | 144 | 320 | 8192 | 143 |

For instance $F_{10}(0BB)=88$ and $F_{10}(0AB)=56$. This gives $H_8=144$. See the [full initial table](masks5.txt).

## 3. A uniform growth rate

Let $\lambda>1$ solve $\lambda^4=\lambda^3+2$, equivalently $\lambda^3=2\lambda^2-2\lambda+2$. It lies between $3/2$ and $31/20$. Set
$$
 x=1,\quad y=\lambda,\quad z=\lambda^3/2,\quad w=\lambda^2 .
$$
Use the following weights $v(s)$ in (1). The last column is the minimum sum of the two child weights.

| States | Weight | Minimum sum |
|---|---:|---:|
| $0AA$ | $0$ | $0$ |
| $1AC$ | $x$ | $y$ |
| $0AB,1AD$ | $y$ | $w$ |
| $0CC,0CD,1BC,1CC,1CD$ | $z$ | $x+z$ |
| $0BB,0DD,1BD,1DD$ | $w$ | $2z$ |

For example in the $z$ row the only possible competing minimum besides $x+z$ is $2y$. In the $y$ row it is $y+z$ besides $w$. The comparisons follow from $0<x<y<z<w$, $x+z<2y$, and $w<y+z$. The [checker](masks5.py) verifies all 123 transitions with exact arithmetic. The minimum column equals $\lambda v$ because $\lambda z=x+z$. Since $v\le F_2\le2v$ and (1) preserves order and positive scaling,
$$
 \lambda^{d-2}v\le F_d\le2\lambda^{d-2}v .
$$
In particular $A_{q+7}\ge\lambda^{q+5}$ and
$$
 (\lambda+\lambda^2)\lambda^q\le H_q\le2(\lambda+\lambda^2)\lambda^q<A_{q+7},
\tag{3}
$$
using $\lambda^5-2\lambda-2\lambda^2=4-2\lambda>0$. This rate is for the relaxed model. Actual support may grow faster.

## 4. Divisibility and the unrestricted term count

Take any $q\ge0$ with $r<H_q$ and any dyadic $B\ge512\cdot2^q$. If the small-error hypothesis in §1 holds, all classes at $b_0=B/2^q$ are inactive. Indeed a first activation at $8\le b\le b_0$ gives at least $H_q$ active residues by modulus $2^q b\le B$. Any activation at $1,2,4$ gives an active class modulo 4. Its descendants at $512\cdot2^q$ lie $q+7$ levels below it, giving at least $A_{q+7}$ active residues. Both counts exceed $r$. In particular for $q=4h$ the early case uses $4(h+1)+3$ levels, as required by [the corrected count](SPARSE5.md#2-signed-sparsity-forces-a-divisor).

Now $\mu_{b_0}=0$. The exact grouping identity of [SPARSE5 (4)](SPARSE5.md#2-signed-sparsity-forces-a-divisor) gives
$$
 5^{NB/2^q}-1\mid d .
\tag{4}
$$
For $5\nmid d$ take $B=512\cdot2^q$. If $d\|dX_s\|<1/2$ and $\log_5d\ge(4B+1)N$, then (4) gives $5^{4n}-1\mid d$ with $n=128N\ge128T_*$. The [backward-gain lemma](SPARSE5.md#why-a-large-period-divisor-blocks-the-backward-gain) rules this out. Hence
$$
 \log_5d<(2048\cdot2^q+1)N .
$$
Choose the least $q$ with $r<H_q$. When $q\ge1$, (3) gives $r\ge H_{q-1}\ge(\lambda+\lambda^2)\lambda^{q-1}$. Since $N<2T_*$,
$$
 \log d=O(T_*r^\alpha),\qquad
 \alpha=\frac{\log2}{\log\lambda}.
$$
For bounded signed coefficients this requires $r\gg(\log d)^\beta$ with $\beta=1/(1+\alpha)=0.385138353972\ldots$. The argument for this conclusion requires $5\nmid d$.

## 5. Divergence through 143 terms

For $0\le q\le8$ take $J=32\cdot2^q$, $r<H_q$ and $D=\log_5 d\ge256N(J+1/2)$. Then
$$
 \inf_{s\ge0}d\|dX_s\|\ge \tfrac12\,5^{-16T_*}d^{1/(2J+1)} .
\tag{5}
$$
Here $5\mid d$ is allowed. This uses the [finite rank computation](SCALES5.md#the-certificate-on-the-original-digit-word) through degree $J$, independently of the count.

For clarity choose the least dyadic $n$ with $(J+1/2)n\ge D+8T_*+1$. Then $n\ge256N$. Take $B=4\cdot2^q n/N\ge1024\cdot2^q$ and $L=(4B+1)N=Jn/2+N$. If $\|dX_s\|>5^{-L}$, minimality gives $D-L>D/(2J+1)-8T_*-1-N\ge D/(2J+1)-16T_*$. Otherwise (4) gives $5^{4n}-1\mid d$.

The rest is the [polynomial argument in SPARSE5 §4](SPARSE5.md#4-a-power-lower-bound-for-up-to-95-signed-blocks). Writing $s=an+v$, $0\le v<n$, choose $c\in[v,v+8T_*)$ for $v\le n/2$, or $c\in[0,8T_*)$ otherwise. We get $5^cd=P(5^n)$ with coefficient norm at most $5^n/32$, $T^4-1\mid P$, and $4\le l=\deg P\le J$ by $D+c\le(J+1)n-1$ and leading-term dominance. The rank certificate forces a nonzero fractional coefficient by index $l-1$. Thus the product is at least $(31/32)(7/8)$ times $5^{n+v-2c}$ or $5^{v-2c}$ respectively. The exponent is at least $n/2-16T_*\ge D/(2J+1)-16T_*$. This proves (5).

In particular for $r\le143$ and $T_*=o(\log d)$ these products diverge at least as $d^{1/16385-o(1)}$. The 143 is a sufficient cutoff for this argument, without any optimality claim for real multipliers.

## Verification

Run the standard-library command below from the project root.

~~~text
python -B lifting/masks5.py
~~~

Besides (1)–(3), the [checker](masks5.py) independently keeps all 34 ordered masks on seven nodes and enumerates all 256 bottom layers for each. It compares both recurrences through depth 40. The eigenvector inequalities use exact rational bounds on $\lambda$ and its cubic identity. The rounded logarithms in [the log](masks5.txt) are only for readability. The checker does not re-run the separate rank computation or certify the preceding Fourier and carry identities.

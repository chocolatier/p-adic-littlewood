# Where the 21,696,637 comes from

Companion results include [the unique three-pulse lift](PULSES5.md), [integer carry balancing for all three witnesses](BALANCE5.md), [the four-pulse classification at 24,395](FOUR5.md) and [the past-lattice formula](FRAMES5.md).

This note uses only **the original stationary Lai–Sprang word at 5**, lifted by the ordinary digits $0,2,3$. The [definition in the paper](https://arxiv.org/pdf/2606.00633#page=2) gives these residues. The signed lift is a different real number. Here
$$
 a(n)=
 \begin{cases}2&\operatorname{odd}(n)\equiv1\bmod8,\\
 3&\operatorname{odd}(n)\equiv5\bmod8,\\
 0&\text{otherwise},\end{cases}
 \quad x=\sum_{n\ge1}a(n)5^{-n},\quad X_s=\{5^s x\}.
$$
Write $W(s,m)$ for the integer with digits $a(s+1),\ldots,a(s+m)$, most significant first. For $5\nmid d$ the score at $q=5^s d$ is $d\|dX_s\|$.

**Outcome.** The witness has a sharp one-column description modulo 5 and an obstruction to keeping one column modulo 25. The [full lift](PULSES5.md) uses two columns modulo 25 and exactly three from 125 onward. It forces four runs of integer carry valuations and exponentially growing carry heights. The score comes from divisibility of the numerator after a change of shift. The optimal returns of this same denominator form a strictly improving family with a **positive** limit, computed below. Doubling the whole configuration fails at every larger scale. The arguments do not prove or disprove zero liminf for this word.

**Further witnesses.** The [dyadic search](SCALES5.md#evidence-and-how-to-reproduce-it) gives a 957-digit multiplier at shift 24,395 with inverse score above 2,933,279,097. Its [integer carries](strong5.csv) admit no one-column raw recoding even modulo 5. A 36,090-digit multiplier at 48,237 gives a uniform bound $L_5(x)<1/3400686747$ by recurrence. [Lean](LaiFive.lean) verifies all three strict bounds, with [axiom output](lean-five.log). The [sparsity theorem](SPARSE5.md) explains why the spacings and signs of a fixed list of terms do not suffice.

## 1. The numerator accounts for ten places

[The exact checker](witness5.py) and [machine-readable data](walls5.json) give the full integers $d,c$. One can reconstruct them without copying the long numbers. At $s=121$ take the convergent of $X_s$ indexed 265, starting with $0/1$ at index 0. The first 600 digits determine this cut. Equivalently apply the rational Euclidean search in [five.py](five.py) to $W(121,600)/5^{600}$ and round $dX_{121}$ to $c$.

Set $E=c-dX_{121}$. Direct interval arithmetic gives
$$
 5^{192}<d<5^{193},\quad 5^{-203}<E<5^{-202},\qquad
 21696637<1/(dE)<21696638 .
$$
For $0\le i\le10$ define $c_i=5^i c-dW(121,i)$. Then
$$
 dX_{121+i}-c_i=-5^i E,\qquad c_i+d W(121,i)=5^i c .
$$
The second identity measures exactly how many places one can go back. At the next earlier position $c+2d\equiv3\bmod5$. Thus all eleven cuts have the same starting point for the improvement.

| Shift | Index of $c_i/d$ | Next partial quotient | Inverse score |
|---:|---:|---:|---:|
| 121 | 265 | 21,696,637 | 21,696,637.40954 |
| 124 | 255 | 173,572 | 173,573.09928 |
| 128 | 263 | 277 | 277.71696 |
| 130 | 279 | 10 | 11.10868 |
| 131 | 269 | 1 | 2.22174 |

At the last cut the approximation has entirely ordinary quality. Looking backwards, it gains a factor $5^{10}=9,765,625$ from the numerator congruence. At the especially convenient dyadic cut 128, seven of those places remain. This is the finite version of the direction calculation in [the projective note](../PROJECTIVE.md). The row used for a backward shift tests the **numerator plus the preceding block times the denominator**. The row for a forward multiplication tests the denominator.

### The precise target for a zero family

For any irrational $x$ and prime $p$, put $X_s=\{p^s x\}$ and use the analogous base-$p$ definition of $W$. For a reduced convergent $c/d$ at cut $s$, let
$$
 h_s(c,d)=\max\{0\le t\le s:p^t\mid c+dW(s-t,t)\}.
$$
The zero-liminf conjecture at $x$ is **equivalent** to unbounded $h_s$ on just the convergents satisfying
$$
 \frac1{2p}\le d|dX_s-c|<\frac12.
\tag{1}
$$
These have next digit at most $2p-1$. In particular for $p=5$ one may restrict to next digits at most 9.

Indeed an admissible $t$ gives the earlier numerator $(c+dW(s-t,t))/p^t$ and divides the product by $p^t$. For $t>0$ the denominator is prime to $p$ by primitivity. Conversely split any small-score denominator into $p^u d$ with $p\nmid d$, take the nearest numerator to $dX_u$, and reduce the fraction. Reduction only decreases the score. Move forward by the smallest number $t$ making the product at least $1/(2p)$. The product before moving was positive, so this is possible. The product after moving is strictly below $1/2$, the fraction stays reduced and Legendre's criterion makes it a convergent. The depth is at least $t$, which tends to infinity as the original score tends to zero. For irrational $x$, a sequence of positive scores tending to zero necessarily escapes every finite set of denominators.

This converts the question into a divisibility problem on ordinary continued fractions. The equivalence alone gives no frequency or independence of the congruences.

## 2. Integer carries and the number walls

Let $q_i$ be the 193 ordinary digits of $d$, **units first**, and $Q(T)=\sum_{i=0}^{192}q_iT^i$. With $s=121$ set
$$
 P=\sum_i q_i W(s,i),\quad U_j=\sum_i q_i a(s+j+i),\quad C_0=c-P,\quad C_j=5C_{j-1}-U_j.
$$
The signed residual is measured relative to the chosen integer $c$, so these are centered carries. In standard multiplication the value approaches $c$ from below. For any $m$,
$$
 d X_s-c=5^{-m}\left(\sum_{\ell\ge1} U_{m+\ell} 5^{-\ell}-C_m\right).
$$
The [CSV](witness5.csv) lists the actual integers, including $C_0$. The [JSON](walls5.json) contains the integers and the seven complete triangular walls modulo 5. For a zero-indexed array $v$, entry $i$ of row $k-1$ is
$$
 H_k(i)=\det(v_{i+r+t})_{0\le r,t<k}\bmod5.
$$
The center of the entry is $i+k-1$. Reverse the columns for the Toeplitz convention, multiplying by $(-1)^{k(k-1)/2}$. The zero locations are unchanged.

| Array | Observations | Range | Linear recurrence length over $\mathbb F_5$ |
|---|---:|---:|---:|
| Input beginning at 122 | 394 | 0 to 3 | 197 |
| Ordinary multiplier | 193 | 0 to 4 | 97 |
| Raw columns $U$ | 202 | 375 to 524 | 102 |
| Carries $C$ including $C_0$ | 203 | 98 to 128 | 102 |
| Recoded multiplier | 193 | −10 to 15 | 128 |
| Recoded raw columns | 202 | 430 to 815 | 135 |
| Recoded carries including $C'_0$ | 203 | 120 to 195 | 135 |

The input uses exactly $192+202=394$ letters. The ten adjacent order-193 Hankel determinants are
$$
 1,\ 3,\ 4,\ 2,\ 1,\ 3,\ 1,\ 2,\ 4,\ 0.
$$
In particular the first 193 carry residues $C_1,\dots,C_{193}$ recover all the ordinary multiplier digits uniquely by solving $H q=-C\bmod5$ with the first square Hankel matrix. The other nine rows impose nine compatibility conditions. After decoding, the **integer** recursion must still be checked.

The near-repetitions come from the input. At lag $4B$ for dyadic $B$, all input differences away from multiples of $B$ vanish. Thus $5(C_{j-1+4B}-C_{j-1})-(C_{j+4B}-C_j)$ is a convolution with a few isolated coefficients. For lag 128 only positions $160,192,256,288,320,384$ in the original indices contribute anywhere on the available overlap, with respective differences $-1,3,-2,1,-3,2$. The largest observed difference of carries at lag 128 is four. This local correlation coexists with a large recurrence length.

### One pulse is possible, and its location is forced

There are 154 nonzero $U_j\bmod5$. This count changes radically under a different polynomial representation of the same integer. Put
$$
 J(T)=(1-T^{128})(3+T^{32}+2T^{64}).
$$
The integer raw columns of $J$ through column 202 are exactly

| Column | 7 | 71 | 135 | 199 |
|---|---:|---:|---:|---:|
| Coefficient | −5 | −5 | 11 | 5 |

Indeed $1-T^{128}$ cancels all positions off the 32-grid, and on it the comparison uses $a(n)-a(n+4)$ for small $n$. The sole field pulse is at $121+135=256$. In general take $B$ a power of two, replace 32 by $B$ and start at $4B-t$ with $1\le t\le B$. From column $t$ through $t+7B$ the nonzero raw coefficients are the same four at $t,t+2B,t+4B,t+6B$. Off-grid columns vanish until at least $t+8B-1$.

The polynomial $J$ does not evaluate to $d$. To preserve the multiplier exactly, choose $R_i$ for $0\le i<192$ in $[-2,2]$ congruent to $J_{i+1}-q_{i+1}\bmod5$. Put $Q'=Q+(T-5)R$. Then $Q'(5)=d$ and $Q'\equiv J\bmod5$, since $q_0=3$. In the resulting carry sequence only $C'_0=3\bmod5$ and $C'_{135}=4\bmod5$ are nonzero modulo 5. The long pulse-free stretches are genuine statements about residues, while the corresponding integers are large.

The rectangular matrix $H=(a(121+j+i))_{1\le j\le202,\,0\le i\le192}$ has rank 193. Row reducing $[H\mid I_{202}]$ gives a left nullspace basis in the last nine rows on the right. Exactly one of its 202 columns vanishes, column 135. Hence a nonzero one-place output must occur there, and $q_0=3$ fixes its height to 1. This verification uses no fitting or rounding.

### A certificate against lifting the pulse modulo 25

Use the difference operator $(\Delta v)_j=v_j-v_{j+4}$ on rows, and the $198\times193$ integer matrix $G=\Delta H$. Write $e_j$ for a coordinate vector, $U^J=HJ$, and
$$
 b=(11e_{135}-U^J)/5=e_7+e_{71}-e_{199}.
$$
The vector $h$ in the field `obstruction25` of [the data](walls5.json) satisfies, modulo 5,
$$
 h^tG=0,\quad h^t\Delta e_{135}=h^t\Delta e_{136}=0,\qquad h^t\Delta b=3.
\tag{2}
$$
The checker constructs the vector and verifies these four equations by direct products. Also $G$ has full column rank, even modulo 5. The leading order-194 Hankel minor of the differenced word is 2, which implies the required rectangular rank.

Suppose $Q'\equiv J\bmod5$ and that the raw output still has support at 135 alone modulo 25. Write $Q'=J+5K$. Comparing with $11e_{135}$ and dividing by 5 forces $GK=\Delta b+\lambda\Delta e_{135}\bmod5$, contradicting (2). For a single **carry** pulse through columns 1 to 202, the raw output can also have terms at 136 and at 1 from the preceding carry. At 136 the term is allowed by (2). At 1 there is a boundary term $5 C'_0$. The treatment of that term is given below.

For the specified $d,c$, all representations of degree at most 192 with the one-pulse residue have $C'_0\equiv3\bmod5$. Indeed their differences are $(T-5)R$ with every coefficient of $R$ divisible by 5, so the polynomial part changes by a multiple of 5. Since $h_1=2$, the last pairing in (2) becomes $3+3\cdot 2=4\bmod5$, still nonzero.

For a simultaneous dilation by $b_0=2^k>1$, take shift $121b_0$, degree at most $192b_0$ and output length $202b_0$. Restrict to rows $j b_0$, then subtract rows four coarse steps apart. All multiplier indices off the $b_0$-grid cancel exactly, since the corresponding input positions have period dividing $4b_0$. The grid coefficients are tested by the same $G$. A single raw or carry pulse at $135b_0$ of unit height would therefore reduce, up to a scalar, to the same $J$ on the grid by injectivity of $G\bmod5$. The terms at 1 and $135b_0+1$ are now both off-grid. Equation (2) again forbids lifting. This excludes preserving the specific sparse support. It makes no restriction on the introduction of additional nonzero positions.

## 3. Exact optimum at the size of the witness

[The finite search](envelope5.py) is over every integer shift and all $1\le d'<5^{193}$, $5\nmid d'$. Here is the full list with $d'\|d'X_s\|<10^{-5}$. The shift labels are representatives of length-408 prefix classes, described just below. The score shown is for the reduced fraction. A multiplier $k$ of that fraction multiplies the score by $k^2$.

| Shift representative | Digits of reduced denominator | Floor of inverse score | Allowed $k$ |
|---:|---:|---:|---|
| 121 | 193 | 21,696,637 | 1, 2, 3, 4 |
| 122 | 193 | 4,339,327 | 1, 2, 3, 4 |
| 123 | 193 | 867,865 | 1, 2 |
| 124 | 193 | 173,573 | 1 |
| 2271 | 161 | 142,962 | 1 |

The first four have the same reduced denominator $d$. The first class consists exactly of $s=121+4096k$, $k\ge0$.

**Finite verification.** Write a start as $s_0+2048k$, $0\le s_0<2048$. The digits off the 512-grid are unchanged. There is at most one grid letter in 408 positions. If its position for $s_0$ is $512h$, $1\le h\le4$, its shifted value is $a(h+4k)$. The choices for $h=1,2,3,4$ are respectively $\{2,3\},\{0,2,3\},\{0\},\{0,2,3\}$. All occur with $0\le k\le4$. This gives 4088 cases. At 121 the hole is $512$ with $h=1$, and the value 2 occurs precisely for even $k$.

For each prefix $V/B$ with $B=5^{408}$, the unknown tail changes a product by less than $d'^2/B<5^{-22}$. Thus any reduced fraction meeting the threshold must be a convergent of $V/B$. A nonreduced fraction can only come from such a reduced one. For a convergent with residual $r=|d'V-c'B|$ and next digit $a$, $B/(d'r)<a+2$ except for a possible equality in short terminating cases, where the weak inequality suffices. Hence it suffices to inspect $a\ge99998$. Direct integer bounds $d'(r\pm d')/B$ decide the classifications with no borderline cases. [The log](envelope5.txt) records the 1,073,640 convergents and the results.

### The maximizing tail is at a rational 2-adic phase

Extend $a$ to nonzero negative integers by the same odd-part rule. Set
$$
 Y=\sum_{j\ge1} a\big(4096-7(121+j)\big)5^{-j},\quad
 k_m=\frac{8^m-1}{7},\qquad s_m=121+4096 k_m.
$$
Then
$$
 \boxed{\quad
 \inf_{\substack{s\ge0,\ 1\le d'<5^{193}\\5\nmid d'}}d'\|d'X_s\|
 =d(c-dY)=\lim_{m\to\infty} d\|dX_{s_m}\|
 \in(1/21696638,1/21696637).\quad}
\tag{3}
$$
The scores decrease strictly. Thus even optimizing over the entire orbit, and over **all** denominators of this size or smaller, gives a positive number.

To see why, maximizing $X_s$ in the winning prefix class minimizes the product, since $dX_s<c$ throughout. The lexicographic order of the letters agrees strictly with real order, as the remaining range after the first difference is at most $3/4$ of one unit there. Off the 1024-grid the digits in this class are fixed. On it they are $a(i+4k)$ for $i\ge1$.

The lexicographic maximum in the closure must have $k\equiv1\bmod8$. Position 1 forces $k$ odd. Then 2 and 3 are zero, and 4 can attain 3 at $k=9$. Position 5 is fixed. Position 6 can simultaneously attain 3 at $k=9$, forcing $k\equiv1\bmod4$. For such $k$, position 4 is $a((1+k)/2)$, forcing $k\equiv9\bmod16$ and in particular $1\bmod8$. Now write $k=1+8l$. All choices agree except at $i=8j-4$, where the letter is exactly $a(j+4l)$. Thus one has the same optimization in $l$. The optimal 2-adic parameter is $1+8+8^2+\cdots=-1/7$. Multiplication by $-7\equiv1\bmod8$ leaves odd-part residues unchanged, giving the formula for $Y$. No nonnegative integer realizes that infinite parameter.

The first strict improvement from $k_0$ to $k_1$ is at grid index 1. Under the recursion the index changes by $i\mapsto8i-4$. The first different absolute position from $s_m$ to $s_{m+1}$, measured before the shift by $4096k_m$, is $1024(3\cdot8^m+4)/7$, and the digit changes from 2 to 3. The limiting strict bounds follow already from the closed 600-digit interval at $s=121$, which is shared by all these shifts. The [parallel extremum calculation](../coordination/B/EXTREMA5.md) generalizes this to both ends of every dyadic class, including the second distinct reduced denominator at 2271.

## 4. The 256-digit rational block

Let $N=2^k$, $Z=5^N$, $D=Z^4-1$, $A=W(2N,4N)$. The first $7N-1$ digits of $X_{2N}$ agree with the infinite periodic repetition of this block. Indeed differences after displacement $4N$ occur only on the $N$-grid. The comparisons starting at $3N,4N$ agree, and the next compares $a(5)=3$ to $a(9)=2$. Hence
$$
 D X_{2N}=A+\epsilon_N,\qquad -2Z^{-3}<\epsilon_N<0 .
$$
For $0\le t\le N$, $W_t=W(2N-t,t)$ satisfies
$$
 A+D W_t\equiv -2\bmod 5^t.
$$
The last $t-1$ positions before the two right endpoints agree by periodicity off the grid, and $a(6N)-a(2N)=-2$ at the endpoints. Since $D$ is a unit at 5, a pair $(d,r)$ with $r\equiv dA\bmod D$ can be taken back $t$ positions exactly when $5^t\mid r+2d$. For such a pair set $a_0=(dA-r)/D$, $c_t=(a_0+dW_t)/5^t$. Then
$$
 d|dX_{2N-t}-c_t|
 =\frac{d|r+d\epsilon_N|}{5^tD}
 \ \le\ \frac{d|r|}{5^tD}+\frac{2d^2}{5^t D Z^3}.
\tag{4}
$$

For $N=64$, $a_0=5^7c-47252d$ and
$$
 r=-1913621199093403739010076593135247929556416,\qquad v_5(r+2d)=7.
$$
The two dimensionless sizes are $d/Z^3=1.02005104\ldots$ and $r/Z=-0.003530008\ldots$. The factor $5^7$ in (4) is exact. The small remainder divided by $D$ gives the remaining factor near 277.717. The bound (4) by itself certifies the advertised score.

For a family, it suffices to find $N\to\infty$ and integer vectors in these lattices with $5\nmid d$,
$$
 t=\min\{N,v_5(r+2d)\},\quad
 d|r|=o(5^t Z^4),\quad d^2=o(5^t Z^7).
\tag{5}
$$
For example, at the observed sizes $d\asymp Z^3$ and $|r|=O(Z)$, **any unbounded subsequence of depths** suffices. This criterion allows dense digits throughout the multiplier. It remains a condition to establish for infinitely many scales.

The block arithmetic, the obstruction to scaling all the carries, and the more general obstruction to fixed-degree formulas are developed in [the scaling note](SCALES5.md). A relation to [continued-fraction directions](DIRECTIONS5.md) uses both sides of the underlying digit word.

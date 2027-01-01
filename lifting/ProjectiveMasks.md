# Retaining four vector values modulo 11

This is a stronger count for the signed carries of [SPARSE5](SPARSE5.md) and the inverse equation of [DUAL-SPARSE5](DUAL-SPARSE5.md). The rational grid equation is unchanged. The extra information is the joint reduction of the actual masses of four adjacent classes, after division by a common power of **11**. This auxiliary prime is independent of the real base 5.

Write
$$
 \lambda=161503/100000,\qquad
 \alpha=\frac{\log2}{\log\lambda}=1.446004115\ldots,\qquad
 \theta=\frac1{1+\alpha}=0.408830056\ldots .
$$

* For a multiplier $d>0$ prime to 5 given by $w$ signed terms of total coefficient length $S$, if $d\|dX_s\|<1/2$ at any shift, then $\log d=O(S w^\alpha)$. With bounded coefficients this forces $w\gg(\log d)^\theta$.
* For a remainder $r$ in [DUAL-SPARSE5, (1)](DUAL-SPARSE5.md#1-statements), the ordinary weight satisfies $w\gg (N/\log N)^\theta$. The same divisor and product estimates there apply with the new count.
* At the [verified rank cutoff 32768](filter5-32768.txt) the power divergence test for signed multipliers covers **674** terms. The corresponding sufficient bounds for signed remainders at cutoffs $2Z^3,2Z^2,2Z$ are **258, 674, 1757**. Here the total coefficient length must be sublinear as specified in the respective estimates.

This count supersedes the exponent and corresponding numerical thresholds from [VectorMasks](VectorMasks.md), without using that computation. It needs no endpoint inequality on the boundary weights. It also avoids counting zeros only after a single global reduction, where rationally nonempty subtrees could disappear.

## 1. One local step

Use paired rational masses $(\mu,\nu)$, projected to smaller moduli by summing. For the inverse problem first interchange and scale the two coordinates as in [the inverse identity](DUAL-SPARSE5.md#3-the-inverse-local-equation). In a list of eight residues at modulus $b$, use coordinates $(\mu,\nu/\rho)$ with $\rho=4B/b$. Their first four entries minus the opposite four are pairs $(x_i,y_i)$ satisfying
$$
 y_i=x_{i+1}-\tfrac52 x_{i+2},\qquad x_{i+4}=-x_i
 \qquad(0\le i<4).                                                 \tag{1}
$$
At the next level $\rho$ halves, hence the second coordinate doubles.

Represent a node by its four **grandchild** sums $A_0,\ldots,A_3$ in cyclic order, in the coordinates just used for the eight entries. Group them by parity as $P=(A_0,A_2)$ and $Q=(A_1,A_3)$, each a vector of length four. The differences on the even side $\delta=(x_0,y_0,x_2,y_2)$ determine those on the odd side $\Phi\delta=(x_1,y_1,x_3,y_3)$ by
$$
 x_1=y_0+\tfrac52x_2,\quad x_3=y_2-\tfrac52x_0,\quad
 y_1=x_2-\tfrac52x_3,\quad y_3=-x_0+\tfrac52x_1 .                    \tag{2}
$$
For two pairs $a=(m,n)$ and $e=(x,y)$ let
$$
 B(a,e)=\big((m+x)/2,n+y,(m-x)/2,n-y\big),\quad
 T(P,\delta)=\big(B(A_0,(x_0,y_0)),B(A_2,(x_2,y_2))\big).
$$
Here $T$ acts the same way on any two four-vectors. The two child states are exactly $T(P,\delta)$ and $T(Q,\Phi\delta)$. In the left child the new even positions have original indices 0 and 4, the new odd positions 2 and 6. This accounts for the interleaving in $T$.

## 2. A lower bound that tolerates cancellations

Take the zero state and all projective states $[P,Q]$ over $\mathbb F_{11}$. For rational $(P,Q)\ne0$ associate the state obtained by scaling all eight coordinates to be 11-integral with at least one unit and reducing. For $(P,Q)=0$ use the zero state. This rule is applied **afresh at every node**.

Let $W_2(P,Q)$ be the number of nonzero pairs among the four reduced entries. Recursively for $h\ge3$ define, over the finite field,
$$
 \begin{aligned}
 C_h&=\min_{\delta\ne0}
       \big(W_{h-1}(T(0,\delta))+W_{h-1}(T(0,\Phi\delta))\big),\\
 W_h(P,Q)&=\min\left\{C_h,\
      \min_\delta\big(W_{h-1}(T(P,\delta))+W_{h-1}(T(Q,\Phi\delta))\big)\right\}.
                                                                    \tag{3}
 \end{aligned}
$$
Both minima are finite and the functions are invariant under simultaneous nonzero scaling. The zero state always has value zero.

**Claim.** The number of actual nonzero descendants $h$ levels below a node is at least $W_h$ of its state. If the four rational grandchild entries all vanish but some of the eight next entries do not, the lower bound improves to $C_h$.

The depth-two claim is immediate. For the induction scale the eight parent coordinates **and the differences together** to be integral at 11 with a unit. If the parent keeps a unit its reduction is its original projective state. Otherwise the parent reduces to zero and the difference must have a unit by (2). In this second case the cost is at least $C_h$ even if the rational parent was nonzero. For either child whose reduction survives, it is the correct child state. A child disappearing under the common scaling contributes the valid lower bound zero, regardless of what would survive at its own scale. Apply induction in the disjoint children and add. This proves both assertions. The additional minimum with $C_h$ in the second line of (3) is essential to this argument.

The claim only needs the rational identities above and holds at any odd auxiliary prime with the corresponding recurrence. The displayed numerical bounds use 11.

## 3. From the count to a power

Let $m_h$ denote the minimum of $W_h$ over the nonzero projective states and put $H_q=\min(C_{q+3},m_{q+9})$. At the final dyadic modulus $B\ge512\cdot2^q$ suppose at most $w<H_q$ residues are active. Then **all projected pairs vanish through modulus $B/2^q$**.

Indeed if any class is already active modulo 4, the claim at the root gives at least $m_{q+9}$ active residues modulo $512\cdot2^q$. Otherwise consider the first active modulus $b\ge8$. Take a class at $b/8$ containing a newly active entry at $b$. All four of its grandchildren were zero at $b/2$. If $b\le B/2^q$, the strengthened claim at this class gives at least $C_{q+3}$ active descendants at $b\,2^q$. In both arguments each active descendant must still have an active descendant at the final modulus, by projection.

| $q$ | $C_{q+3}$ | $m_{q+9}$ | Largest covered $w$ |
|---:|---:|---:|---:|
| 0 | 6 | 38 | 5 |
| 1 | 10 | 61 | 9 |
| 2 | 15 | 99 | 14 |
| 3 | 23 | 159 | 22 |
| 4 | 38 | 257 | 37 |
| 5 | 61 | 413 | 60 |
| 6 | 99 | 670 | 98 |
| 7 | 160 | 1081 | 159 |
| 8 | 259 | 1750 | 258 |
| 9 | 418 | 2822 | 417 |
| 10 | 675 | 4559 | 674 |
| 11 | 1088 | 7356 | 1087 |
| 12 | 1758 | 11883 | 1757 |

The [exact computation](projective_masks5.txt) gives, simultaneously on all 21,435,888 nonzero projective states,
$$
 \frac{W_{48}}{W_{47}}\ge \frac{10983230472}{6800617744}>
                              \frac{161503}{100000}.
$$
The zero state satisfies $W_{48}\ge\lambda W_{47}$ as well. The map in (3) is monotone for the coordinatewise order and positively homogeneous over the nonnegative reals. Hence $W_{h+1}\ge\lambda W_h$ for every $h\ge47$, with the same conclusion for $C_{h+1}$ from $h=48$. All the finite minima needed to start this induction are positive. Thus $H_q\gg\lambda^q$. For any $w\ge1$ one can take $w<H_q$ with $2^q=O(w^\alpha)$.

**Multiplier application.** Use $B=512\cdot2^q$, $N$ the first dyadic at least $S=\sum_i(1+\lceil\log_5|c_i|\rceil)$. If $\log_5d\ge(4B+1)N$ and $d\|dX_s\|<1/2$, the carry argument of [SPARSE5](SPARSE5.md#1-freely-placed-ordinary-digits) supplies (1) with at most $w$ active classes. Vanishing modulo 512 gives $5^{512N}-1\mid d$, contrary to [the divisor lemma](SPARSE5.md#why-a-large-period-divisor-blocks-the-backward-gain) for $5\nmid d$. This proves the asymptotic assertion. For quantitative divergence use $J=32\cdot2^q$ in the [rank argument](SparseMasks.md#5-divergence-through-143-terms) whenever $J$ is covered by the verified ranks. It uses only the vanishing just proved, with a possibly larger final modulus. For $w<H_q$ and $\log_5 d\ge256N(J+1/2)$ it gives
$$
       \inf_s d\|dX_s\|\ \ge\ \tfrac12\,5^{-16S}d^{1/(2J+1)} .
$$
No restriction on $5\mid d$ is required in this last estimate.

**Remainder application.** Use (1) after the [inverse transformation](DUAL-SPARSE5.md#3-the-inverse-local-equation). The proof there starting from vanishing modulo 512 goes through unchanged. For the stronger divergence statement at cutoff $2Z^\ell$ the required degree is $\ell\cdot 2^{\ell+2}\cdot 2^q$. For the weight of an ordinary nonzero remainder the carry separation condition must fail. With $S\le2w$ this yields $N\ll w^{1+\alpha}\log N$ when $w\le N$, proving the second asymptotic assertion.

## 4. Reproduction

The [Rust checker](projective_masks5.rs) uses only the standard library. From the project root, in PowerShell

~~~powershell
rustc --edition 2021 -O -C overflow-checks=yes lifting/projective_masks5.rs -o .work/ProjectiveMasks5.exe
.work/ProjectiveMasks5.exe 11 48
~~~

The projective index uses the first nonzero entry of $P$, or of $Q$ if $P=0$. The separate zero state is included in every sweep. For $\delta=0$ each parent state need be processed only once. For every nonzero $\delta$ normalize its first nonzero entry to 1, then sweep **all** $P,Q$, with no normalization on them until storing the combined state. Common scaling leaves both child costs invariant. For a fixed $\delta$, sort right costs and visit each left state with every right cost whose sum is strictly below $C_h$. Higher sums cannot improve (3). The row for $h=48$ is checked by cross-multiplying integers, independently of the printed decimal approximations. Depth is limited to 60 so that even the trivial leaf count fits in 64 bits and its square fits in 128. These checks prove bounds for the discrete recurrence. Passing from the rational carry law to that recurrence is the argument in §§1–2.

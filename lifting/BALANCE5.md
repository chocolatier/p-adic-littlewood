# Balancing the actual integer carries

This note concerns the original real lift $a(n)=2,3,0$ according as the odd part is $1,5,$ or neither modulo 8. The ordinary digits of the **input** never change. Only the representation of the multiplier changes. All recodings below evaluate to the **same integer** $d$ and keep the same nearest center $c$. See [WITNESS5](WITNESS5.md) for the original trace.

## 1. The effect on three actual approximations

Here $s$ is the shift, $L+1$ is the number of ordinary multiplier digits and $\|dX_s\|<5^{-M}$. The ranges include $C_0$. In the signed column all multiplier coefficients are between $-5$ and 5 in these examples.

| $s$ | $L+1$ | $M$ | Ordinary carry range | Signed carry range | Inverse score above |
|---:|---:|---:|---:|---:|---:|
| [121](balanced-121.csv) | 193 | 202 | 98 to 128 | −8 to 8 | 21,696,637 |
| [24,395](balanced-24395.csv) | 957 | 969 | 571 to 618 | −10 to 9 | 2,933,279,097 |
| 48,237 | 36,090 | 36,103 | 22,374 to 22,667 | −13 to 17 | 3,400,686,747 |

The [program](balance5.py) reconstructs all three from their indices, checks both ends of the real prefix intervals, and computes every uncarried column $U_j$ and carry $C_j$ over the integers. The largest convolution uses a nonnegative coefficient offset and integer multiplication with slots wide enough to preclude any overflow from one slot to the next. The two smaller ones are also checked by direct summation. Run `python -B lifting/balance5.py --data` for the CSV files and compare [the log](balance5.txt). Row $i$ records $q_i$ in increasing degree, and $U_i,C_i$ in reading order. The modulus column indicates which residue constraints were imposed, with 1 for the freely balanced representation and 5 for reporting the unchanged ordinary digits.

The effect persists asymptotically. For ordinary digits, let $r$ be the number of nonzeros. Every four consecutive input positions include a letter of value at least 2, so $X_t\ge2/625$. By the exact carry formula and [SPARSE5 (1)](SPARSE5.md#1-freely-placed-ordinary-digits),
$$
 \min_{0\le j\le M}C_j\ \ge\ (2/625)r-1
 \ >\ (2/625)\sqrt{M/180}-1 .
\tag{1}
$$
With signed coefficients bounded by 6 one can always keep the **largest absolute** carry $O(\log(L+1))$. More generally, one can prescribe any compatible residues of the multiplier coefficients modulo $m$ and pay only a factor $m$. The real product itself is invariant throughout.

## 2. An integer rounding lemma

Take $L\ge1$, $0<d<5^{L+1}$ and $j\ge0$. Put $\varepsilon=dX_s-c$. For any integer polynomial $Q$ of degree at most $L$ and value $d$ at 5, use
$$
 U_j=\sum_{i=0}^L q_i a(s+j+i)\quad(j\ge1),\qquad
 C_j=\sum_{i=0}^L q_iX_{s+j+i}-5^j\varepsilon,\qquad
 C_j=5C_{j-1}-U_j\quad(j\ge1).
$$
These are integers. Fix $m\ge1$ and an arbitrary target polynomial $Q_*$ of degree at most $L$ modulo $m$ with $Q_*(5)\equiv d\bmod m$.

**Claim.** There is an integer $Q$ of the same degree bound with $Q(5)=d$, $Q\equiv Q_*\bmod m$ and
$$
 \max_i|q_i|\le6m,\qquad
 \sup_{j\ge0}|C_j+5^j\varepsilon|
 \le 15/4+m(5\lceil\log_2 L\rceil+3).
\tag{2}
$$
In particular all $|C_j|$ through $M$ are at most $5+m(5\lceil\log_2 L\rceil+3)$ when $|\varepsilon|\le5^{-M}$. Also all $|U_j|$ for $j\ge1$ are bounded by six times the right side of (2), with no small-error hypothesis.

**Proof.** Start with the ordinary digits $q_i^0$ of $d$, padded by zeros as needed. Put
$$
 t_i=\{d/5^{i+1}\}\ (0\le i<L),\qquad t_{-1}=0,\qquad \theta=d/5^L .
$$
Write $Q=Q^0+(T-5)\sum_{i<L}r_iT^i$. Division by the monic polynomial $T-5$ uniquely specifies $r_i\bmod m$ from the target, even for $5\mid m$. With $z_i=t_i-r_i$, $z_{-1}=0$, we have
$$
 q_i=5z_i-z_{i-1}\ (i<L),\qquad q_L=\theta-z_{L-1}.
$$
The identity $5X_v-X_{v+1}=a(v+1)$ gives
$$
 C_j+5^j\varepsilon
  = \theta X_{s+j+L}+\sum_{0\le i<L} z_i a(s+j+i+1).
\tag{3}
$$

Order $0,\ldots,L-1$ by reading their binary digits **least significant first**, padding to $\lceil\log_2L\rceil$ bits. In this order choose each $r_i$ within its prescribed class modulo $m$ so that the running sum of $z_i$ stays in one fixed half-open interval of length $m$ centered at zero. Consequently the sum over any consecutive segment in this order has magnitude at most $m$. This includes every individual $z_i$ and every residue class of $i$ modulo any power of two. In particular the asserted coefficient bound follows since $0<\theta<5$.

For each shift in (3), the letters of exact 2-part $2^h$ come from two such classes with coefficients 2 and 3. Each layer contributes at most $5m$ in absolute value. All layers $h\ge\lceil\log_2 L\rceil$ together contain at most one index and contribute at most $3m$. Use $X_v\le3/4$ to finish (2). The code certifies each running-sum rounding with integer intervals, increasing precision if an endpoint is ambiguous.

This choice can be made once for all $s$. Only the small-error conclusion about the uncentered $C_j$ depends on the chosen approximation.

## 3. Six nonzero raw columns suffice modulo every power

Write $B$ for the largest power of two at most $L/4$, with $L\ge4$. Suppose
$$
  L\le M\le L+B,\qquad 5\nmid d.
$$
For every $k\ge1$ one can prescribe a multiplier polynomial modulo $m=5^k$ with **at most eight** nonzero coefficients and **at most six** nonzero $U_j$ among $1\le j\le M$. The positions lie on a single grid of spacing $B$. The normalized polynomial can be chosen once over $\mathbb Z_5$ for all $k$. It works by scaling for every unit $d$. Every putative sequence with product tending to zero for this word is eventually in the displayed range, taking $M=\lfloor-\log_5\|dX_s\|\rfloor$ and $L=\lfloor\log_5 d\rfloor$, by [the transfer bound](TRANSFER.md#1-a-statement-for-all-shifts).

**Proof.** Set $\ell=\lfloor L/B\rfloor\in\{4,5,6,7\}$, $u=\lfloor s/B\rfloor$, $n=\lfloor(s+M)/B\rfloor-u$. Then $\ell\le n\le\ell+2$. Use the polynomial
$$
 D(T)=(T^{4B}-1)P(T^B),\qquad \deg P\le\ell-4 .
$$
Off the $B$-grid the input has period $4B$. Thus only the $n$ positions $j=B(u+t)-s$ can contribute, and the outputs there are
$$
 \sum_{i=0}^{\ell-4}P_i\big(a(u+t+i+4)-a(u+t+i)\big),
 \qquad 1\le t\le n .
\tag{4}
$$
The first $\ell$ rows have full column rank over $\mathbb F_5$. Otherwise the nonzero polynomial $(T^4-1)\bar P$ would have first negative index $>\ell$ after multiplication by the shifted Laurent series, contrary to the [field lemma](README.md#4-a-word-giving-the-contrast-in-every-odd-characteristic). Equivalently this tiny rank check can be made by direct enumeration, as below.

Choose $\ell-4$ rows in the first $\ell$ on which the columns after the constant one have unit determinant. Use their signed maximal minors as the coefficients of $P$, giving $P_0$ a unit. When $\ell=4$ take $P=1$. These rows vanish over the integers. At most $n-\ell+4\le6$ entries remain, at least one a unit among the first $\ell$ rows. The coefficients of $P$ have size at most 141 by Hadamard on matrices of order at most three with entries bounded by 3. Use $Q_*=(d/D(5))D$ in (2). This proves the claim.

**Sparsity versus size.** If there are $r$ pulses modulo $5^k$, at most $(r+1)k$ entries of $C_0,\ldots,C_M$ are nonzero modulo $5^k$. Indeed every consecutive zero run of $U$ multiplies the carry by 5 at each step. But take the first unit pulse at $j\le \ell B\le L$. We have $5\nmid C_j$, and until the next grid position
$$
 v_5(C_{j+i})=i\qquad
 (0\le i<\min(k,B,M-j+1)).
\tag{5}
$$
Thus at $k\le\min(B,M-L+1)$ a specific carry has magnitude at least $5^{k-1}$. This holds for **every** integral lift of the chosen residues. It complements the upper bound (2). One extra allowed pulse gives a longer unconditional range. Take $B$ instead the largest dyadic integer at most $L/5$ for $L\ge5$, and use $\ell=\lfloor L/B\rfloor-1$ in (4). When $L\le M\le L+B$ there are at most seven pulses, $j\le L-B$, and (5) gives the lower bound for every $k\le B$.

### Actual templates

For the original 193-digit window the smaller [three-column polynomial](PULSES5.md) is unique at high precision. The [957-digit classification](FOUR5.md) gives exactly two four-column choices. For the 36,090-digit witness take simply $D=T^{32768}-1$ and $B=8192$. Before scaling by $d/D(5)$, the entire raw vector of length 36,103 is
$$
 3e_{915}-2e_{17299}+e_{25491}-3e_{33683}.
$$
Here $s+17299=65536$ is exactly the cut in the dyadic lattice calculation. No minimality claim is made for this last vector. Running `python -B lifting/balance5.py --data` from the project root regenerates the omitted `balanced-48237.csv`. It gives an exact integral lift at each of $5,25,125,78125$. At modulus 5 only four of the 36,103 carries $C_1,\ldots,C_M$ are nonzero modulo 5, compared with 28,803 for ordinary multiplier digits. This conversion exists even for a multiplier with a poor score. A small support in a 5-adic recoding alone cannot explain the real gain.

## 4. The logarithmic order is needed in general

Here is a lower bound independent of the nearest center and of real approximation. It concerns **most multipliers**, with no averaging over the choice of representation or shift. It does not assert typicality for the rare multipliers that give the best approximations.

Take $N=2^h\le L<2N$, $h\ge4$, and choose $d$ uniformly among the integers of exactly $L+1$ base-5 digits. With probability $1-O(N^{-\xi})$, where $\xi=(7/8)\log_2 5-2>0$, **every** shift and **every** integer recoding of degree at most $L$ satisfy
$$
 \boxed{\quad
 \max_{1\le j\le N}|U_j|+24\max_{0\le i\le L}|q_i|
 \ \ge\ (h-3)/80-15.\quad}
\tag{6}
$$
The same probability order holds restricted to $5\nmid d$. Thus the optimal worst-case order of the combined coefficient and raw-column bound in (2) is logarithmic. For bounded coefficients (6) also forces logarithmic growth of some integer carry, since $|U_j|\le6\max(|C_{j-1}|,|C_j|)$. The constants in (6) are deliberately loose.

### A dyadic mean and its increments

Replace $a$ by the $N$-periodic function $a^\circ$ equal to the average of the original word in each residue class modulo $N$. This average can be evaluated just by counting the possible odd parts. Keep the old values off the multiples of $N/4$. At the residues $N/4,3N/4,N/2,0$ the values are respectively $5/2,0,5/4,5/4$. These rules are consistent under taking averages at coarser dyadic moduli $b\ge8$. Indeed the odd parts of the two classes with exact 2-part $b/4$ are fixed modulo 4, and the mean over all four odd classes modulo 8 is $5/4$. The class zero has the same mean by dilation.

For any recoding, take the $z_i=t_i-r_i$ from §2 and define
$$
 F(j)=\sum_{i=0}^{L-1}z_i a^\circ(j+i),\qquad j\in\mathbb Z/N\mathbb Z .
$$
Let $F_b(j)$ denote the mean over residues equal to $j\bmod b$. Put $D_b(j)=F_b(j)-F_b(j+b/2)$ for $b=2^r$, $4\le r\le h$. The two child means have average $F_{b/2}(j)$. With $t=j+i$, the coefficients of $z_i$ in $2D_b(j)$ are

| $t\bmod b$ | $b/8$ | $5b/8$ | $b/4$ | $3b/4$ | Other |
|---|---:|---:|---:|---:|---:|
| coefficient | −2 | 2 | 5 | −5 | 0 |

The first two entries use the difference between 2 and 3. The next two use the difference of the conditional means $5/2$ and 0. There is no dependence on the choices of lifts $r_i$ **modulo one**.

### Random low digits, with all paths controlled at once

Compute $2D_b(j)$ modulo one. Replace $z_i$ by $t_i$ and $5t_i$ by $t_{i-1}$, with $t_{-1}=0$. For fixed $j$ the resulting coefficient supports are disjoint as $r$ varies. In fact the first two terms use indices $i$ with $v_2(j+i)=r-3$, and the shifted terms use indices $i$ with $v_2(j+i+1)=r-2$. The first type has $j+i$ even and the second has it odd. Within a type the valuation fixes the level. The nonzero coefficients are $\pm2,\pm1$ and each level has at least one index since $L\ge N$.

Order the levels by their largest contributing index $i$. Reveal the independent lower $L$ ordinary digits of $d$ in increasing order. At that index, conditional on all earlier digits, $t_i$ is uniform over five equally spaced values modulo one, and the coefficient is a unit modulo 5. Hence
$$
 \Pr\big(\|2D_b(j)\|_{\mathbb R/\mathbb Z}<1/10
       \mid \text{earlier digits}\big)\le1/5 .
$$
Here the distance is to the nearest integer. Any specified list of $r_0$ levels has probability at most $5^{-r_0}$ of all being this small, by successive conditioning. There are $h-3$ levels. By a union bound over subsets and **all** $N$ possible final residues, the probability that some path has at least $7(h-3)/8$ small levels is at most
$$
 N\,2^{h-3}5^{-7(h-3)/8}=O(N^{-\xi}).
$$
These tests are the same for all integer recodings.

Outside this exceptional event, start at any residue modulo 8 and at each refinement choose the child with the larger absolute mean. The increase in absolute mean is exactly $|D_b(j)|/2$. On every level that is not small this is at least $1/40$. The resulting path, like every path, has at least $(h-3)/8$ such levels. Thus $\max_j|F(j)|\ge(h-3)/320$.

Finally the cyclic raw convolution with $a^\circ$ is
$$
 \sum_{i=0}^{L}q_i a^\circ(j+i)
   =5F(j)-F(j+1)+\theta a^\circ(j+L).
$$
Its maximum absolute value is at least $4\max |F|-15$. In any interval of $L+1\le2N$ indices at most eight terms are multiples of $N/4$. Replacing $a^\circ$ by $a$ costs at most $24\max |q_i|$ in each row. Every $N$ consecutive rows visit all residues. This proves (6).

The [independent integer checks](roundcheck5.py) test the conditional-mean rule, the disjoint coefficients, the congruence for arbitrary lifts and the short-template ranks from §3. The logarithmic lower bound is a counting argument, not an inference from observed ranges.

# Two unequal runs in a substitution

Research draft. The word here is a word of **continued-fraction digits**. The base-5 expansion in [WITNESS5](../WITNESS5.md) is a different coding. No identification of its continued fraction with a substitution word is assumed.

## 1. Results

At each level choose positive integers $u_n,v_n$ and use
$$
 \sigma_n(a)=a^{u_n}b^{v_n},\qquad
 \sigma_n(b)=b^{v_n}a^{u_n}.
$$
Take the limit of $\sigma_0\cdots\sigma_{n-1}(a)$, with the rightmost substitution applied first. Code $a,b$ by two nonempty noncommuting blocks $U,V$ of positive digits. Call the resulting word $w$. A line over a word is admissible at $p$ if for its primitive row $\ell$ and the prefix products $P_i$ of the word,
$$
 \inf_{i\ge0,\ 0\ne z\in\mathbb Z^2} H(z)^2|\ell P_i z|_p>0.       \tag{1}
$$

* **Three lines.** For arbitrary directives at every prime, no word in the orbit closure of $w$ admits three distinct lines. In particular the ordinary base-5 lift $x$ of Lai–Sprang has $L_5(x)=0$ if its continued fraction shares arbitrarily long factors with $w$. This uses the three lines forced by the possible letters at the hole in [DIRECTIONS5, §2](../DIRECTIONS5.md#2-a-consequence-for-every-limit-of-the-continued-fraction).
* **One line.** Unbounded run lengths exclude even a single line. For constant $(u,v)$ with $p\nmid m=u+v$, a single line requires convergence of two explicit integer traces to $(0,0)$ in $\mathbb Z_p^2$. Failure of this convergence has finite certificates. If $u=v$, [LIMITS](LIMITS.md) already excludes every line at every prime by recoding.
* **Counting the remaining codings.** Fix unequal $u,v$, $p\nmid m$, and fixed positive lengths for $U,V$ with sum $s$. Among the noncommuting pairs with all $s$ entries in $[1,N]$, at most
$$
 O_{u,v,p,|U|,|V|}\big(N^{s-2}(1+\log N)^4\big)                 \tag{2}
$$
can pass the necessary trace convergence test. The proof is in [RUN-CURVE](RUN-CURVE.md). In particular two distinct single digits give at most a polylogarithmic number of exceptions. This count bounds an exceptional set from above. It supplies no example of an admissible line.

Whenever even a single line is excluded, every bounded-digit irrational whose continued fraction shares arbitrarily long factors with $w$ satisfies $d(K)=C_p=L_p=0$, by the limiting-cut argument in [LIMITS, §1](LIMITS.md#1-result) and [projective comparison](../../PROJECTIVE.md). The three-line conclusion by itself concerns a more restrictive configuration.

## 2. Words and limits

Uniform recurrence follows since each fixed factor is in a sufficiently long prefix tile, and both next-level tiles contain that prefix tile. The same holds from any starting level. Before coding there is no eventual period. Indeed, if $d$ is an eventual period, the subsequence at multiples of $m_n=u_n+v_n$ gives an eventual period $d/\gcd(d,m_n)$ one level up. Continuing would give a fixed period $d$ coprime to every late length. At an unequal level a common column in the two images would then force the entire periodic tail to be constant, since that column samples every phase. Both letters keep occurring. At an equal level the first and last columns are complementary, so shifting the periodic pattern by $m_n-1$ complements it. Iterating $d$ times is impossible since $d$ is odd. Noncommuting block coding preserves nonperiodicity by the prefix-code reduction of [LIMITS, §2](LIMITS.md#2-word-and-return-properties). The same section shows that any finite tuple of admissible rows on a word in the orbit closure transports back to $w$. Pairwise distances are preserved. Arbitrarily large $u_n$ or $v_n$ give arbitrarily high powers in this minimal language, excluded by [POWERS](POWERS.md). We henceforth take both sequences bounded.

Use $\pi_n(a)=a^{u_n},\pi_n(b)=b^{v_n}$ and $\tau(a)=ab,\tau(b)=ba$, so $\sigma_n=\pi_n\tau$. Group instead as $\pi_0(\tau\pi_1)(\tau\pi_2)\cdots$. Apply [RETURNS](RETURNS.md) with coding enlarged by $\pi_0$ and $D=\{a\}$. Indeed the images are now $(ab)^{u_{n+1}},(ba)^{v_{n+1}}$. A $ba$ occurs near the start since a $b$ occurs there one level higher. Applying another level gives $aa$ at a junction, then one further level gives $aba$. Thus $aa$ and $aba$ occur uniformly near the start at every level. Quotients between prefixes before the respective $a$'s recover $a$ and $ab$. The common-prefix condition follows from prolongability and lengths at least two.

Let $X_n,Y_n$ denote the original level-$n$ matrices, with coding understood. The recoded generators are $A_n=X_n^{u_n}, B_n=Y_n^{v_n}$. Suppress subscripts at one step and use a prime for the next level. Thus
$$
 X'=X^uY^v,\qquad Y'=Y^v X^u .                                \tag{3}
$$
Work first in the projective group and write $R$ for the image of the limiting compact group in RETURNS. Every limiting pair of $A_n,B_n$ belongs to and topologically generates $R$. For generation, modulo each fixed depth the legal prefix image contains $R$ at that depth and is contained in the group generated by the two letters. Pass to the joint limit. Likewise every limiting pair of $X_n,Y_n$ belongs to $R$ by (3) at the preceding level and generates it by taking powers. The two members are conjugate **in** $R$ since the preceding powers have limits in $R$.

For trace computations from level one use determinant-one lifts. Multiply the two original matrices at level one by the same $\lambda_1\in\{1,i\}$ with $\lambda_1^2$ their common determinant, then put $\lambda_{n+1}=\lambda_n^{u_n+v_n}$. This retains (3) exactly. We use $\mathbb Q_p(i)$ with $v_p(p)=1$ as needed. The traces are equal, and their complex absolute values tend to infinity.

Write $t=\operatorname{tr}X=\operatorname{tr}Y$, $w_0=\operatorname{tr}(XY)$ and
$$
 Z=X+Y-tI,\qquad J=X-Y,\qquad z=w_0-2,\qquad j=t^2-w_0-2 .
$$
Cayley–Hamilton gives $Z^2=zI$, $J^2=jI$, $ZJ=-JZ=YX-XY$. In particular $z,j$ are rational integers even for determinant $-1$ before normalization. Define $F_0=0,F_1=1,F_{k+1}(t)=tF_k(t)-F_{k-1}(t)$, $F_{-k}=-F_k$ and $T_k(t)=tF_k(t)-2F_{k-1}(t)$ for $k\ge1$. With $m=u+v$, direct multiplication gives
$$
 \begin{aligned}
 t'&=T_m(t)-F_u(t)F_v(t)j,\\
 Z'&=F_m(t)Z+F_{u-v}(t)J,\qquad J'=-F_u(t)F_v(t)ZJ,\\
 z'&=F_m(t)^2 z+F_{u-v}(t)^2 j,\qquad
 j'=-F_u(t)^2 F_v(t)^2 z j .                                 \tag{4}
 \end{aligned}
$$
For example $2X^u=T_u I+F_u(Z+J)$ and $2Y^v=T_v I+F_v(Z-J)$. Add and subtract the products in the two orders. Every squared $F$ is integral polynomial in $t^2=4+z+j$.

## 3. Three lines force uniformly rapid approach to a finite group

Suppose there are three distinct admissible rows over the same word. The projective prefix products have Assouad dimension zero by [ZOOM](ZOOM.md). Concretely, in any depth-$d$ ball there are only $\exp(o(k))$ classes at depth $d+k$, uniformly in $d$. It suffices to apply the estimate to each row and interpolate projectivities on the three lines, which loses a fixed number of places. The finite-orbit argument of [RETURNS, §2](RETURNS.md#2-the-limiting-group-and-a-finite-orbit) on each row makes $R$ finite. A projectivity fixing all three is the identity.

Let $h_n$ be the minimum over $X_n,Y_n$ of the projective depth of agreement with the nearest element of $R$, and $d_n$ the analogous value for $A_n,B_n$. Then
$$
 h_n\le d_n\le h_{n+1},\qquad h_n\longrightarrow\infty.
$$
All depths are finite since every positive digit product has infinite projective order. We need the following uniform estimate even with changing exponents,
$$
 \lim_{l\to\infty}\inf_{n\ge n_0}\frac{h_{n+l}-h_n}{l}=+\infty.        \tag{5}
$$

First prove it for the $d_n$. At each sufficiently late level one of the bounded legal prefix products is outside $R$ modulo $p^{d_n+1}$, since these prefixes generate the letters. Choose this prefix or the empty one. On levels with strictly increasing depths and separated by a fixed sufficiently large gap, concatenate these choices in descending order, expanding into lower levels. This is legal by the common-prefix condition, including the required next letter. At the *smallest* level where two lists differ, the higher products agree with members of $R$ modulo $p^{d_n+1}$. Exactly one of the two extended products there is still in that group modulo $p^{d_n+1}$. The common suffix preserves separation. Thus $k$ such levels yield $2^k$ actual prefix classes one place beyond the largest depth, in at most $|R|$ balls at the smallest depth. Taking every fixed number of distinct depths to ensure the gap, the number of distinct depths in any interval of length $l$ is $o(l)$ uniformly.

Next, plateaus have bounded length. Choose $a$ so large that $p^a$ classes at relative depth $a$ in a single ball are impossible. During a plateau of depth $d\ge2$, reduce the nested legal prefix sets modulo $p^{d+a}$. Each contains the image of $R$ and has cardinality at most $|R|p^{4a}$. A sufficiently long plateau forces identical sets at two levels spaced far enough to append each of the bounded legal prefixes at the lower level to any expanded legal prefix at the higher level. Thus this common set is closed under right multiplication by the short generators and, by finiteness, contains the group they generate. It contains a generator of depth exactly $d$ relative to $R$ and its quotient by a closest element of $R$. Indeed the group generated by the letters contains the whole legal set, so also the image of $R$. The quotient has depth exactly $d$ relative to identity. Its powers give $p^a$ distinct classes in one depth-$d$ ball. For a representative $I+p^d T$ with $T$ nonscalar modulo $p$, raising to the $p$th power increases this depth exactly by one, and a unit exponent leaves it unchanged. This contradicts the choice of $a$.

Bounded plateau length and sparsity of distinct depths imply (5) for $d_n$ and hence for $h_n$ by the sandwich. In particular there cannot be arbitrarily long late intervals with bounded average depth increment.

## 4. Finite groups cannot have this rate

For late $n$ let $(X_*,Y_*)$ denote the nearest pair of actual subsequential limits of the determinant-one lifts at that level. This is a finite list since the projective group $R$ is finite. The nearest pairs follow (3) exactly at late steps, by passing to subsequences fixing the input pair and exponents. Their entrywise depth is $h_n+O(1)$. Indeed closeness projectively to a fixed determinant-one lift gives agreement up to a near-unit scalar whose square is close to 1. Taking the sign of the actual limit loses at most $v_p(2)$ places in the scalar. All comparisons here and below are uniform because the list is finite.

If $R$ is noncyclic, [the finite inverse calculation](RUN-JACOBIAN.md) gives $h_{n+1}\le h_n+O(1)$. It uses
$$
 w_0'=T_u(t)T_v(t)t'-T_u(t)^2-T_v(t)^2+2
$$
to recover $t$ locally. Its derivative with $t'$ held fixed is nonzero at every allowed transition. This already contradicts (5).

If $R$ is trivial, the two limits at each step are the same scalar $\pm I$, by conjugacy using (3). Normalize to $I$ by a common sign. Write $a_n=\max(\|X-I\|_p,\|Y-I\|_p)$. Since $Y'=X^{-u}X'X^u$, one has
$$
 \|X'-Y'\|_p\le a_n\|X'-I\|_p.
$$
Thus $X-Y=o(a_n)$ at late levels, and $X'-I=m(X-I)+o(a_n)$ with $\|X-I\|_p=a_n$. The nonzero integers $m$ come from a fixed finite list. The depth increment is bounded, again impossible.

In the remaining cyclic case each limiting pair consists of the same matrix $B$. Indeed the preceding limiting powers belong projectively to $R$, and lifts of elements of a cyclic group commute. Its projective order is $q=|R|>1$, and $\gcd(q,m)=1$ at every late step since $B^m$ must still generate. Write $t_*=\operatorname{tr}B$ and $b=t-t_*$. This error never vanishes at late steps since the actual traces grow in complex absolute value and the finite-order traces are bounded. The matrix $Z_*=2B-t_*I$ is invertible. Also $F_m(t_*)\ne0$, since $B^m$ is nonscalar, and $T_m'(t_*)=mF_m(t_*)\ne0$.

At every step with $q\nmid u$ and $q\nmid v$, both $F_u,F_v$ are nonzero at $t_*$. In (4) one first has $\|J\|_p\ll \|J'\|_p$. Then
$$
 |b|_p\ll |b'|_p+\|J\|_p^2,\qquad
 \|Z-Z_*\|_p\ll \|Z'-Z_*'\|_p+|b|_p+\|J\|_p .
$$
Thus the inverse loses bounded precision. By (5) there must be steps with $q\mid u$ or $q\mid v$ at bounded gaps.

At each such step $F_u(t)F_v(t)=O(|b|_p)$ in norm, while $j=O(\|J\|_p^2)$. The first and third identities of (4) imply
$$
 |b'|_p=|m F_m(t_*)|_p |b|_p,\qquad
 \|J'\|_p=o(|b'|_p).                                          \tag{6}
$$
The first equality uses the strict ultrametric inequality once the nonlinear corrections are smaller than the linear term. The same two estimates hold at the next step whenever the input satisfies $\|J\|_p=o(|b|_p)$, even when neither exponent is a multiple of $q$. Since the gaps are bounded, they hold eventually everywhere. The trace valuation is therefore $O(n)$, so $h_n=O(n)$, contradicting (5). This proves the three-line result.

## 5. What survives for one line

Fix $u,v$ with $p\nmid m$. Suppose a line is admissible and let $E$ be its finite orbit under $R$. Each point is admissible for the same word by [RETURNS, §2](RETURNS.md#2-the-limiting-group-and-a-finite-orbit). Thus $|E|\le2$.

We will use one part of (6) independently of (5). **A nontrivial finite cyclic group with $q\mid u$ or $q\mid v$ is impossible** here. In this case the first equality of (6) holds at every late step. Moreover $F_m(t_*)$ is a unit. Indeed choose $l$ with $m^l\equiv1\bmod q$. The product of the $l$ successive $F_m$ values along $B,B^m,\ldots$ is $F_{m^l}(t_*)=\pm1$ by the eigenvalue formula. All factors are integral over $\mathbb Z_p$. As $m$ is a unit, the nonzero errors $b$ could never tend to zero.

If $|E|=2$, both generators in any limiting pair interchange the two points, by conjugacy and transitivity. Such a projectivity is an involution. If $m$ is even both outputs fix the points. If $m$ is odd the two outputs are equal projectively to the same involution, so $R$ is cyclic of order 2 with one exponent even. Both alternatives are impossible.

For a singleton, the [rank-one derivative argument](../DIRECTIONS5.md#4-a-test-for-a-single-direction-when-the-incidence-matrix-has-rank-one) makes the derivative character of $R$ finite. For this application one can take the same limiting group and depths as there using stationary return words, by [JACOBIAN, §2](JACOBIAN.md#2-passing-between-binary-letters-and-returns). The two constructions have identical projective groups, since each is generated by any limiting pair of the original matrices. The common derivative $\chi$ of each pair generates the character image of order $q$, and $\chi^m$ does too. If $q>1$ and $q$ divides an exponent, the corresponding power is scalar. The two next generators coincide, so $R$ itself is finite cyclic of order $q$, already excluded. Otherwise for $q>1$ the [displacement derivative](JACOBIAN.md#1-matrices-acting-on-small-balls) has determinant
$$
 (1+\chi+\dots+\chi^{u-1})(1+\chi+\dots+\chi^{v-1})(\chi^m-1)\ne0 .
$$
This bounds all late displacement increments, impossible by [branching](RETURNS.md#4-what-growth-is-necessary) and the binary depth comparison.

Consequently $\chi=1$. All limiting projectivities are unipotent or trivial and fix the same line. They commute, so the next limiting pair has equal lifts with trace $\pm2$. Every limiting pair has a predecessor. It follows that
$$
              (z_n,j_n)\ \longrightarrow\ (0,0)\quad\text{in }\mathbb Z_p^2.     \tag{7}
$$
These coordinates are the ones in (4), computed at each level from level one onward. This is the promised necessary test.

For example, if $p=2$ or $p\equiv3\bmod4$, and $m$ and $u|U|+v|V|$ are odd, (7) is impossible. Every original matrix has determinant $-1$, so $t^2$ is a negative square and cannot approach 4. At an odd prime reduce modulo $p$. At 2 use the impossibility of a square congruent to 12 modulo 16. In particular **all pairs of distinct single digits work at 2 for odd $m$**. For a general finite test, iterate (4) modulo $p^k$. Failure ever to reach the origin at any one such modulus precludes (7). A much faster version follows from [the stable curve](RUN-CURVE.md#1-the-necessary-curve).

When $u=v=r$, the recoding of §2 uses the constant pair $(ab)^r,(ba)^r$ with blocks $U^r,V^r$, still noncommuting. This explains the unconditional conclusion from [LIMITS](LIMITS.md). Nothing above asserts that (7) suffices for an admissible row.

## 6. Finite checks

[The exact checker](run_check.py) uses $G_k=F_k(t)^2$, with $G_0=0,G_1=1$ and $G_{k+1}=(t^2-2)G_k-G_{k-1}+2$. It checks the first failed precision by doubling the modulus exponent after entering the origin modulo $p$. For a direct comparison, the test suite multiplies the two original signed-determinant matrices at every step and compares all 2,132 resulting trace pairs to (4).

Run `python -B lifting/substitutions/run_check.py --scan` from the project directory for the [log](run_check.txt). Here $1\le u<v\le10$, $p\nmid u+v$ and the two ordered single digits are distinct and in $[1,64]$. Every tested case fails a necessary congruence and therefore excludes an admissible row subject to the draft proof. The last column is the largest **first** failing precision over the entire indicated sample.

| $p$ | Run pairs | Codings tested with runs | Depth |
|---:|---:|---:|---:|
| 2 | 25 | 100,800 | 4 |
| 3 | 30 | 120,960 | 19 |
| 5 | 36 | 145,152 | 13 |
| 7 | 39 | 157,248 | 17 |
| 11 | 40 | 161,280 | 11 |
| 13 | 41 | 165,312 | 15 |

For example at $p=5$ with $u=2,v=4$ and single digits $1,12$, the level-nine pair is $(4\cdot5^{12},0)\bmod 5^{13}$. It disappears modulo $5^{12}$ but cannot converge in $\mathbb Z_5^2$ by [the exact difference identity](RUN-CURVE.md#1-the-necessary-curve). The larger precision matters.

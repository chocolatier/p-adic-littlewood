# Substitution words as limits of continued fractions

**Research draft.** The main claim below uses the uniform simultaneous approximation bound in [ZOOM.md](ZOOM.md). The quadratic-line exclusion also has [an elementary proof](../../QUADRATIC-ROWS.md). The claim has not been independently refereed or formalized. The purpose is to test the projective obstruction in [PROJECTIVE.md](../../PROJECTIVE.md) when the real continued-fraction coordinate has a specified limiting language. No assertion of priority is intended.

## 1. Result

For $r\ge1$ let
$$
 \tau_r(a)=(ab)^r,\qquad \tau_r(b)=(ba)^r.
$$
Take **any sequence** $r_0,r_1,\ldots$ of positive integers. Form the word $s$ with successive prefixes $\tau_{r_0}\tau_{r_1}\cdots\tau_{r_{n-1}}(a)$, composing functions from right to left. Replace $a,b$ by nonempty finite blocks $U,V$ of positive continued-fraction digits, with $UV\ne VU$, and denote the result by $w$.

**Claim.** For every prime $p$, every primitive $p$-adic row $u$, and every word $w'$ in the shift-orbit closure of $w$, the prefix products $P_j(w')$ satisfy
$$
 \inf_{j\ge0,\ 0\ne z\in\mathbb Z^2} H(z)^2 |uP_j(w')z|_p=0 .
\tag{1}
$$
In particular, if the continued fraction of a bounded-digit irrational $x$ contains arbitrarily long factors in common with $w$, then
$$
 d(K)=0,\qquad \inf_{k\ge0}c(p^kx)=0,\qquad
 \sup_{k\ge0}\limsup_i a_i(p^k x)=+\infty .
$$
Here $K$ is the compact set of limiting denominator rows and $c(y)=\liminf_{d\to\infty}d\|dy\|$. For the implication, move halfway along each common factor to obtain cuts tending to infinity with matching lengths still tending to infinity. Take a joint subsequential limit of the words and rows. A positive $d(K)$ would give one lower bound valid at every fixed forward shift of that limit, contrary to (1). Apply [the projective comparison](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). Unbounded digits already give $\inf_k c(p^kx)=0$. These conclusions also imply the ordinary homogeneous conjecture for this $x$.

The distinction between a continued fraction and its **limits** is essential. A recurrent tail already suffices by [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 3.3](https://arxiv.org/pdf/1405.5545#page=7). A limit can come with an arbitrary irrational row. [Badziahin, Theorems 2–4](https://arxiv.org/pdf/1406.3594#page=5) treats Sturmian limit words and several recursive cases. [Peronvuo's December 2026 AI-assisted preprint](https://hexagonmath.org/pdf/2612.10101v1) treats the case $r_n=1$ throughout. Its use of three returns, a traceless matrix and independently chosen prefixes motivates this argument. The finite-group and depth argument here handles changing $r_n$ without any special order-three or small-prime analysis. The [last section](#5-an-example-separate-from-the-earlier-families) explains why even constant $r_n=3$ goes beyond straightforward coding of the earlier examples.

## 2. Word and return properties

If the $r_n$ are unbounded, $w$ contains arbitrarily high powers of the blocks $\phi\tau_{0,n}(ab)$, so the [uniform power bound](POWERS.md) suffices once nonperiodicity and recurrence have been checked below. The argument using a finite substitution list is only needed for bounded directives.

Write $s_n$ for the word formed from the directive starting at $r_n$, so $s_n=\tau_{r_n}(s_{n+1})$. The sets in [the return lemma](RETURNS.md) can be taken with $D=\{a\}$. Indeed $\tau_{n,m}(a)$ is a prefix of length at least $2^{m-n}$. For bounded directives every $s_n$ has occurrences of both $aa$ and $aba$ at bounded initial positions uniformly in $n$. A $ba$ is visible in the image of a $b$, and $b$ is present by the second position. Applying one more level to $ba$ gives $aa$ at the junction, and applying another level to $aa$ gives $aba$ at the junction. These constructions use a bounded number of substitutions of bounded length. The legal prefixes before the first and last letters of $aa$ give $a$ by taking the quotient. Those for $aba$ give $ab$. Together they generate the free group.

Each $s_n$ has infinitely many changes of letter. Equal adjacent letters occur infinitely often and only across the boundaries between its length-$2r_n$ tiles. Thus an eventual period would be divisible by $2r_n$, and reading the first letter of each tile would give an eventual period smaller by that factor for $s_{n+1}$. Iteration is impossible. A coding by noncommuting blocks preserves non-eventual-periodicity in this binary situation. Indeed for a prefix code any eventually periodic output would have an eventually periodic input by following the finitely many phases in the periodic part. When one block is a prefix of the other, say $V=UW$, recode $a,b$ as $a,ab$ and use the shorter noncommuting pair $U,W$. An eventually periodic intermediate sequence decodes to an eventually periodic input by reading the gaps between consecutive $a$'s. Induct on total block length. This is also the elementary coding argument in [Peronvuo, §4](https://hexagonmath.org/pdf/2612.10101v1#page=4).

The word is uniformly recurrent. Any fixed factor is contained in a coded prefix tile of some level. Both types of tile one level later contain this tile, and those two lengths are fixed. Consequently a word in the shift-orbit closure has shifts converging back to $w$. If it admitted a row satisfying a uniform positive lower bound in (1), take the limit of the corresponding shifted rows along such a subsequence. The same bound would hold on $w$ by closedness. It suffices to treat $w$.

## 3. Matrix calculation

Suppose (1) fails. Use the finite orbit $E$, compact group $R$ and displacement depths $\delta_n$ of [RETURNS.md](RETURNS.md). Denote the two level-$n$ transfer matrices by $X_n,Y_n$ in reading order. For $r=r_n$ the recursion is
$$
 X_{n+1}=(X_nY_n)^r,\qquad Y_{n+1}=(Y_nX_n)^r.
$$
From $n=2$ onward these are positive integral matrices of determinant one and common trace $t_n>2$. Omit subscripts at one level and use a prime to indicate the next level. Define
$$
 v=\operatorname{tr}(XY),\qquad Z=X+Y-tI,\qquad J=X-Y.
$$
Set $F_0=0$, $F_1=1$, $F_{r+1}(v)=vF_r(v)-F_{r-1}(v)$ and $T_r(v)=vF_r(v)-2F_{r-1}(v)$ for $r\ge1$. A determinant-one matrix $B$ of trace $v$ satisfies $B^r=F_r(v)B-F_{r-1}(v)I$. Also $\frac{d}{dv}T_r(v)=rF_r(v)$, seen by substituting $v=\lambda+\lambda^{-1}$ and then using the polynomial identity. Cayley–Hamilton gives
$$
 \begin{aligned}
 Z^2&=(v-2)I, & ZJ&=YX-XY,\\
 t'&=T_r(v), & Z'&=t F_r(v) Z,\\
 J'&=-F_r(v) ZJ, &
 v'-2&=t^2 F_r(v)^2(v-2).
 \end{aligned}
\tag{2}
$$
For the sum identity use $XY+YX=t(X+Y)+(v-t^2)I$. Consequently $Z_n=c_n Z_2$ with $c_2=1$ and $c_{n+1}=t_nF_{r_n}(v_n)c_n$. These integers are nonzero, since the traces exceed two and $F_r(v)>0$ for $v>2$. The ordinary traces $t_n$ grow without bound, for the digit lengths grow and all digits are positive.

## 4. Two alternatives

**The valuations of $c_n$ are unbounded.** They are nondecreasing, so $Z_n\to0$, $v_n\to2$ and $J_n\to0$ by (2). Also $t_n\to2$ since $T_r(2)=2$ and the set of $r$ is finite. Thus $X_n,Y_n\to I$. The limiting permutations on $E$ are eventually the identity. The ratio of the next $c$ to the current one tends to $2r_n$ in the sense that its difference from $2r_n$ tends to zero. Its valuation is eventually $v_p(2r_n)$, by $F_r(2)=r$. In particular $v_p(c_n)=O(n)$.

For a primitive representative $u$ of the initial line, $\det(u,uZ_2)\ne0$ since $Z_2$ is nonscalar integral and the line is neither rational nor quadratic. Hence
$$
 \delta_n\le v_p\det(u,uZ_n)=v_p(c_n)+O(1).
$$
For clarity, an upper bound linear in $n$ by itself might leave sparse distinct depths. Here the jumps are also bounded. For large $n$, (2) gives $\nu_{\min}(J_{n+1})\ge \nu_{\min}(J_n)+v_p(c_n)$, where $\nu_{\min}$ is the minimum entry valuation. Thus $\nu_{\min}(J_n)-v_p(c_n)\to+\infty$, since the increments of $v_p(c_n)$ are bounded and its values diverge. Now $2X_n=t_nI+c_nZ_2+J_n$ and the corresponding identity for $Y_n$ with $-J_n$ give
$$
 \delta_n=v_p(c_n)+O(1).
$$
For the lower bound use integral primitive rows representing $E$ and the fixed loss $v_p(2)$. Bounded jumps contradict [the branching estimate](RETURNS.md#4-what-growth-is-necessary).

**The valuations of $c_n$ are bounded.** They stabilize. Thus $t_n,F_{r_n}(v_n)$ are eventually units, and $v_p(v_n-2)$ is constant by $Z_n^2=c_n^2 Z_2^2$. The orbit $E$ has at least three elements. Otherwise at any joint limit $(X_*,Y_*)$ both matrices would preserve a set of at most two lines. Interchanging two distinct lines forces trace zero. Hence both fix $u$, making it an eigenline of $Z_*=c_* Z_2$ for some $c_*\ne0$, impossible as above.

Now $R$ is finite. The kernel of its action on three or more lines consists of scalar matrices, and determinants in $R$ are $\pm1$. Thus the set of limiting pairs is finite. Denote the nearest limiting pair to $(X_n,Y_n)$ for large $n$ by $P_n^*=(X_n^*,Y_n^*)$ and their depth of agreement entrywise by $h_n$. This is finite eventually since $t_n$ grows over the reals. The next nearest pair is the image of $P_n^*$ by the same recursion with $r_n$. To see this, pass to any infinite subsequence where the nearest limiting pair and $r_n$ are fixed. By continuity its image is the next limit, and separation of the finite set forces this choice eventually.

We have $\delta_n=h_n+O(1)$. One direction follows from entrywise congruence. For the other, $X_n(X_n^*)^{-1}$ is close to $I$ and fixes at least three distinct projective rows modulo $p^{\delta_n}$. By interpolation of the binary quadratic $y\mapsto\det(y,yX_n(X_n^*)^{-1})$ it is scalar modulo $p^{\delta_n-O(1)}$, as in [ZOOM.md](ZOOM.md). The determinant is one, and the scalar approaches 1, so this gives agreement with $I$ with at most an additional $v_p(2)$ loss. The same holds for $Y_n$.

Finally the recursion has a local inverse with a bounded loss of precision at each of the finitely many limiting transitions. Indeed $t'=T_r(v)$ recovers $v$ locally since $rF_r(v)\ne0$ at the limit. Directly, the difference quotient tends to this nonzero derivative. Next
$$
 t^2=\frac{v'-2}{F_r(v)^2(v-2)}
$$
recovers $t$ locally since $2t\ne0$. The equations for $Z',J'$ recover $Z,J$ since $tF_r(v)\ne0$ and $Z^2=(v-2)I$ is invertible. These operations are Lipschitz in small neighborhoods over $\mathbb Q_p$ with a constant depending only on the finite collection of limiting transitions. This proves $h_{n+1}\le h_n+O(1)$, so $\delta_n$ again has bounded jumps, contradicting the branching estimate. The two alternatives exhaust the possibilities and prove (1).

## 5. An example separate from the earlier families

Take $a\mapsto ababab$, $b\mapsto bababa$ and the one-digit coding $a=1,b=2$. Write $s$ for the resulting word. At each level, a sufficiently long factor determines the starting position modulo $6^k$ for each fixed $k$. For $k=1$ find equal adjacent letters. They occur with bounded gaps and only across boundaries, revealing the phase modulo 6. Given that phase, read the complete tiles in the factor. Their first letters form a long factor one level higher, so induction recovers the starting phase modulo $6^k$. The same property holds throughout the orbit closure by passing to limits. In particular neither large powers of one fixed word nor a Sturmian language can occur as limits here. For Sturmian words one can alternatively use the fact that the factor complexity of $s$ exceeds $n+1$ for all large $n$. It already has all four two-letter factors, and the complexity of an aperiodic word is strictly increasing.

This phase property also defeats two hypotheses in [Badziahin's Theorems 3 and 4](https://arxiv.org/pdf/1406.3594#page=6).

* In Theorem 3, the oldest unknown must occur an odd number of times in the concatenation rule. Otherwise replacing its matrix $X$ by $-X$ preserves the product and violates uniqueness. Thus the length recurrence is invertible modulo every $2^k$. The successive nested prefixes give returns of lengths tending to infinity with common prefixes tending to infinity, since the appended part starts with an earlier nested prefix. For each fixed $k$ the lengths must eventually all be divisible by $6^k$, impossible by invertibility modulo $2^k$ and fixed positive initial lengths.
* In the bipartite graph of Theorem 4, an edge joining two consecutive length-$n$ factors determines their phases modulo $6^k$ for $n$ large enough. The second phase is the first plus $n$, so there are at least $6^k$ components. The count is unbounded.

Finally $s$ does not share arbitrarily long factors with **any** fixed nonerasing block coding of Thue–Morse. For such a coding by $U,V$, group pairs in Thue–Morse to get a constant-length coding by $UV,VU$, of length $h=|U|+|V|$. Every factor frequency in this coding has denominator dividing $3h\,2^j$ for some $j$. Indeed the Thue–Morse pair frequencies for $aa,ab,ba,bb$ are $1/6,1/3,1/3,1/6$: each level contributes the internal alternating pairs and the boundaries of the preceding level. More explicitly the pair-frequency vector for a prefix of length $N$ is, up to $O(1/N)$, the sum of $(0,1/4,1/4,0)$ and half the previous vector at $\lfloor N/2\rfloor$ permuted by complementing the first letter. Letter frequencies are $1/2$ by pairing. The contraction gives the displayed limit. At sufficiently large $j$, the factor at an offset in a length-$h2^j$ tile is determined by the type of two consecutive tiles. Average over offsets and the four pair frequencies.

If arbitrarily long common factors existed, the two uniformly recurrent words would have the same language. For a fixed $k$ group all factors of one sufficiently long length by starting phase in $s$. Consecutive phases must advance by one throughout the coded Thue–Morse word as well, by equality of languages. The sum of frequencies in each group is therefore $1/6^k$, impossible for large $k$ by the denominator bound. This separation concerns the listed hypotheses and does not claim that no other theorem could cover this example.

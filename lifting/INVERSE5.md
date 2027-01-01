# The inverse orbit is dense at 5

Here the [inverse formula](SCALES5.md#a-second-inverse-description) produces a real number for which carry propagation **does** give a zero liminf. We also get arbitrarily good products on the periodic rational blocks with a fixed inverse multiplier. Putting back the very next omitted layer destroys this particular family for the ordinary real Lai–Sprang lift. The [general obstruction](FINITE5.md) explains the size of the gap.

## 1. The two limits of the inverse formula

Keep $N=2^k$, $Z=5^N$, $D=Z^4-1$, $A=W(2N,4N)$, $g=3N$, $L=D/g$, $I=(A/g)^{-1}\bmod L$ and $\beta_k=I/L$. Use $V_j$ from [SCALES5, (9)–(10)](SCALES5.md#2-the-rational-blocks-are-related-across-scales). Put
$$
 C=208\cdot641\cdot193\cdot73,\qquad
 G_0=36C/641,\quad G_1=36C/386,\quad G_2=18C/146 .
$$
Define the rational number
$$
 B_k=\sum_{i=0}^{k-1}\frac{4^i G_{j(i)}V_{j(i)}(5^{2^i})}{5^{4\cdot2^i}+1},\quad
 j(i)=\begin{cases}0&i\le k-3,\\1&i=k-2,\\2&i=k-1.\end{cases}
$$
Then $B_k+C\beta_k$ is an integer. In particular $L B_k$ is integral. On the real side
$$
  B=G_0\sum_{i\ge0}\frac{4^i V_0(5^{2^i})}{5^{4\cdot2^i}+1}.
$$
The first change is at $i=k-2$, giving
$$
 B_k-B=(24G_1-50G_0)4^{k-2}5^{-N/4}+O(N^2 5^{-N/2}).             \tag{1}
$$
This follows by expanding each rational term at infinity.

In $\mathbb Z_5$ remove the constant terms first. The result is
$$
 B_k\equiv B_*+V4^{k-2}\pmod {5^{N/4}},\qquad
 B_*=\frac{20G_0}{3}
   +G_0\sum_{i\ge0}4^i\left(\frac{V_0(5^{2^i})}{5^{4\cdot2^i}+1}+20\right),
\qquad
 V=-20G_0/3-23G_1-92G_2=-26039109408.                           \tag{2}
$$
The series converges since its $i$th corrected summand is divisible by $5^{2^i}$. For the constants, sum $-20G_0\sum_{i<k-2}4^i$ and add the two final constants $-23G_1 4^{k-2}-23G_2 4^{k-1}$. In particular $V$ is a 5-adic unit. While $B_k$ converges in the reals, its 5-adic residues move through two full residue classes modulo 5. Indeed $v_5(16^d-1)=1+v_5(d)$ for $d\ge1$ by the binomial expansion, so the even and odd powers of 4 separately fill all lifts of their residues modulo 5.

## 2. A carry construction on the limiting real number

**Claim.** The orbit $\{5^s B\bmod1:s\ge0\}$ is dense. Along an explicit sequence of powers $q=5^s$,
$$
              q|q|_5\|q B\|\ll 1/\log\log q.                        \tag{3}
$$
In particular $B$ is irrational. Every real accumulation point of $\beta_k$ also has dense orbit and zero liminf.

Write $B=\sum_{n\ge1} b_n5^{-n}$ by expanding the rational terms. These are unbounded signed **integer** coefficients before carrying. For every nonzero integer $n$, including negative indices for later use, put
$$
 b_n=G_0\sum_{i=0}^{v_2(n)}4^i f(n/2^i),\qquad
 (f(1),\ldots,f(8))=(50,125,-8,-20,-50,-125,8,20)
$$
with $f$ extended periodically. Absolute convergence for positive indices follows from $|b_n|\ll n^2$. For $n=2^m$ with $m\ge2$ one obtains
$$
 b_n=G_0\left(\frac{3860}{3}\,4^{m-2}-\frac{20}{3}\right).           \tag{4}
$$
Indeed the top three terms are $50\cdot4^m+125\cdot4^{m-1}-20\cdot4^{m-2}$, times $G_0$, and the earlier terms use $f(8)=20$.

For $0<|j|<n/4$ one has $b_{n+j}=b_j$. In every contributing summand $2^i$ divides $j$ and $n/2^i$ is divisible by eight. Thus for $2\le h<n/4$,
$$
 5^{n-h} B\ \equiv\
 \frac{b_n+\sum_{j=1}^{h-1}5^j b_{-j}+B+O(n^2 5^{-n/4})}{5^h}
                 \pmod1 .                                        \tag{5}
$$
Terms before position $n-h$ are integral, and the positive tail beyond the agreement interval gives the displayed error. This formula keeps the carry coming from the entire tail $B$.

The coefficient of $4^{m-2}$ in (4) has valuation exactly one. For fixed $h$ the possible $b_n$ modulo $5^h$ therefore include an entire class modulo 25 with all its lifts, already at one parity of $m$. For any target on the real circle, fix $h$ and take the nearest grid point in (5) using this class, ignoring the vanishing error. To realize its residue, solve one congruence $16^r\equiv a\bmod5^{h-1}$ with $a\equiv1\bmod5$. One may start at $r=0$ modulo 1 and lift by one base-5 digit at a time, since $v_5(16^{5^j}-1)=j+1$. Thus there are arbitrarily late such $m$ and one may take $h+10\le m\le h+12+2\cdot5^{h-2}$. The resulting distance is $O(5^{-h})$ for every target. Taking the target zero and using $\log\log(5^{2^m-h})\ll m$ proves (3).

For an accumulation point $\beta$ we have $C\beta+B\in\mathbb Z$ by (1). The estimate (3) transfers with $q$ multiplied by the fixed integer $C$. For density, the orbit closure of $\beta$ is a compact set whose image under multiplication by $C$ is the full circle. Its finitely many translates by multiples of $1/C$ cover the circle. Thus it contains an interval, since a finite union of closed sets with empty interior has empty interior. Its forward invariance under multiplication by 5 proves density.

## 3. There are exactly 288 real limits

Let $M_k=B_k+C I/L$. The integer $M_k$ is determined by $M_k\bmod C$ for $k\ge8$, since $0<I<L$ and
$$
  2634425397.113<B_k,B<2634425397.115.
$$
For this interval it suffices to sum the first five terms for $B$ exactly. Terms with $i\ge5$ in either expression are bounded by $10^{11}4^i5^{-2^i}$, with sum less than $10^{-8}$. The following gives the residues of $M_k$. Every calculation with a unit denominator is in the indicated local ring.

* **Modulo 16.** Write $u_k=(5^{2^k}-1)/2^{k+2}$, which is odd and constant modulo 16 from $k=3$ since $u_{k+1}=u_k+2^{k+1}u_k^2$. Then $L/16=u_{k+2}/3$. Write $a_k=A_N/(3N)$ where $A_N=W(2N,4N)$. By [the doubling identity](SCALES5.md#2-the-rational-blocks-are-related-across-scales), using $K(1+x)=3x-x^3$, we get $a_{k+1}\equiv a_k+2u_k\bmod16$ for $k\ge3$. The term multiplying $a_k$ is $(Z^4+1)Z^2/2\equiv1\bmod16$, and the modulus before dividing by $6N$ has 2-valuation $k+5$. Here $B_k\equiv0\bmod16$ by the displayed denominators in §1. Thus $M_k\equiv (C/16)3/(u_{k+2}a_k)\bmod16$, of period dividing 8.
* **Modulo 13.** Here $a_k\equiv11$, $L/13\equiv16$ by expanding $(5^4)^N$ modulo $13^2$, and $B_k\equiv0$. Therefore $M_k\equiv(C/13)/(11\cdot16)$.
* **Modulo 641.** We have
$$
 a_k\equiv P_0(5^8)/96,\qquad L/641\equiv(5^{64}-1)/(48\cdot641),
$$
by (9) of SCALES5 and the binomial expansion of $(5^{64})^{N/16}$. Both residues are units. Add $(C/641)/(a_k(L/641))$ to the terms of $B_k$ with $0\le i\le k-3$. The other terms vanish modulo 641. At $i=3$ first cancel 641 from numerator and denominator, as proved in [the shared-factor check](SCALES5.md#a-second-inverse-description). For $i\ge6$ all remaining terms are $4^i G_0 V_0(1)/2\bmod641$. As $V_0(1)=147$ and the order of 4 modulo 641 is 32, the residue distinguishes all $k\bmod32$.
* **Modulo 193 and 73.** Here $L$ is a unit, and only terms $i=k-2$ and $i=k-1$, respectively, remain from $B_k$. The orders of 5 are 192 and 72, and the orders of 4 are 48 and 9, respectively. Thus the periods divide 48 and 18. Modulo 73 the residues for $k=8,\ldots,25$ are
$$
 (25,38,70,11,59,37,54,12,49,15,34,4,67,23,27,47,53,32).
$$
They distinguish all $k\bmod18$.

In the first three computations $I$ reduces to $a_k^{-1}$ at the required modulus because that modulus divides $L$. Since $\operatorname{lcm}(8,32,48,18)=288$ and already $\operatorname{lcm}(32,18)=288$, these residues prove
$$
 M_{k+288}=M_k,\quad
 \beta_{k+288j}\longrightarrow (M_k-B)/C
 \quad\text{with exactly 288 distinct limits}.                     \tag{6}
$$
Meanwhile each such progression still allows all lifts of one 5-adic residue in (2), since $v_5(4^{288}-1)=1$. Thus even fixing a real limit does not determine a single 5-adic phase.

## 4. Forcing a backward gain with the least possible remainder

The shift here is in the same direction as the one in the original 21,696,637 calculation. It is possible to impose **any prescribed depth** with $r=-g=-3N$, the smallest possible nonzero magnitude. The cost is a multiplier of order $D/(3N)$.

Take $k=10+288n$, $d=L-I$. Then $A d\equiv-g\bmod D$. Since $M_{10}=3557224443$ we have $d/L=1-\beta_k\to 0.50874656\ldots$ along this progression. Put $H=V+72C=109209880416$. For $1\le h\le N/4$, (2) gives the exact test
$$
 \begin{aligned}
 5^h\mid 2d-g
 &\iff C(1-\beta_k)-Cg^2/(2D)\equiv0\bmod5^h\\
 &\iff B_*+C-M_{10}+H4^{k-2}\equiv0\bmod5^h .                    \tag{7}
 \end{aligned}
$$
Here $D\equiv-1$, $g^2/2=72\cdot4^{k-2}$ and $2L,C$ are units at 5. The constant $B_*$ is zero modulo 5. At depth one (7) holds for every $n$. At depth $h$ it specifies precisely one class $n\bmod5^{h-1}$ by the same lifting calculation as §2, using $4^{288}$ in place of 16. One may realize exact depth $h$ by avoiding the one further lift, taking $k$ large enough for the test at $h+1$.

Thus for unbounded $h$ choose $k$ by (7), with $k>h+2$. The multiplier $d$ is a unit because $2d\equiv g\bmod5$. At the shift $s=2N-h$ there is an integer center $c$ with
$$
 d Y_{N,h}-c=\frac{-g}{5^h D},\qquad
 \boxed{\quad d\|dY_{N,h}\|=(1-\beta_k)5^{-h}\ \longrightarrow\ 0 .\quad}    \tag{8}
$$
In particular **removing the size cutoff** in [SCALES5, (6)](SCALES5.md#1-a-finite-minimum-converging-to-the-exact-liminf) gives a liminf of zero even when one explicitly excludes the exact rational vector $r=0$.

At the true $X_s$ the same center is still nearest. Indeed $|(-g+d\epsilon_N)/(5^h D)|\to0$. Both terms are negative, and by [the first omitted layer](FINITE5.md)
$$
 \boxed{\quad
 d\|dX_s\|=(1-\beta_k)5^{-h}
  +(1-\beta_k)^2\,\frac{5^{N-h}}{9 N^2}(1+O(5^{-N}))
     \ \longrightarrow\ +\infty .\quad}                            \tag{9}
$$
This family answers the congruence question for all depths but fails completely in real size. Multiplying $d$ by $5^s$ leaves exactly (9) as the ordinary $5$-adic Littlewood product. For a new family it is necessary to control both the residue and the omitted layer, as quantified by [FINITE5, (3)](FINITE5.md).

## 5. How fast can this particular backward gain grow?

The same method also gives an upper bound. For $0\ne R\in\mathbb Z$ and an integer $P$, put $d=I R-LP>0$, $r=gR$. Suppose $|P|+|R|=5^{o(N)}$. Any admissible backward depth $t\le N$ satisfies
$$
 t\le 2\log_5 H_0+O\big(\sqrt{\log H_0}\big),
 \qquad H_0=3+N^2|R|+|P|.                                        \tag{10}
$$
In particular in (7) the maximum depth is at most $(4+o(1))\log_5 N$, whereas the infinite tail in (9) would require depth close to $N$.

To see this, the congruence $5^t\mid2d+gR$ and (2) imply
$$
 R B_*-\big(R M_k-C P-R H4^{k-2}\big)\equiv0\bmod 5^{\min(t,N/4)} .
$$
The integers in parentheses and the coefficient $R$ have magnitude $O(H_0)$. We prove
$$
 |b B_*-a|_5 \ge J^{-2}\exp\big(-K\sqrt{\log J}\big),
 \qquad J=\max(3,|a|,|b|),\quad (a,b)\ne(0,0).                     \tag{11}
$$
Since $\log H_0=o(N)$, (11) proves (10).

For (11) use the Laurent series
$$
 F(T)=\sum_{i\ge0}4^i\frac{20+50T^{2^i}+125T^{2\cdot2^i}-8T^{3\cdot2^i}}{T^{4\cdot2^i}+1}.
$$
It satisfies $B_*=20G_0/3+G_0 F(1/5)$, where the evaluation is in $\mathbb Q_5$. It suffices to prove (11) for $F(1/5)$, by clearing fixed denominators. Its coefficients at $T^{-j}$ are $O(j^2)$ by summing the geometric weights through $v_2(j)$. For every nonzero rational polynomial $Q$ of degree $l$,
$$
                 j(QF)\le l+8 .
$$
Here $j$ denotes the first strictly negative index. For completeness, run the [sign subtraction in the field lemma](README.md#4-a-word-giving-the-contrast-in-every-odd-characteristic) over $\mathbb Q$. The odd numerator $50T-8T^3$ is coprime to the irreducible $T^4+1$, and the sign subtraction removes the even numerator. For a violating polynomial divisible by $T^4-1$, the argument forces $T^8-1$ to divide it. This clears the *entire* first rational term, leaving $4F(T^2)$ and allowing descent as there, with arbitrary shifts. Multiplying an arbitrary $Q$ by $T^4-1$ then gives the displayed bound.

**A common divisor of the minors.** Write $h_n=[T^{-n}]F$ for $n\ge1$. Layer $i$ has coefficients bounded by $125\cdot4^i$, supported on multiples of $2^i$ and periodic with period $8\cdot2^i$. Thus
$$
 \sum_{1\le n\le2l}|h_n|\le
       125\sum_{2^i\le 2l}4^i\lfloor 2l/2^i\rfloor\le1000l^2,\qquad
 n\equiv n'\bmod 4\cdot2^v\ \Longrightarrow\ 4^v\mid h_n-h_{n'} .
$$
In the congruence, layers below $v$ agree and all others have the stated weight divisor.

Use the matrix $(h_{i+j})_{1\le i\le l,0\le j\le l}$. For $l\ge4$ take $4\cdot2^m\le l<8\cdot2^m$. In any set of $r$ selected rows let $v_i$ be the greatest $1\le v\le m$ with an earlier selected index congruent to $i$ modulo $4\cdot2^v$, or zero if none exists. Subtract that earlier **original** row when $v_i>0$, then **divide by $4^{v_i}$**. The operations keep the matrix integral, preserve its rational kernel and divide every order-$r$ minor by the same $4^{\sum v_i}$. At most $4\cdot2^v$ rows have $v_i<v$ for $1\le v\le m$. Thus $\sum(m-v_i)\le2l$ and the product of the new row norms is at most
$$
 (2000 l^2/4^m)^r\,4^{2l}\le(128000\cdot16)^l .
$$
This supplements the real row estimate in [TRANSFER](TRANSFER.md#2-proof). It works unchanged for the real-side series with numerator $V_0$.

Choose a dyadic $b_0$ so that $\log z=b_0\log5$ lies between $K_0\sqrt{\log J}$ and twice that, with $K_0$ sufficiently large. Put $l=\lceil\log_z J\rceil+8$. Annihilate the first $l$ coefficients by a nonzero integral polynomial $Q$ of degree at most $l$, writing $QF=A_0+E$ for its polynomial and strictly fractional parts. Use $r$ independent rows, the operations above and signed order-$r$ minors on $r$ pivot columns and one extra column. Hadamard gives height $\exp(O(l))$. The same bound applies to $A_0$ and to the first nonzero coefficient $e_j$ of $E$ with $l+1\le j\le l+8$. By increasing $K_0$ these bounds are below $z^{1/4}$ for large $J$.

With $D_0=z^4-1$ the initial layers give
$$
 D_0 F(1/5)=S+b_0^2 D_0 F(1/z),\qquad S\in\mathbb Z,\quad |S|\ll b_0^2 D_0.
$$
Indeed the earlier denominators divide $D_0$ and the archimedean sizes of the individual unweighted rational terms are bounded. Consequently
$$
 b'=z^l D_0 Q(1/z),\qquad
 a'=z^l\big(S Q(1/z)+b_0^2D_0 A_0(1/z)\big)
$$
are integers of magnitude at most $z^{l+5}$ for large $J$. Here $b'\ne0$ by dominance of the lowest nonzero coefficient at $1/z$ in the real evaluation. The error $b'F(1/5)-a'$ in the 5-adic norm has magnitude $z^{-l-j}|e_j|_5$, since $5\nmid b_0 D_0$ and $0<|e_j|<z$. In particular it lies between $z^{-2l-9}$ and $z^{-2l-1}$.

For primitive $(a,b)$, if $ab'-a'b\ne0$ then its 5-adic norm is at least $1/(2J z^{l+5})$, strictly larger than the auxiliary error. Hence $|bF(1/5)-a|_5\ge1/(2J z^{l+5})$. Otherwise the auxiliary pair is an integer multiple of $(a,b)$, so the lower error bound applies to $(a,b)$ as well. These estimates give (11). A common factor $g_0$ in the test pair costs at most $g_0$ in the 5-adic norm while increasing height by $g_0$, so the same result holds without primitivity. The argument excludes any exact relation by taking growing height cutoffs for a fixed primitive relation, or directly by comparing with the nonzero auxiliary errors. Enlarge the constant for the remaining bounded heights.

## 6. How fast can the dense real inverse orbit return?

For $y=B$ or **any of the 288 real limits** of $\beta_k$, put
$$
 L_1=\log(3+d),\qquad H_1=1+\log(1+s/L_1),\qquad
 U=\sqrt{L_1H_1}+H_1 .
$$
Uniformly for integer $s\ge0$ and $d\ge1$ one has
$$
 d\|d5^s y\|\ge \exp(-K U).                                       \tag{12}
$$
In particular $s=O(\log d)$ retains the same square-root exponent as the ordinary bounded word. For very small multipliers we have a more explicit exponent in the shift,
$$
 s\to\infty,\quad \log d=o(\log s)\quad\Longrightarrow\quad
                     d\|d5^s y\|\ge s^{-2-o(1)}.                  \tag{13}
$$
At $d=1$ this allows the dense returns of §2. These statements concern the **real inverse limits** and are independent of any zero-liminf claim for the original lift.

**Proof of (12).** First work with $y=G(5)=B/G_0$ where
$$
 G(T)=\sum_{i\ge0} 4^i V_0(T^{2^i})/(T^{4\cdot2^i}+1).
$$
The sign subtraction in §5 gives $j(T^w QG)\le\deg Q+8$ for every shift $w\ge0$, since the odd numerator $-8T+50T^3$ is also coprime to $T^4+1$. Choose a dyadic $b_0$ with $\log z=b_0\log5$ in $[K_0 U,2K_0 U)$ for a large fixed $K_0$. Write $s=b_0 w+v$, $0\le v<b_0$, and put $l=\lceil L_1/\log z\rceil+6$.

In the minor argument of §5 the row entries now have indices $w+1,\ldots,w+2l$. The divisibility is unchanged. The sum of absolute coefficients through $w+2l$ is at most $250(w+2l)^2$, by the same geometric sum. Hence the divided minors have size at most
$$
             (2048000)^l (1+w/l)^{2l}.
$$
Take $Q\ne0$ from these minors so that $T^w QG=A_0+E$ with first negative index $l+1\le j\le l+8$. The coefficient bound just obtained is $\exp(O(lH_1))$ since $w/l\le s\log5/L_1$. If $Q$ has height $H_Q$, then
$$
 |[T^{-i}]E|\le 250(l+1)H_Q(w+l+i)^2 .
$$
The bound at $i=l+8$, even multiplied by $b_0^2$, is at most $z^{1/3}$ for $K_0$ sufficiently large, uniformly. Indeed $lH_1\le U/K_0+7H_1$, $\log(2+w+l)=O(U)$ and $\log b_0=O(\log K_0+\log(2+U))$. Thus at $z$ the geometric tail with this quadratic factor gives
$$
 \tfrac12 z^{-j}\le |E(z)|\le 2 z^{1/3} z^{-j}.
$$

With $D_0=z^4-1$ one has $D_0 G(5)\in\mathbb Z+b_0^2D_0G(z)$. Put $b'=D_0 Q(z)$. It is nonzero by leading term dominance. For an integer $a'$ we get
$$
 b'5^s G(5)-a'= b_0^2 D_0\,5^v E(z).
$$
In particular $0<|b'|\le d z^{14}$ and the absolute error lies between $1/(d z^{14})$ and $1/(2d)$. For the upper bound use the coefficient estimate with $b_0^2$ included and $l\ge L_1/\log z+6$. For the lower use $l\le L_1/\log z+7$ and $j\le l+8$. The same integer determinant comparison as in [TRANSFER, (11)](TRANSFER.md#2-proof) proves (12). Replacing $d$ by $G_0 d$ handles $B$, and $\|d5^s B\|\le C\|d5^s y\|$ gives the claim for the limits.

**Proof of (13).** Work with $B$ and let $h=\lceil 12\log_5(s+5)\rceil$. Take a power of two $M$ with $8h\le M<16h$, and $0\le s'<4M$ congruent to $s$ modulo $4M$. Off multiples of $M$, the signed coefficients $b_n$ of §2 have period $4M$. Within the next $h$ positions there is at most one exception $t$, where $M\mid s+t$. The tail after $h$ costs $O((s+h)^2 5^{-h})$ by $|b_n|\ll n^2$. Thus on the circle
$$
 5^s B = 5^{s'}B + \Delta 5^{-t}+O(s^{-9}),
 \qquad |\Delta|\ll s^2,
$$
where the middle term is omitted if there is no exception. Equation (12) gives $d\|d5^{s'}B\|\ge s^{-o(1)}$ since $s'=O(\log s)$ and $L_1=o(\log s)$. If the original score is at least half this bound we are done. Otherwise the exceptional term is present and $5^t\le s^{2+o(1)}$ by the triangle inequality, including the factor $d^2$.

At this very exception $b_{s+t+i}=b_i$ for $1\le i\le h$, since $M\mid s+t$ and $i<M/4$. Therefore
$$
 5^t d\|d5^s B\|\ \ge\ d\|d5^{s+t}B\|\ \ge\ d\|dB\|-O(d^2 s^{-9})\ \ge\ s^{-o(1)}
$$
by (12) at zero shift. Dividing by $5^t$ proves (13). The same comparison with $C$ handles each limit.

## Reproduction

Run `python -B lifting/weighted5.py` for [440 exact minor identities](weighted5.txt) using both numerators, including nonconsecutive rows and large shifts. The common-divisor proof applies in all dimensions.

Run `python -B lifting/inverse5.py` for [the exact checks](inverse5.txt). They include the full residue table for the 288 phases internally, comparison with actual modular inverses for $k=8,\ldots,14$, the weighted coefficient identity through $m=13$, and constructive lifts through depth 64. At large $h$ the algorithm constructs **indices** by modular exponentiation. For example at $h=5$ it gives $k=133930$ in (7), without constructing a number of length $2^{133930}$.

# What actually transfers to the reals

A uniform bound on the first nonzero Laurent coefficient does survive evaluation in a weaker form. In the setting below it rules out **every fixed power saving**, uniformly over the whole base orbit, including for the unchanged higher-order Lai–Sprang words. It leaves room for the logarithmic improvements in [the examples](README.md).

## 1. A statement for all shifts

Take a bounded integer sequence $a_j$, $j\ge1$, with $|a_j|\le H$ and $H\ge1$. Suppose that for every $N=2^k$ the sequence obtained by putting zero at multiples of $N$ and retaining the other letters has period dividing $hN$ for a fixed integer $h\ge1$. Call this the periodicity hypothesis. Write
$$
 F_k(T)=\sum_{j\ge1}a_{Nj}T^{-j},\qquad
 x_b=F_0(b),\quad b\text{ an integer},\quad b\ge2.
$$
For a Laurent series $G$ let $j(G)$ be the first **strictly negative** index, so $[T^{-j(G)}]G\ne0$ and $j(G)=+\infty$ for a polynomial.

Assume the signed integer series, regarded over $\mathbb Q$, satisfies
$$
 j(T^s P F_0)\le\deg P+C_0 \quad
 (s\ge0,\quad 0\ne P\in\mathbb Q[T]).
\tag{8}
$$
This is precisely failure of the $T$-adic conjecture for this series over $\mathbb Q$, on moving powers of $T$ to the shift. A bound over **one finite field** obtained by reducing the integer word is sufficient. Clear the denominators of $P$ and divide the coefficients by their gcd. The reduction is nonzero, its degree can only decrease, and any exact initial zeros survive reduction.

**Transfer statement.** For some $K>0$ and every sufficiently large integer $d$,
$$
 \boxed{\qquad
 \inf_{u\ge0} d\|d\, b^u x_b\|
 \ \ge\ \exp\left(-K\sqrt{\log d}\right).\qquad}
\tag{9}
$$
The left-hand infimum is over integer shifts. In particular for $b=p$ and $q=p^u d$ with $p\nmid d$, this bounds $q|q|_p\|qx_p\|$ in terms of its prime-free part $d$, irrespective of $u$. Every fixed $d$ also has positive infimum. All points of the closed base orbit are irrational with ordinary irrationality exponent exactly 2. This includes all choices of the folding instructions, all the varying masks satisfying the field lemma, and the normalized signed, scaled signed and least-nonnegative **letter lifts** of the stationary Lai–Sprang word.

For context, the exponent 2 at a single regular paperfolding value was established in [*On the irrationality exponent of the regular paperfolding numbers*](https://www.sciencedirect.com/science/article/pii/S0024379513008318). The improvement here over estimating a general bounded determinant by $l! H^l$ comes from subtracting rows in common dyadic classes. This removes the factor $\sqrt{\log\log d}$ in the exponent of the earlier estimate in this note. The argument needs uniformity as $u$ varies, and the layer instructions need not be periodic or automatic.

## 2. Proof

**Passing the coefficient bound to the tails.** The periodicity hypothesis gives, as a formal identity and after real evaluation,
$$
 F_0(t)=R_k(t)+F_k(t^N),\qquad (t^{hN}-1)R_k(t)\in\mathbb Z[t].
\tag{10}
$$
Given $T^s P(T) F_k(T)$ with $\deg P=l$ and first index $j>h$, apply (8) to shift $sN$ and polynomial $(t^{hN}-1)P(t^N)$. The periodic part disappears and the first index is exactly $(j-h)N$. Hence $j\le l+2h+C_0/N$. The same bound holds trivially for $j\le h$, and an infinite index is impossible. Fix an integer $C\ge2h+C_0$.

**An exponential bound for every minor.** For any $k,s$ and positive integer $l$ consider the matrix
$$
 A_{ij}=a_{N(s+i+j)},\qquad 1\le i\le l,\quad 0\le j\le l,\quad N=2^k.
$$
Every square minor has absolute value at most $B_l=B^l$ with $B=4H\sqrt{2h+1}$. Indeed two rows with $i-i'$ divisible by $h2^v$ agree except possibly on the columns $j\equiv-s-i\bmod 2^v$. Apply the periodicity hypothesis at $N2^v$ to see this.

For $l<h$ the claim follows at once by Hadamard. Otherwise choose $m$ with $h2^m\le l<h2^{m+1}$. Order the selected rows. For each selected row let $v_i$ be the greatest $1\le v\le m$ for which an earlier selected row agrees with its index modulo $h2^v$, or zero if there is none. When $v_i>0$ subtract that earlier **original** row. This simultaneous operation has triangular matrix with determinant one. The resulting row norm is at most
$$
 2H\sqrt{1+l/2^{v_i}}\le
 2H\sqrt{2h+1}\,2^{(m-v_i)/2},
$$
including unchanged rows. This uses only the ambient column interval, so arbitrary omissions are allowed. For each $1\le v\le m$ at most $h2^v$ selected rows have $v_i<v$, one first occurrence per class. Thus
$$
 \sum_i(m-v_i)\le\sum_{v=1}^m h2^v\le2l .
$$
Multiplying the row bounds proves the claim by Hadamard. In particular this estimate is uniform in the initial shift and the level.

**Auxiliary integer polynomials.** Solve the $l$ homogeneous equations making the first $l$ negative coefficients of $T^sP F_k$ zero, with $\deg P\le l$. The coefficient matrix is $A$ above. If the rank is $r$ choose $r$ independent rows and pivot columns and one extra column. Signed maximal minors on these columns give a nonzero integer vector annihilating all rows. At rank zero take $P=1$. Thus all coefficients can be taken of magnitude at most $B_l$. Writing
$$
 T^sP F_k=A+E,\qquad E=\sum_{i\ge j} e_i T^{-i},\quad A\in\mathbb Z[T],
$$
we have
$$
 l+1\le j\le l+C,\qquad 1\le|e_j|,\qquad |e_i|\le M_l=(l+1)H B_l.
$$
The upper bound on $j$ is the point at which the field obstruction is used. For an integer $z\ge4M_l+2$, the geometric tail gives
$$
 \tfrac12 z^{-j}\le |E(z)|\le 2M_l z^{-j},\qquad
 0<|P(z)|\le (l+1)B_l z^l .
$$
Indeed the leading integer coefficient dominates all lower terms of $P(z)$.

**Choosing the scale.** Set $L=\log d$, $A_0=2\sqrt{\log B}$. Take $N=2^k$ the smallest power of 2 for which $\log z=N\log b\ge A_0\sqrt L$, where $z=b^N$. For large $d$ we have $\log z<2A_0\sqrt L$. Let $l=\lceil\log_z d\rceil+h+2$. Then $l\le\sqrt L/A_0+h+3$ and
$$
 \log M_l=\log((l+1)H)+l\log B\le (A_0/4)\sqrt L+O(\log L).
$$
Thus $z\ge4M_l+2$ for large $d$. All choices are independent of the shift.

Write $u=sN+v$, $0\le v<N$. Put $D=z^h-1$, $Y=b^u x_b$ and $B=DP(z)$. By (10) there is an integer $a$ with
$$
 BY-a=D b^v E(z).
$$
Consequently
$$
 0<|B|\le d z^{2h+4},\qquad
 \frac{1}{4d z^{C+3}}\le |BY-a|<\frac1{2d}.
\tag{11}
$$
For the lower bound use $D\ge z^h/2$, $j\le l+C$ and $l\le\log_z d+h+3$. For the upper bound use $b^v<z$, $j\ge l+1$, and $2M_l z^{h-l}\le 2M_l/(d z^2)$.

Finally take $c$ nearest to $dY$. If $Bc-da\ne0$, then $1\le |B|\|dY\|+d|BY-a|$, giving $d\|dY\|\ge1/(2z^{2h+4})$. If $Bc-da=0$, the lower bound in (11) instead gives
$$
 d\|dY\|=\frac{d^2}{|B|}|BY-a|\ge\frac1{4z^{2h+C+7}}.
$$
This proves (9). If the infimum vanished for any fixed $d$, it would vanish at arbitrarily large multiples of that $d$ as well, by $\|my\|\le m\|y\|$. Continuity for fixed $d$ extends the lower bounds to the orbit closure. They exclude rational points and irrationality exponents greater than 2, and Dirichlet approximation gives the reverse inequality for the exponent.

For the examples, the periodicity assumption holds because layer $i<k$ has period dividing $2h\,2^i$. Changing letters individually preserves the period of the off-grid part. Congruent representatives of a field counterexample still give (8). For paperfolding in an arbitrary real base take the auxiliary field of characteristic 3. For a translated digit alphabet or a nonzero rational affine recoding one may also apply (9) directly to the original word at a fixed multiple of $d$ and clear the denominator of the translation.

## 3. A converse with a repeated pattern of layers

Suppose also that arbitrarily long prefixes of $F_0$ occur as prefixes of $F_k$ with $k$ arbitrarily large. This holds in particular for periodic instructions. Then (8) over $\mathbb Q$ is equivalent to absence of a fixed power gain, meaning
$$
 \text{for every }\varepsilon>0,\qquad
 \inf_{u\ge0} d\|d b^u x_b\|\ge d^{-\varepsilon}
 \quad\text{for all sufficiently large }d.
$$
Only the converse remains. If (8) fails, choose one fixed integer polynomial $P\ne0$ of degree $l$ and shift $s$ with at least $l+2h$ initial zero columns in $T^s P F_0$. The same finite constraints persist for arbitrarily large $k$. Set $z=b^{2^k}$ and $d=(z^h-1)|P(z)|\asymp z^{l+h}$. By (10),
$$
 d\|d b^{s2^k}x_b\|\ll z^{l+2h-(l+2h+1)} = z^{-1}.
$$
The estimate is uniform on these levels because the coefficients are bounded. This is a fixed power gain along a sequence of unbounded $d$. The converse concerns the integer series over $\mathbb Q$. A modular zero need not be an exact zero over the integers.

For a stationary or periodic list of layers this leaves a particularly simple interpretation. The function-field counterexample over the rationals controls the **exponent** of real approximation, while a small integral divisor can still defeat the **constant**. In the paperfolding family the explicit $N^{-2}$ improvement is of order $(\log d)^{-2}$, fully consistent with (9).

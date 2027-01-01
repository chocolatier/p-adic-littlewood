# Doubling at the fixed half-shift

For the ordinary Lai–Sprang lift at 5, the [reverse denominator test](PARENT5.md#6-a-test-on-denominators-only) asks whether $v_5(Q)$ is unbounded among nonfinal convergents of $G_B$ in

$$
                 5^{7B/4}\le\delta Q/146\le5^{11B/4}.             \tag{1}
$$

Here $B=2^b$ and the earlier cut is always $u=B/2$. A hit at depth $h=\min(v_5(Q),B/2)>0$ gives an ordinary product below $4\cdot5^{-h}$. This is a sufficient criterion for zero liminf. The results below leave unboundedness **in (1)** open.

* The **normalized top row of the whole continuant** obeys an affine recurrence. There are 45 phases modulo 288 in which its second entry lifts to zero modulo every $5^k$. These are hits at the penultimate convergent.
* The **whole matrix** modulo $5^k$ can be computed using integers of bit length polynomial in $b+k$. Even its residue together with $b\bmod288$ and the cancellation divisor fails to determine the next matrix at the same precision.
* The penultimate denominator at $B$ has the right size for the window at $2B$. Its approximation product there is at least $5^{27B/8-o(B)}$. The [transfer obstruction](RELAY5.md) also handles small linear combinations of the final two denominators.
* An exact change of coordinates removes the new factor $5^{4B}+1$. Its apparent rank-one contraction modulo 5 comes from an index of 5. After including the missing classes the matrix is invertible. The smaller lattice differs from the old one. [RELAY5](RELAY5.md#3-the-cost-of-mapping-the-old-lattice-into-the-new-one) quantifies this difference. For [any two actual middle cuts](CUTS5.md), the matrix taking one physical basis to the other requires a common denominator $\gg5^{11B/16}$, even for cuts far from the balanced size.

## 1. Which row moves

Keep the notation of [PARENT5](PARENT5.md#2-one-rotation-and-one-euclidean-remainder). Write
$$
 Y=5^B,\quad X=5^{B/2},\quad F=Y^4-1,\quad E=Y^4+1,\quad
 g=6B,\quad L=146F/g,\quad c=C_{B/2},\quad \chi_b=c/L .
$$
Set $\delta=\gcd(c,L)$, $m=L/\delta$, $\omega=(c/\delta)^{-1}\bmod m$ and $G_B=\omega/m$. These symbols at the doubled scale will carry a prime. Use the canonical finite continued fraction $G_B=[0;a_1,\ldots,a_n]$ with $a_n>1$ and set

$$
 H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad
 K_{b,i}=H(a_1)\cdots H(a_i),\qquad
 K_b=K_{b,n}=\begin{pmatrix}m&v\\\omega&w\end{pmatrix}.
$$

The top row lists the last two denominators. Throughout the formulas for $b\ge9$, $m>2$. Put $\sigma_b=\operatorname{sgn}(1/2-\chi_b)$, $\eta_b=(1-\sigma_b)/2$. The determinant and $0<v<m/2$ give

$$
 \tau_b=v/m=\eta_b+\sigma_b\chi_b,\qquad
 \det K_b=-\sigma_b,\qquad w=G_B v-\sigma_b/m.                    \tag{2}
$$

Indeed $\omega v\equiv\pm1\bmod m$. The smaller of $c/\delta$ and $m-c/\delta$ is forced. With $N_\pm(t)$ the upper and lower unipotent matrices respectively, and $D_b=\operatorname{diag}(m,-\sigma_b/m)$, the full transition is

$$
 \begin{aligned}
 K_b&=N_-(G_B)D_b N_+(\tau_b),\\
 K_{b+1}&=N_-(G_{2B})D_{b+1}D_b^{-1}N_-(-G_B)\,K_b\,N_+(\tau_{b+1}-\tau_b),\\
 m'/m&=\frac{E}{2}\frac{\delta}{\delta'}\equiv
       \frac{\delta}{2\delta'}\pmod{5^k}\qquad(k\le4B).
 \end{aligned}                                                   \tag{3}
$$

All these expressions make sense modulo powers of 5. The useful issue in (3) is which parameters are predictable. Sections 2–3 determine $\tau$ and [the full computation](CONTINUANT5.md) supplies the additional coordinate $G$ and $\delta$.

## 2. Exact rotation of the inverse layers

Use $C=208\cdot641\cdot193\cdot73$, $(G_0,G_1,G_2)=(36C/641,36C/386,18C/146)$, $y_i=5^{2^i}$, $E_i=y_i^4+1$, and

$$
 V_0(z)=-20-8z+125z^2+50z^3,\quad
 V_1(z)=-23-14z+67z^2+24z^3,\quad
 V_2(z)=-23-11z-37z^2-5z^3.
$$

Let $\mathcal B,\mathcal B_*$ be the real and 5-adic constants, and $M_{b+1}$ the integer phase, of [INVERSE5 §§1–3](INVERSE5.md#1-the-two-limits-of-the-inverse-formula), at $N=2B$. Set $s=b-3$, $T=5^{B/8}=y_s$, so $X=T^4$, and define

$$
 \begin{aligned}
 W_0(z)&=-125-50z-20z^2-8z^3,\\
 W_1(z)&=14-67z-24z^2-23z^3,\\
 W_2(z)&=123z^7+5z^5+37z^3+11z,\\
 P(T)&=\frac{G_0V_0(T)}{1+T^4}+\frac{4G_0W_0(T^2)}{1+T^8}
      +\frac{16G_1W_1(X)}{1+X^4}+\frac{64G_2W_2(X)}{X^8-1},\\
 \widetilde H_b&=-\sum_{i<s}\frac{4^i G_0 V_0(y_i)}{E_i}+4^s P(T).
 \end{aligned}
$$

For $b\ge9$ the exact formula is

$$
 \boxed{\quad C\chi_b=M_b^*+\widetilde H_b,\qquad
 M_b^*\equiv X^{-1}\bigl(M_{b+1}+\theta\,4^s\bigr)\pmod C,\qquad
 \theta=-35G_0+368G_1-7872G_2.\quad}                              \tag{4}
$$

Choose the unique integer $M_b^*$ in $(2634425397,2634425397+C]$. It is periodic in $b$ with period 288.

**Derivation.** With $I=(A_{2B}/g)^{-1}\bmod(EF/g)$, the [lattice identity](DESCENT5.md#3-the-smaller-rational-and-exact-reconstruction) applied to the row with remainder $g$ gives
$$
 \frac{C_0}{L}\equiv
 \frac{I}{EF/g}+\frac{(50E-V_2(Y))g^2}{146EF}\pmod1.
$$
In the inverse expansion use $2/(EF)=1/F-1/E$. The final $V_2/E$ term cancels. Thus $C C_0/L\equiv M_{b+1}+H_b\bmod C$, where
$$
 H_b=-\sum_{i=0}^{s+1}\frac{G_0 4^i V_0(y_i)}{E_i}
     -16\cdot4^s G_1\frac{V_1(X)}{1+X^4}
     +64\cdot4^s G_2\frac{100-V_2(X^2)}{X^8-1}.
$$

Now $X\chi_b\equiv C_0/L\bmod1$. For $i<s$, $E_i\mid X-1$. On the four remaining denominators the inverses of $X$ are $-1,-X,-X^3,X^7$, respectively. Polynomial division gives the integer

$$
 H_b-X\widetilde H_b =
 \sum_{i<s}G_0 4^i V_0(y_i)(X-1)/E_i
 +4^s\{G_0(-V_0(T)+80+32T^2)+368G_1-7872G_2\}.
$$

The sum vanishes modulo $C$. Indeed $641\mid X-1$ and $641\nmid E_i$ except at $i=3$, where $641\mid V_0(5^8)$ by the [shared-factor check](SCALES5.md#a-second-inverse-description). Also $T\equiv1\bmod641$ and $V_0(1)=147$. The braces therefore give $\theta\bmod C$. Since $X(C\chi_b-\widetilde H_b)$ is integral and the denominators of $C\chi_b-\widetilde H_b$ are prime to 5, the difference is integral. This proves the congruence in (4).

At infinity the first changed layer has the opposite sign, with leading coefficient 50 on each side. Thus
$$
       \widetilde H_b+\mathcal B
       =100 G_0\,4^s/T+O(4^s/T^2).                                 \tag{5}
$$
The difference is less than $10^{-3}$ in absolute value already at $s=6$ by bounding each polynomial by its coefficient sum times its leading power, and summing the remaining geometric majorant. The real enclosure in INVERSE5 puts $\mathcal B$ between $2634425397.113$ and $2634425397.115$. Hence the representative in (4). The orders of 5 and 4 at the prime factors of $C$, as in [INVERSE5 §3](INVERSE5.md#3-there-are-exactly-288-real-limits), give periods dividing 6 and 288 for $X$ and $4^s$ modulo $C$ in this range. Checking one period gives 288 distinct $M_b^*$ and
$$
 \min_b |2(M_b^*-2634425397)-C|=91104 .
$$
In particular the phase fixes the sign $\sigma_b$.

## 3. The 5-adic recurrence and the endpoint hits

Write
$$
 \mathcal B_*=\frac{20G_0}{3}+
 G_0\sum_{i\ge0}4^i\left(\frac{V_0(y_i)}{E_i}+20\right),\qquad
 \lambda=-1540G_0/3+224G_1=-14912631552 .
$$
For $1\le k\le B/8$ one has
$$
 \boxed{\quad \chi_b\equiv C^{-1}(M_b^*-\mathcal B_*+\lambda\,4^{b-3})
                      \pmod{5^k}.\quad}                             \tag{6}
$$
Indeed the initial negative sum in (4) contributes $-\mathcal B_*+(20G_0/3)4^s$ at this precision. The rest contributes $4^s P(0)$ with $P(0)=-520G_0+224G_1$.

The recurrence under one doubling is therefore
$$
 \boxed{\quad
 \tau_{b+1}-\eta_{b+1}\equiv
 4\sigma_{b+1}\sigma_b(\tau_b-\eta_b)
 +\frac{\sigma_{b+1}}{C}(M_{b+1}^*-4M_b^*+3\mathcal B_*)\pmod{5^k}.
 \quad}                                                            \tag{7}
$$

The slope is a unit. The mechanism is translation through all lifts inside a residue class. For each fixed $k$, the eventual period of $\tau_b\bmod5^k$ is exactly $288\cdot5^{k-1}$. Indeed the period modulo 5 is 288 by [the finite check](doubling5.txt). For $j>0$ the binomial expansion gives $v_5(4^{288j}-1)=1+v_5(j)$ and $5\nmid C\lambda$. On a phase class $b+288j$, (6) therefore visits every lift of the initial residue exactly once for $j\bmod5^{k-1}$, at sufficiently large exponents. In one period modulo 5 the counts for $\tau_b=0,1,2,3,4$ are $45,59,62,60,62$.

Since $5\nmid m$, each of the 45 zero classes lifts to give $5^k\mid v$ for arbitrarily large $k$. For example starting with $b=14$ one obtains representatives $14,590,6350,13550,49550$ for depths 1 through 5. The corresponding block lengths are $B=2^b$.

By (5) the positive real values $\tau_b$ are uniformly bounded away from zero. Thus $\delta v=L\tau_b\asymp5^{4B}/B$, exponentially above (1). At $2B$ this size lies in (1), since the divisors have size $5^{o(B)}$ by [CONTINUANT5](CONTINUANT5.md). The [direct transfer bound](RELAY5.md#1-why-the-endpoint-hits-do-not-transfer) rules out using these same integers there.

## 4. What the middle product has to do

For $0\le i<n$ let $S_{b,i}=H(a_n)\cdots H(a_{i+2})$ have first column $(q,p)^t$, using the identity for an empty product. With $(Q_i,P_i)^t$ the first column of $K_{b,i}$,
$$
 K_{b,i}=K_b S_{b,i}^{-t}H(a_{i+1})^{-1},\qquad
 Q_i=|v q-m p|,\qquad q=|\omega Q_i-mP_i|.
$$
This is exact, including the possible final 1 in the literal reversal. The first identity follows by reversing the suffix, the second by taking the first column, and the third by applying the inverse of $K_{b,i}$ to the first column of $K_b$. Thus at any depth
$$
        5^k\mid Q_i\quad\Longleftrightarrow\quad
             5\nmid q,\qquad p/q\equiv\tau_b\bmod5^k .             \tag{8}
$$

The first column of $S_{b,i}$ is a convergent of the reversed fraction $\tau_b$. At a fixed distance from the end the reversed digits stabilize along each phase by (5) and the irrationality in INVERSE5. When the stabilized column matches modulo 5 it therefore lifts to every depth. These fixed positions still have $\delta Q_i\asymp L$, since the limiting real error is nonzero.

**Distance to the middle.** Throughout (1), $q$ must satisfy
$$
              5^{5B/4-O(\sqrt B)}\le q\le 5^{9B/4}/g.              \tag{9}
$$
The upper bound follows from $q Q_i\le m$. Put $R=\pm\delta Q_i$ with $R\equiv c q\bmod L$, $r=gq$, and
$$
    d=(EXR-(50E-V_2(Y))r)/146 .
$$
The [integral reconstruction](PARENT5.md#3-exactly-when-this-gives-a-real-backward-gain) at $t=u=B/2$ applies even if $5\nmid Q_i$ or $5\mid q$. In particular $r\equiv A_{2B}d\bmod EF$ and $5^u\mid r+2d$. Put $W_u=W(4B-u,u)$. By [WITNESS5 §4](WITNESS5.md#4-the-256-digit-rational-block), $A_{2B}+EF W_u\equiv-2\bmod5^u$. Thus $d(A_{2B}+EF W_u)-r$ is divisible by both $EF$ and $5^u$, which are coprime. This gives the integer center required for the nonzero remainder $r$. Also $d\ne0$ since $0<r<EF$, and $|d|\ll 5^{29B/4}$. Apply [FINITE5 (2)](FINITE5.md) with $N=2B$ to get $|d|r/(XEF)\ge \exp(-O(\sqrt B))$, which gives (9).

Even across an entire period of the real phase, $\tau_b$ and $\tau_{b+288}$ differ by $\asymp 4^{b-3}5^{-B/8}$ by (5). Two numbers with the same convergent of denominator $q$ differ by at most $2/q^2$. Hence a common literal reversed prefix reaches only $q\ll 5^{B/16}/B$. This is well below (9). The [fractional-linear bound](RELAY5.md#4-how-far-a-fractional-linear-correction-can-align-the-reversed-tails) gives the same cutoff after applying any integer fractional-linear map of height at most $5^{(1/48-\epsilon)B}$. The one-step difference in the unreflected coordinates is also explicit,
$$
 \chi_{b+1}-\chi_b=\frac{M^*_{b+1}-M_b^*}{C}
 -\frac{100G_0\,4^{b-3}}{C T}+O(4^{b-3}/T^2).
$$
Subtracting the rational phase shift still leaves an error on scale $4^{b-3}/T$.

**A sufficient coverage condition.** Restrict (8) to the indices in (1), and form
$$
 \mathcal V_{b,k}=\{p/q\bmod5^k:\ 5\nmid q,\ i\text{ satisfies (1)}\}.
$$
A single target $\tau_b$ suffices. In particular, if the largest $k$ for which $\mathcal V_{b,k}=\mathbb Z/5^k$ is unbounded, then the ordinary liminf is zero. This stronger test is insensitive to the phase. The [exact window log](doubling5-windows.txt) records each top and boundary matrix modulo 5, and counts valuations in both directions. The boundary matrices are $S_{b,i}$ at the first included index and at the first excluded index on the high side.

| $b$ | $B$ | Indices in (1), inclusive | Largest $v_5(Q_i)$ | First such $i$ | Largest full depth $k$ | Classes at $k+1$ |
|---:|---:|---:|---:|---:|---:|---:|
| 9 | 512 | 1220–1893 | 4 | 1445 | 2 | 124 / 125 |
| 10 | 1024 | 2485–3883 | 4 | 3067 | 3 | 532 / 625 |
| 11 | 2048 | 4881–7634 | 5 | 5692 | 3 | 617 / 625 |
| 12 | 4096 | 9797–15277 | 5 | 11704 | 4 | 2407 / 3125 |
| 13 | 8192 | 19440–30407 | 6 | 21177 | 4 | 2987 / 3125 |
| 14 | 16384 | 38775–60892 | 6 | 47804 | 4 | 3115 / 3125 |
| 15 | 32768 | 77640–122259 | 6 | 96913 | 5 | 14205 / 15625 |
| 16 | 65536 | 155552–244257 | 6 | 162865 | 5 | 15497 / 15625 |
| 17 | 131072 | 311608–489480 | 6 | 311882 | 5 | 15624 / 15625 |
| 18 | 262144 | 622297–978542 | 9 | 936719 | 6 | 76333 / 78125 |
| 19 | 524288 | 1244671–1955730 | 8 | 1657301 | 6 | 78094 / 78125 |

At $b=18$ the counts for valuations 0 through 9 are $296828,47519,9512,1939,341,86,13,7,0,1$. The drop from 9 to 8 at the next doubling rules out monotonicity of the maximum. This is a fixed half-shift calculation. The earlier depth-16 witness used a different shift. No independence, nesting or eventual coverage is implied by the table.

The [projective version](VISITS5.md) gives a phase-independent sufficient test via returns inside the middle. At $b=19$ there are three disjoint blocks that each cover all $18{,}750$ directions modulo $5^6$. The test on a return group uses only modulus 25, though the underlying recurring words must still match to the desired depth. [Section 6](VISITS5.md#6-two-explicit-tests-for-nonperiodic-blocks) gives one-occurrence criteria for standard and Thue–Morse blocks. [Section 5](VISITS5.md#5-a-limitation-of-endpoint-information) shows what can vary with the same endpoint residues and asymptotically equal real height.

## 5. Where the full transition fails to close

The [full residue audit](continuant5.txt) gives, modulo 5,
$$
 K_9=K_{297}=\begin{pmatrix}2&1\\1&0\end{pmatrix},\quad
 K_{10}=\begin{pmatrix}1&4\\4&2\end{pmatrix},\qquad
 K_{298}=\begin{pmatrix}1&4\\2&4\end{pmatrix}.
$$
All four cancellation divisors are 1, and $297-9=288$. Thus there is no single-valued rule taking $(K_b\bmod5,b\bmod288,\delta,\delta')$ to $K_{b+1}\bmod5$ for the whole range $b\ge9$. This rules out that particular finite-state proposal. A larger state, or a rule that only begins later, would require its own analysis.

For truncated products an exact alternative is [the smaller lattice formula](RELAY5.md#2-removing-the-new-factor). It gives a constant invertible action modulo $5^k$ when $k<B$, with a new input lattice at each step. Proving (8) for arbitrarily large $k$ needs control of the **moving** suffix columns, or an argument forcing the corresponding slope on these new lattices.

## Reproduction

From the project root with Python 3.10 or later, with assertions enabled, run

```text
python -B lifting/doubling5.py
python -B lifting/doubling5.py --windows 19
python -B lifting/continuant5.py --check-through 17 --collision
python -B lifting/continuant5.py --matrix 64 32
python -B lifting/relay5.py
python -B lifting/cuts5.py
python -B lifting/visits5.py --checks
python -B lifting/visits5.py --last 19
python -B lifting/blocks5.py
python -B lifting/doubling5_check.py
```

[Phase code](doubling5.py) and [output](doubling5.txt) check (4) against direct inversion through $b=14$ and (6) to its stated precision there. The window option uses exact continued fractions and rechecks the valuation histogram by a forward scan and the maximum by an integer continuant. The [matrix code](continuant5.py) never builds a giant block for a requested matrix. Its audit compares all four residues against literal continuants through the specified exponent. The [transfer code](relay5.py) and [output](relay5.txt) check the polynomial identities and rank computations. The [independent checks](doubling5-checks.txt) compare the original block inverse on three small scales, the entire suffix test on four scales, and the counts and endpoint residues in the two window logs. These are integer and rational computations. No Lean verification of these new results is claimed.

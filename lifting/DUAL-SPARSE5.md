# Sparse remainders face the same local equation as sparse multipliers

**Stronger bounds.** [ProjectiveMasks](ProjectiveMasks.md) and the [larger rank check](filter5-32768.txt) raise the three signed-term cutoffs to 258, 674 and 1757 respectively, with the same proof after the support count. They replace the exponent in (2) by $0.408830056\ldots$.

This note concerns the ordinary $0,2,3$ word and $A=W(2N,4N)$, $D=5^{4N}-1$, $Z=5^N$, $N=2^k$ from [SCALES5](SCALES5.md). All uses of the inverse formula include the cancellation at 641 in that note. The main observation is the exact duality in (5) below.

## 1. Statements

Consider **any** integer pair
$$
             1\le d\le2Z^\ell,\qquad r\equiv A d\bmod D,
             \qquad \ell\in\{1,2,3\}.                              \tag{1}
$$
The case $\ell=3$ covers the entire lattice minimum converging to $L_5(x)$. For large $N$ there is no solution in this range with $r=0$ since $\gcd(A,D)=3N$. Write the signed remainder as
$$
 r=\sum_{i=1}^w c_i5^{e_i},\qquad
 t_i=\lceil\log_5|c_i|\rceil,\qquad S=\sum_i(1+t_i),
 \qquad e_i\ge0,\quad c_i\in\mathbb Z\setminus\{0\}.
$$
No upper bound on the exponents is needed.

**Consequence for a zero-liminf construction.** If $w$ stays bounded and $S=o(N)$, then $\inf_{s\ge0}d\|dX_s\|$ stays bounded away from zero. Thus a family of lattice minimizers tending to zero would need increasing signed complexity on **both** sides. This follows for $d$ itself from [SPARSE5](SPARSE5.md), and for $r$ here. For the ordinary base-5 digits of $|r|$, even just (1) forces
$$
       w\gg (N/\log N)^{1/(1+\alpha)},\qquad
       \alpha=1.5204054\ldots .                                   \tag{2}
$$
For small fixed signed supports there is a stronger conclusion using the [finite rank certificate](SCALES5.md#4-a-more-flexible-obstruction-for-multipliers-built-out-of-separated-blocks).

| Cutoff | Signed terms in $r$ | Conclusion if $S=o(N)$ |
|---|---:|---|
| $2Z^3$ | up to 83 | The true products tend to infinity uniformly in $s$. |
| $2Z^2$ | up to 213 | The same conclusion holds. |
| $2Z$ | up to 519 | The same conclusion holds. |

**Quantitative form.** Choose $q\ge0$ such that the support rule below excludes $w$ terms. The elementary choice is $q=4h$ with $w<6\cdot4^h$. The sharper choice uses [VectorMasks, §3](VectorMasks.md#3-growth-and-the-numerical-bounds) with $w<H_q$ and $2^q=O(w^\alpha)$. For the table above we use its additional endpoint charges, justified in §3 here. Put
$$
 B=512\cdot 2^q,\quad \delta=\frac{N}{2^\ell B},\quad n=128\delta,\quad
 J=N/n=2^{\ell+2}2^q,\quad C=208\cdot641\cdot193\cdot73,\quad a_*=9 C J^2 .
$$
Assume
$$
 \delta\ \ge\ 2(S+w b),\qquad b=\left\lceil\log_5(10^{16}N^2 w)\right\rceil .
                                                                    \tag{3}
$$
In particular the displayed lengths are integers. Then
$$
 \boxed{\quad 5^{4n}-1\mid r,\qquad
     \inf_{s\ge0} d\|dX_s\|\ \ge\
     \begin{cases}
     5^{31 n/64}/(2a_*^2)& \ell J\le8192,\\
     1/(2a_*^2)&\text{always}.
     \end{cases} \quad}                                           \tag{4}
$$
Moreover under (3) there can be no representation with all coefficients of the same sign. For (2), if $w\le N$ apply this last conclusion with $S\le2w$, $b=O(\log N)$ and $2^q=O(w^\alpha)$. Condition (3) must fail. If $w>N$ the claim is immediate.

## 2. The weighted integer carries

Use $B_k,V_j,G_j$ from [INVERSE5](INVERSE5.md#1-the-two-limits-of-the-inverse-formula). From $g=3N$, $g\mid r$ and $d\equiv I(r/g)\bmod D/g$ one has
$$
            r B_k+C g^2 d/D\in\mathbb Z.
$$
Write $B_k=\sum_{m\ge1} b_m^{(k)}5^{-m}$. The signed coefficients come from the finite layer sum
$$
 b_m^{(k)}
 =\sum_{\substack{0\le i<k\\2^i\mid m}}
       G_{j(i)}4^i f_{j(i)}(m/2^i),\quad
 f_j(l)=[Y^{4-l}]V_j(Y)\quad (1\le l\le4),\qquad f_j(l+4)=-f_j(l).
$$
Thus $|b_m^{(k)}|\le10^{11}N^2$. Off multiples of $\delta$ the coefficients have period $4\delta$. They are not required to be ordinary digits.

Choose $0\le e<\delta$ and write $e+e_i=\delta v_i+\eta_i$, $0\le\eta_i<\delta$, so that with $w_i=c_i5^{\eta_i}$,
$$
 \sum_i |w_i|\le5^\delta/(10^{16} N^2).
$$
Indeed discard the last $b+t_i$ residues for each $i$. Fewer than $\delta$ choices are lost by (3). The same construction works for any block length at least $\delta$ in any interval of $\delta$ consecutive shifts.

Put $R_0=4B$. The integer sequence
$$
 \mathcal U(j)=\sum_i w_i b_{\delta(v_i+j)}^{(k)},\qquad 1\le j\le R_0
$$
is exactly 4-periodic on its given range. For clarity, put $E=-C g^2 d/D$. For $m\ge0$ the quantities
$$
 \mathcal C_m=\sum_i c_i\sum_{l\ge1}
 b^{(k)}_{e_i+e+m\delta+l}5^{-l}-5^{e+m\delta} E
$$
are integers, because $rB_k-E$ is an integer. Compare $\mathcal C_m,\mathcal C_{m+4}$ for $0\le m\le R_0-4$. The difference of the two sums only uses the $\delta$-grid and has magnitude at most $2\cdot10^{11}N^2 \sum_i|w_i|/(5^\delta-1)<1/4$. The correction is at most $5^{e+R_0\delta}|E|<1/4$, since $\ell+4/2^\ell\le7/2$ and $\delta\le N/1024$. Here and below the numerical bounds hold already under (3), which forces $N\ge2048$. The integer difference vanishes. Taking $5^\delta$ times one such identity minus the next yields $\mathcal U(m+1)=\mathcal U(m+5)$ for $0\le m<R_0-4$.

## 3. The inverse local equation

At each modulus $b'\mid B$ put $\mu(u)=\sum_{v_i\equiv u} w_i$. For the second measure, restrict the layer sum for $b_m^{(k)}$ to $2^i\ge B\delta$ and call this part $b_m^{\rm hi}$. Define
$$
 z_i=\sum_{j=1}^{R_0} b_{\delta(v_i+j)}^{\rm hi},\qquad
 \nu(u)=\sum_{v_i\equiv u} w_i z_i .
$$
Residues in these definitions are taken modulo $b'$. The same $z_i$ work at every modulus, so the pairs project by summation.

For $8\le b'\mid B$ and $h$ odd take the Fourier sum of $\mathcal U(j)$ with weight $\exp(2\pi i h j/b')$. It is zero by 4-periodicity. After shifting by $v_i$, the high part is supported on multiples of $B$ and therefore has phase one. Every lower layer has period dividing $R_0$, and all but the layer $2^i=\delta b'/8$ contribute zero. Indeed the terms $2^i<\delta$ have period dividing four on this grid, and a larger layer of period dividing $R_0$ has only odd harmonics at its exact period since $f_j(l+4)=-f_j(l)$. The contributing layer uses $G_0,f_0$, since $B\delta\le N/2$.

As in [SPARSE5, §2](SPARSE5.md#2-signed-sparsity-forces-a-divisor), take one list of eight residues within a fixed class modulo $b'/8$. Use $S_0$ for translation backwards by one position with sign on wrapping a list of four, so $S_0^4=-I$. Put superscript $-$ for the vector of first four values minus the opposite four. The odd Fourier identities are equivalent to
$$
 \nu^-=-\frac{R_0 G_0\delta^2 b'}{32}\,
       f(S_0)\mu^-,\qquad f(X)=20+50X+125X^2-8X^3 .
$$
Indeed in units of $R_0/b'$ the contributing layer has weight $G_0(\delta b'/8)^2$ and Fourier sum $2f(\exp(2\pi i h/8))$ by the eight entries in [INVERSE5, §2](INVERSE5.md#2-a-carry-construction-on-the-limiting-real-number). The Fourier transforms of the measures here use the negative exponent.

The central identity is
$$
                (2X-5X^2)f(X)\equiv641\bmod (X^4+1).               \tag{5}
$$
In particular, after **interchanging** the roles of the measures and scaling one by a single number independent of $b'$, set
$$
 \mu'=\nu,\qquad
 \nu'=-\frac{641G_0\delta^2 R_0^2}{64}\mu .
$$
Then the equation is exactly the original one,
$$
           (\nu')^-=\frac{R_0}{b'}(S_0-\tfrac52 S_0^2)(\mu')^- .   \tag{6}
$$
There are at most $w$ active residues at the final modulus. The elementary projection and growth argument of [SPARSE5, (4)–(5)](SPARSE5.md#2-signed-sparsity-forces-a-divisor) now gives inactivity through modulus $512=B/2^q$ when $q=4h$ and $w<6\cdot4^h$. The same holds for $w<H_q$ in the 17-state estimate of [VectorMasks, §3](VectorMasks.md#3-growth-and-the-numerical-bounds), which uses precisely (6) and projection. In particular $\mu$ vanishes at modulus 512. This is impossible for nonempty weights all of the same sign. Evaluating $\sum_i w_i(5^\delta)^{v_i}$ modulo $5^{512\delta}-1$ yields $5^{4n}-1\mid r$.

### Endpoint charges are valid by a 2-adic estimate

The extra charge in [VectorMasks, §4](VectorMasks.md) requires a separate check, since the original real bound on the boundary weights no longer applies. At any endpoint $8\le b'\mid B$, take a group of eight whose four opposite pairs are all empty or occupied on just one side, with some occupancy. Suppose every active residue has just one original term. Put $\rho=R_0/b'\ge4$, $x=(\mu')^-$ and $y=(\nu')^-/\rho$. For the 2-adic norm,
$$
 |z_i|_2\le4|G_0\delta^2 B^2|_2 .
$$
This follows term by term from $2^i\ge\delta B$ in the high sum and $v_2(G_j/G_0)\ge-2$. If $W$ is the largest 2-adic norm of a contributing singleton weight, then
$$
 \|x\|_2\le 4|G_0\delta^2 B^2|_2 W,\qquad
 \|y\|_2=|641G_0\delta^2 B^2/(4\rho)|_2 W\ge16|G_0\delta^2 B^2|_2 W.
$$
This contradicts $\|y\|_2\le2\|x\|_2$ from (6). Hence at least one extra term is required in this group. Inactive residues may contain cancelling weights and contribute zero to both sides.

This verifies the endpoint charges. The three pairs of lower bounds for first activation and early activation at $q=6,8,10$ are $(84,216),(214,542),(520,1338)$. Using them at $\ell=3,2,1$ respectively gives $\ell J=6144,8192,8192$.

## 4. From a sparse remainder to a period divisor on the multiplier

The step $5^{4n}-1\mid r$ alone cannot be transferred by simply cancelling $A$. Its common factor $3N$ with $D$ grows. Instead recover a short polynomial for a **fixed multiple** of $d$ when $w$ is fixed.

Put $T=5^n$ and $l=\log_2 n$. This time choose a shift $c$ in any specified $\delta$ consecutive positions within $[0,n)$ as in §2, grouping $5^c r$ at block length $n$. Reducing the exponent of each block modulo $4J$, obtain $P\in\mathbb Z[X]$ with
$$
 \deg P<4J,\qquad P(T)\equiv5^c r\bmod D,\qquad
             \|P\|_1\le T/(10^{16}N^2).
$$
Here $\|\cdot\|_1$ is the sum of absolute coefficients. To see that $X^4-1\mid P$, note that the remainder modulo $X^4-1$ has no larger norm and its value at $T$ is a multiple of $T^4-1$ of smaller absolute value. Thus the value vanishes, and successive reduction modulo $T$ makes every coefficient zero.

Each term of $B_k$ below $l$ now gives an integer on multiplication by $P(T)$, since its denominator divides $T^4-1$. Replacing $5^c r$ by $P(T)$ also preserves integrality of the discrepancy, since $D B_k$ is integral. Define
$$
 Q(X)\equiv-P(X)\sum_{i=l}^{k-1}4^{i-l}G_{j(i)}
       V_{j(i)}(X^{2^{i-l}})
       \frac{X^{4J}-1}{X^{4\cdot2^{i-l}}+1}
        \pmod{X^{4J}-1},\qquad \deg Q<4J.                          \tag{7}
$$
Every quotient here is a polynomial, and $X^4-1$ still divides $Q$. Its coefficient norm is less than $10^{11}J^2\|P\|_1$ since the geometric quotient has norm $J/2^{i-l}$, and $G_j\|V_j\|_1<10^{11}$. As $N=nJ$,
$$
       \|Q\|_1<T/(10^5 n^2).
$$
The inverse congruence in §2 gives
$$
       a_*5^c d-Q(T)\in (D/n^2)\mathbb Z .
$$
Indeed multiply $5^c r B_k+C g^2 5^c d/D\in\mathbb Z$ by $D/n^2$, and use $4^l=n^2$ in (7). This is a relation in the rationals. There is no assumption $n^2\mid D$. But $|Q(T)|<D/(4n^2)$ by its norm, and $a_*5^c d<D/(4n^2)$ by $c<n$, $n\le N/8$ and (1). Consequently
$$
           a_*5^c d=Q(T),\qquad 4\le m=\deg Q\le\ell J.             \tag{8}
$$
For the upper degree bound, $a_*5^c d\le2a_* T^{\ell J+1}$ alone is insufficient. The choices below use only $c\le n/2+\delta$, so $2a_*5^c < T/2$ by (3). Leading-term dominance $|Q(T)|\ge(31/32)T^m$ gives the stated bound for those choices. We restrict (8) to such $c$.

## 5. Applying the field bound

Write $s=an+v$, $0\le v<n$, and $d'=a_*d$. For $v\le n/2$ use $v\le c<v+\delta$ and $u=a$. For $v>n/2$ use $0\le c<\delta$ and $u=a+1$. By (8) and the [block calculation of SPARSE5, (7)–(8)](SPARSE5.md#why-a-large-period-divisor-blocks-the-backward-gain),
$$
  d'\ge(31/32)T^m5^{-c},\qquad
  5^c d' 5^{un}x=I+E,\qquad
  \tfrac78 |E_j|T^{-j}\le |E|<1/8.
$$
Here $I$ is integral, $j$ is the first strictly negative index in $X^u Q(X)F(X)$ with $F$ the original series, and $E_j$ is the corresponding nonzero integer. The field lemma gives $j\le m$. If $\ell J\le8192$, the finite rank bound gives $j\le m-1$.

When $j<m$, the comparison at the later cut gives
$$
 d'\|d' X_s\|\ \ge\
 \tfrac12\begin{cases}
 5^{n+v-2c}&v\le n/2,\\
 5^{v-2c}&v>n/2 .
 \end{cases}
$$
Both exponents are at least $n/2-2\delta=31n/64$.

For completeness, allow $5\mid d'$ in the borderline case $j=m$. Write $a_0=v_5(d')$. By the field lemma the content of $Q$ at 5 has valuation exactly $c+a_0$ since its primitive reduction has nonzero constant and leading coefficients. We thus have the stronger bounds $d'\ge(31/32)5^{a_0}T^m$, $|E_j|\ge5^{c+a_0}$. If $v\le n/2$ these give $d'\|d'X_s\|\ge5^{v+2a_0}/2$. If $v>n/2$ and $a_0\ge n-v$, they give at least $5^{v-n+2a_0}/2$. In the last case $v>n/2$ and $a_0<n-v$, use $u\ge1$ and the unit numerator argument in SPARSE5. The integer $I/5^{c+a_0}$ is prime to 5. Dividing it, with its error of magnitude below $1/8$, by $5^{n-v-a_0}$ yields a distance at least $(7/8)5^{v+a_0-n}$ from the nearest integer. Multiplication by $d'$ gives more than $1/2$.

Finally $d'\|d'X_s\|\le a_*^2 d\|dX_s\|$. This proves (4). For the vanishing problem the comparison uses an integer multiplier $a_*$ depending on the term bound only. A loss growing with $N$ at fixed $w$ would not suffice.

## Verification

The [Lean proof](DualGrowth.lean) starts with the inverse local law and projection by addition. It checks the signed inverse identity, preservation of the active count under swapping, and the resulting elementary exclusion for every depth and every support bound. For this purpose the nonzero multiplier in the local law may vary arbitrarily from node to node. The Fourier reduction and the sharper 17-state estimate remain separate. From the project root with Mathlib built, use a local output directory on the Lean path, for example in PowerShell

~~~powershell
New-Item -ItemType Directory -Force .work/lifting | Out-Null
lake env lean -o .work/lifting/SparseGrowth.olean lifting/SparseGrowth.lean
$env:LEAN_PATH = (Resolve-Path '.work').Path + ';' + $env:LEAN_PATH
lake env lean lifting/DualGrowth.lean
~~~

Run `python -B lifting/dual_sparse5.py` for the [integer checks](dual_sparse5.txt). The program compares all four entries in 4,824 signed Fourier lists with direct sums over the actual layers, including the boundary term before imposing any vanishing. It tests (7) on period multiples by direct cyclic multiplication and 75 evaluations against actual base-5 blocks. It also checks 374 finite-field ranks from [FINITE5, (4)](FINITE5.md#1-a-finite-field-calculation-up-to-the-full-denominator), and replays the ordered support audit to depth 17 for the three term counts. These are regression checks. The general descent, duality and estimates above are mathematical proofs.

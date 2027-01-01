# A three-column lift through all powers of 5

The [six integers of the descent](DESCENT5.md#2-the-six-integers) give an alternative derivation of the polynomial and a backward-gain formula valid through the entire dyadic interval. They recover the same witness from a smaller continued fraction.

This note continues [the original witness](WITNESS5.md) with exactly the same $0,2,3$ digits, multiplier $d$, center $c$ and $s=121$. Keep the multiplier polynomial in increasing powers, degree at most 192, with integer coefficients of either sign and value $d$ at 5. Count the positions of the raw vector $U$ or of the carries $C$ on $1\le j\le202$. We do not count $C_0$.

**Main result.** The one-column raw output modulo 5 needs exactly one new column modulo 25, and one more modulo 125. Those three suffice at every precision. For $k\ge4$ the output of weight at most three modulo $5^k$ is unique, and so is the polynomial modulo $5^k$. In these representations every one of the 202 integer carries is nonzero modulo $5^{98}$ once $k\ge98$. At least one carry has size $\ge5^k/6$. Making the uncarried convolution sparse to higher precision thus forces large integer carries.

The formulas and the small-support exhaustion are verified by [pulses5.py](pulses5.py). The [table](pulses5.csv) contains actual signed multiplier coefficients, integer raw columns and integer carries at the first seven precisions. The [log](pulses5.txt) includes checks through $k=256$. The proof for all $k$ uses exact identities and a finite rank computation.

## 1. The polynomial behind the three columns

Write $B=32$, $t=7$. First leave $B$ free to be a power of two, with $1\le t\le B$ and shift $4B-t$. Put
$$
 P(Y)=6+2Y+9Y^2,\qquad
 D_*(T)=(T^{4B}-1)P(T^B),\qquad D_*=D_*(5).
$$
Off the $B$-grid all raw columns vanish. At $j=t+iB$, $0\le i\le6$, the raw column is
$$
 (6,2,9)\cdot \big(a(8+i+l)-a(4+i+l)\big)_{l=0,1,2}.
$$
These seven values are $25,0,0,5,-37,0,0$. The nonzeros follow from choosing a vector perpendicular to $(1,-3,0)$ and $(-3,0,2)$, the two independent constraints at $i=1,2,5,6$. The primitive positive vector is exactly $(6,2,9)$. The same polynomial appears in the inverse calculation of §5 below.

For the actual witness put $\lambda=d/D_*$. This rational number is a 5-adic unit. The polynomial $Q_*=\lambda D_*(T)$ evaluates to $d$, and its raw vector is
$$
 U_*=\lambda(25e_7+5e_{103}-37e_{135}).
\tag{1}
$$
These are the input positions $128,224,256$ after adding the shift. Modulo 5 the polynomial is precisely $J$ of [the one-column calculation](WITNESS5.md#one-pulse-is-possible-and-its-location-is-forced). For **every** $k$, $Q_*$ can be realized modulo $5^k$ by an integer polynomial of degree at most 192 with the exact value $d$ at 5. In fact $Q_*-Q=(T-5)R$ over $\mathbb Z_5$ for the ordinary multiplier $Q$. Take balanced representatives of every coefficient of $R$ modulo $5^k$ and use $Q+(T-5)R_k$. This gives coefficient height at most $3\cdot5^k+1$.

## 2. What happens to the carries

Use $C_{*,0}=c-\sum_i Q_{*,i} W(s,i)$ over $\mathbb Q$ and the exact recursion $C_{*,j}=5C_{*,j-1}-U_{*,j}$. These rational carries have real absolute value below 1 throughout the window, verified by exact fractions. The corresponding integer carries of any representative are congruent to them modulo $5^k$. By the boundary calculation $C_{*,0}\equiv3\bmod5$. Equivalently the raw column at $j=0$ is zero, so $C_{*,0}\equiv c+d a(s)\bmod5$. In each run the valuation rises by one per column. A new pulse has strictly smaller valuation than the incoming term $5C_{*,j-1}$. Thus
$$
 v_5(C_{*,j})=
 \begin{cases}
 j&0\le j\le6,\\
 j-5&7\le j\le102,\\
 j-102&103\le j\le134,\\
 j-135&135\le j\le202 .
 \end{cases}
\tag{2}
$$
The support size of the carries modulo $5^k$ on columns 1 through 202 is therefore
$$
 \min(6,k-1)+\min(96,\max(0,k-2))+\min(32,k-1)+\min(68,k).
$$
It is $1,4,8,12,16,20,24$ for the first seven precisions, 99 at $k=32$, and 202 from $k=98$. For example at precision 25 the raw entries are $U_{103}=10,U_{135}=16$. The nonzero carry entries at positive indices are $C_1=15,C_{103}=15,C_{135}=9,C_{136}=20$. All values in this example are residues.

## 3. Why three positions are necessary and eventually forced

Here are the counts of **distinct outputs** with the given support sizes, over every integer recoding of $d$ in the allowed degree. The carry counts use the actual center $c$.

| Modulus | Raw size 1 | Raw size 2 | Raw size 3 | Carry size 1 | Carry size 2 | Carry size 3 |
|---:|---:|---:|---:|---:|---:|---:|
| 5 | 1 | 2 | 534 | 1 | 2 | 534 |
| 25 | 0 | 1 | 42 | 0 | 0 | 0 |
| 125 | 0 | 0 | 5 | 0 | 0 | 0 |
| 625 | 0 | 0 | 1 | 0 | 0 | 0 |

There is no zero output even modulo 5. In particular the four carry positions modulo 25 in §2 are minimal **among all recodings**. At higher precisions (2) describes the recodings from (1), without claiming they minimize the number of nonzero carries among recodings with unrestricted raw support.

For the verification, every possible change is $(T-5)R$ with $\deg R\le191$. Write $H_{j,i}=a(s+j+i)$, $1\le j\le202$, $0\le i\le192$. The changes in $U$ and in $C$ are respectively the products with $R$ of the two matrices
$$
 M_U=(H_{j,i+1}-5H_{j,i})_{j,i},\qquad
 M_C=(-H_{j,i+1})_{j,i},\qquad 0\le i\le191.
$$
The second identity follows by telescoping the integer recurrence, including $C_0$. Both matrices have a unit maximal minor at 5. Row reducing $[M\mid I]$ modulo 625 on the first 192 columns therefore leaves ten check rows $V$ on the right. The sign of $M_C$ does not affect these checks. An output $y$ modulo $5^k$ with $1\le k\le4$ is possible exactly when $Vy=Vy_{\rm ordinary}$ at that modulus.

To enumerate, start with the zero vector modulo 1. At the step from $m$ to $5m$, write $y'=y+mz$ with $z$ over $\mathbb F_5$. Require
$$
 Vz=(Vy_{\rm ordinary}-Vy)/m\bmod5.
$$
Try the five digits on each already occupied position and at most $3-|\operatorname{supp}(y)|$ new positions, each with one of four nonzero digits. A lookup for the final column makes this finite check short. Old positions cannot disappear on lifting. At 625 the sole raw solution has residues $175,35,616$ on the three stated positions. The three columns of $V$ there are independent modulo 5, checked by all 124 nonzero combinations. This forces uniqueness at every higher precision by subtracting two lifts at the first differing digit. Existence was proved in §1. The unit maximal minor also forces uniqueness of the multiplier coefficients modulo the same power.

## 4. Integer cost and dyadic dilation

For $k\ge4$, let a recoding have at most three raw positions modulo $m=5^k$. If every coefficient has magnitude less than $m/5$, the congruence to $Q_*$ forces equality over the integers in the following relations. All off-template coefficients vanish, the last three template entries are negatives of the first three, and
$$
 q_0=3q_B,\qquad 2q_{2B}=3q_0 .
$$
Indeed each difference is divisible by $m$ and has magnitude less than $m$. Thus the recoding is an integer multiple of $D_*(T)$, using primitivity. This is impossible since $0<d<D_*$.

If instead all carries including $C_0$ have magnitude below $m/6$, all raw entries outside the three specified positions must be exactly zero, by $U_j=5C_{j-1}-C_j$. Apply the uniqueness in §3 at arbitrarily high precision to this **same integer polynomial**. It would equal $Q_*$ over $\mathbb Q_5$ and hence over $\mathbb Q$, again impossible. Thus
$$
 \boxed{\quad \max_i |q_i|\ge5^{k-1},\qquad
               \max_{0\le j\le202}|C_j|\ge 5^k/6 .\quad}
\tag{3}
$$
For fixed window length these are sharp in order by the construction of §1 and the formula for the carry changes.

**Dilation.** For any $b=2^l\ge1$ take shift $121b$, degree at most $192b$ and output length $202b$. For **every** unit multiplier $d'$ at 5, the minimum raw support size is one modulo 5, two modulo 25 and three from 125 onwards. For $k\ge4$ the unique recoding modulo $5^k$ with at most three raw positions is
$$
 \frac{d'}{D_*(5^b)}D_*(T^b)
$$
using the original $B=32$ in $D_*(T)$. Here a recoding just means any integer polynomial of the indicated degree evaluating to $d'$ at 5, even for $d'$ above the ordinary digit range. The integral construction of §1 applies as before. The lower bounds (3) hold when $0<d'<D_*(5^b)$, in particular for $d'<5^{192b+1}$.

To prove this, group output rows at $jb-r$ for $1\le j\le202$, $0\le r<b$. Subtract rows four coarse steps apart. All input differences off the $b$-grid vanish. Thus with $\Delta$ as in [the witness note](WITNESS5.md#a-certificate-against-lifting-the-pulse-modulo-25) the differenced vectors are
$$
 \Delta (U_{jb-r})_j =
 \begin{cases}
 G(q_{ib})_{0\le i\le192},& r=0,\\
 G_0(q_{ib+r})_{0\le i<192},&0<r<b ,
 \end{cases}
 \qquad G=\Delta H,\qquad G_0=G\text{ without its last column}.
$$
Both matrices have full column rank modulo 5. Row reduction of $[G\mid\Delta]$ and $[G_0\mid\Delta]$ shows that $\Delta e_j$ can be in the respective images modulo 5 only for $j=135$ for $G$ and for **no** $j$ for $G_0$. These are the projected checks in the script. For $G_0$ this excludes a singleton at any precision, by dividing by the highest common power of 5, using full rank. Zero output on a class forces that class of multiplier coefficients to vanish at the tested precision.

The class $r=0$ has a nonzero output modulo 5 because $q_0$ is a unit. A single position there cannot persist modulo 25 by [the differenced certificate](WITNESS5.md#a-certificate-against-lifting-the-pulse-modulo-25), which already allows a scalar multiple of the field output. Thus for $k\ge2$ any output of total weight at most three has at least two positions on the grid and cannot afford a nonzero class off it. All multiplier coefficients off the grid vanish at that precision. On the grid the original $H$ now acts on the coarse polynomial $\widetilde Q(T)=\sum q_{ib}T^i$. Its value at 5 is a unit. Scale the polynomial modulo $5^k$ by $d/\widetilde Q(5)$ to use the original classification. An equality of values modulo $5^k$ can always be made exact by adding a multiple of $5^k$ to the constant coefficient. Undo the scaling and evaluate at $5^b$ to get the displayed formula. At $k=1$ existence and the lower bound follow directly from (1) and the grid test.

**Where a large carry must occur.** The carry bound in (3) even holds on $6b\le j\le202b$ alone, and for $b=1$ on $8\le j\le202$. Thus the boundary carry cannot bear this cost by itself. Here are two small rank checks from [the log](pulses5.txt). The determinant of $G_0$ on rows 7 through 198 is 6 modulo 7. The determinant of $H$ on rows 9 through 202 omitting 103 and 135, with columns 0 through 191, is 4 modulo 7. Both matrices are square of order 192.

Indeed if all the indicated carries were smaller than $5^k/6$, all the later raw rows outside the three positions would vanish **over the integers**. For each off-grid class, differencing on rows 7 through 198 uses only positions strictly above $6b$ and forces every coefficient in that class to vanish by the first determinant. The remaining coarse vector belongs to the kernel of the second row selection with column 192 included. That kernel is one-dimensional over $\mathbb Q$, spanned by the coefficients of $D_*(T)$. Primitivity again contradicts $0<d'<D_*(5^b)$. When $b=1$ only the second determinant is needed.

## 5. The same polynomial reduces the block remainder

For $B$ dyadic set $Z=5^B$, $F=Z^4-1$, $E=Z^4+1$, $D=FE$, $P=P(Z)$, $D_*=FP$. Write $A=A_{2B}=W(4B,8B)$ in [the notation of the scaling note](SCALES5.md#2-the-rational-blocks-are-related-across-scales). The doubling correction is $K(Y)=-Y^3+3Y^2-2$. We have
$$
 P(Y)K(Y)\equiv5Y-37\bmod(Y^4+1).
$$
In fact asking for the product modulo $Y^4+1$ to have degree at most one gives the two linear constraints of §1. It follows from $A\equiv K(Z)\bmod E$ that
$$
 A_*=\frac{P A-(5Z-37)}{E}\in\mathbb Z,\qquad
 D_* X_{4B}-A_*=\frac{5Z-37+P\epsilon_{2B}}{E},
$$
where $\epsilon_{2B}=D X_{4B}-A$. For $1\le t\le B$ and $W_t=W(4B-t,t)$, the earlier congruence $A+D W_t\equiv-2\bmod5^t$ gives $A_*+D_* W_t\equiv25\bmod5^t$. Indeed $E\equiv1$ and $P\equiv6$. This is the leading pulse of (1).

At any integer center $c_0$ at the cut $4B$ put $r=dA-Dc_0$ and $r_*=D_*c_0-d A_*$. Then
$$
 E r_* = d(5Z-37)-P r,\qquad
 r_*+25d\equiv-6(r+2d)\pmod{5^B}.
$$
At $B=32$, $c_0=5^7c-47252d$, the [exact check](pulses5.txt) gives
$$
 v_5(r_*)=2,\qquad v_5(r_*/25+d)=5 .
$$
So the seven backward places at this dyadic cut can also be read from the three-column representation. The exact polynomial accounts for a factor 25 in the corrected remainder. Five further places come from cancellation in $r_*/25+d$. The same template works with an arbitrary unit multiplier after 5-adic normalization, so its existence cannot by itself choose good multipliers or prove increasing depth. The open problem is still to force unbounded gains for integers of the right real size.

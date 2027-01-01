# A smaller continued fraction for the original carry witness

[Detecting a gain at an earlier cut](PARENT5.md) removes the compulsory congruence from (3). It recovers both the 193-digit and 910,263-digit multipliers by the valuation of an ordinary Euclidean remainder. Sections 6–7 give a sufficient test on reversed denominators and a converse in a central height range.

The 193-digit multiplier at shift 121 can be recovered from **convergent 79** of a rational number constructed from the **128 digits at shift 64**. Its next partial quotient is exactly **21,696,637**. The associated pair of integers has 61 and 66 base-5 digits. This gives a short search prescription and an exact test for using the same mechanism at increasing scales.

There are two ingredients. The three-pulse polynomial in [PULSES5](PULSES5.md) is an intermediate row of an integral change of coordinates. The final row removes one complete dyadic layer of the inverse rational in [SCALES5](SCALES5.md). One must still pay two real error terms. Neither the sparse pulse nor a large partial quotient of the smaller rational, taken alone, proves that the real liminf vanishes.

## 1. Removing the top layer

Take $B\ge4$ dyadic, $Y=5^B$, $F=Y^4-1$, $E=Y^4+1$ and $D=FE$. Set
$$
 a=A_B=W(2B,4B),\qquad A=A_{2B}=W(4B,8B),\qquad g=6B .
$$
Use the polynomials evaluated at $Y$
$$
 \begin{aligned}
 K&=-Y^3+3Y^2-2,& P&=9Y^2+2Y+6,\\
 V&=-5Y^3-37Y^2-11Y-23,& \alpha&=100-22Y-5Y^2 .
 \end{aligned}
$$
Here $V=V_2$ of the inverse table and $146-VK=E\alpha$. In the doubling identity [SCALES5, (7)](SCALES5.md#2-the-rational-blocks-are-related-across-scales) one has the actual equality
$$
             A=E\big(Y^2 a-F W(2B,2B)\big)+K .                    \tag{1}
$$
The bracket rotates the two halves of $a$. It is the first half of $A$, and the second half differs from it by $K$ as in the four grid comparisons of (7).

Fix $0\le t\le2B$. For any signed integers $d,r$ the two original lattice conditions become
$$
 \begin{aligned}
  r\equiv Ad\pmod D,\quad 5^t\mid r+2d
  \quad\Longleftrightarrow\quad
  &r=Kd+EH,\quad H\in\mathbb Z,\\
  &H\equiv Y^2 a d\pmod F,\quad 5^t\mid H .                        \tag{2}
 \end{aligned}
$$
Indeed $K+2=Y^2(3-Y)$ and $E$ is a unit at 5. Thus $H/5^t\equiv5^{2B-t}ad\bmod F$ gives an exact rotation of the smaller rational block. There is no division by a possible nonunit modulo $F$.

There is also an unshifted recursion through all layers. Fix a global integer numerator $c$ and multiplier $d$, and put $c_n=5^{2n}c-dW(0,2n)$, $r_n=A_nd-(5^{4n}-1)c_n$. Then $c_{2B}=Y^2 c_B-dW(2B,2B)$. Substitution in (1) gives $r_{2B}=Kd+EY^2r_B$. Formula (2) allows intermediate cuts where the numerator can be moved back only $t$ places.

## 2. The six integers

Write $X_i=u_i d+v_i H=(w_i d+v_i r)/E$. The following table gives both expressions. The labels $X_i$ in this table are local coordinates, distinct from the real digit tails $X_s$ elsewhere.

| $i$ | Name | $u_i$ | $v_i$ | $w_i=E u_i-Kv_i$ |
|---:|---|---|---|---|
| 0 | $d$ | $1$ | $0$ | $E$ |
| 1 | $H$ | $0$ | $1$ | $-K$ |
| 2 | $U$ | $1$ | $-Y-3$ | $9Y^2-2Y-5$ |
| 3 | $R$ | $25-9Y$ | $P$ | $37-5Y$ |
| 4 | $T$ | $\alpha$ | $-V$ | $146$ |
| 5 | $r$ | $K$ | $E$ | $0$ |

The five consecutive determinants $c_i=u_i v_{i+1}-v_i u_{i+1}$ are
$$
                    1,\ -1,\ 81,\ -25,\ 146 .
$$
Thus the image on coordinates $i,i+1$ has index $|c_i|5^t F$ in $\mathbb Z^2$. The inverse is integral on the image, with
$$
 c_i d=v_{i+1}X_i-v_i X_{i+1},\qquad
 c_i r=w_i X_{i+1}-w_{i+1}X_i .
$$
The rows arise by polynomial division of $K$ against $E$, making the coefficient of $d$ in $E X_i$ successively smaller. Directly,
$$
 U=d-(Y+3)H,\quad R=(25-9Y)U+81H,\quad
 81T=25U+(45Y+323)R,\quad 25r=(5Y-37)T+146 R .
$$
In particular $ER=Pr-(5Y-37)d$. So $R=-r_*$ in [the three-pulse calculation](PULSES5.md). This identifies the correction selected by those seven coarse raw columns purely from the block remainder.

**Forced and variable places.** If $t\ge3$ and $5\nmid d$, then $d,U,r$ are units, $v_5(R)=v_5(T)=2$, and
$$
 \begin{aligned}
  R/25&\equiv (1-9Y/25)U &&\pmod{5^{t-2}},\\
  z:=T/25&\equiv -(2-11Y/25)r &&\pmod{5^{t-2}} .                  \tag{3}
 \end{aligned}
$$
The valuations follow from the $u_i$ column, since $H$ vanishes modulo $5^t$. The first congruence uses $81H$. For the second use
$$
       146(r+2d)=(146+2V)r+2ET,\qquad
       146+2V=100-22Y-74Y^2-10Y^3 .
$$
Each test in (3) separately recovers the full depth after adding two and capping at $2B$. At $t\le B$ the second test is again the original shape, $5^{t-2}\mid z+2r$. At deeper cuts the term $11Y/25$ matters. For example at $B=16384$ the uncorrected depth is 16382, the corrected depth is 17297, and the original gain is 17299.

## 3. The smaller rational and exact reconstruction

Let $2\le t\le2B$, and set
$$
 m=2F/g,\quad M=73m\,5^{t-2},\quad A_0=K+Y^2 a E .
$$
The integer $J\in[0,M)$ is specified by three congruences
$$
 \begin{aligned}
 25(A_0/g)J&\equiv\alpha-Y^2 a V &&\pmod m,\\
 25EJ&\equiv -Vg &&\pmod {73},\\
 J&\equiv (11Y/25-2)g &&\pmod {5^{t-2}} .                         \tag{4}
 \end{aligned}
$$
Only the smaller block $a$ is needed. In fact $A_0\equiv A\bmod D$, and $\gcd(A,D)=g$ by [SCALES5, (8)](SCALES5.md#2-the-rational-blocks-are-related-across-scales). Since $2F\mid D$ and $g\mid 2F$, $\gcd(A_0/g,m)=1$. The order of 5 modulo 73 is 72, so neither $E$ nor $F$ is divisible by 73. All inversions in (4) are legitimate.

The **entire** signed lattice in (2) is parameterized by
$$
 \boxed{\quad r=gq,\qquad z=Jq-Mp,\qquad
           d=\frac{25E z+V r}{146},\qquad p,q\in\mathbb Z .\quad}   \tag{5}
$$
For necessity, $g\mid r$ by (2) and $25\mid T$ by the table. In addition to $146d=25Ez+Vr$ one has $146H=\alpha r-25Kz$. Subtract $146Y^2ad$ from this last identity and use (2). Then
$$
                  25A_0 z\equiv(\alpha-Y^2 a V)r\bmod146F.        \tag{6}
$$
Reducing at $2F$ gives the first relation of (4) for $z,q$ after division by $g$. The second follows from the formula for $d$. The last follows by the same identity used in (3), also for nonunits and for $t=2$.

For sufficiency take $r,z$ from (5). The numerator for $d$ is even since $E,r$ are even, and divisible by 73 by (4). Equation (6) holds modulo $2F$ by construction. To check it modulo 73 multiply its two sides by $E$ and use $25Ez\equiv -Vr$ and $E\alpha+KV=146$. Thus (6) holds modulo $146F$. It says precisely that $H=(\alpha r-25Kz)/146$ is integral and congruent to $Y^2ad\bmod F$. Substitution gives $r=Kd+EH$, and the third congruence in (4) gives $5^t\mid r+2d$ using $146(r+2d)$. This proves (5) without losing an index at 2, 5 or 73.

## 4. The score and a sufficient criterion

For any pair from (5) with $5\nmid d$, change the simultaneous sign to have $d>0$. Use the center supplied by (2) at shift $s=4B-t$. Write $\epsilon=D\{5^{4B}x\}-A$, so $|\epsilon|<2Y^{-6}$. The signed score is exactly
$$
   \frac{d(r+\epsilon d)}{5^tD}
       = q\left(q\frac JM-p\right)
        +\frac{Vr^2}{146\cdot 5^t D}+\frac{\epsilon d^2}{5^t D}.     \tag{7}
$$
This is a real equality before taking absolute values. It follows by substituting (5) once in $dr$ and using $M=146 F5^{t-2}/g$. The absolute value bounds $d\|d5^s x\|$ from above.

Suppose along dyadic $B\to\infty$ there are convergents $p/q$ to $J/M$ with next digits tending to infinity. A sufficient size test is
$$
 5\nmid q,\qquad
     g q=o(5^{t/2}Y^{5/2}),\qquad
     |Jq-Mp|=o(5^{t/2}Y^3).                                       \tag{8}
$$
Indeed $5\nmid r$ implies $5\nmid d$. The second term of (7) is $o(1)$ since $V=O(Y^3)$. Then $d=o(5^{t/2}Y^7)$ by (5), so the third term is $o(1)$. Since $s\ge2B$, these would give a zero family. In particular, within these two size bounds any zero family with $q\ne0$ also forces a vanishing ordinary continued-fraction product on the reduced rational. The existence of such a sequence is open here.

**Recovering the numbers.** Use $B=32,t=7$, form (4), take convergent 79 with $0/1$ at index zero, and reverse the sign of $(p,q)$ for $d>0$. This gives
$$
 \begin{aligned}
 r&=-1913621199093403739010076593135247929556416,\\
 z&=3229349338358377251476294153798760816194328457.
 \end{aligned}
$$
The pair is coprime and $v_5(z+2r)=5$. At the final shift $c=((Ad-r)/D+dW(121,7))/5^7$ recovers the original numerator. The reduced inverse score $146\cdot5^5 F/|rz|$ has floor 21,696,637, while $146F/|rz|$ has floor 6,942. The actual score has the same inverse floor by the independent interval check of [WITNESS5](WITNESS5.md). A second example uses $B=8192$, $t=3800$ and convergent **21,012** of (4), whose next digit is **491,695,192**, recovering the 53,969-digit multiplier. In the other six examples of [the larger search](SCALES5.md#evidence-and-how-to-reproduce-it) the $Vr^2$ term cannot simply be discarded.

Run [descent5.py](descent5.py) with Python 3.10 or later for [the log](descent5.txt). It checks both directions on small layers, including nonprimitive and negative pairs, and the six coordinates for all eight witnesses. The routines `smaller`, `inverse` and `lift` require only the smaller block. The comparisons with the known witnesses independently use the larger block.

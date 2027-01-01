# The same three pulses at a second scale

[The earlier continued fractions](PARENT5.md) distinguish the two high-gain witnesses from other unit multipliers with the same pulse template. The winning Euclidean remainders have 10 and 16 trailing base-5 zeros, respectively.

Let $x$ be the ordinary base-5 lift of [WITNESS5](WITNESS5.md). Use $a(n)$ for its digits, $X_s=\{5^s x\}$ and $W(s,j)$ for the next $j$ digits as a base-5 integer. No signed change to $x$ is involved.

## 1. An explicit infinite family

Take $N=262144$, $D=5^{4N}-1$, $A=W(2N,4N)$ and $t_0=69056$. Form
$$
  Y_{t_0}=\frac{A+D W(2N-t_0,t_0)}{5^{t_0} D}.
$$
Take convergent **1235648** of $Y_{t_0}$, numbering $0/1$ as convergent zero. Write it $c_0/d$. The denominator has 910,263 digits in base 5 and $5\nmid d$. Put $s=455229$, $t=2N-s=69059$, $c=(c_0+d W(s,3))/125$. Then
$$
 \boxed{\quad q_j=5^{455229+16777216j}d,\quad j\ge0,\qquad
 \sup_j q_j |q_j|_5\|q_jx\|<1/1244398355342.\quad}                 \tag{1}
$$
The [screen](stream5-262144.txt) used stride 16 and threshold 100,000,000,000. It processed 26,216,841,064 partial quotients. The [replay](stream5-audit-262144.txt) checks both hits. A second one at shift 298798 has a different multiplier of 87,391 digits with inverse floor 133,907,485,871.

Here are two integer tests for (1). In both let $H=1244398355342$.

* With $b=5^{1820578}$ and $\Delta=d W(s,1820578)-cb$, one obtains
  $$
     0<\Delta-d,\qquad H d(\Delta+d)<b<(H+1)d(\Delta-d).
  $$
  The interval allows every digit continuation. The largest power of 2 dividing an index in $[s+1,s+1820578]$ is $2^{21}$. Adding $8\cdot2^{21}j$ preserves the odd part of every such index modulo 8. The first inequality for the product therefore holds with a common strict margin along the displayed progression.
* Put $Z=5^N$, $r=d(A+D W(2N-t_0,t_0))-5^{t_0}D c_0$. Then $v_5(r+2d)=t$, and
  $$
     H d (|r| Z^3+2d)<5^t D Z^3<(H+1)d (|r| Z^3-2d).
  $$
  Use $dX_s-c=(r+d\epsilon)/(5^t D)$ and $|\epsilon|<2 Z^{-3}$ from [the rational-block calculation](WITNESS5.md#4-the-256-digit-rational-block). This second check at the initial shift uses the omitted digits analytically.

The two tests give the exact floor of the inverse product, including its distinction from the next partial quotient. The [earlier bound](STREAM5.md) at shift 87968 also has a [Lean certificate](LaiLower.lean). The computations here use exact integer arithmetic.

## 2. Three descriptions of the gain

1. At shift **455245**, $y=5^{16}c-d W(s,16)$ gives the real convergent $y/d$, with next digit **8**. The [trace](stream-trace5-455229.txt) checks $1/10<d|dX_{s+16}-y|<1/2$ and uses the preceding neighbor as in [STREAM5 §1](STREAM5.md#1-two-exact-checks-and-the-source-of-the-gain). Since $c+d a(s)\equiv2\bmod5$, the congruence for the preceding block of 16 digits fails at 17. The inverse product grows by exactly $5^{16}$ in these 16 steps.
2. The rational convergent of §1 has next digit **9955186842**. It accounts for a portion of the gain before the last three steps. The 69,059 places in $r+2d$ count from the dyadic reference cut. Most are imposed already in the denominator of $Y_{t_0}$. They are not an extra factor $5^{69059}$ on top of the 16-step gain.
3. Set $B=131072$, $Y=5^B$, $E=Y^4+1$, $F=Y^4-1$, $g=6B$ and $V=-5Y^3-37Y^2-11Y-23$. Construct $J/M_0$ by [DESCENT5 (4)](DESCENT5.md#3-the-smaller-rational-and-exact-reconstruction) with $M_0=146 F 5^{t-2}/g$. This uses only the smaller block $W(2B,4B)$. Take convergent **281112**, with next digit **1244398355341**, and write it $p/q$. Then
   $$
     r=gq,\qquad z=Jq-M_0 p,\qquad d=(25Ez+Vr)/146
   $$
   with the common sign chosen to make $d>0$. The [direct reconstruction](descent-stream5.txt) gives lengths 207355 and 385976 for $|r|$ and $|z|$. Both are 5-adic units. One has $v_5(z+2r)=69057$. The identity $146(r+2d)=(146+2V)r+50Ez$ explains the other two places because $146+2V\equiv100\bmod Y$ and $t<B$.

The reduced product $|rz|/(g M_0)$ and the actual product have the same inverse floor. The former next digit is one smaller. This is a second large instance of [the sufficient size test](DESCENT5.md#4-the-score-and-a-sufficient-criterion) at the original three-pulse shape. For an asymptotic proof one would have to force unbounded next digits together with both size bounds there.

## 3. The raw output and the integer carries

Let $L=910262$ and $M=910280$. The trace verifies $5^{-M-1}<dX_s-c<5^{-M}$. With the ordinary multiplier digits the 910,280 raw columns range from 2,272,374 to 2,280,278. Exactly 728,085 survive modulo 5. The ordinary carries are in $[568332,569845]$. [Bit-reversed rounding](BALANCE5.md) gives signed digits of absolute value at most 5, raw outputs in $[-92,95]$ and carries in $[-17,20]$.

A different recoding explains the match with 21,696,637. Here $s=4B-t$, $1\le t\le B$, $6B\le L$ and $t+6B\le M<t+7B$. The [same polynomial](PULSES5.md#1-the-polynomial-behind-the-three-columns)
$$
 D_*(T)=(T^{4B}-1)(6+2T^B+9T^{2B}),\qquad Q_*=\lambda D_*,\quad
 \lambda=d/D_*(5)\in\mathbb Z_5^\times
$$
has raw output
$$
 U_*=\lambda(25 e_{69059}+5 e_{462275}-37 e_{593347}).
$$
The seven grid values are always $25,0,0,5,-37,0,0$ by the odd-part rule. Off the grid the difference by $4B$ vanishes. The two end positions plus the middle position thus scale in *absolute index* as $4B,7B,8B$, including in the original $B=32$ case. The agreement holds for **any unit multiplier** with this degree allowance and window. Consequently the three pulses by themselves cannot select an exceptional approximant.

The boundary value is $C_{*,0}\equiv c+d a(s)\equiv2\bmod5$. The incoming term has larger valuation at every pulse. Thus
$$
 v_5(C_{*,j})=
 \begin{cases}
 j&0\le j<69059,\\
 j-69057&69059\le j<462275,\\
 j-462274&462275\le j<593347,\\
 j-593347&593347\le j\le910280.
 \end{cases}
$$
These are congruences for actual integer recodings at every precision, by taking integer representatives after division by $T-5$ as in [PULSES5](PULSES5.md). The [large Hankel tests](wall-pairs5.txt) give computational minima of one raw position through 25, two at 125 and 625, and three at 3125. The lower bound at 3125 persists by reduction, and the displayed recoding gives the upper bound at all higher precisions. These tests allow arbitrary integer coefficients at the specified degree. See the [screen summary](SCREENS5.md) for verification status.

## Reproduction

With Python 3.10 or later, from the project root, use the following standard-library commands. The last command can also write the full integer sequences if given a CSV path via `--csv`.

~~~text
python -B lifting/stream5.py --audit lifting/stream5-262144.txt --threshold 100000000000
python -B lifting/half5.py
python -B lifting/descent_stream5.py
python -B lifting/stream_trace5.py --triple 262144 69056 1235648
~~~

[half5.py](half5.py) predicts quotient batches from high bits and certifies their entire continuant matrices against the original integers. For a proposed positive digit prefix, the inverse matrix must give consecutive remainders $x>y\ge0$. If $y=0$ the final digit must exceed 1. A failing suffix is undone exactly. Reverse substitution then proves all accepted divisions. The routine has been compared with ordinary Euclid on the control cuts of [STREAM5](STREAM5.md) and on 1,120 additional integer pairs.

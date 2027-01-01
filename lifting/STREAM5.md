# Fifteen backward places from a partial quotient of six

Use the original ordinary $0,2,3$ lift $x$ and notation of [WITNESS5](WITNESS5.md). The best vector here can be specified without writing its 132,586 base-5 digits. Set $N=65536$, $D=5^{4N}-1$, $A=W(2N,4N)$ and
$$
 Y_t=\frac{A+D W(2N-t,t)}{5^tD},\qquad W(s,0)=0.
$$
Let $d$ be the denominator of convergent **179970** of $Y_{43092}$, where convergent zero is $0/1$. Then $5\nmid d$ and
$$
 \boxed{\quad q_j=5^{87968+2097152j}d,\quad j\ge0,\qquad
 \sup_j q_j|q_j|_5\|q_jx\|<\frac1{231470270276}.\quad}
$$
The [Lean kernel certificate](LaiLower.lean) for the strict liminf bound uses a longer prefix and a factorial return step. The [axiom log](../results/lai-lower-axioms.log) lists just the three standard axioms. The explicit progression above uses the shorter prefix below. Neither construction makes the liminf zero. For a fixed nonzero multiplier the infimum over all shifts is strictly positive by [TRANSFER](TRANSFER.md).

## 1. Two exact checks and the source of the gain

Let $c_0/d$ be the indicated convergent, $t=43092$, and set
$$
 r=d(A+D W(2N-t,t))-5^tD c_0,\qquad
 h=\min(N,v_5(r+2d)),\qquad s=2N-h.
$$
The next partial quotient is 947. The [exact replay](stream5.py) gives $h=t+12=43104$, $s=87968$, and the integer center
$$
 c=(c_0+dW(s,12))/5^{12}.
$$
For $Z=5^N$ and $\epsilon=D X_{2N}-A$, the signed error is
$$
 dX_s-c=\frac{r+d\epsilon}{5^h D},\qquad -2Z^{-3}<\epsilon<0.
$$
With $B=231470270276$ the integers satisfy
$$
 B d (|r| Z^3+2d)<5^hD Z^3<(B+1)d(|r| Z^3-2d).
$$
This proves both strict sides of $B<1/(d\|dX_s\|)<B+1$. It uses the [omitted-layer bound](WITNESS5.md#4-the-256-digit-rational-block).

One can instead compute $b=5^{265224}$ and $\Delta=d W(s,265224)-c b$. The fresh prefix gives
$$
 0<\Delta-d,\qquad B d (\Delta+d)< b <(B+1)d (\Delta-d).
$$
Every digit continuation lies in the same interval. The greatest power of two dividing any index in $[s+1,s+265224]$ is $2^{18}$. Adding $8\cdot 2^{18} j$ preserves all those odd parts modulo 8, so the second proof works uniformly over the entire displayed progression.

For the mechanism, follow the *same* $d$ forward by 15 places. With $y=5^{15}c-dW(s,15)$ one gets
$$
 \frac1{10}<d|dX_{87983}-y|<\frac12,\qquad
 y+d W(s,15)=5^{15}c,\qquad c+d a(s)\equiv1\pmod5 .
$$
Thus $y/d$ is a real convergent and the backward depth is exactly 15. Its next digit is 6. The [integer trace checker](stream_trace5.py) finds the preceding neighbor $z/v$ from $dz-yv=1$, $0<v<d$ and bounds the floor of $1/(5^{15}d|dX_s-c|)-v/d$ using both prefix endpoints. This is the same backward-gain test that gave ten places at shift 131 in [the 193-digit case](WITNESS5.md#1-the-numerator-accounts-for-ten-places).

## 2. Integer carries and two raw positions

Write $L=132585$, $M=132602$ so $5^{-M-1}<dX_s-c<5^{-M}$. In the [exact computation](stream-trace5.txt) the ordinary multiplier has digit sum 264,611. Its raw columns range from 329,262 to 332,359. Of the $M$ columns, 106,054 survive modulo 5. The ordinary carries lie in $[82373,82996]$. With [balanced signed coefficients](BALANCE5.md) of absolute value at most 5 the same multiplier has raw range $[-80,86]$ and carries in $[-16,17]$.

For a different objective, retain degree at most $L$ and minimize the number of raw positions. Take $B_0=32768$ and
$$
 Q_*(T)=\lambda (T^{4B_0}-1),\qquad \lambda=\frac{d}{5^{4B_0}-1}\in\mathbb Z_5^\times.
$$
The difference $a(s+j+4B_0)-a(s+j)$ vanishes off the $B_0$-grid. On it the four comparisons are at $s+j=3B_0,4B_0,5B_0,6B_0$ with differences $0,0,-1,3$. Consequently
$$
 U_*=\lambda(-e_{75872}+3e_{108640}).
$$
As in [PULSES5](PULSES5.md), reduce the coefficients of $(Q_*-Q)/(T-5)$ modulo any $5^k$ and add the resulting multiple of $T-5$ back to $Q$. This gives integral coefficients, preserves the exact evaluation $d$ and realizes the two raw positions modulo $5^k$.

Here $a(s+4B_0)=a(s)=3$, so $C_{*,0}=c-\lambda W(s,4B_0)\equiv1\bmod5$. Each new unit pulse resets the valuation. It follows that
$$
 v_5(C_{*,j})=
 \begin{cases}
 j&0\le j<75872,\\
 j-75872&75872\le j<108640,\\
 j-108640&108640\le j\le132602.
 \end{cases}
$$
The number of surviving carries at positive indices is $\min(75871,k-1)+\min(32768,k)+\min(23963,k)$. Thus two raw positions can give **every** carry position at sufficiently high precision. The raw description alone gives no height control for the integer carries.

## 3. Streaming continued fractions across neighboring shifts

The [Rust search](stream5.rs) starts from a single rational continued fraction, omitting its leading zero. For stride $l$ put $w=W(2N-t-l,l)$. The next input satisfies
$$
 Y_{t+l}=(w+Y_t)/5^l .
$$
Thus on the reciprocal complete quotient one starts with the matrix
$\bigl(\begin{smallmatrix}5^l&0\\ w&1\end{smallmatrix}\bigr)$. Absorb each incoming digit $a$ by right multiplication by $\bigl(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\bigr)$. Both columns bound the output on the nonnegative cone. If the two ratios have a common finite positive floor $b$, emit $b$ and apply the inverse digit matrix on the left. All entries remain nonnegative. When the input ends the first column represents the exact remaining ratio, so Euclid finishes the output. Arithmetic is integral with overflow checks enabled.

At a sampled cut $t$ put $u=\min(l-1,N-t)$ and $w'=W(2N-t-u,u)$. For every convergent $c_0/d$ compute $c_0+w'd$ modulo $5^u$ by the same continuant recurrence. For $k\le u$ the suffix of $w'$ of length $k$ is exactly the block needed for the backward test. If $k$ is the resulting truncated valuation and the next quotient is $a$, the inverse rational product after those $k$ steps is at most $(a+2)5^k$. This is a screening bound. Every reported hit is reconstructed and checked independently.

Two details matter when interpreting the output.

* The replay uses the full $h\le N$, which can give more backward steps than the truncated test. If $5\mid d$ at the sampled cut, primitivity forces $h=t$. Put $d=5^v d'$ and move to shift $s+v$ with center $c'=c-d' W(s,v)$. Then $d'X_{s+v}-c'=dX_s-c$. The original $d$ is still used inside $r+d\epsilon$ in the omitted-layer test. Deduplicate using the normalized triple $(s+v,d',c')$.
* A large rational hit can fail on the true tail. At cut 18,298 the estimate is 1,460,400,390,625. At the proposed center the actual inverse floor is zero. This rejects that vector at that center. It gives no bound on unrelated centers or longer searches.

### Runs

| $N$ | Stride | Screen threshold | Quotients processed | Raw hits |
|---:|---:|---:|---:|---:|
| [65,536](stream5-65536.txt) | 14 | 3,400,686,747 | 1,872,812,353 | 15 |
| [131,072](stream5-131072.txt) | 16 | 100,000,000,000 | 6,554,557,140 | 0 |

The [audit](stream5-audit.txt) at 65,536 found twelve distinct normalized vectors. Nine had positive inverse floors, eight exceeded the screen threshold. The cut 40,222 gives 2,398,742,262. Cuts 9,114 and 9,128 yield the same vector at 121,944 with inverse floor 106,605,081,458. Cuts 43,092 and 43,106 yield the same best vector. In the latter representation the denominator has an extra factor 25. The table describes these particular screens and makes no global optimality claim.

### Reproduction

From the project root with an existing scratch directory `.work`, the first three Python checks need only the standard library. To export all multiplier coefficients, raw outputs and carry integers add `--csv .work/trace-87968.csv` to the trace command.

~~~text
python -B lifting/stream5.py --replay 65536 43092 179970
python -B lifting/stream_trace5.py --triple 65536 43092 179970
python -B lifting/stream5.py --audit lifting/stream5-65536.txt --threshold 3400686747 --old
rustc --edition 2021 -O -C overflow-checks=yes lifting/stream5.rs -o .work/stream5.exe
python -B lifting/stream5.py --check .work/stream5.exe
python -B lifting/stream5.py --seed 65536 0 --path .work/stream-65536-0.in
.work/stream5.exe 65536 14 3400686747 0 65536 .work/stream-65536-0.in
~~~

The control tests compare 1,168,824 quotients at 1,122 sampled cuts and 88,147 hit tuples with separate unbatched Euclidean calculations. To reproduce the second screen replace 65536 by 131072 in the last two commands and the stride and threshold by the corresponding table entries.

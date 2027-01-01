# Which small block remainders survive the infinite tail?

This note uses the original ordinary digit word at 5 and the [dyadic lattice](SCALES5.md). It gives a uniform lower bound for **every nonzero remainder** of the rational approximation, including denominators so large that replacing the true number by the periodic block need not be accurate. It also rules out a tempting shortcut using the [dense inverse orbit](INVERSE5.md).

Let $N=2^k$, $Z=5^N$, $D=Z^4-1$, $A=W(2N,4N)$, $W_t=W(2N-t,t)$ and $0\le t\le N$. The rational and real numbers at the cut are
$$
 Y_{N,t}=\frac{A+D W_t}{5^t D},\qquad
 X_{2N-t}=Y_{N,t}+\frac{\epsilon_N}{5^tD}.
$$
As in [WITNESS5, §4](WITNESS5.md#4-the-256-digit-rational-block), $\epsilon_N=D X_{2N}-A$. In fact
$$
 \epsilon_N=-Z^{-3}+O(Z^{-4}).                                     \tag{1}
$$
In the difference of tails with spacing $4N$ the only possible differences are on the $N$-grid. The first two comparisons agree and the third has $a(9)-a(5)=-1$. All other terms are bounded by $3\sum_{j\ge4}Z^{-j}$.

**Claims.** For some $K>0$ and all large dyadic $N$, all $0\le t\le N$ and all integers $d>0,c$, put $r=d(A+D W_t)-5^tD c$. Then
$$
 \begin{aligned}
 r\ne0\quad&\Longrightarrow\quad
          \frac{d|r|}{5^t D}\ \ge\ \exp(-K\sqrt N),                  \tag{2}\\
 d|dX_{2N-t}-c|\le 1\quad&\Longrightarrow\quad
          |r|\ \ge\ 5^{(N+t)/2}\exp(-K\sqrt N).                     \tag{3}
 \end{aligned}
$$
One can replace 1 by any fixed positive bound in (3), with the starting scale depending on it. In particular, a small inverse denominator $R=r/(3N)$ cannot be used to make a good true approximation, even if one uses all available backward places. The exponent $(N+t)/2$ is an exclusion threshold. No assertion of attainability at that threshold is needed.

## 1. A finite field calculation up to the full denominator

For $N$ dyadic let $a^{(N)}$ agree with $a$ through $2N$, then repeat the next $4N$ letters forever. Write $F^{(N)}(T)$ for its series in $T^{-1}$ starting at index 1. Thus $Y_{N,t}$ is the real base-5 value of this word at shift $s=2N-t$. For $N\ge2$ one has over the integers
$$
 F^{(N)}(T)=\frac{T^3(2T^4+3)}{T^8-1}+F^{(N/2)}(T^2).
$$
Indeed the odd layer retains its period eight, and the even letters before and after repeating are exactly the shorter construction.

Work modulo 5. Use $j$ for the first strictly negative index, with value infinity for a polynomial. We claim that for every nonzero polynomial $Q$ divisible by $T^4-1$,
$$
 j\big(T^{2N-t}Q F^{(N)}\big)>\deg Q
     \quad\Longrightarrow\quad T^t(T^{4N}-1)\mid Q .                 \tag{4}
$$
For $N=1$ the only extra assertion is at $t=1$. Multiplication by $T^4-1$ then leaves the single fractional coefficient $a(6)-a(2)=-2$, so $Q/(T^4-1)$ must have zero constant term.

At $N\ge2$ the odd term becomes $2T^3/(T^4+1)$ in the field. The subtraction at $T,-T$ in [the field lemma](README.md#4-a-word-giving-the-contrast-in-every-odd-characteristic) gives $T^8-1\mid Q$. To recall the key step, write $T^s QF^{(N)}=A_0+O(T^{-\deg Q-1})$. Cross-multiply the two signs and divide by $T^s(T^4-1)$. The odd rational difference leaves a polynomial plus an error $O(T^{-5})$ with denominator dividing $T^4+1$, so the error vanishes. Thus $T^4+1$ divides $Q(T)Q(-T)$. Its irreducible factors $T^2\pm2$ are invariant under the sign change.

Write $Q=Q_0(T^2)+TQ_1(T^2)$. Both $Q_e$ are divisible by $T^4-1$. After the odd rational term has been cleared, the parity class of $s+e$ comes from $Q_e$. For **each** nonzero $Q_e$ the series
$$
 T^{s_e} Q_e(T) F^{(N/2)}(T),\qquad
 s_e=\lfloor(s+e)/2\rfloor=N-t_e,\qquad t_e=\lceil(t-e)/2\rceil
$$
has its first $\deg Q_e$ fractional coefficients zero. Indeed their old indices are $2i-((s+e)\bmod2)$, positive and at most $\deg Q$. Here $0\le t_e\le N/2$. By induction $T^{t_e}(T^{2N}-1)\mid Q_e$, also true when $Q_e=0$. Since $2t_e+e\ge t$, recombination gives (4). Using both parities is important at the end of this finite descent.

Consequently for any nonzero rational polynomial $P$ of degree $l$ with $l+4<4N+t$,
$$
                 j(T^{2N-t}P F^{(N)})\le l+8 .                    \tag{5}
$$
Indeed clear denominators and take primitive coefficients. An initial stretch of $l+8$ exact zeros would survive reduction, and multiplying by $T^4-1$ would leave at least $l+4$ zeros. This contradicts (4) even if the degree drops.

## 2. The rational product

We give the cutoffs since the estimate must hold even near the end of a finite continued fraction. Take $b$ the least dyadic integer at least $20\sqrt N$, so $20\sqrt N\le b<40\sqrt N$ and $b\mid N$ for large $N$. Put $z=5^b$, $M=N/b$, and write $2N-t=ub+v$ with $0\le v<b$. Then $t'=2M-u=\lceil t/b\rceil$ lies in $[0,M]$.

For $\log_5 d\ge4N+t-16b$ the integer inequality $|r|\ge1$ gives (2) immediately. Otherwise put $l=\lceil\log_z d\rceil+6$. Then $l+4<4M+t'$ and $l\le5M$. By the [minor estimate and polynomial construction](TRANSFER.md#2-proof), solve the $l$ equations for the first $l$ fractional coefficients of $T^u P(T)F^{(M)}(T)$ to vanish with $\deg P\le l$ and nonzero integral coefficient vector of height at most $36^l$. To check applicability, deleting the multiples of each dyadic $b'\le M$ leaves a sequence of period $4b'$. The prefix and repeated block agree off that grid. The row subtraction proof uses only $b'$ with $4b'\le l$, hence only $b'\le M$. Its constants are $h=4,H=3$. Thus the minor bound applies, regardless of the shift. At a degree drop (5) still applies, so the first nonzero negative index $j$ satisfies $l+1\le j\le l+8$.

Write $T^u P F^{(M)}=A_0+E$ with polynomial part $A_0$. All coefficients of $E$ have magnitude at most $M_l=3(l+1)36^l$, and $4M_l+2<z$ for large $N$, since $l\le5N/b$ and $b^2\ge400N$. At evaluation this gives
$$
  \tfrac12 z^{-j}\le |E(z)|\le2M_l z^{-j}.
$$
Splitting off the periodic layers from $F^{(N)}$ leaves $F^{(M)}(T^b)$ and a rational function cleared by $T^{4b}-1$. Therefore for $B=(z^4-1)P(z)$ some integer $a_0$ satisfies
$$
 B Y_{N,t}-a_0=(z^4-1)5^v E(z),\quad 0<|B|\le d z^{12},\qquad
 \frac{1}{4d z^{11}}\le |B Y_{N,t}-a_0|<\frac{1}{2d}.
$$
Here $z^l\le d z^7$, and for the upper error use $2M_l z^{4-l}\le2M_l/(d z^2)$. The nonzero leading coefficient and the bound $36^l<z-1$ give $B\ne0$.

If $Bc-da_0\ne0$, the integer separation gives $d|dY_{N,t}-c|\ge1/(2z^{12})$. Otherwise $d|dY_{N,t}-c|=d^2|B Y_{N,t}-a_0|/|B|\ge1/(4z^{23})$. This proves (2).

## 3. Putting back the tail

Put $P_0=5^t D$. If $r=0$ then $d$ is a multiple of $P_0/(3N)$ by [SCALES5, (8)](SCALES5.md#2-the-rational-blocks-are-related-across-scales), since $A+D W_t\equiv-2\bmod5^t$. The actual product is at least $P_0|\epsilon_N|/(3N)^2$, which tends to infinity uniformly in $t$.

For $r\ne0$, assume $d|r+d\epsilon_N|/P_0\le1$. If $d|\epsilon_N|\le2|r|$, then (2) gives
$$
 |r|^2\ge \tfrac12 P_0|\epsilon_N|\exp(-K\sqrt N).
$$
In the other case $d^2|\epsilon_N|\le 2P_0$, so (2) gives
$$
 |r|\ge \sqrt{P_0|\epsilon_N|/2}\exp(-K\sqrt N).
$$
Since $P_0|\epsilon_N|\sim 5^t Z$, both yield (3) after changing $K$.

For any fixed $\delta>0$ this distinguishes two regimes.

* Below $d=5^{(7N+t)/2-\delta N}$, putting back the real tail changes the rational score by $O(5^{-2\delta N})$. Relative to any nonzero rational score the change tends to zero by (2).
* Above $d=5^{(7N+t)/2+\delta N}$, a bounded true score requires $r=-d\epsilon_N(1+O(5^{-2\delta N}))$. It comes from cancellation against the tail.

At the transition either mechanism can matter. The original witness uses the first regime in scale, with $\log_5 d$ near $3N$ and $t=7$. These estimates do not give a positive lower bound independent of $N$.

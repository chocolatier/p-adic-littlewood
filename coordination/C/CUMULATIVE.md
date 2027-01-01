# Counting all branches in the low-complexity presentation

**Research draft.** This extends [SLOPE-AUDIT §12](SLOPE-AUDIT.md#12-consequences-for-power-free-complexity-at-odd-primes). The arithmetic input is the restriction on powering exponents from §§10–11 there, together with the finite plateau bound in [RETURNS §1](../../RETURNS.md#a-finite-bound-on-time-spent-at-one-depth). The symbolic input is the Creutz–Pavlov presentation described in [FOURTH-FREE §1](../../FOURTH-FREE.md#1-two-words-at-each-level). The conclusions below depend on these inputs. The new step is to count distinct branches simultaneously even when their length intervals overlap.

## 1. Statement and boundary cases

Fix a prime $p$ and suppose $C=C_p(\xi)>0$. Let $X$ be a nonempty $E$-power-free minimal subsystem of the two-sided limits of the regular continued-fraction digits of $\xi$, where $E\ge5$ is an integer. Write $P(q)$ for its number of length-$q$ factors. Put
$$
 M=E-3,\qquad
 \lambda=\frac{\sqrt{M^2+4M}-M}{2},\qquad
 T=E-2+\lambda,\qquad
 B=p^4(p^2-1)p^{2\lfloor\log_p(2/C)\rfloor+1},
 \quad \varepsilon=E^{-3B}.
$$
Then
$$
 \boxed{\displaystyle
 \limsup_{q\to\infty}\frac{P(q)}{q}
 \ \ge\ 1+\min\!\left\{\frac12,\frac{p-1+\varepsilon}{T}\right\}.}
 \tag{1}
$$
In particular the complexity of the original expansion satisfies the same lower bound. The argument also applies when the expansion and a minimal language as above have arbitrarily long factors in common, by uniform recurrence.

* For $E\le2p-1$ the right side is $3/2$. Equality at $3/2$ is left open since the presentation is used only for slope strictly below $3/2$.
* For $E\ge2p$ the second term is strictly below $1/2$, since $\lambda>1/2$ and $2\varepsilon<\lambda$. In particular the slope is **strictly greater** than $1+(p-1)/T$.
* For $2p\le E\le3p-2$ this improves both terms in [SLOPE-AUDIT (14)](SLOPE-AUDIT.md#12-consequences-for-power-free-complexity-at-odd-primes). Indeed $T<E-1\le3(p-1)$. For example, $p=3,E=6$ gives slope strictly greater than $6-\sqrt{21}$, and $p=3,E=7$ gives slope strictly greater than $1+2/(3+2\sqrt2)$.
* For $E\ge3p-1$ this agrees with the second term of that estimate, since $T\ge3(p-1)+\lambda$ and $3\varepsilon<\lambda$. In particular $p=2$ gets the bound of [POWER-SLOPE](../../POWER-SLOPE.md). For $E=4$ use [FOURTH-FREE](../../FOURTH-FREE.md) instead.

## 2. Two branch lengths at a level

It suffices to treat slope strictly below $3/2$. The power restriction excludes periodic points. Use the notation of [POWER-SLOPE §1](../../POWER-SLOPE.md#1-the-two-kinds-of-extra-factors). The short and long words are $v,u$, and with $0\le r<m<n$, $d=n-m$, the new pair is
$$
 v'=v^{m-1}uZ,\qquad u'=v^{n-1}uZ,\qquad
 Z=\begin{cases}\varnothing&r=0,\\v^{r-1}u&r>0.\end{cases}
$$
Let $a=|v|$, $b=|u|-|v|$, $l=|Z|$ (zero or $ra+b$), $t$ the common prefix up to the first disagreement and $s$ the maximal common suffix of the pasts $v^\infty$ and $v^\infty u$. Put $S=|s|+|t|$, $h=2a+b-S>0$. The presentation gives
$$
 \begin{aligned}
 a'&=ma+b+l,& b'&=da,\\
 S'&=S+(m-1)a+a',& h'&=h+(d-1)a+l.
 \end{aligned} \tag{2}
$$
In particular $a,S$ increase. The legal periodic block $sv^{n-1}t$ gives
$$
 S+(n-1)a<Ea,\qquad n\le E-1,\qquad n=E-1\Longrightarrow h>b.
 \tag{3}
$$

The words $st$ form a nested sequence of right-special suffixes. Indeed $s$ ends every past tiled by $v,u$, and either next tile can occur. The next word $s't'=sv'v^{m-1}t$ ends in $st$ by that same suffix property. A witness word $w$ below is right-special and has exactly $L$ final digits in common with any sufficiently long member of the nested sequence. Write $Q=|w|$.

| Condition | Witness $w$ | $L$ | $Q$ | $Q-L$ |
|---|---|---|---|---|
| $d\ge2$ | $sv^{n-2}t$ | $S+(m-1)a$ | $S+(n-2)a=na+b-h$ | $(d-1)a$ |
| $r>0$ | $sZv^{r-1}t$ | $S+(r-1)a$ | $S+(2r-1)a+b$ | $l$ |

For the first witness use the first or second $v$ in $v^{n-1}u$ inside $u'$, also when $r>0$. For the second use the last $r-1$ copies of $v$ before the first $u$ inside $v'$, or take the terminal $Z$ of a new tile followed by the next tile, which begins with at least $r$ copies of $v$. The universal suffix $s$ makes both readings legal and the disagreement after $t$ gives the two extensions. The exact common lengths follow by comparing with $s't'=sv'v^{m-1}t$. Just before the indicated $v^{m-1}t$ or $v^{r-1}t$ the last two tile types being compared are $v$ and $u$. Preceding each tile the infinite string ends with $s$, so after adjoining the tile the last $|s|+1$ digits agree with the corresponding past $v^\infty$ or $v^\infty u$. Those pasts agree on exactly $|s|$ digits.

**Simultaneous count.** All $L$ are distinct. At one level $r<m$ and each $L$ lies in $[S,S')$, while later levels start at $S'$ or beyond. For any length $q$, every witness with $L<q\le Q$ supplies a right-special suffix of length $q$. These suffixes are pairwise distinct and distinct from the nested suffix at length $q$. In fact the witness with smaller $L$ differs from the nested suffix at position $L+1$ from the right, whereas every witness with larger $L$ still agrees there. Consequently
$$
 P(q+1)-P(q)-1\ \ge\ \#\{w:L(w)<q\le Q(w)\}.
 \tag{4}
$$
This counts all overlaps with multiplicity.

## 3. Completing earlier increments

At a sufficiently late $d\ge2$ level let $Q_A=na+b-h$ be the first endpoint. The strict slope margin and (4) give $2(d-1)a<Q_A$, using the count through length $Q_A+1$. Therefore
$$
 a'\ge ma+b>(d-2)a+h,\qquad 2a'>(d-1)a.
 \tag{5}
$$
The second inequality uses $a'>a$ for $d=2$ and $2(d-2)\ge d-1$ for $d\ge3$. Thus $Q_A<S'+a'$. The second endpoint, when present, already satisfies $Q_B<S'$ by (2). Every endpoint at a later level is at least $S'+a'$, since $n-2\ge1$ for the first witness and $2r-1\ge1$ for the second. After discarding a fixed initial segment, the increments from every preceding level have therefore all been counted by the time the first witness reaches its endpoint. Equations (2) and (4) now give
$$
 P(Q_A+1)-(Q_A+1)\ \ge\ h+(d-1)a-O(1).
 \tag{6}
$$
No count of the second witness at the current level is needed here.

Write $x=b/a$ and $z=h/a$. Eventually $x<3$ by (5) for $d\ge3$ and $a'>a$ for $d=1,2$. The estimates we need on $z$ are
$$
 z\ge\varepsilon\quad\text{eventually},\qquad
 n=E-1\ \Longrightarrow\ (z>x\ \text{and}\ z\ge1/(E+1))\quad\text{eventually}.
 \tag{7}
$$

Call a level mixed if $r>0$ and pure otherwise. At mixed levels
$$
 x'=\frac d{m+r+2x},\qquad
 z'=\frac{z+d-1+r+x}{m+r+2x}\ge\frac1{m+1}\ge\frac1{E-1},
 \qquad z'>x'.
 \tag{8}
$$
At pure levels $x'=d/(m+x)$ and $z'=(z+d-1)/(m+x)$. If $d\ge2$ then $m\le E-3$, so $z'\ge1/E$. At a pure $d=1$ step with $x\le2$ the loss in $z$ is a factor at most $E$. If $x>2$ the preceding step was mixed, or was pure with $d_{\rm prev}\ge3$. In either case $z>4/3$, using $z\ge(1-1/d_{\rm prev})x$ in the pure case. Thus $z'>(4/3)/(E+1)\ge1/E$ here as well. The [finite plateau argument](../../POWER-SLOPE.md#2-how-previous-extra-factors-limit-the-next-rule) forbids $3B$ consecutive pure $d=1$ steps. This proves the first bound in (7). For the second use (3), then apply (8) if the preceding step was mixed. If it was pure, then $x\ge1/(E+1)$ since $m_{\rm prev}\le E-2$ and $x_{\rm prev}<3$.

## 4. The comparison with resets

Put $\mu=1/(M+\lambda)$, so $\lambda=1/(1+\mu)$ and $T=1/(1-\lambda)$. We will prove
$$
 x-z\le\lambda+o(1).
 \tag{9}
$$
Start at a sufficiently late level with $y=x$. At pure steps with $m\le M$ set $y'=1/(m+y)$. At all other steps set $y'=\mu$. We claim $|x-y|\le z$ throughout.

* For the ordinary updates, $|x'-y'|\le(d-1+y'|x-y|)/(m+x)\le z'$.
* At mixed levels $x'-z'<0$ and
  $$
  x'+z'\ge\frac{1+r+x}{m+r+2x}
   \ge\min\!\left(\frac12,\frac2{m+1}\right)\ge\mu.
  $$
  The last inequality uses $m\le E-2$ and $M=E-3\ge2$.
* The only remaining case is pure $m=E-2$. Here $n=E-1$, $d=1$ and $z>x$ by (7). Thus $x'-z'\le1/(E-2)<\mu$. For the other direction,
  $$
  x'+z'=\frac{1+z}{E-2+x}\ge\frac{1+z}{E-2+z}\ge\mu.
  $$
  Indeed $(M+\lambda-1)z\ge1-\lambda$ by $z\ge1/(E+1)$ and
  $$
  (M+\lambda-1)T=(M+\lambda)^2-1=M^2+M\lambda-1\ge M+4=E+1.
  $$

The interval $[\mu,\lambda]$ is invariant under all the ordinary updates. After any reset $y$ is therefore in that interval forever. With no reset, the two-step contraction from [POWER-SLOPE §3](../../POWER-SLOPE.md#3-a-comparison-continued-fraction) gives $y\le\lambda+o(1)$. This proves (9).

## 5. Applying the arithmetic restriction

The application of [SLOPE-AUDIT §§10–12](SLOPE-AUDIT.md#10-quantitative-depths-exclude-infinite-limits) uses only the conclusion that at odd $p$ there are infinitely many $p\mid d$, and at $p=2$ either there are infinitely many even $d$ or infinitely many mixed levels. The latter mixed case alone suffices when $p=2$, since the second witness has $Q_B=2l+a-h<3l$ and yields slope at least $4/3$.

In the remaining cases use infinitely many $d\ge p$. The single first witness and (3) already give slope at least $1+(p-1)/(E-1)$, contradicting the strict slope margin if $E\le2p-1$. Suppose $E\ge2p$. At these levels (6) gives a lower bound on the excess ratio at $Q_A+1$ of
$$
 \frac{p-1+z}{n+x-z}-o(1).
$$
For $n\le E-2$ this is at least $(p-1+\varepsilon)/T-o(1)$ by (7) and (9). For $n=E-1$ the main term is at least
$$
 \frac{p-1+1/(E+1)}{E-1}>\frac{p-1+\varepsilon}{T}.
$$
In fact $T/(E+1)>7/12$ since $E\ge5$ and $\lambda>1/2$, whereas
$(p-1)(1-\lambda)+\varepsilon(E-1)<1/2+1/25$ since $p-1\le(E-2)/2$ and $\varepsilon\le E^{-3}$. This proves (1).

The proof uses the arithmetic draft for the divisibility restriction and the published presentation for the symbolic structure. It does not address general minimal subshifts of slope at least $3/2$.

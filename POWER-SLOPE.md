# Complexity beyond the fourth-power case

**Research draft.** This sharpens the limsup estimate of [the elementary gap argument](COMPLEXITY-GAP.md) for any integer $E\ge5$. It relies on the structure of minimal subshifts of complexity slope below $3/2$. The case of no fourth powers has a [separate, stronger conclusion](FOURTH-FREE.md).

## Statement

Suppose $C=C_p(x)>0$ and let $X$ be an $E$-power-free minimal subsystem of the two-sided limits of the continued fraction. Denote its factor complexity by $P$. Put
$$
M=E-3,\qquad
\lambda=\frac{\sqrt{M^2+4M}-M}{2},\qquad
B=p^4(p^2-1)p^{\,2\lfloor\log_p(2/C)\rfloor+1}.
$$
Then
$$
\boxed{\displaystyle\limsup_{q\to\infty}\frac{P(q)}q
\ \ge\ 1+\frac{1+E^{-3B}}{E-2+\lambda}
\ >\ 1+\frac{1}{E-1}.}
\tag{1}
$$
In particular for a fifth-power-free language the limsup is strictly greater than $3-\sqrt 3=1.267949\ldots$. For the original continued fraction $P_x(q)\ge P(q)$. Likewise, arbitrarily long shared factors with a minimal language of smaller slope force $C_p(x)=0$ when the corresponding necessary inequality fails. The threshold independent of $p,C$ in the fifth-power example can thus be used simultaneously at every prime.

The correction $E^{-3B}$ is extremely small. Its role is to make the strict endpoint meaningful. The proof uses only the **finite** plateau part of [RETURNS](RETURNS.md#a-finite-bound-on-time-spent-at-one-depth) on the arithmetic side. In particular the argument for this estimate does not need a dimension theorem.

For an additional prime-dependent restriction, see [the quantitative return argument](coordination/C/SLOPE-AUDIT.md#10-quantitative-depths-exclude-infinite-limits) and [the cumulative complexity calculation](coordination/C/CUMULATIVE.md). These later drafts use the [power saving for row counts](TRACK3-RATE.md) and further structural arguments. The numerical bound (1) above is independent of that strengthening.

## 1. The two kinds of extra factors

It suffices to treat the case
$$
\limsup P(q)/q < 1+1/(E-2).
\tag{2}
$$
Indeed $(E-2)E^{-3B}<\lambda$, since $\lambda>1/2$ and $B\ge1$. Use the [Creutz–Pavlov presentation](https://arxiv.org/pdf/2308.14901#page=9) with the notation of [FOURTH-FREE §1](FOURTH-FREE.md#1-two-words-at-each-level), without assuming any ban on fourth powers. Write $d=n-m$, $a=|v|$, $b=|u|-|v|$, $S=|s|+|t|$ and $h=2a+b-S>0$. Here $s$ is the common periodic suffix and $t$ the common prefix. We always have $S\ge a$. As before, $sv^{n-1}t$ is legal of period $a$, so
$$
S+(n-1)a<Ea,\qquad n\le E-1,\qquad n=E-1\ \Longrightarrow\ h>b.
\tag{3}
$$

There are right-special words $st$ at every level, nested as suffixes. Indeed $s't'=sv'v^{m-1}t$ ends in $st$ by the universal suffix property, and both tiles occur after $s$. For the next two counts use a sufficiently long word from this nested sequence. Two distinct right-special suffixes at length $q$ force $P(q+1)-P(q)\ge2$.

* If $r>0$, put $Z=v^{r-1}u$, $l=|Z|=ra+b$. The word $sZv^{r-1}t$ is right-special. In the new short tile, take the last $r-1$ copies of $v$ before the first $u$ and read through the following $v^{r-1}$ up to the prefix $t$ of the second $u$. At a new boundary the terminal $Z$ is instead followed by at least $r$ copies of $v$. In the first reading the next letter after $t$ comes from $u$, in the second from $v$. Against the nested suffix $s't'$ this word agrees on exactly $S+(r-1)a$ final digits. Before the common $v^{r-1}t$ the last tiles are $u$ and $v$, so the suffix before that has length exactly $|s|$. We get $l$ extra increments through
  $$
  Q=S+(2r-1)a+b=2l+a-h<3l.
  $$
  Infinitely many such levels would give $\limsup P(q)/q\ge4/3$, contrary to (2).
* Discard the finite initial part so $r=0$. If $d\ge2$, the word $sv^{n-2}t$ is right-special by reading in $v^{n-1}u$, starting before its first or its second $v$. The common suffix with the nested right-special sequence has length $S+(m-1)a$. Before the common $v^{m-1}t$, one ends with $v$ and the other with $u$. This gives $(d-1)a$ extra increments through
  $$
  Q=S+(n-2)a=na+b-h < (E-1)a .
  $$
  Infinitely many $d\ge3$ would give $\limsup P(q)/q\ge 1+2/(E-1)$, again impossible under (2).

We may therefore keep only the pure rules with $d\in\{1,2\}$. The two counts agree with the right-special intervals in [Creutz–Pavlov, Proposition 3.16 and Lemma 3.17](https://arxiv.org/pdf/2308.14901#page=13). We have used lower bounds throughout.

## 2. How previous extra factors limit the next rule

The recursion now reads
$$
a'=ma+b,\qquad b'=d a,\qquad
S'=S+(m-1)a+a',\qquad h'=h+(d-1)a .
\tag{4}
$$
In particular $b<2a$ after one step. At each $d=2$ level the interval of extra increments lies in $(S,S']$ since $S'-Q=(m-1)a+b>0$. These intervals are disjoint. Thus for a fixed constant $C_0$ from the initial level,
$$
P(Q+1)-(Q+1)\ge h+a-C_0
\tag{5}
$$
at every such level. Using the strict margin in (2), all sufficiently late $d=2$ levels satisfy $(E-2)(h+a)<Q$, or
$$
(E-1)h<(n-E+2)a+b\le a+b<3a.
\tag{6}
$$
In particular $h<a$. If $m\ge2$, it follows that $h'=h+a<a'$. For $m=1$ we have $n=3\le E-2$, so (6) gives $h<b$ and again $h'<a'$. At a $d=1$ step the inequality $h<a$ is preserved.

There are infinitely many $d=2$ levels, with **at most $3B$ steps** between them. Indeed every $d=1$ transition generates the same group since its new words are $v^{m-1}u$ and $v(v^{m-1}u)$. The common terminal list after three levels contains both old types with a predecessor, as in [FOURTH-FREE §4](FOURTH-FREE.md#4-the-arithmetic-obstruction). The [finite plateau bound](RETURNS.md#a-finite-bound-on-time-spent-at-one-depth) allows at most $3B$ consecutive levels at the same depth, so a run of $3B$ consecutive group-preserving transitions is impossible. These properties are independent of the row chosen at the boundary.

Consequently $h<a$ eventually. Equation (4) gives $h'-b'=h-a<0$, and (3) then excludes $n=E-1$ at every sufficiently late level. We have reached
$$
n\le E-2,\quad 1\le m\le M,\quad
\frac{h}{a}\ge E^{-3B}\quad\text{eventually}.
\tag{7}
$$
For the final bound, each step increases $a$ by a factor $m+b/a<E$. At least one of the last $3B$ steps added its old $a$ to $h$.

## 3. A comparison continued fraction

Put $x_i=b_i/a_i$ and $z_i=h_i/a_i$. Starting at a sufficiently late index $i_0$ set $y_{i_0}=x_{i_0}$ and update
$$
y_{i+1}=\frac{1}{m_i+y_i}.
$$
The comparison ignores which rules had $d=2$. Its error satisfies
$$
|x_{i+1}-y_{i+1}|
\le\frac{d_i-1+y_{i+1}|x_i-y_i|}{m_i+x_i}
\le \frac{d_i-1+z_i}{m_i+x_i}=z_{i+1}.
$$
The second inequality follows inductively since $y_{i+1}\le1$.

The interval $[\mu,\lambda]$, where $\mu=1/(M+\lambda)$, is invariant under all these inverse branches. Indeed $\lambda=1/(1+\mu)$. Any two successive maps have derivative in absolute value at most $1/4$ on the nonnegative axis, since their composition has denominator $m_{i+1}(m_i+y)+1$. Thus $y_i\le\lambda+o(1)$ by comparing with a point of the invariant interval. We obtain
$$
x_i-z_i\le\lambda+o(1).
$$
At a $d=2$ level the ratio $Q/a=n+x_i-z_i$ is therefore at most $E-2+\lambda+o(1)$. Applying (5) and (7) at the infinitely many such levels proves (1).

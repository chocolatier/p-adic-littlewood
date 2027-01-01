# Fourth-power-free words below complexity slope 3/2

**Research draft.** This combines a published structure theorem with the [nested-return test](RETURNS.md). It applies to a limit language, so there is no need for the original continued fraction to have a recurrent tail.

## Result

Let $X$ be a nonempty minimal two-sided subshift of positive continued-fraction digits on a finite alphabet. Write $P_X(q)$ for its number of length-$q$ words. Assume

$$
W^4\notin\mathcal L(X)\quad\text{for every nonempty }W,\qquad
\limsup_{q\to\infty}\frac{P_X(q)}q<\frac32 .
\tag{1}
$$

If the continued fraction of $x$ has arbitrarily long factors in common with $X$, then for **every prime** $p$,

$$
C_p(x)=\inf_{k\ge0}\liminf_{d\to\infty} d\|dp^kx\|=0,\qquad
L_p(x)=\liminf_{d\to\infty} d|d|_p\|dx\|=0.
$$

In particular, a fourth-power-free continued fraction with $C_p(x)>0$ would have to satisfy $\limsup P_x(q)/q\ge3/2$. Indeed, take a minimal subsystem of its two-sided limit words. Its complexity is no larger. A positive $C_p(x)$ already bounds the digits. The argument also applies when just one minimal subsystem avoids fourth powers.

The restriction in (1) is stronger than zero entropy. This leaves the case of larger complexity open, as well as words whose only known forbidden power has exponent greater than four.

## 1. Two words at each level

The fourth-power condition makes $X$ infinite. Apply [Creutz and Pavlov, Proposition 3.1](https://arxiv.org/pdf/2308.14901#page=9), including the choice made in its proof and [Remark 3.15](https://arxiv.org/pdf/2308.14901#page=13). We use their construction with the following notation.

At each level $i$ there are two words $v_i,u_i$ with $v_i$ a proper suffix of $u_i$. Every point decomposes into these words. Both types occur, since omission of one would give a periodic point. Neither can they commute, for the same reason. Suppress $i$ and write $v',u'$ for the next pair. For integers $0\le r<m<n$ put
$$
Z=\begin{cases}
\varnothing&r=0,\\
v^{r-1}u&r>0 .
\end{cases}
\qquad
v'=v^{m-1}uZ,\qquad u'=v^{n-1}uZ.
\tag{2}
$$
Here $\varnothing$ denotes the empty word. Write $t$ for the common prefix of $v,u$ up to their first disagreement and $s$ for the longest common suffix of the left-infinite words $v^\infty$ and $v^\infty u$. The construction starts with $t_0$ empty and has $t'=v^{m-1}t,\ s'=sv'$. In particular $|t|<|v|$ throughout, and $|s|\ge|v|$. The lemma that $s$ ends **every** left-infinite concatenation of these two words is [Creutz–Pavlov, Lemma 3.8](https://arxiv.org/pdf/2308.14901#page=10).

Define the positive integers
$$
a=|v|,\qquad b=|u|-|v|,\qquad S=|s|+|t|,\qquad h=2a+b-S.
$$
Positivity of $h$ is part of Proposition 3.1. In any occurrence of $u'$ there is a block
$$
s\,v^{n-1}t.
$$
Use the level-$i$ decomposition obtained by expanding the preceding level-$(i+1)$ tiles. This block has period $a$, because $s$ comes from the left-periodic $v$ and $t$ is a prefix of $v$. Thus
$$
(n-1)a+S<4a .
\tag{3}
$$
It follows that $n\le3$ and that **$h>b$ whenever $n=3$**. This includes the case where the period is not primitive. To see the overlap explicitly, write $v=tz$. If $S\ge2a$, then $s$ ends in $zv$, so $svvt$ ends with $(zt)^4$. This argument recognizes fourth powers that start inside a tile.

There are just four possible rules. The updates follow from (2), $S'=S+(m-1)a+a'$ and the definitions.

| Rule | $(m,n,r)$ | $(v',u')$ | $(a',b',h')$ |
|---|---|---|---|
| $F$ | $(1,2,0)$ | $(u,vu)$ | $(a+b,a,h)$ |
| $P$ | $(1,3,0)$ | $(u,vvu)$ | $(a+b,2a,h+a)$ |
| $T$ | $(2,3,0)$ | $(vu,vvu)$ | $(2a+b,a,h)$ |
| $R$ | $(2,3,1)$ | $(vuu,vvuu)$ | $(3a+2b,a,h+a+b)$ |

The length $a$ increases strictly. At every level after the first, $b<2a$.

## 2. What the complexity bound forces

Write $e(q)=P_X(q)-q$. This function is nondecreasing by aperiodicity. We will use two short intervals on which it increases by at least one per step. The following counting proof needs no exact formula for $P_X$.

A word is right-special when it admits at least two different next symbols. Two right-special words with a maximal common suffix of length $S$ and shorter length $Q$ give two distinct right-special suffixes at every length $S<q\le Q$. Hence $P_X(q+1)-P_X(q)\ge2$ there. The right-special words we need are as follows.

* At a $P$ step, $svt$ and $sut$ are right-special. The first uses the $vvu$ tile, reading after the first and second $v$. The second uses the fact that every new tile ends in $u$, and the next tile can start with either $v$ or $u$. Thus $Q=S+a$.
* At an $R$ step, $sut$ is right-special since a final $uu$ can be followed by $v$, and we may read after either $u$. Another right-special word is $s't'=svuu\,vt$. At a new boundary the common suffix is $s'$, and the next tile can be either $vuu$ or $vvuu$. Thus $Q=S+a+b$.

In both cases the two right-special words have **exactly** $S$ common final digits. Immediately before the final $t$, one ends with the tile $v$ and the other with $u$. The preceding infinite strings each end with $s$ before that tile, so their last $|s|+1$ digits after the tile agree respectively with those of $v^\infty$ and $v^\infty u$. Those two disagree exactly one place before their common suffix. This verifies the strict separation of the suffixes used in counting.

The intervals $(S,Q]$ at different levels are disjoint since $S'\ge Q$ at both steps and $S$ increases. Their lengths are exactly the positive increments of $h$. Counting through the **last** index $Q$ gives
$$
e(Q+1)\ \ge\ h'-h_0+1 .
\tag{4}
$$
By (1) we have $e(q)\le(1/2-\nu)q$ for some $\nu>0$ and all large $q$. Since $Q\to\infty$, (4) gives $2h'<Q$ at all sufficiently late $P,R$ steps, absorbing the fixed initial constant. Substituting $S=2a+b-h$ yields
$$
\begin{array}{ll}
P:&3h<a+b,\\
R:&3h<a.
\end{array}
\tag{5}
$$
Only strict inequalities at large indices are needed.

## 3. Classification of the tail of the directive sequence

There can be no sufficiently late $R$ step. To see this, suppose the **next** rule is $R$, so $3h'<a'$ and $h'>b'$. Check the rule immediately before it.

* After $F$ or $P$, $a'=a+b<3a\le3b'$, impossible.
* After $T$, $h'=h>b$ by (3), and $h'>b'=a$. Thus $3h'>2a+b=a'$.
* After $R$, $3h'=3h+3a+3b>3a+2b=a'$.

Work past these exceptions. If only finitely many $P$ steps occur, the rules are eventually $F,T$. In fact they are eventually all $F$, since $h$ is then constant while $b$ tends to infinity and $T$ needs $h>b$.

Otherwise consider any sufficiently late $P$ step. By (5) and $b<2a$ we have $h<a$. Then $h'=h+a<2a=b'$, so the next rule must be $F$. Two steps after the initial $P$ we have
$$
a''=3a+b,\qquad h''=h+a<a''.
$$
If the rule here is $F$ or $T$, the next height $h'''$ is strictly smaller than $b'''=a''$. Once $h\le b$ and $h<a$, only $F$ is possible and it preserves both inequalities. This would forbid every later $P$. Consequently the rule two steps after $P$ is again $P$. The sequence is **eventually alternating $P,F$**.

## 4. The arithmetic obstruction

Any given finite word of $X$ occurs in the expansion of $x$. This follows by uniform recurrence in a minimal subshift, applied to the arbitrarily long shared blocks. In particular this holds for all tiles at all levels. The common-suffix hypothesis in [RETURNS §1](RETURNS.md#1-a-test-for-a-hierarchy-of-blocks) holds with a fixed number of levels. Every new tile ends in the old $u$, and the new $u$ contains both old letters. After three levels the common terminal list contains both old letters with a predecessor. The shortest lengths tend to infinity.

The $F$ rule just interchanges the generators and multiplies them. In the eventually $F$ case their closed group stays constant, contradicting the finite bound on the number of consecutive levels at the same depth from [RETURNS §1](RETURNS.md#a-finite-bound-on-time-spent-at-one-depth).

For $P$ we square the first word, multiply by the second and interchange. The only powering prime is 2. In the convention with new words as rows, the counts in the alternating case give
$$
M_F M_P=
\begin{pmatrix}0&1\\1&1\end{pmatrix}
\begin{pmatrix}0&1\\2&1\end{pmatrix}
=\begin{pmatrix}2&1\\2&2\end{pmatrix},
\qquad (M_FM_P)^2\equiv0\pmod2 .
$$
Every tail therefore has a product vanishing modulo 2. Apply [RETURNS §2](RETURNS.md#2-a-test-involving-only-two-by-two-integer-counts), which uses the uniform dimension theorem and the finite cyclic quotient obstruction. This excludes the alternating case at **every** $p$, including $p=2$. Finally $0\le L_p(x)\le C_p(x)$ gives the direct conclusion.

## Verification boundary

[FactorLanguage.lean](PadicLittlewood/FactorLanguage.lean) counts right extensions of actual finite lists. [FourthWords.lean](PadicLittlewood/FourthWords.lean) proves the rotated fourth-power obstruction, reduces (2) to the four possible rules and produces the two intervals of extra factors. [FourthFree.lean](PadicLittlewood/FourthFree.lean) verifies the resulting numerical argument, including the absorption of a fixed initial offset and the classification in §3.

The combined theorem in FourthWords is **two_tails**. Its premises are a factorial, right-extendable language finite at each length, the Creutz–Pavlov presentation, absence of fourth powers and the strict complexity bound. The presentation records the two tiles, their strict overlap bound, a first prefix disagreement, the two distinct letters before the common suffix, occurrence of both tiles after that suffix and the raw transitions in (2). These are supplied mathematically by the cited structure theorem and its construction. Its existence proof and the arithmetic exclusion in §4 remain outside this Lean result.

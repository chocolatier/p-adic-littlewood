# How a digit language can force the direction infimum to vanish

Let $x$ be irrational with positive-index continued-fraction digits bounded by $A$. For a prime $p$, use the [limiting rows](PROJECTIVE.md) $L=(a,b)$ of consecutive denominators. Write
$$
d=d(K)=\inf_{L,\ (s,t)\in\mathbb Z^2\setminus\{0\}}\max(|s|,|t|)^2|sa+tb|_p.
$$
The [cut comparison](PadicLittlewood/CutComparison.lean) gives $d/(A+2)^2\le C_p(x)\le 2d$ and $0\le L_p(x)\le C_p(x)$. The arguments below use neither a dimension estimate nor a quadratic exclusion.

## 1. Missing residue and shear tests

[DirectionHoles.lean](PadicLittlewood/DirectionHoles.lean) treats both affine charts $b/a$ and $a/b$ whenever integral. Inside every ball of depth $r\ge1$ there is a subball at depth $r+2h+1$ whose intersection with either chart implies $d\le p^{-(h+1)}$. Thus complete sets of descendants at unbounded relative depths force $d=0$, even if the parent balls vary.

For a parent centered at $y$, pigeonhole to get a nonzero column $(s,t)$ of squared height at most $p^{r+h}$ with $s+ty=0\bmod p^{r+h}$. If $p^{h+1}\mid t$, divide both entries by $p^{h+1}$ and use the subball centered at $y$. Otherwise $t\mid p^h$ in $\mathbb Z_p$. Move the center inside the parent to the zero of $s+tz$ and use the original column.

[ShearWalk.lean](PadicLittlewood/ShearWalk.lean) gives a different test. Fix a starting row $(a,b)$. Suppose for every integer $0\le j<p^h$ there is a limiting row congruent modulo $p^{3h}$ to a scalar multiple over $\mathbb Z_p$ of
$$
(a,b+(j+\delta)a),\qquad \delta\in\mathbb Z,\quad |\delta|\le B.
$$
Then $d\le(B+1)^2 p^{-h}$. If $p^h\mid a$, use $(1,0)$. Otherwise $a=p^l u$ with $l<h$ and $u$ a unit. Choose $0\le s<p^l$ with $b+su=p^l c$, then $0\le j<p^h$ with $p^h\mid c+ju$. The column $(s-p^l\delta,p^l)$ has height at most $(B+1)p^l$ and evaluates to zero modulo $p^{2l+h}$ on the corresponding row. This explains the common modulus and the quadratic loss.

## 2. Finite left and right contexts

Let $W$ be a nonempty family of finite words occurring arbitrarily late in the actual digits of $x$. Assume every member occurs in every sufficiently long word of $W$, with threshold allowed to depend on the member. The language of any uniformly recurrent digit limit has these properties. No uniform recurrence of $x$ is required.

For length $m$, put two copies of the words of $W$ of length $m$ on opposite sides of a graph. Label an edge $(l,r)$ by $a$ whenever $lar\in W$. An alternating walk uses successive pairs $(l_i,r_i,a_i),(l_{i+1},r_i,b_i)$ and has displacement $\sum_i(a_i-b_i)$.

**If $d>0$**, set $B=\lceil A\rceil$ and fix $p^h>(B+1)^2/d$. For all sufficiently large $m$ there are integer functions on the two sides with
$$
a=f_m(l)+g_m(r)\quad\text{on every edge},\qquad 0\le f_m(l)<p^h .
$$
In particular every alternating displacement has absolute value less than $p^h$ by telescoping. Two different center digits with the same arbitrarily long margins, or arbitrarily large positive displacements at arbitrarily large lengths, force $d=C_p(x)=L_p(x)=0$. Even open walks count. This strengthens the [infinite-context cycle test](coordination/C/DISJOINT.md).

**Proof.** At depth $3h$, record the finite set of residues of actual denominator rows before arbitrarily late occurrences of each word. These sets are nonempty and every such residue lifts to a limit. Their cardinality cannot increase on passing to a larger word containing the original, because transport through the preceding digits is invertible. Choose a member of $W$ minimizing the cardinality. All long enough members contain it and give equality.

Consequently, for each edge the rows just after $l$ map onto those just before $r$ by the matrix $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ modulo $p^{3h}$. Passing out and back across two edges acts on a row by $(q,t)\mapsto(q,t+(a-b)q)$. All intermediate rows lift to actual limits. If the displacement reaches $p^h$, its first crossings give the shear test above. Thus $f_m(l)$ can be taken as the largest displacement of a walk starting at $l$, including the empty walk. Prepending a pair of edges and then using the reverse pair shows $a-f_m(l)=b-f_m(l')$ at every common right vertex. This defines $g_m$.

The precise hypotheses and implications are in [RecurrentMargins.lean](PadicLittlewood/RecurrentMargins.lean) and [DigitMargins.lean](PadicLittlewood/DigitMargins.lean). The threshold for $m$ is not effective. Unused edges from a larger symbolic graph cannot be added to the argument.

## 3. A separate exclusion for nested words

**StandardBlocks.vanishing** works for any real $x$. Start with distinct one-digit words $w_0,w_1$ and form $w_{i+2}=w_{i+1}^{e_i} w_i$ with arbitrary positive integers $e_i$. If each $w_i$ occurs even once in the continued-fraction digits of $x$, then $C_p(x)=L_p(x)=0$ for every prime. This includes the Fibonacci recursion $e_i=1$.

Each word occurs arbitrarily late because it is a suffix two levels up, with a nonempty preceding block. From index one the successive words have nested prefixes. At each fixed modulus their nonempty sets of recurring start residues eventually stabilize to the same set $S$. Reading $w_{i+1}$ from the start of $w_{i+2}$ leaves a suffix beginning with $w_i$ or $w_{i+1}$. Thus the map of $w_{i+1}$ carries $S$ into itself, hence onto itself. Canceling powers in the recursion shows both original digit maps preserve $S$. On a graph with one vertex per side the two different digits now give two parallel edges. The splitting conclusion is impossible for large enough $h$ if $d>0$. Positive tail constant would supply the needed irrationality and digit bound, so the stated vanishing needs neither as an input.

## Scope

All three tests leave open the possibility of sparse directions with bounded alternating displacements and no such nested sequence. No general argument forcing one of the tests for an arbitrary bounded digit language is known from this work.

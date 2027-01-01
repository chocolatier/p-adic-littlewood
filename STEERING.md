# From a projective trajectory to an actual real slope

**Proposed qualitative result.** This is a mathematical research draft. It does not rely on the large computations. It has not been formalized or independently peer-reviewed. No assertion of priority is intended.

Fix a prime $p$. Let $\mathcal E_p$ denote the irrational numbers $x$ with $\sup_k B(p^k x)<\infty$, where $B$ is the limsup of the partial quotients. For an integer column $z=(s,t)^{\mathsf T}$ write $H(z)=\max(|s|,|t|)$. For projective rows $u$ represented by primitive $p$-adic integral vectors define
$$
\mathcal B_c=\{[u]: H(z)^2|uz|_p\ge c\text{ for all }0\ne z\in\mathbb Z^2\}.
$$
This is a closed subset of $\mathbb P^1(\mathbb Q_p)$ with no rational direction. The digit matrix is $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$, acting on rows on the right. To avoid any convention issue, all orbit conditions below are specified explicitly.

## 1. The proposed equivalence

The following three conditions are equivalent.

1. $\mathcal E_p$ is nonempty.
2. For some $A<\infty,c>0$ there is a sequence $a_i\in\{1,\ldots,A\}$ and a row $u_0$ such that $[u_i]=[u_{i-1}H(a_i)]\in\mathcal B_c$ for all $i\ge1$, with $[u_0]\in\mathcal B_c$ too, and the set of rows visited is infinite.
3. The orbit in item 2 can be chosen with a digit word which is **not eventually periodic**.

This relates the real tail question to the direction dynamics in [Badziahin, §2, Problem B](https://arxiv.org/pdf/1406.3594#page=5), up to exchanging coordinates and transposing the action. Finite preperiods are explicitly allowed among eventually periodic words. The implication from item 2 to item 1 is an approximation construction. It does not require the prescribed $p$-adic starting direction to be rational.

**More precisely**, if these conditions hold, $\mathcal E_p$ contains real slopes that *satisfy* the original homogeneous $p$-adic Littlewood conjecture. In fact in every nonempty real interval the set of such slopes has infinite Hausdorff measure for every specified gauge $h$ with
$$
h(r)\downarrow0,\qquad \log(1/h(r))=o(\log(1/r))\qquad(r\downarrow0). \tag{1}
$$
We take gauges positive near zero and nondecreasing as a function of radius. The constructed family may depend on $h$. This implies infinite logarithmic Hausdorff dimension if the tail-exceptional set is nonempty. It is compatible with [packing dimension zero](PROJECTIVE.md#3-what-a-counterexample-would-force).

**Logical scope.** The [question about equivalence of the two universal conjectures](https://arxiv.org/pdf/2506.04110#page=17) remains open. If the tail conjecture fails, the construction separates the two conditions on particular slopes. It does not decide whether some other slope must then falsify the original conjecture.

## 2. Three preliminary facts

Write $U_m(r)$ for the projective residue class of a row $r$ modulo $p^m$, for $m\ge1$. The action of every matrix in $\mathrm{GL}_2(\mathbb Z)$ preserves congruences and their exact depths. In particular any such matrix taking a point of a ball $U_m(r)$ back into that ball permutes the whole ball.

**Local motion.** Let $P=H(W)$ be the product attached to a nonempty positive digit word $W$. If $rP\ne r$ projectively, then for some $b>0$ the powers of $P^b$ act transitively on the subballs of $U_d(r)$ at every depth $K\ge d$, where
$$
P^b\equiv I\bmod p^2,\qquad d=v_p\det(r,rP^b)<\infty .
$$
Indeed the two eigenvalues of $P$ are real with distinct absolute values, so a power cannot introduce new fixed lines. For $A=P^b$ the [binomial calculation](REPETITIONS.md#3-a-row-which-is-not-an-eigenline) gives $v_p\det(r,rA^j)=d+v_p(j)$ for positive $j$. The first $p^{K-d}$ powers visit all the subballs modulo $p^K$. Since the action is a permutation, it is one cycle and this holds starting at *any* point of $U_d(r)$. Replacing $b$ by $bp^a$ increases $d$ by exactly $a$.

**Infinite orbit versus word.** If a row occurs infinitely many times, every word between visits fixes it. Such a row is quadratic because any positive return word has two irrational quadratic fixed lines, interpreted over $\mathbb Q_p$ when they exist. The two real conjugates of that fixed line are common to all the returns. For row action one can transpose and reverse each return word. The positive fixed point of the reversed word matrix is the purely periodic continued fraction with that reversed period. Thus all reversed return words, and hence all return words, are powers of a common primitive word. The original digit sequence is eventually periodic. This proves that a non-eventually-periodic word has infinitely many distinct rows. Conversely, if the digits are eventually periodic with period $W$, local motion would put a whole $p$-adic ball in the closed set $\mathcal B_c$ unless the row at the start of the periodic part is fixed by $H(W)$. Every ball contains a rational point, which is impossible here. Thus the direction orbit is finite.

**Real slopes to directions.** If $x\in\mathcal E_p$, its partial quotients are bounded, and $C_p(x)=\inf_k c(p^kx)>0$. By [the projective formula (2)](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone), all limiting denominator rows lie in $\mathcal B_{C_p(x)/2}$. Pass to a simultaneous limit of a row and an infinite forward digit tail by compactness. Every shift remains a limit of the corresponding later cuts. By [the quadratic obstruction](PROJECTIVE.md#3-what-a-counterexample-would-force) none of the rows is quadratic, so none can repeat. This proves condition 2 from condition 1. The obstruction for the tail problem alone follows from the two theorems of Bugeaud and de Mathan as explained in that note. It needs no converse from the present argument.

## 3. Reaching successive residue balls

Assume condition 2 and choose an accumulation point $r$ of infinitely many **distinct** visited rows. Then $r\in\mathcal B_c$. For each $m\ge1$ there are infinitely many distinct visits in $U_m(r)$. A word between two visits will be called a return at depth $m$. Each such word preserves $U_m(r)$ as a set. When it is read starting anywhere in that ball, every intermediate row agrees modulo $p^m$ with a row of the given orbit. This follows from the congruence isometries at each digit. In particular, the entire word can be repeated or concatenated with other returns at that depth.

At every $m$ there is a return $W_m$ moving $r$. Otherwise the distances of all visiting rows to $r$ are equal, since every map between visits fixes $r$. This contradicts accumulation by distinct points. Apply local motion to choose a positive power of $W_m$, denoted $V_m$, with depth $d_m\ge m$, arranging the $d_m$ strictly increasing. From anywhere in $U_{d_m}(r)$, repeating $V_m$ a suitable positive number of times leads into $U_{d_{m+1}}(r)$. All intermediate rows are still congruent to some row in $\mathcal B_c$ modulo $p^m$.

Start with a finite ordinary continued-fraction prefix whose denominator row lies in $U_{d_1}(r)$. We can even prescribe an arbitrary initial prefix first. Indeed modulo $p^{d_1}$ the semigroup generated by $H(1),H(2)$ contains their inverses by finiteness. The products $H(2)H(1)^{-1}$ and $H(1)^{-1}H(2)$ give the two elementary shears. Their powers act transitively on primitive projective rows over $\mathbb Z/p^{d_1}\mathbb Z$, by clearing the coordinate opposite a unit. Appending digits 1 and 2 therefore suffices.

Concatenate the stages just described. At every late cut in stage $m$ the actual integer denominator row is within $p^{-m}$ of $\mathcal B_c$. Each stage is finite and positive in length. Every subsequential limit belongs to $\mathcal B_c$, although every actual row is rational. The digits beyond the prefix are at most $A$. The lower comparison in [formula (2)](PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone) now gives
$$
C_p(x)\ge c/(A+2)^2>0.
$$
Only large indices enter that proof, so the arbitrary finite prefix is harmless. This proves condition 1 from condition 2.

## 4. Forcing the ordinary Littlewood conclusion at the same time

At the end of stage $m$ choose a rational projective row in $U_{d_{m+1}}(r)$ and a primitive integral column $z_m$ in its exact kernel. Write $H_m=H(z_m)$. Fix $K_m\ge d_{m+1}$ with
$$2H_m^2 p^{-K_m}<1/m,\qquad K_m\ge m.$$
Instead of just reaching the next ball, steer to the chosen rational row modulo $p^{K_m}$. Local motion achieves this in at most $p^{K_m-d_m}$ positive repetitions of $V_m$. Before that final motion, add sufficiently many repetitions or other returns preserving $U_{d_m}(r)$ to make the final convergent denominator $q_n>H_m$. A common sufficient length exists by the Fibonacci lower bound.

At that cut let $(R,Q)^{\mathsf T}=G_n z_m$. Then $p^{K_m}$ divides $Q$. It is nonzero, since an integer kernel vector of the primitive row $(q_n,q_{n-1})$ would have height at least $q_n$. Therefore $|Q|\to\infty$ and by the exact cut identity of [§1](PROJECTIVE.md#1-an-exact-minimum-for-each-fixed-exponent),
$$
|Q|\,|Q|_p\Vert Qx\Vert\le2H_m^2 p^{-K_m}<1/m.
$$
The proof applies to every infinite continuation of the constructed prefixes. The varying exponent $K_m$ explains why these witnesses do not violate the fixed-exponent tail bound.

## 5. How many such slopes?

Fix an initial prefix in the desired open real interval and append the finite entrance word from §3. Keep the choices $V_m,d_m,K_m,z_m$ fixed. At each depth $m$ there are two noncommuting return words. Otherwise the consecutive returns at that depth would all be powers of one primitive word by the elementary commutation criterion for words (cancel the shorter prefix and use induction). The given trajectory would then be eventually periodic, contrary to §2.

Raise the two returns to positive powers of a common *word length* $L_m$ so both matrices are the identity modulo $p^{d_m}$. This is possible by taking common multiples of the two lengths times the corresponding finite group orders. The resulting two words are distinct, since equality of positive powers would imply commutation. Either word can be read from $U_{d_m}(r)$, preserving that ball, and all intermediate rows shadow $\mathcal B_c$ modulo $p^m$.

In stage $m$ make $T_m$ independent binary choices between these equal-length words and then carry out §4. Use the first positive steering exponent that works. There is a bound $S_m=|V_m|p^{K_m-d_m}$ for this last length, independent of all the choices. Make $T_m$ large enough that the length requirement for $q_n>H_m$ is met. Two paths with a first different bit agree in all earlier steering words, and differ by the end of the block for that bit. This gives an injection of infinite bit strings.

Here are the details ensuring sufficiently rapid separation for any prescribed gauge (1). All the resulting slopes have digits bounded by some fixed $A'$ including the entrance prefix after the integer part. A length-$n$ continued-fraction cylinder met by the construction has length at least $1/(2(A'+1)^{2n})$. Choose $D>2\log(A'+1)+2$. Choose a nondecreasing $f(n)\to\infty$ so slowly that
$$
f(n)\le\sqrt n,\qquad f(n)\log(1/h(e^{-D(n+1)}))=o(n).
$$
For instance take the inverse square root of the nonincreasing tail supremum of $\max(1,\log(1/h(e^{-D(j+1)})))/j$ over $j\ge n$.

Write $N_m=T_1+\cdots+T_m$. In addition to the length requirement above, enlarge $T_m$ until
$$
f(N_m)\ge 1+\max_{j\le m+1} L_j,\qquad
N_m\ge \text{entrance length}+\sum_{j\le m} S_j .
$$
Every required quantity on the right is fixed before choosing $T_m$. For a bit number $b$ in stage $m\ge2$, the first $b$ choices have therefore been encoded within at most $2b f(b)$ digits, uniformly over all paths. This uses only the costs of steering at *earlier* stages.

Push fair independent bits to a measure $\mu$ on the resulting compact family. A length-$n$ prefix determines at least $\lfloor n/(2f(n))\rfloor$ bits for large $n$. Any interval of length $e^{-Dn}$ meets the interiors of at most two occupied length-$n$ cylinders. Thus for $e^{-D(n+1)}\le t\le e^{-Dn}$,
$$
\sup_{|I|\le t}\frac{\mu(I)}{h(t)}
\le \frac{2^{1-\lfloor n/(2f(n))\rfloor}}{h(e^{-D(n+1)})}\longrightarrow0.
$$
Summing over any fine cover proves infinite $h$-Hausdorff measure. In particular this is true for $h(t)=(\log(1/t))^{-s}$ for every fixed $s>0$.

## What remains

Nothing here proves the existence or the impossibility of the infinite direction trajectory in condition 2. The construction only works in the limit and allows earlier thresholds to deteriorate. Requiring uniform control at every finite cut would change the problem. The [finite-graph note](RIGIDITY.md) describes the corresponding compactness statement in the doubling case.

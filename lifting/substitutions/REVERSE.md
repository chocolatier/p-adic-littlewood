# The complement is a rotation of the reversal

This research draft gives a second family for the trace method in [CYCLIC.md](CYCLIC.md). Assume $W$ is a nonempty binary word with $\bar W$ a cyclic rotation of $\operatorname{rev}W$. Equivalently a cyclic rotation of $W$ has the form
$$
 U\operatorname{rev}(\bar U).
$$
Indeed on positions modulo $L=|W|$ the reflection interchanging the letters cannot have a fixed point. Thus $L$ is even and its axis passes between letters. Rotate the positions so that one such gap comes first. Write $L=2l$.

Consider $\sigma(a)=W,\ \sigma(b)=\bar W$ with any two noncommuting positive digit blocks as coding. Use the fixed point of the square if needed. The same balance and aperiodicity proof as in [CYCLIC.md](CYCLIC.md) applies. For example $W=aababb$ has $\bar W=\operatorname{rev}W$ but $\bar W$ is not a rotation of $W$.

## 1. Results

The conclusion (1) of [LIMITS.md](LIMITS.md) holds under any of the following sufficient hypotheses.

* $L\equiv2\bmod4$, at every prime.
* $p=2$, for every $L$.
* $p=3$, if both digit blocks have odd length.
* $p=3,5$ or $p\equiv2,3\bmod5$, and either $3\mid L$ or $8\nmid L$.
* The [finite trace test](CYCLIC.md#5-exact-cycle-test) has no possible cycle containing a singular transition.

There is a further simple all-length result at 5. If **$W=U\operatorname{rev}(\bar U)$ in the given orientation** and the coding blocks are palindromes, the conclusion holds at $p=5$ for every $U$. In particular this gives every pair of distinct one-digit codings. The orientation matters for this argument.

As in [DENSITY.md](DENSITY.md), for each $W,p$ and fixed pair of coding lengths the conclusion holds for all but $O(N^{s-\kappa})$ of the $s$-digit tuples in $\{1,\ldots,N\}^s$, for some $\kappa>0$. For $W=U\operatorname{rev}(\bar U)$ with $U$ starting in $a$ and $1\le|U|\le13$, the all-prime finite test [passes 8,140 out of 8,191](reverse.txt). The 51 remaining cases are inconclusive by this test alone.

## 2. Reduction to the finite test

The use of the rotation hypothesis in the first three sections of [CYCLIC.md](CYCLIC.md) was to obtain equal traces. For transfers $X,Y$ of two noncommuting digit blocks, their additive commutator is invertible and conjugates each to its adjugate by [the reversal identity](PALINDROMES.md#2-the-midpoint-of-a-genuine-prefix). Thus the traces of a word in $X,Y$ and of its reversal are equal. This holds at every substituted level. The two new matrices therefore have equal trace, and from level two also determinant one. If $W$ starts in $b$, one may interchange $W,\bar W$ in the substitution since the squares agree and so do the trace maps.

The fixed-direction calculation, cyclic case, finite group count and reduction at 3 now apply unchanged. In the order-12 case the two generators have the same image in the quotient of order three since the preceding substitution gave equal letter counts. Hence the argument excluding $v=0$ in [CYCLIC.md, §4](CYCLIC.md#4-a-dyadic-derivative-check-independent-of-the-target-prime) still holds. The only possible noncyclic limits have the same fourteen trace pairs. In the order-12 case this reduces to $(t,v)=(\pm1,1)$. The finite test, density theorem and finite cone test use just the trace dynamics on these pairs, with $T_W$ even in $t$, and carry over directly.

## 3. A derivative check for both lengths

Use a common determinant $D$ in the two-by-two word reductions, with $X,Y$ of trace $t$ and $v=\operatorname{tr}(XY)$. Put $T=T_W$, $B=B_W$ as in [CYCLIC.md, §1](CYCLIC.md#1-the-fixed-direction), now with $D$ a third argument. The two polynomials have homogeneous weights $L,L-1$ for variables $t,v,D$ of weights $1,2,2$. For computing $T$ we may rotate $W$ to $U\operatorname{rev}(\bar U)$ by cyclicity of trace. The orientation in $B$ remains unchanged.

Write $U(X,Y)=aI+bX+cY+dXY$, $S=T_U$, $R=b-c$. Reversing and interchanging the letters swaps the coefficients $b,c$ while preserving the others. This follows either directly from the defining relations or by applying the reversal identity and then interchanging the letters. The two half products have trace $S$, determinant $D^l$, and difference $R(X-Y)$. Taking the trace of its square gives
$$
 T=S^2-2D^l-R^2(t^2-v-2D).
\tag{1}
$$
In particular $T_D$ is even, where the subscript now denotes partial differentiation.

At $D=1$ the determinant of the trace-map Jacobian is
$$
 J=T_t(B^2+2(v-2)B B_v)-2(v-2)B B_t T_v .
$$
On a possible cycle the elements $t,v,T,B$ are units above 2, since the input and output traces are in the list and $v'-2=(v-2)B^2$. Weighted homogeneity gives
$$
 tT_t/2=lT-vT_v-T_D,\qquad
 tB_t=(2l-1)B-2vB_v-2B_D .
$$
Substitution yields $tJ/2\equiv B^2(lT-T_D)\bmod2$. By (1) this is a unit for odd $l$, proving the first case of §1.

For even $l$ and an order-12 limit we can go one digit deeper. Here $t=\pm1$, $v=1$. For any even-length word $V$ we have
$$
 (T_V)_D\equiv (B_V)_D\equiv0\bmod2
$$
at these inputs. Indeed take $X=Y$ with trace 1 and determinant $1+\epsilon$ over $\mathbb F_2[\epsilon]/(\epsilon^2)$. Then $v=1$. The trace of $X^{|V|}$ is the square of a trace and has no linear term in $\epsilon$. Also $B_V=T_V$ there, from the sum identity for $V,\bar V$ evaluated at $X=Y$ in characteristic two.

In particular $S_D,B_D$ are even. Formula (1) gives $T_D/2\equiv R^2\equiv T_v\bmod2$ since $l$ and $t^2-v-2$ are even. At $v=D=1$ the full expansion is
$$
 tJ/2=B^2\big(lT+(2l-2)T_v-T_D\big)
 -2B B_v(lT-T_D)-2B B_D T_v .
$$
Thus $tJ/4\equiv B^2(l/2)T\bmod2$. This is a unit when $l\equiv2\bmod4$. In the absence of the order-60 group this proves the extra length case in §1.

For an arbitrary power $W=V^m$ one can use half the length of its **primitive root** $V$ for the dyadic length test. The reflection descends to the positions of $V$. At a putative order-12 transition, the intermediate pair from $V,\bar V$ generates the same group, since its powers do. Its two images in the quotient of order three are equal by balance and thus nontrivial. Their product is also nontrivial there. Its trace pair is consequently again $(\pm1,1)$. The final simultaneous $m$-th power has Jacobian determinant $m F_m(t)^3$ by [CYCLIC.md, §4](CYCLIC.md#4-a-dyadic-derivative-check-independent-of-the-target-prime). It cannot vanish since that would make the final $v'=2$. The full length still controls the quotient-of-order-three exclusion.

## 4. An obstruction from transpose matrices at 5

Suppose $W=\operatorname{rev}(\bar W)$ exactly. Each coding block is palindromic in the digit alphabet, so its transfer is symmetric. Whenever $X,Y$ are symmetric, the next pair satisfies $Y'=X'^{\mathsf T}$, by the reversal identity of the words. Conversely if $Y=X^{\mathsf T}$ then both $X',Y'$ are symmetric, since transposition reverses order and swaps letters. Thus there are arbitrarily high levels with $Y=X^{\mathsf T}$.

A hypothetical noncyclic finite limit at 5 has to be the order-12 case. Pass to a subsequence of those transpose-pair levels. Writing $X=(x_{ij})$ with determinant one gives
$$
 (x_{12}-x_{21})^2=\operatorname{tr}(XX^{\mathsf T})-(\operatorname{tr}X)^2+2=v-t^2+2 .
$$
The right side would tend to 2, which is not a square modulo 5. This excludes the last possibility. The same reasoning works at any odd prime with 2 nonsquare and the order-60 case excluded.

More generally put $K_0=X_0Y_0-Y_0X_0$ for the initial transfers. At odd levels $X_n-Y_n$ is proportional to $K_0$. In fact $\operatorname{rev}\sigma^n(a)=\sigma^n(b)$ for odd $n$ because reversal interchanges the two images and complementation commutes with substitution. The adjugation identity with $K_0$ then shows that $X_n-Y_n$ commutes with $K_0$. Both are traceless and the centralizer of the nonscalar $K_0$ is spanned by $I,K_0$. Consequently $v-t^2+2=\det(X_n-Y_n)$ is $\det K_0$ times a square. The order-12 limit requires $2/\det K_0$ to be a square in $\mathbb Q_p$. This also covers nonsymmetric digit blocks failing that square-class condition.

## 5. Checks

Run the two commands below from this directory to obtain [the all-prime table](reverse.txt) and [the small coding calculation](coding_reverse.txt).

~~~text
python cycles.py --halves 13 --reverse
python coding_check.py --halves 13 --digits 4 --prime 5 --depth 12 --reverse
~~~

The second test excludes 8,163 of these words independently of coding at 5. The other 28 pass modulo 5 in all 168 unordered small-digit tests, as predicted by the all-length obstruction in §4.

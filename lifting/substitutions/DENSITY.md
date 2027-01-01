# A density theorem and a finite test at singular trace cycles

This research draft continues [CYCLIC.md](CYCLIC.md). It concerns limiting continued-fraction words with arbitrary initial projective rows. None of the results assumes that the base-5 Lai–Sprang sequence is a word of partial quotients.

**Claim.** Fix **any** nonempty binary word $W$ whose complement is a cyclic rotation, any prime $p$, and any two positive lengths $s_1,s_2$. Form the fixed word for $a\mapsto W,\ b\mapsto\bar W$ as in [CYCLIC.md](CYCLIC.md). Choose the two coding blocks of the prescribed lengths, with digits from $1,\ldots,N$. Put $s=s_1+s_2$. For some $\kappa>0$ depending only on the fixed data, all but $O(N^{s-\kappa})$ of the ordered digit tuples have the conclusion (1) of [LIMITS.md](LIMITS.md), for all rows and all words in the orbit closure. Consequently they imply $d(K)=0$ for every bounded-digit irrational whose continued fraction shares arbitrarily long factors with their coded word.

The parameter in this density statement is the size of the digit alphabet. The estimate need not be effective at a small alphabet. A separate, finite calculation in §4 covers an explicit small alphabet at 5.

## 1. The only remaining trace dynamics

Use the two integer traces $\xi_n=(t_n,v_n)$ at level $n\ge2$ and their polynomial update
$$
 f(t,v)=\big(T(t,v),\,2+(v-2)B(t,v)^2\big)
$$
from [CYCLIC.md, §1](CYCLIC.md#1-the-fixed-direction). For noncommuting coding blocks, failure of (1) in [LIMITS.md](LIMITS.md) implies convergence, with corresponding phases, to one of the finitely many trace cycles of [CYCLIC.md, §5](CYCLIC.md#5-exact-cycle-test). The minimum valuation of the two coordinate differences, divided by $n$, tends to infinity. All points of such a cycle are in $\mathbb Q_p^2$. If the algebraic trace list needs a choice of embedding, there are at most two possibilities.

Let $\theta$ lie on a possible cycle of length $q$ and write $g=f^q$, $A=Dg(\theta)$. We need only consider the case $\det A=0$. A crucial point is that
$$
 e=\operatorname{tr} A\ne0 .
\tag{1}
$$
Indeed at every transition the first column of $Df$ vanishes modulo 2 in $\mathbb Z[\varphi]$, since $T$ is even in $t$ and the second entry of $f$ is 2 plus $(v-2)$ times a square. The bottom-right entry is $B^2$ modulo 2, a unit there since $v$ and its successor are units above 2. The product thus has nonzero trace modulo 2. This proves (1) as an algebraic identity, regardless of the target prime. Hence $A$ has distinct eigenvalues $0,e$ over $\mathbb Q_p$ and $|e|_p\le1$.

## 2. A graph containing all superlinear approaches

Center at $\theta$, and take coordinates $z=(z_1,z_2)$ diagonalizing $A$ as $\operatorname{diag}(0,e)$. In a sufficiently small closed ball around zero the map $g$ has the form
$$
 z\longmapsto (0,e z_2)+R(z),\qquad
 \|R(z)-R(w)\|_p\le p^{-1}|e|_p\|z-w\|_p
$$
in the maximum norm. The remainder estimate follows termwise from the finitely many terms of degree at least two. The ball maps into itself. If two distinct points have $|z_2-w_2|_p\ge |z_1-w_1|_p$, then their images have the same property and their distance is multiplied by **exactly** $|e|_p$. They cannot both approach zero with valuations growing superlinearly under iteration. Therefore on the set of all such points, the first coordinate determines the second by a Lipschitz function. In the original coordinates this set meets $O(p^k)$ residue pairs modulo $p^k$, since an invertible linear change of coordinates loses at most a fixed number of digits in either direction.

Choose $r$ large enough that the ordinary depth-$r$ ball about each possible $\theta$ lies in its chosen coordinate ball, and that the different trace points are separated modulo $p^r$. If a trace sequence tends to a cycle as above, it reaches the depth-$r$ ball about $\theta$ at some
$$
 2\le n\le 2+p^{2r}.
$$
Indeed its evolution modulo $p^r$ is deterministic on at most $p^{2r}$ states, and that residue is eventually visited. From this first visit the subsequence of step $q$ stays there by nonexpansion of integral polynomials. Separation forces its eventual phase to be $\theta$, so $\xi_n$ is already in the graph set. The bounded entrance time is important when counting integer points. A countable union of null sets by itself would give no such count.

## 3. Pullback to digit tuples

For each fixed $n\ge2$ the pair $P=(t_n,v_n)$ is a polynomial in the $s$ individual digit variables, with integer coefficients. Some two-by-two minor $D$ of its Jacobian is a nonzero polynomial. Here is a direct check.

Put all digits in the first block equal to $a$ and all in the second equal to $b$. Write $t,v$ for the restricted pair. On $a=b$ the two transferred words have the same length by balance and give the same matrix, so $t$ varies nontrivially there and $F=v-t^2+2$ vanishes. But $F$ is not identically zero. For instance take $a=1,b=2$. The two positive transferred words are different and give different integral matrices $X,Y$ of common trace $t>2$ and determinant one. If $F=0$, then $\operatorname{tr}(XY^{-1})=2$. In an eigenbasis of $X$ with eigenvalues $\lambda,\lambda^{-1}$, the last equality and $\operatorname{tr}Y=t$ force the diagonal of $Y$ to be $(\lambda,\lambda^{-1})$. The determinant then forces one off-diagonal entry to vanish. Thus there is a common eigenline, and also its distinct quadratic conjugate since the matrices are integral. This gives $X=Y$, a contradiction.

In variables $h=a-b,b$ write $F=h^m C(h,b)$ with $m\ge1$ and $C(0,b)\not\equiv0$. The coefficient at $h^{m-1}$ in the Jacobian determinant of $(t,F)$ is $-m C(0,b)\,\partial_b t(0,b)\ne0$. This is also the determinant for $(t,v)$. The chain rule proves the nonvanishing-minor assertion in all digit variables.

Consider target sets meeting $O(p^k)$ residue pairs modulo $p^k$ as in §2. Let $D$ be one such nonzero minor of total degree $d$. For $0<h<k$, the fraction of digit residues with $v_p(D)\ge h$ is $O(p^{-h/d})$ if $d>0$. To see this, take a direction $(1,c_2,\ldots,c_s)$ with integer entries at which the top homogeneous part of $D$ is nonzero. Use the determinant-one change $x_1=y_1$, $x_j=y_j+c_jy_1$ for $j>1$. On every line with the other $y_j$ fixed, the leading coefficient in $y_1$ is the same nonzero integer $C_0$. Factor in an algebraic closure of $\mathbb Q_p$. Some root must be within distance $p^{-(h-v_p(C_0))/d}$ of $y_1$. Each such ball cuts out at most one class at the corresponding integral depth in $\mathbb Z_p$. This proves the fraction bound. For constant $D$ take $h>v_p(D)$ to remove this exceptional set.

On the remaining classes fix the other $s-2$ digit residues modulo $p^k$ outside the chosen minor. Group the two varying digits by their residues modulo $p^h$. In one such class, two inputs $x,y$ satisfy
$$
 \|P(x)-P(y)\|_p\ge p^{-(h-1)}\|x-y\|_p.
$$
Indeed the adjugate bounds the linear term below by $|D(x)|_p\|x-y\|_p$, whereas the quadratic error has norm at most $p^{-h}\|x-y\|_p$. For each target residue pair at depth $k$ there are therefore at most $p^{2h}$ input residues per class. Multiplying by the $p^{2h}$ classes and $O(p^k)$ target residues, the good part has fraction $O(p^{-k+4h})$ among the $p^{2k}$ varying digit pairs.

Take $h$ within one of $dk/(4d+1)$ for $d>0$, or fixed sufficiently large for $d=0$. The entire exceptional fraction is $O(p^{-k/(4d+1)})$. Taking $k=\lfloor\log_p N\rfloor$ transfers this to the box of positive digits through $N$, with a fixed loss depending on $p,s$. Only finitely many levels $n$ and graphs occur by §2, so some common positive exponent works. Commuting codings also belong to a set of size $O(N^{s-1})$ since their two initial digits must agree. This proves the claim.

## 4. A practical cone test

Suppose a possible singular cycle has period $q$, and use $g,A,e$ as in §1. Work in **integral trace coordinates**. The cone test below requires $\theta\in\mathbb Z_p^2$, $\det A=0$, $e=\operatorname{tr}A\ne0$, and a Taylor expansion of $g$ at $\theta$ with integral coefficients on the ball being tested. In particular $g(\theta+h)-\theta-Ah$ must have valuation at least $2\nu(h)$ there, where $\nu(z)=\min_i v_p(z_i)$. This is automatic for the order-12 group $A_4$ in the original coordinates, since $\theta=(\pm1,1)$ and $g$ has integer coefficients. The eigenbasis in §2 is used only for the density proof.

Put $E=v_p(e)\ge0$. At a point $x$ with $m=\nu(x-\theta)>0$, let $n=\nu(g(x)-\theta)$. The finite criterion
$$
 2E<n<2m-E
\tag{2}
$$
rules out superlinear convergence to this point of the cycle. Indeed $n\ge m$ by nonexpansion. Cayley–Hamilton gives $A^2=eA$. Taylor expansion twice now gives
$$
 g^2(x)-\theta\equiv e(g(x)-\theta)\pmod {p^{2m}}.
$$
By (2) the next depth is exactly $n+E$, and the same criterion holds again since $n>2E$. All subsequent depths grow linearly.

For odd $p$ with $p=5$ or $p\equiv2,3\bmod5$ the only remaining noncyclic possibility is the group of order twelve, and the trace list reduces to $(1,1),(-1,1)$. Evenness of the full trace map in $t$ implies that at most one is periodic, necessarily a fixed point. The checker first excludes a trajectory missing that point modulo $p$, using the finite deterministic trace orbit starting at level two. Otherwise (2) can be checked with a finite modulus. At precision $k$ the test requires the exact finite valuations $0<m\le n<k$ and the certified inequalities $2E<n<2m-E$. An unresolved congruence at depth $k$ is only a lower bound on its valuation. Inconclusive output proves no obstruction to the desired result.

**Guardrail for the order-60 case.** The coding-specific checker does not run this cone test for $A_5$. Before extending it, fix an embedding of the trace field into $\mathbb Q_p$, verify the chosen value of $\varphi$ satisfies $\varphi^2-\varphi-1=0$ and is integral, and check the entire cycle and the return map $g=f^q$ in that embedding. If a different chart is used, certify its domain and the integrality of the recentered Taylor coefficients, including the remainder estimate above. An arbitrary diagonalization over $\mathbb Q_p$ can lose digits. One must certify the phase, $E$ and the finite depths $m,n$ in the same coordinates with the stated strict bounds, allowing for any precision loss, and exclude all other possible phases and cycles separately. The formula (2) without these checks does not furnish a modular certificate.

For the coding-independent length shortcut, the quotient of order three uses the full length $|W|$. The dyadic derivative test uses **half the primitive root length**. For instance $W=\mathtt{abbaabba}$ has full length eight and primitive half-length two. Its primitive root passes the derivative test, and the remaining square map is nonsingular at a possible limiting transition. The argument for arbitrary powers in the reversal family is given in [REVERSE.md, §3](REVERSE.md#3-a-derivative-check-for-both-lengths).

The following standard-library commands reproduce the [coding-specific examples](coding_check.txt) from this directory.

~~~text
python coding_check.py --halves 13 --digits 4 --prime 5 --depth 12
python coding_check.py aaabbbba --u 1 --v 3 --prime 5
~~~

Among all 8,191 words $W=U\bar U$ with $U$ beginning in $a$ and $1\le|U|\le13$, the [checker](coding_check.py) at 5 excludes 8,127 independently of coding. The remaining 64 give 384 unordered pairs of distinct one-digit codings in $\{1,2,3,4\}$. All pass by depth nine. Swapping the two coding blocks just swaps the two matrices at all levels, preserving both traces. This is a finite verification of the sufficient hypotheses, not a formalization of the mathematical argument.

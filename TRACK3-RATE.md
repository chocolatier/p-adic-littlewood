# A power saving in the logarithm of the covering number

Let $p$ be prime and $\delta>0$. Write $E_\delta$ for the set in [BBEK, Theorem 4.2](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8), with the inequality
$$
 \max(a,b)|a x-b|\,|a\beta-b|_p\ge\delta
 \quad(a,b\in\mathbb Z,\ a\ge1,\ b\ge0)
$$
on $[0,1]\times\mathbb Z_p$. At every integer $n\ge1$ the set $E_\delta$ and each projection have a cover by balls of radius $p^{-n}$ with cardinality
$$
 \le \exp(A n^{1-\sigma}),\qquad A>0,\quad 0<\sigma<1.
 \tag{1}
$$
The constants may depend on $p,\delta$. For the application to the cut, take $\delta=C_p(x)/2$ and use [the two charts](TRACK3.md#checking-the-chart-at-the-continued-fraction-cut). In fact the cut itself satisfies a stronger, symmetric bound below.

[PairRate](PadicLittlewood/PairRate.lean) proves (1) for pairs and both projections. The proof uses finite entropy and integer matrices. It has no input from the dimension theorem or from quadratic exclusion. This note records the additional steps beyond [the zero-entropy argument](ENTROPY.md) and [the lattice count](ELEMENTARY-DIMENSION.md). A longer derivation with alternative estimates is in [the entropy audit](coordination/C/ENTROPY-AUDIT.md#9-a-stronger-rate-by-keeping-the-same-parameters).

## 1. Keep both parameters fixed

Fix $C>0$, $0<R\le1$. For $0<x<1$, $0\le\rho\le1$, a primitive row $r\in\mathbb Z_p^2$ and $z=(s,t)^{\mathsf T}$ write
$$
 f=(x,-1)/(1+x\rho),\qquad g=(1,\rho).
$$
Use the whole family satisfying
$$
 |fz|\,|gz|\,|rz|_p\ge C
 \quad(0\ne z\in\mathbb Z^2,\ |fz|\le R|gz|).
 \tag{2}
$$
Let $W(n)$ count distinct length-$n$ continued-fraction prefixes across this family, and $Z(n)$ count its projective row classes modulo $p^n$. For a nonempty family put $F(n)=\log W(n)$. The empty case is immediate.

* A [genuine limiting cut](PadicLittlewood/ProductLimits.lean) gives $(x,\rho)=(1/\theta,\rho)$ with the original tail constant and $R=1$. Here the product estimate even holds for all nonzero integer columns.
* [Every pair in $E_\delta$](PadicLittlewood/ProductInput.lean) gives (2) with $r=(\beta,-1)$, $\rho=0$, $C=\delta/2$ and $R=\min(\delta/2,1)$. The test $(1,0)$ gives $x\ge\delta$. For a sector test change signs to make $s>0$. Then $t\ge0$ and $\max(s,|t|)\le2s$. Irrationality follows by testing a putative rational value.
* After a [continued-fraction prefix](PadicLittlewood/ProductShift.lean) the parameters $C,R$ are unchanged. In particular $F$ is nondecreasing and subadditive. A uniform digit cap $M$ follows from the convergent tests.

The second operation uses a basis $V$ of the congruence lattice $rz=0\bmod p^k$, with $N=p^k$ and $|\det V|=N$. Write $gV=(a,b)$, $\rho'=b/a$ and $fV(1,y)^{\mathsf T}=0$. When $0<y<1$, $0\le\rho'\le1$ and $|a|\ge\sqrt N$, the identities
$$
 a fV=(\det V)f',\qquad gV=a g',\qquad rV=p^k r'
$$
give (2) for $(y,\rho',r')$ with exactly the original $C,R$. Indeed a new sector test pulls back into the old sector because $N/a^2\le1$, and the factors $N$ and $p^{-k}$ cancel. The index and primitivity of $r$ give primitivity of $r'$. The prefix operation is the determinant-one-in-absolute-value case.

The [basis construction](PadicLittlewood/RestoreBasis.lean) first takes a short basis of a balanced lattice, with entries $O(\sqrt N)$. It uses signed column permutations to arrange the first slope, then a prefix of bounded length in that slope to arrange the second. To see why the latter works, divide the two transformed real rows by $\sqrt N$. The first has the form $\pm t(y,-1)$ with $t$ bounded above, and the second is $(u,v)$ with $|v|$ bounded. The determinant gives $|u+yv|=1/t$. The two entries after multiplying by the length-$m$ prefix are $(u+yv)q_j+O(|v|)$ for $j=m,m-1$. The inequalities $q_m-q_{m-1}\ge q_{m-2}$ and $q_{m-1}\to\infty$ uniformly allow a fixed $m$. Both entries then have the same sign and the first has larger absolute value, at least one. A uniform digit cap for this intermediate slope bounds the cost of that prefix. [ProductTransport](PadicLittlewood/ProductTransport.lean) verifies the exact change of forms.

## 2. Pay for row information with the same prefix language

For fixed $C,R,p$ there are constants $B,D_0$ such that
$$
 Z(k)\le B(k+1)W(k)^{D_0}\qquad(k\ge1).
 \tag{3}
$$
First shift by a common $O(k+1)$ digits. At this distance the input sector tests give
$H(z)^2|r_{\rm shifted}z|_p\ge C/4$ for all $0<H(z)\le p^{k/2}$, where $H$ is maximum column height. Thus the index-$p^k$ kernel lattice is balanced. Knowing the shift word recovers the old projective class from the shifted class.

Apply the basis operation of §1. For each shifted row record enough digits of the two slopes, before and after the basis operation, to put each in a real interval of diameter at most $p^{-6k}$. Each prefix has length $O(k+1)$ and belongs to the **same** language. In each such pair of intervals the [signed packing estimate](PadicLittlewood/PrefixPacking.lean) gives $O(k+1)$ possibilities. It uses bounded integral traces after comparing commuting rational matrices with denominators dividing $p^k$. The restored basis itself is used in the packing. There is no extra free matrix to encode. Subadditivity now gives (3), as proved in [ProductBudget](PadicLittlewood/ProductBudget.lean).

## 3. Charge local entropy to the endpoints

In the conditional finite-group estimate of [ENTROPY §3](ENTROPY.md#3-a-finite-entropy-lemma), absorb the fixed unit multiplier and write $Y=X+B$ on $\mathbb Z/p^D\mathbb Z$. Assume at least one value of $X$ is absent. For every $\epsilon>0$ there is $L<\infty$ such that
$$
 H(B\bmod p)\le
 \epsilon(H(X)+H(Y))+L\big(I(X;B)+I(Y;B)\big).
 \tag{4}
$$
This is [AffineFraction](PadicLittlewood/AffineFraction.lean), with its conditional version in [ConditionalFraction](PadicLittlewood/ConditionalFraction.lean). Here is the additional argument needed when the endpoint entropy is small.

Take modal values $x,y$ and put $b=y-x$, $u=1-\Pr(B=b,X=x)$. The sum of the two off-mode probabilities bounds $u$ and is bounded by $H(X)+H(Y)$. Each other joint atom differs from $(b,x,y)$ in at least two coordinates. If a distinguished value has off-mass $v\le u$, the marginal entropy is at least $v\log(1/u)$. Consequently
$$
 H(B)+H(X)+H(Y)\ge 2u\log(1/u),\qquad
 H(X)+H(Y)\ge u\log(1/u).
$$
Also $H(B,X)\le u\log(1/u)+O_D(u)$ by splitting off the distinguished atom. Hence
$$
 I(X;B)+I(Y;B)
 =2H(B)+H(X)+H(Y)-2H(B,X)\ge H(B)-O_D(u).
$$
For sufficiently small positive $u$ the last error is at most $\epsilon(H(X)+H(Y))$. At $u=0$ the claim is immediate. Away from this case the compactness argument of ENTROPY §3 works with a fixed additive loss smaller than the available endpoint allowance. No independence of the actual variables is assumed.

## 4. Contract the log count

Choose a word uniformly from the $W(tn)$ possibilities and a witnessing row for each word. Follow the $t$ successive length-$n$ blocks. At depth $T=O(n+1)$ write $b(n)=\log Z(T)$. Equation (3) gives $b(n)\le K(F(n)+\log n+1)$. After a fixed number $s$ of blocks all row tests of squared height at most $p^T$ hold with the same lower bound as in §2. This suffices for both the [missing child](PadicLittlewood/ProjectiveOmission.lean) and [collision estimates](PadicLittlewood/FiniteCollision.lean).

The [weighted path inequality](PadicLittlewood/WeightedPath.lean) now gives, for $t\ge s$,
$$
\begin{aligned}
 F(tn)-b(n)\le{}&sF(n)+t\{c+\log[p^8(4Mn+5)]+2\epsilon D b(n)\}\\
 &+L\{2D(tF(n)-F(tn)+b(n))+D b(n)\}.
\end{aligned}
$$
Here $K,D,s,c,M$ are independent of $\epsilon,t,n$ and $L$ depends on $\epsilon$. The $2D$ counts the source and destination digit layers in (4). The deficit $tF(n)-F(tn)$ pays for dependence among the blocks, and the first $s$ blocks cost at most $sF(n)$.

First choose $2\epsilon DK<1$, then choose the integer $t>1$ large enough that
$$
 t(1-2\epsilon DK)>s+(1+3LD)K .
$$
After collecting terms one obtains $F(tn)\le a F(n)+O(\log n+1)$ with $a<t$. Iteration and monotonicity give $F(n)\ll n^{1-\sigma}$ for some $0<\sigma<1$. Apply (3) once more to get the same exponent for $\log Z(n)$. This is [product_rates](PadicLittlewood/ProductRate.lean). Taking a linear number of digits for the real coordinate and depth $n$ for $(\beta,-1)$ proves (1). The proof does not specify a numerical $\sigma$.

## 5. Consequences for aperiodic inputs

The [terminal tower theorem](TOWER-RATE.md) converts this rate into a test using two products at the last level of a tower, with a loss measured by a Cayley–Hamilton coefficient.

The [past agreement estimate](PAST-RATE.md) gives a deterministic length scale from the recurrence radius. The [matrix index bound](RETURN-ALGEBRA.md) then forces superlinear growth in the number of iterations of that scale, with a finite determinant test at each endpoint.

Under $C_p(x)>0$, [BlockRate](PadicLittlewood/BlockRate.lean) bounds the number of length-$n$ factors occurring arbitrarily far out by $\exp(A n^{1-\sigma})$. The backward language is exactly their reversal. The bound here is for recurrent factors. The separate zero-entropy result for the whole language allows a cutoff that depends on the factor length.

The [relative estimate](PadicLittlewood/RelativeRate.lean) bounds the number of depth-$(h+j)$ classes over **any** depth-$h$ class of cut rows by $\exp(K j^{1-\sigma})$, uniformly in $h\ge1$. A common kernel basis magnifies the parent ball and only a bounded number of charts are used. For a tuple of $t$ limiting rows, suppose each of $m$ suffix choices preserves the tuple up to permutation at its own depth and changes it at the next digit. Require strictly increasing depths in $[h,h+j)$ and require every subconcatenation to be an actual suffix at every terminal cut. Compensating for those permutations, the first different bit distinguishes the resulting tuples. Thus
$$
 m\log 2\le tK j^{1-\sigma}.
 \tag{5}
$$
The word requirement is part of [ReturnDepths](PadicLittlewood/ReturnDepths.lean). Membership of the matrices in a generated group alone does not imply it.

In particular, a fixed positive fraction of $n$ choices in windows of width $O(n\log(n+1))$ forces $C_p(x)=L_p(x)=0$. There is a convenient [two-component test](PadicLittlewood/CountWindows.lean) for this width. Suppose a nonnegative count column $(u_i,v_i)$ remains primitive modulo $p$, starts with entries at most one, evolves by matrices of row sum at most $p^C$, and every product of $B$ successive matrices has positive second column. Here $C,B$ denote fixed integer bounds. A swap of the two coordinates can be included in the transitions. Suppose successive preservation depths satisfy
$$
 k_{i+1}-k_i\le A+v_p(u_i)
$$
at positive $u_i$. At zero entries use a separate bound, or use [the marked-depth version](PadicLittlewood/ReturnExceptions.lean) which permits unrestricted jumps there if each selected depth is a $k_i$.

Indeed $v_p(u_i)\le Cn$ at nonzero entries in a window of $n$ steps. If $i+B\le j$ and $p^d$ divides both entries $u_i,u_j$, primitivity implies $p\nmid v_i$ when $d>0$. Writing $u_j=a u_i+b v_i$ gives $p^d\mid b$ with $1\le b\le p^{C(j-i)}$. Thus $d\le C(j-i)$. Grouping valuations in dyadic ranges yields total cost $O(n\log(n+1))$. The [matrix reduction](PadicLittlewood/CountProducts.lean) and [dyadic packing](PadicLittlewood/ValuationPacking.lean) are finite statements and allow the matrices to vary with the window.

This is an obstruction to **frequent** independent choices. Polynomial factor complexity and independent choices at quadratically spaced depths are compatible with the qualitative form of these estimates. A [separate draft](coordination/C/SLOPE-AUDIT.md#10-quantitative-depths-exclude-infinite-limits) analyzes the structural hypotheses giving such choices for two-generator systems. Those hypotheses are additional to the Lean covering and window theorems.

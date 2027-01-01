# Independent check of the elementary entropy argument

**Status.** The proof strategy communicated by track C works under the stated stationarity and fixed uniform direction bound. This is a mathematical audit of the argument, not a Lean verification. Two points worth making explicit are the nonnegative conditional entropy defect and the very short proof of polynomial multiplicity. The conclusion below concerns forward digit entropy. It alone does not give the uniform upper box estimate on all pairs used elsewhere.

## Inputs and notation

Use the stationary process of bounded regular continued-fraction letters $a_i\le A$ and primitive projective rows $Y^{(i)}$ with $Y^{(i+1)}=Y^{(i)}H(a_i)$. At every time assume
$$
 H(v)^2|Y^{(i)}v|_p\ge\delta>0
 \quad(0\ne v\in\mathbb Z^2),\qquad H(v)=\max(|v_1|,|v_2|).
$$
Products and rows are taken on the right. For $W=a_0\ldots a_{n-1}$ write $Y=Y^{(0)}$, $P=P(W)$, $Z=YP$ projectively. Subscripts on rows indicate residue **depth**, so $Z_k$ has the law of $Y_k$. Let $h$ be the entropy rate of the digits.

## Uniform small information

For every finite $N$ split $mn$ digits into $m$ blocks. Knowing the initial $Y_N$ and the preceding blocks gives the row at each block entrance modulo $p^N$. By the chain rule and stationarity
$$
 mn h\le H(a_0,\ldots,a_{mn-1})\le H(Y_N)+m H(W\mid Y_N).
$$
First let $m\to\infty$ at fixed $N,n$. Thus $I(W;Y_N)\le H(W)-nh=o(n)$, with the **same** upper bound for every $N$, including $N$ depending on $n$.

## The finite increment step

Choose $D$ such that every populated residue of depth $k$ has an unpopulated descendant at $k+D$. One justification is the short basis of the common index-$p^k$ lattice, with entries $\ll_\delta p^{k/2}$. At least one basis vector is primitive at $p$. In the parent residue the kernel of that vector determines a descendant, and the bound with $p^{-k-D}$ excludes it for one fixed sufficiently large $D$.

Take $k\ge D$ and $C=(Y_k,Z_k,P\bmod p^D)$. In the canonical residue charts let $X,X'$ be the next $D$ digits of the initial and final rows. Then
$$
 X'=a X+B\pmod {p^D},
$$
where $a$ is a unit determined by $C$, and $B$ is determined by $Y_k,W$. Indeed the fractional linear map sending the input chart into the output chart has unit denominator on the whole input residue. Its derivative modulo $p^D$ is determined by the reduction of the coefficients and the input modulo $p^D$. The quadratic remainder vanishes modulo $p^{k+D}$ since $2k\ge k+D$. Use the canonical initial lift to calculate the constant term. Only $a$, and not $B$, needs to be determined by $C$.

Put $J_k=I(X;W\mid Y_k)$. Since $C$ is determined by $Y_k,W$ and includes $Y_k$,
$$
 I(X;B\mid C)\le J_k,\qquad
 H(X'\mid C)-H(X\mid C)\le J_k .
$$
The latter follows from $H(X'\mid C)\le H(Z_{k+D}\mid Z_k)=H(Y_{k+D}\mid Y_k)$ and $H(X\mid C)\ge H(Y_{k+D}\mid Y_k)-J_k$. Telescoping over the $D$ congruence classes of indices gives $\sum_{k=D}^{N-1}J_k\le D I(Y_{N+D};W)=o(n)$.

At an individual conditioning value $C=c$ the entropy difference can be negative. Use instead the nonnegative quantity
$$
 I(X';B\mid C=c)=H(X'\mid c)-H(X\mid c)+I(X;B\mid c),
$$
which holds because $X\mapsto aX+B$ is bijective once $B$ is fixed. Averaging, $I(X';B\mid C)\le2J_k$. The sum of the two mutual informations is nonnegative at every $c$ and its average summed over $k$ is $o(n)$.

If both mutual informations are zero then $X$ and $X'$ are each independent of $B$. Thus all translates of the law of $aX$ by supported values of $B$ coincide. Distinct such values modulo $p$ would generate the full additive group by their difference and force uniform $X$, impossible because of the missing descendant. Hence $H(B\bmod p\mid c)=0$. By compactness of the finite-alphabet probability simplex with the closed condition “some entry of the $X$ marginal is zero”, for each $\epsilon>0$ the sum of the two mutual informations is uniformly positive whenever this last entropy is at least $\epsilon$. This is uniform over the finitely many units $a$. For $N=O(n)$ the average bound and $H(B\bmod p\mid c)\le\log p$ now give
$$
 \sum_{k=D}^{N-1} H(B\bmod p\mid C)=o(n).
$$

Condition on $Y_N,P\bmod p^D$ and reveal $Z$ one digit at a time. Given these data and $Z_k$, $X\bmod p$ is known for $k<N$ and the sole missing part of the next output is $B\bmod p$. The chain rule therefore gives $H(Z_N\mid Y_N,P\bmod p^D)=o(n)$, paying $O_D(1)$ for the first $D$ digits.

## Multiplicity by two column tests

Here is a shortcut avoiding any classification of common eigenlines over residue rings. Let $M=(A+1)^n$. All word matrices have entries at most $M$. Fix one populated pair $(Y_N,Z_N)$, **one** actual row $y$ over its initial residue, and one word matrix $P_0$ realizing this pair. Every other matrix $P_i$ in the fiber gives
$$
 Q_i=P_iP_0^{-1}\in\mathrm{SL}_2(\mathbb Z),\qquad
 yQ_i\equiv u_i y\pmod {p^N}
$$
for some unit $u_i$. All determinants are 1 because the word lengths agree. The chosen $y$ need not realize all the words. Only its residue matters.

Take $p^N>1024 M^8/\delta^2$, decreasing $\delta$ to at most 1 if necessary. This is possible with $N=O(n)$.

* Each column of $Q_i Q_j-Q_j Q_i$ is killed by $y$ modulo $p^N$ and has height at most $16 M^4$, since $\|Q_i\|_{\max}\le2M^2$. By the lower bound on $y$, every column is zero. Thus all $Q_i$ commute **over the integers**.
* If $\operatorname{tr}Q_i=2s$ with $s=\pm1$, then $(Q_i-sI)^2=0$. Consequently $(u_i-s)^2 y\equiv0\bmod p^N$ and $u_i-s\equiv0\bmod p^{\lceil N/2\rceil}$ by primitivity. Each column of $Q_i-sI$ is killed at that depth and has height at most $3M^2$, so $Q_i=sI$.

If a hyperbolic $Q_i$ occurs, all the matrices are diagonal on the same two real lines. On a fixed line write the eigenvalue as $\lambda_j$. Then $|\log|\lambda_j||\le\log(4M^2)$. Two distinct values of $\log|\lambda_j|$ are separated by at least $\log((3+\sqrt5)/2)$ since their quotient matrix is hyperbolic with integral trace. At most two matrices give each value, by determinant one. This gives $O_A(n)$ matrices. Otherwise there are only scalar matrices and possibly a common pair of nonreal eigenlines. On a chosen line an elliptic eigenvalue solves $x^2-tx+1=0$ with $t\in\{-1,0,1\}$, so there are $O(1)$ choices. The matrix determines the word by applying it to an irrational complete quotient $>1$ and reading the first $n$ digits.

It follows that $H(W\mid Y_N,Z_N)=O(\log n)$. Combining the estimates,
$$
 nh\le H(W\mid Y_N)
 \le H(P\bmod p^D)+H(Z_N\mid Y_N,P\bmod p^D)+H(W\mid Y_N,Z_N)
 =o(n).
$$
This proves $h=0$. To pass to a whole closed invariant language use a maximal-entropy measure or the standard empirical-measure proof of the variational principle. That passage must concern a compact invariant system with the same $\delta$ throughout.

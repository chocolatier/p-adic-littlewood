# Local anchors for comparisons between different scales

**Research draft.** This note concerns finite cuts. The statements are
deterministic and have not been formalized in Lean.

## 1. Definitions

Let $p$ be prime and $0<C\le1/2$. Put $\sigma=C/2$,
$A=\lceil1/C\rceil$ and take $K$ from
[the finite reduction](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction).
Write
$$
 B_0=\log(2p(A+1)K/\sigma),\qquad
 D=\lfloor\log_p(256/C)\rfloor+1,\qquad q=p^D,\qquad K_0=16 .
$$
Thus $q$ is the first power of $p$ strictly greater than $256/C$.
We can take any integers $M,L\ge1$ and
$s\ge500(M+L+100)B_0$.

A cut consists of $0<\alpha,\rho<1$ with $\alpha$ irrational
and a primitive projective $p$-adic row $Y$. The real forms are
$$
 f=(\alpha,-1)/(1+\alpha\rho),\qquad g=(1,\rho),\qquad
 D_{\alpha,\rho}(z)=|fz|\,|gz|.
$$
The maximum norm of a column is $H$. The cut is good through
logarithmic height $U$ when
$$
 D_{\alpha,\rho}(z)|Yz|_p\ge C\qquad
 (0<H(z)\le e^U,\ z\in\mathbb Z^2).
$$
For a regular continued-fraction word $V$ write $P(V)$ for the
product of the digit matrices
$\left(\begin{smallmatrix}d&1\\1&0\end{smallmatrix}\right)$,
and $l(V)=P(V)_{11}$. A first crossing at height $s$ is the
shortest prefix of the regular expansion of $\alpha$ whose
continuant reaches $e^s$. Under the finite test through $4s$
all digits through this crossing are at most $A$, and its
continuant is at most $(A+1)e^s$, by
[SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant).

Let $a\ge1$ be the total parent depth, $N=p^a$, and
$\Lambda_a=\ker(Y\bmod p^a)$. For a time interval $I\subset\mathbb R$
consider the projective annihilators at depth $a+D$ of columns
$$
 v\in\Lambda_a,\qquad v\text{ primitive at }p,\qquad
 D_{\alpha,\rho}(v)\le16N,\qquad
 t_a(v):=\log(|gv|/\sqrt N)\in I.                             \tag{1}
$$
Write $S_a(I)$ for this set, counting different directions once.
If $gv=0$, omit the column from all finite time windows.
A column primitive at $p$ has a unique annihilator at each
positive projective depth. Thus $S_a(I)$ is a set of refinements
of $Y[a]$, the projective residue of $Y$ modulo $p^a$. There are
$q$ such refinements, since a unit coordinate normalizes each
lift of a given parent in the same chart.

For $I=[r_1,r_2]$, every column in (1) satisfies
$$
 H(v)\le|gv|+|fv|\le\sqrt N(e^{r_2}+16e^{-r_1}),
$$
by inverting the matrix of the two real forms, whose inverse
has entries bounded by one. In particular the set can be defined
by finitely many columns. At test heights reaching this bound,
the actual $Y[a+D]$ is absent from $S_a(I)$, since otherwise
the product tested at the corresponding column is at most
$16/q<C$. For disjoint or overlapping time intervals one can
take unions of the direction sets. A direction occurring more
than once contributes only one to their union.

## 2. Transport in both coordinates

For an ordinary continued-fraction prefix with matrix $P$ write
$l(P)=P_{11}$. The change of coordinates is $v=Pz$. A single
digit $d$ changes $\alpha,\rho$ to $1/\alpha-d,1/(d+\rho)$ and
the row to $YH(d)$ with $H(d)$ its digit matrix. Multiplying
the forms by $H(d)$ gives the new forms times $-1/(d+\rho)$
and $d+\rho$ respectively. Hence $gP=Gg'$ with $G=(gP)_1$ and
$$
 D_{\alpha,\rho}(v)=D_{\alpha',\rho'}(z),\quad
 t_a(v)=\log G+t'_a(z),\quad
 \log l(P)\le\log G\le\log l(P)+\log2.
$$
The annihilating rows transform by right multiplication by $P$.
Primitivity is preserved in both directions.

For a change of basis $W_b$ at a depth $0\le b<a$ as in
[EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction),
take $W_0$ to be the identity at $b=0$. For $b\ge1$ this
reduction is available if $e^U\ge Kp^{b/2}$. The columns of
$W_b$ are an integral basis of $\Lambda_b$ and $|\det W_b|=p^b$.
At both $b=0$ and $b>0$ write
$Y'=p^{-b}YW_b$, $gW_b=p^{b/2}w_0g'$, with
$1\le w_0\le2K$. The upper bound follows from the entry bound
on $p^{-b/2}W_b$. At $b=0$ we have $w_0=1$ and the cut is
unchanged. In general the new cut remains good through
$U-\log(2Kp^{b/2})$. We have
$$
 W_b:\Lambda_{a-b}(Y')\longrightarrow\Lambda_a(Y)
 \text{ is bijective},\qquad
 \frac{D_{\alpha,\rho}(W_bz)}{p^a}
 =\frac{D_{\alpha',\rho'}(z)}{p^{a-b}},\qquad
 t_a(W_bz)=\log w_0+t'_{a-b}(z).
$$
If $W_bz=pv_1$ for a $z$ in the indicated domain, then
$Yv_1\equiv0\bmod p^{a-1}$ and $a-1\ge b$, so $v_1$ belongs
to the image of $W_b$. Thus $z$ is divisible by $p$. The
converse implication is immediate. For primitive columns the
annihilating rows of two original columns coincide through
depth $a+D$ exactly when the transformed annihilators coincide
through depth $a-b+D$, since $|\det W_b|=p^b$. Hence the two
anchor sets have the same cardinality after translating time
by $\log w_0$. This uses $a>b$, and allows a rational $\rho$.

More precisely the map on all refinements of the parent is
$$
 \Phi_b(R)=p^{-b}R W_b\bmod p^{a-b+D}
 \quad(R\bmod p^{a+D}\text{ over }Y[a]).
$$
Its entries are integral at $p$ and its row is primitive, since
$p^b e_j\in\Lambda_b$ for a coordinate with $R_j$ a unit. The
formula is well-defined on projective classes. The determinant
of two such rows is multiplied by $\pm p^{-b}$, proving
injectivity on the refinements and hence bijectivity. This
map sends the annihilator of $W_bz$ to the annihilator of $z$.

### Absolute time after a change of depth

Now perform the change $W_b$ and then follow any prefix $P$ of
the new real endpoint. Write the new coordinates with a star.
Combining the two formulas gives the exact identity
$$
 S^*_{a-b}(I)=\Phi_b\bigl(S_a(\Delta+I)\bigr)\,P,\qquad
 \Delta=\log w_0+\log (g'P)_1,\qquad
 \log l(P)\le\Delta\le\log l(P)+\log(4K).                      \tag{2}
$$
Thus a comparison with the original time measured by the
continuant uses an error at most $B_0$, independently of the
total depth and prefix length. For consecutive prefixes the
increments $\log(g'P)_1$ add exactly with $g'$ updated at
each step, since the factors in the first-coordinate
normalization multiply. One can always apply the displayed
continuant bounds to the whole prefix. If an original prefix
precedes the change of basis, add its exact time shift to
$\Delta$ and compose the corresponding row maps. Only one
change of basis is needed for each choice of $b$.

## 3. A common family determined by a short real prefix

Fix the parent $Y[a]$ and the first crossing at height $s$.
For any representative in that collection every element of
$$
 S_a([4,s-5B_0])
$$
is a common hole, provided the tests reach height
$2\sqrt N\,e^{s-5B_0}$. Indeed (1) gives
$$
 |fv|\le16N/|gv|,\qquad H(v)\le |gv|+|fv|\le2|gv|.
$$
Consequently $H(v)|(\alpha,-1)v|\le64N$. For any other
$\widehat\alpha$ in the cylinder, and every $0<\widehat\rho<1$,
$$
 D_{\widehat\alpha,\widehat\rho}(v)
 \le128N+2H(v)^2e^{-2s}\le129N .
$$
Thus the test in the corresponding annihilator class would
be at most $129/q<C$. In particular the **union** of these sets over all
eligible representatives is a set of common holes. This union
is determined by the parent and crossing alone. No real
parameter has to be transmitted beyond the crossing.

## 4. A single canonical anchor for every representative

One can choose a single direction determined by $Y[a]$ and a
first crossing at height $12B_0$ that belongs to
$$
 S_a([2B_0,7B_0])
$$
for **every** cut with those data and sufficiently many tests.
For example it suffices that the logarithmic test height be
at least $(a\log p)/2+60B_0$.

Take any representative and perform the reduction $W_a$.
Let $P_j$ be the first crossing at $4B_0$ of the transformed
real endpoint, with continuants $q_j,q_{j-1}$. At least one
of $v=W_aP_j e_\ell$ for $\ell=1,2$ is primitive at $p$ since
these columns generate $\Lambda_a$. This $v$ has
$D_{\alpha,\rho}(v)\le N$ because each coordinate column at the
last reduced cut has real product at most one,
and
$$
 e^{3B_0}\le q_{j-1}\le gv/\sqrt N
 \le4K(A+1)e^{4B_0}\le e^{6B_0}.
$$
Here $q_{j-1}\ge q_j/(A+1)$ and the factor $w_0$ at the
reduction is between one and $2K$. The preceding common
prefix calculation, now with real product at most $N$, shows
$D_{\widehat\alpha,\widehat\rho}(v)\le9N$ for the common
$12B_0$ crossing. To control the time coordinate as well, use
$$
 g_{\widehat\rho}v=(\rho-\widehat\rho)fv+
           \frac{1+\alpha\widehat\rho}{1+\alpha\rho}gv.
$$
The ratio $g_{\widehat\rho}v/(gv)$ lies in $[1/3,3]$ by the
bound on $|fv|/|gv|$. This proves membership for every cut.
Choose the first direction with this property in any fixed
ordering. The rule depends only on the two prescribed data
and the common test height.

## 5. The anchor near the end of a word

For an anchor near the end of a word with continuant at least
$e^{12B_0}$, assume all its digits are at most $A$ and the
cut at the start of the suffix below has logarithmic test
height at least $(a\log p)/2+60B_0$. Take the shortest terminal suffix
$V$ with $l(V)\ge e^{12B_0}$. Its continuant is at most
$(A+1)e^{12B_0}$ by reversal, so it costs $O(B_0)$ in log count.
Pull the output parent back by $P(V)^{-1}$ and use the initial
$12B_0$ crossing of this suffix to choose the canonical
direction just constructed. Transport it by $P(V)$ to the
output. This gives an anchor determined by the output parent
and the suffix. Its time relative to the output is between
$-12B_0$ and $-5B_0$ by the ordinary-prefix time shift. In
particular a prescribed short suffix suffices even if the
next word is unavailable or the past endpoint is rational.
The logarithmic count for the suffix follows by counting
numerators and denominators through $(A+1)e^{12B_0}$ with at
most two continued fractions per rational. Its one record
supplies the anchor for every admissible parent depth.

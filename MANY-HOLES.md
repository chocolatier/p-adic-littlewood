# Many missing classes at a finite real prefix

**Research draft.** This is a refinement of [SHORT-EQUATIONS](SHORT-EQUATIONS.md).
The estimates below use finite digit sets and finite probability spaces.
They have not been formalized in Lean.

For $w(Q)=\log\log(e^e Q)$ put
$$
 m_p(x,Q)=\min_{1\le b\le Q} b |b|_p\|bx\|.
$$
For a fixed prime $p$ and $0<c(Q)\le 1/2$, the proposed conclusion is
$$
 \boxed{\quad
 \limsup_{Q\to\infty}\frac{\log(1/c(Q))}{\log w(Q)}\le 1
 \ \Longrightarrow\
 \{x\in[0,1]:m_p(x,Q)\ge c(Q)\}
 \text{ has a cover by }Q^{o(1)}\text{ intervals of length }Q^{-2}.
 \quad}                                                        \tag{1}
$$
In particular this allows $c(Q)=c/w(Q)$, or even
$c(Q)=c/(w(Q)(\log w(Q))^B)$ for any fixed $B$ at large $Q$.
The small improvement in the exponent of the information cost below
depends on the positive entropy rate being excluded. By itself it
does not give a fixed power of $w$ larger than one in (1).

## 1. Setup

Use the notation and hypotheses of [SHORT-EQUATIONS §§1–2](SHORT-EQUATIONS.md),
with two changes. Enlarge the depth and the minimum real scale to
$$
 D=\lfloor\log_p(64/C)\rfloor+1,\qquad q=p^D,\qquad
 s_0=\max\{500(M+L+100)B_0,q^2\}.
$$
In particular $\log q\le B_0$ for the $K$ in
[the finite reduction](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction).
Throughout the proof $p$ is fixed. In the main estimate take $q$
sufficiently large, in terms of a fixed $0<\varepsilon\le1$. Put
$$
 \gamma=\min(10^{-4},\varepsilon/100),\qquad \tau=\gamma/2 .
$$
We need the improved estimate only when $d(tT)/(tT)\ge\varepsilon$.

Here are the relevant definitions. A cut has $0<\alpha,\rho<1$ with
$\alpha$ irrational and a primitive projective $p$-adic row $Y$.
Write
$$
 f=(\alpha,-1)/(1+\alpha\rho),\qquad g=(1,\rho),\qquad
 D_{\alpha,\rho}(z)=|fz|\,|gz|\le2H(z)^2
$$
for a column $z$ of maximum norm $H(z)$. Goodness through $U$ means
$$
 D_{\alpha,\rho}(z)|Yz|_p\ge C
 \quad(0<H(z)\le e^U,\ z\in\mathbb Z^2).
$$
The depth-$a$ projective row class is $Y[a]$. The first crossing
at height $s$ is the shortest prefix of the regular continued
fraction of $\alpha$ with continuant at least $e^s$. Write
$P(V)$ for the product of the digit matrices
$\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ and
$l(V)=P(V)_{11}$ for the continuant. The family $\mathcal U(s)$
uses cuts good through $4s$ and $d(s)$ is its log count, zero if
empty. We use
$$
 A=\lceil1/C\rceil,\qquad \sigma=C/2,\qquad
 B_0=\log(2p(A+1)K/\sigma),\qquad T=Ms,\qquad s\ge s_0.
$$
The digit cap $A$ and the bounds $e^s\le l(V)\le(A+1)e^s$ up
to the first crossing follow from
[SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant).

## 2. Counting prefixes with few missing directions

Fix an integer $t\ge100$, a depth $a\ge1$ with $a\log p\le6.21T$,
and **one** projective parent $Y[a]=y$. For each $V\in\mathcal U(s)$
consider all cuts good through $2tT$ with this parent and this first
crossing $V$. A hole is a depth-$(a+D)$ refinement of $y$ absent
from this collection. There are $q$ possible refinements. No
restriction on the other real endpoint $\rho$ is imposed.

**Claim.** Uniformly in $y,a,s,T,t$, the log number of words $V$
with fewer than $q^\gamma$ holes, when nonempty, is at most
$$
 (12\gamma+o(1))s\le \tfrac12\varepsilon s                 \tag{2}
$$
as $q\to\infty$. The $o(1)$ here may depend on $p,\varepsilon$.

### Common holes from one representative

Take a word with fewer than $q^\gamma$ holes. Its collection is
nonempty. Put $N=p^a$. Choose a canonical oriented short basis
$U$ of the lattice $\Lambda=\ker(y\bmod p^a)$ depending only on
$y$, and choose one cut of the collection. By
[EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction)
there is a unimodular $R_0$ of entries bounded by $K$ such that
$W=UR_0$ has determinant $\pm N$, both $W/\sqrt N$ and its
inverse have maximum entry at most $K$, and
$$
 fW=\pm\sqrt N\, f'/w_0,\qquad gW=\sqrt N\,w_0 g',
 \qquad w_0>1.
$$
Here $f',g'$ are the forms of the reduced transformed cut.
That cut is good through $2tT-\log(2K\sqrt N)$. In particular
it is good through $4s$. The number of possible $R_0$ has
logarithm $O(B_0)$.

Let $R=s-5B_0$ and write $P_j$ for the successive prefix products
of the transformed real endpoint through its first crossing at
$R$, including the empty and last prefix. For every
$$
 z\in\mathcal Z=\{e_1,e_2,e_1+e_2,e_1+2e_2,2e_1+e_2\},
 \qquad v=WP_jz,
$$
we have
$$
 H(v)\le 6K\sqrt N(A+1)e^R,\qquad
 D_{\alpha,\rho}(v)\le8N,\qquad |fv|\le2\sqrt N.             \tag{3}
$$
Indeed the continuants are at most $(A+1)e^R$, and the product
of the two real factors after the change of basis is $N$ times
the product at the transformed cut. Every digit shift changes
the first real form by a sign and a factor $1/(a_j+\rho_j)\le1$
in absolute value. At the new cut the first form on $z$ has
absolute value at most two because its two entries have opposite
signs and $z$ is nonnegative.

The inverse of the two-row matrix with rows $f,g$ has entries
bounded by one. Thus $H(v)\le|fv|+|gv|$, so (3) implies
$$
 H(v)|(\alpha,-1)v|\le 2(|fv|^2+D_{\alpha,\rho}(v))\le24N .
$$
Every other cut in the collection has
$|\widehat\alpha-\alpha|\le e^{-2s}$ by the common crossing
cylinder. Even for arbitrary $0<\widehat\rho<1$,
$$
 D_{\widehat\alpha,\widehat\rho}(v)
 \le 2H(v)|(\widehat\alpha,-1)v|
 \le 48N+2H(v)^2e^{-2s}\le49N.                               \tag{4}
$$
The last step uses $72K^2(A+1)^2e^{-10B_0}<1$.
All these tests fit under $e^{2tT}$ by (3). Thus whenever $v$
is primitive at $p$, its annihilating projective row at depth
$a+D$ lies over $y$ and gives a hole. In that class the test
product would be at most $49/q<C$. This explains why a single
finite real prefix is enough, even though the choice of
reduction and transformed words used only one representative.

### Three directions track each matrix

For primitive $v=Wx$ and $\widetilde v=W\widetilde x$ at $p$,
the two annihilating rows agree modulo $p^{a+D}$ precisely when
$$
 p^{a+D}\mid\det(v,\widetilde v)
 \quad\Longleftrightarrow\quad q\mid\det(x,\widetilde x).
$$
The last condition is equality of projective directions modulo
$q$. Consequently all directions $[P_j z]$ with $WP_jz$
primitive at $p$ belong to a single set $\mathcal S$ of size
less than $q^\gamma$ in $\mathbb P^1(\mathbb Z/q)$. Recording
such a set costs $O(q^\gamma\log q)$ in log count, as the line
has $(1+1/p)q$ elements.

The matrix $WP_j$ has rank one modulo $p$. Indeed its columns
generate $\Lambda$, which contains a primitive column at $p$.
If only $e_1$ of the two coordinate directions has nonzero
image modulo $p$, take the three inputs
$e_1,e_1+e_2,e_1+2e_2$. If only $e_2$ does, interchange the
coordinates. When both do, take $e_1,e_2$ and their sum if it
has nonzero image, otherwise take $e_1+2e_2$ as the third
input. In all cases the product of the three pairwise
determinants has absolute value one or two.

For each such input triple and its three images in $\mathcal S$,
there are $O(1)$ possibilities for $P_j\bmod q$ with determinant
$\pm1$. To see this, compare matrices of the same determinant
sign. Their quotient in the order acting on the inputs fixes
the three input directions. The three quadratic equations for
its off-diagonal entries and diagonal difference have determinant
equal, up to sign, to the product just bounded. Thus the quotient
is scalar modulo $q$ for odd $p$, and modulo $q/2$ for $p=2$.
Its determinant is one, giving at most four scalar possibilities
and at most $2^4$ additional lifts in the latter case. This is
the interpolation calculation in
[THREE-PADIC-SAMPLES §3](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images)
applied to columns.

It follows that **all** prefix products modulo $q$ lie in a set
of size $O(q^{3\gamma})$ determined by $\mathcal S$. Every
contiguous subword product is a quotient of two prefix products,
so its residue belongs to a set of size $O(q^{6\gamma})$.

### Tiling and passage back to the original slope

Split the transformed crossing word greedily into maximal
consecutive blocks with continuant strictly below $q$, starting
at the left. Every digit is at most $A<q$, so each block is
nonempty. The product of the continuants of two successive
blocks is at least $q/2$ by maximality and
$l(UV)\le2l(U)l(V)$. Supermultiplicativity applied to disjoint
successive pairs gives at most
$$
 1+\frac{2(R+\log(A+1))}{\log(q/2)}
$$
blocks. Every entry of a block matrix is in $[0,q)$, so the
residue gives it exactly. The first column determines the
finite regular continued fraction up to at most two choices.
Hence the log count of transformed crossing words under
consideration is at most
$$
 O(q^\gamma\log q+\log(2+s))+
 \left(1+\frac{2(R+\log(A+1))}{\log(q/2)}\right)
       (6\gamma\log q+O(1)).
$$

For fixed $y,R_0$ the transformed real cylinder of diameter
$e^{-2R}$ gives an original interval of diameter at most
$4K^2 e^{-2R}$ on the relevant cuts. Indeed the kernel column
$(1,\alpha')^{\mathsf T}$ is sent by $W/\sqrt N$ to a scalar
times $(1,\alpha)^{\mathsf T}$. The scalar has absolute value
at least $1/(2K)$ by the inverse bound. Taking the determinant
of two such columns proves the diameter assertion without a
choice of branch for a fractional linear map. The original
first-crossing cylinders have disjoint interiors and length
at least $e^{-2s}/(2(A+1)^2)$. Thus the interval meets at most
$\exp(O(B_0))$ such cylinders. Including the choices for $R_0$
and using $s\ge q^2$ proves (2).

## 3. Translation entropy when many zeros occur

Use a finite group $\mathbb Z/q^{L+1}\mathbb Z$ with $X'=uX+B$
for fixed unit $u$, with arbitrary joint law. Write
$$
 b=B\bmod q^L,\qquad e_*=I(X;B)+I(X';B).
$$
For each $0\le d<LD$ suppose that at least half the law of $X$
lies in classes modulo $p^d$ with at least $q^\gamma$ missing
refinements modulo $p^{d+D}$. Different $d$ may use different
halves. For $0<\zeta<1/10$, we claim
$$
 \begin{aligned}
 H(b)&\le(\beta+\zeta)H(X)+\zeta H(X')+A_*e_* ,\\
 \beta&=0.501,\qquad
 A_*=10^6(L+1)(1+\log(1/\zeta))\,q^{1-\tau}\log(2q)
 \end{aligned}                                                  \tag{5}
$$
for sufficiently large $q$.

Set $\mu=\mathcal L(uX)$, $\nu=\mathcal L(X')$ and
$s_*=2^{-16}q^{-1+\tau}$. A residue $b$ is good if some lift
has squared Hellinger distance
$\mathfrak h^2(\tau_B\mu,\nu)\le s_*$, where
$\mathfrak h^2(\mu,\nu)=\sum_x(\sqrt{\mu(x)}-\sqrt{\nu(x)})^2$.
The probability of a bad residue is at most $2e_*/s_*$ by
[SHRINKING §1](SHRINKING.md#1-entropy-cost-of-a-translation).

Take one qualifying lift per good residue. For any group of two
or more such lifts let $d<LD$ be the first digit of disagreement.
Split the group by its $m\ge2$ residues modulo $p^{d+D}$ and
keep one lift per child for this calculation. Subtract the first,
divide by $p^d$ and reduce modulo $q$. The resulting set
$\mathcal A$ consists of $m$ distinct residues including zero and
a unit $u_0$. For $Z$ of law $\mu$ put
$$
 f_r(x)^2=\Pr(Z\equiv r+p^d x\bmod p^{d+D}),\quad
 0\le r<p^d,\quad x\in\mathbb Z/q,\quad f_r\ge0.
$$
Use the unitary discrete Fourier transform on $\mathbb Z/q$.
Writing $e(y)=\exp(2\pi i y)$ put
$$
 \lambda_j=|e(ju_0/q)-1|^2+
       \frac1m\sum_{c\in\mathcal A}|e(jc/q)-1|^2,\qquad
 \mathcal E(f)=\sum_j\lambda_j|\widehat f(j)|^2.
$$
Projection of Hellinger distance and the
[low-frequency sumset calculation](EFFECTIVE-ENTROPY.md#sharper-rank-bound-by-addition-of-low-frequencies)
give
$$
 \sum_r\mathcal E(f_r)\le8s_*,
 \qquad
 \sum_{0<\lambda_j\le 1/4}\lambda_j^{-1}\le60 q^2/m^2 .
                                                               \tag{6}
$$
The second estimate uses the geometry of $\mathcal A$ alone.
The only zero eigenvalue occurs at $j=0$.

### Using all the missing classes

If $f$ vanishes on a set $\mathcal H$ of at least $q^\gamma$
points, average Fourier inversion over those points to get
$$
 \widehat f(0)=-\sum_{j\ne0}\omega_j\widehat f(j),\qquad
 \omega_j=\frac1{|\mathcal H|}\sum_{x\in\mathcal H}e(jx/q).
$$
Here $|\omega_j|\le1$ and $\sum_j|\omega_j|^2=q/|\mathcal H|$.
Consequently by Cauchy–Schwarz, (6), and Parseval,
$$
 \begin{aligned}
 |\widehat f(0)|^2
 &\le(60q^2/m^2+4q^{1-\gamma})\mathcal E(f),\\
 \|f\|_2^2
 &\le(120q^2/m^2+4q^{1-\gamma}+4)\mathcal E(f).
 \end{aligned}
$$
The norm uses counting measure. Unit multiplication by $u$
preserves the missing-class hypothesis. Summing over the fibers
to which it applies therefore gives
$$
 \frac12\le 8s_*(120q^2/m^2+4q^{1-\gamma}+4),
 \qquad m\le q^{(1+\tau)/2}.                                \tag{7}
$$
For the last bound use $\tau<\gamma$ and $s_*=2^{-16}q^{-1+\tau}$.
This is where the exponent $1-\tau$ becomes available.

### Entropy on every fiber

To compare the branching count to the entropy, keep the constant
Fourier coefficient separately. Fourier inversion and (6) give
$$
 \begin{aligned}
 \sum_r\|f_r\|_\infty^2
 &\le\frac2q+\frac{16s_*}{q}(60q^2/m^2+4q)\\
 &\le\frac2q+960s_*q/m^2+64s_*.
 \end{aligned}                                                  \tag{8}
$$
This estimate allows any number of zeros, including none, on the
remaining fibers. Also the shift $u_0$ traverses a cycle of length
$q$ on each fiber. The maximum of $f_r^2$ is bounded by its mean
plus half its variation on that cycle. The sum of half-variations
is at most $2\sqrt{s_*}$ by the Hellinger bound for the unit
shift, giving the second estimate
$$
 \sum_r\|f_r\|_\infty^2\le1/q+2\sqrt{s_*}.
$$
By Jensen's inequality the conditional entropy
$H_d=H(X[d+D]\mid X[d])$ is at least the negative logarithm of
the left side. For $x=\log m/\log q$, (7)–(8) give
$$
 H_d\ge \log q\cdot
 \max\left\{\frac{1-\tau}{2},\ \min(1-\tau,2x-\tau)\right\}
 -O(1),\qquad 0<x\le(1+\tau)/2 .
$$
The ratio of $x$ to the maximum in braces is at most
$(1+\tau)/(2(1-\tau))$. Indeed on the intervals separated by
$(1+\tau)/4$ and $1/2$ it is respectively increasing, decreasing,
and increasing. Thus for large $q$ we have $H_d\ge1$ and
$\log m\le0.501 H_d$.

Recurse on the children until every group is a singleton. Along
each path the charged intervals $[d,d+D)$ are disjoint and their
conditional entropies sum to at most $H(X)$. Assigning equal
weight to the children of each node gives each final leaf mass
at least $\exp(-\beta H(X))$. The number of good residues is
therefore at most $\exp(\beta H(X))$.
The [off-mode argument in SHRINKING](SHRINKING.md#the-remaining-translations)
now proves (5) verbatim with $2e_*/s_*=2^{17}q^{1-\tau}e_*$
as the upper bound on the probability of the bad residues. Its
only other inputs are the good-residue count, $H(X)\ge1$ when
at least two such residues exist, and the affine relation.

## 4. Averaging the exceptional contexts

Use the experiment of [SHORT-EQUATIONS §1](SHORT-EQUATIONS.md#1-scales-and-notation).
Thus $W_i$ are successive first crossings at $T$, obtained by
continuing one chosen witness per uniform word in $\mathcal U(tT)$,
and $Y_{i+1}=Y_iP(W_i)$ projectively. Use the depths $k,n,b_0,h$
there with the new $D$. In particular $h\log p<T$ for large $M$,
and $Y_i[h]$ has log support at most $r=20d(T)+O(E)$, where
$E=B_0+\log(2+T)$. Put
$$
 \mathcal F_i=(Y_0[h],W_0,\ldots,W_{i-1}),\qquad
 \mathcal D=M d(s)-d(tT)/t,\qquad
 \delta_i=d(s)-H(V_i\mid\mathcal F_i)
$$
where $V_i$ is the first crossing at $s$, a function of $W_i$.
By [splitting the crossings](THREE-REAL-SAMPLES.md#2-splitting-at-real-valued-heights)
we have
$$
 \sum_i\delta_i\le t\mathcal D+r,\qquad
 \varepsilon s\le d(s)\le (d(T)+\mathcal D)/M.                \tag{9}
$$
Indeed given $V_i$, the remaining $M-1$ successive smaller
crossings determine $W_i$. The first inequality follows by the
chain rule and the initial support bound. The second uses
$d(tT)/(tT)\ge\varepsilon$ and $d(tT)/t\le d(T)$.

For $1\le a\le h$ let $\mathcal B_{i,a}$ be the event that the
pair $(Y_i[a],V_i)$ has fewer than $q^\gamma$ holes as defined
in §2. The parent is determined by $\mathcal F_i$. Conditional
on any history the event is therefore specified by a set of at
most $\exp(\varepsilon s/2)$ possible $V_i$. Splitting off its
indicator and using (9) yields
$$
 \Pr(\mathcal B_{i,a})\le
        \frac{2(\delta_i+\log2)}{\varepsilon s}.              \tag{10}
$$
This bound is for each fixed depth. No union over all depths
of the word is needed.

### Replacement of the interval estimate

Retain the case $J_i=J(W_i)$ and conditional laws of
[SHORT-EQUATIONS §3](SHORT-EQUATIONS.md#3-conditional-estimates-on-intervals).
For each requested output interval, record $V_i$ and the matrix
modulo $q^{L+1}$ once. This costs at most $d(s)+O_L(B_0)$,
including for an interval that begins at positive depth.
The extra cost $d(s)$ fits (9). One can share this prefix
across the intervals, but even charging it five times is harmless.

For $v$ divisible by $D$ with $(L+1)D\le v<n+b_0$, use the context
$$
 \mathcal C_{i,v}=(J_i,V_i,P(W_i)\bmod q^{L+1},Y_i[v],Y_{i+1}[v]).
$$
The next $F_0=(L+1)D$ digits of the input and output, denoted by
$X,X'$, obey the affine relation of
[SHRINKING §4](SHRINKING.md#decoding-a-block) on that context.
Each depth-$d$ fiber of $X$ corresponds to fixing $Y_i[v+d]$.
If $\mathcal B_{i,v+d}$ fails there, then the fiber has at least
$q^\gamma$ missing refinements in this conditional law.
Indeed the recorded $V_i$ is common, and conditioning further can
only decrease the support.

Call a context exceptional if for some $0\le d<LD$ the
conditional mass of $\mathcal B_{i,v+d}$ exceeds $1/2$.
On all other contexts (5) applies. On the exceptional ones
charge $L\log q$ for the requested translation. By Markov's
inequality, a union bound, and (10), the probability of an
exceptional context at a fixed $v$ is at most
$$
 2\sum_{0\le d<LD}\Pr(\mathcal B_{i,v+d})
 \le\frac{4LD(\delta_i+\log2)}{\varepsilon s}.                \tag{11}
$$
This argument permits the case $J_i$ and the two parents to
select highly nonuniform conditional laws.

Over all offsets in the interval decoding, extend the exceptional
cost to every such $v$, even if its group is unused in one of the
cases. There are $O(T/\log q)$ possible starting depths. Summing
the charge in (11) over them and over $i$, then using (9), gives
at most
$$
 O_{M,L,\varepsilon}\bigl(D(t\mathcal D+r+t)\bigr).           \tag{12}
$$
There are only a bounded number of requested intervals. No
factor counting possible $J_i$ occurs in (12). It suffices to
apply the unconditional estimate to each of the three sampled
pairs, since each has the original joint law with $W_i$.

For completeness, in the remaining sums insert the nonnegative
terms of (5) on exceptional contexts as well. For the information
part extend the sum over the groups to all depths $v$ as before
and average over all cases. The record in $\mathcal C_{i,v}$ is
still a function of $(Y_i[v],W_i)$, as is the full affine
translation $B$. Hence the same cancellation gives
$$
 \begin{aligned}
 &I(X;B\mid\mathcal C_{i,v})+I(X';B\mid\mathcal C_{i,v})\\
 &\quad\le 2I(Y_i[v+F_0];W_i\mid Y_i[v])\\
 &\qquad +H(Y_{i+1}[v+F_0]\mid Y_{i+1}[v])
                  -H(Y_i[v+F_0]\mid Y_i[v]).
 \end{aligned}
$$
The last two terms telescope over $i$. Averaging over the $L$
offsets counts each digit at most $1+1/L$ times. Thus the sum
before multiplication by $A_*$ is at most
$(1+1/L)(2t\mathcal D+3r)$, with no cost in $A_*d(s)$.
For the input and output entropy terms of (5) drop all conditioning
except the case and the relevant parent. The real sampling
estimate [SHORT-EQUATIONS (7)](SHORT-EQUATIONS.md#real-samples-conditional-on-a-parent)
applies unchanged to the requested intervals enlarged at the
right by $F_0$. In particular the leading coefficient in its
output estimate (8) now uses $\lambda=(1+1/L)\beta$.

To spell out the bookkeeping, (9) costs an additional
$d(T)/M+\mathcal D/M$ per requested interval. In (12) we have
$D\ll A_*$ and $D\ll E$. Thus for any such interval $[a,b)$
depending on $J_i=j$, the analogue of (8) there is
$$
 \begin{aligned}
 &\sum_{i,j}p_{ij}
    H_{ij}(Y_{i+1}[b]\mid Y_i[h],Y_{i+1}[a])\\
 &\quad\le\sum_{i,j}p_{ij}
    \left((1+1/L)\beta\frac{3(b-a)\log p}{4T}
              +O(1/M+\zeta)\right)d(T)\\
 &\qquad\quad+O_{M,L,\varepsilon}\bigl(A_*(t\mathcal D+r)+tE\bigr).
 \end{aligned}                                                  \tag{13}
$$
Here $p_{ij}=\Pr(J_i=j)$ and $H_{ij}$ means entropy conditional
on that case. The first implicit constant is absolute. The
$tE$ term retains its original size outside the factor $A_*$.

## 5. Contraction at positive entropy rate

Use the deterministic recovery and sampling of
[SHORT-EQUATIONS §§2–4](SHORT-EQUATIONS.md). No change in the
rank argument is needed. For rank at most one and for rank at
least two the respective leading coefficients of $d(T)$ are now
bounded by
$$
 \frac34(0.501)(3\cdot0.88)=0.99198,\qquad
 \frac34(0.501)(0.88+1.44-4z)+0.12+z
     =0.99174-0.503z,
$$
where $z=m\log p/T\ge0$ in the second case. The errors
$O(1/L+1/M+\zeta)$ can be made small enough to leave a common
coefficient $c_0=0.995$ by taking $L,M$ sufficiently large and
$\zeta$ sufficiently small. With these fixed, (13) gives some
$K_*\asymp_\varepsilon q^{1-\tau}\log(2q)$ such that
$$
 \frac{d(tT)}{t}\le c_0d(T)+K_*(\mathcal D+r/t)
                         +O_\varepsilon(E)
 \qquad\left(\frac{d(tT)}{tT}\ge\varepsilon\right).           \tag{14}
$$
As throughout, constants may depend on the fixed prime.

Choose $t=\lceil 100 K_* /(1-c_0)\rceil$ and $f(s)=d(s)/s$.
Substitute $r=20d(T)+O(E)$, $d(T)\le Md(s)$, and rearrange to get
$$
 f(tMs)\le\omega f(s)+O_\varepsilon((B_0+\log(2+s))/s),
 \qquad
 \omega=1-\frac{1-c_0}{2(1+K_*)}
 \quad\text{if } f(tMs)\ge\varepsilon .
$$
If $f(u)\ge\varepsilon$ at a large scale $u$, the same is true
at each successive division by $tM$ down to $[s_0,tM s_0)$ by
the exact splitting inequality. Consequently the contraction
can be iterated throughout this descent. The last $f$ is
absolutely bounded by counting rational convergents. The error
terms sum as in [SHORT-EQUATIONS §4](SHORT-EQUATIONS.md#4-contraction-and-the-finite-cover)
since $\log(tM)\ll_\varepsilon\log(2q)$ and $s_0\ge q^2$.
We obtain for $u\ge s_0$
$$
 f(u)\le\max\{\varepsilon,\ O_\varepsilon(1)(u/s_0)^{-\kappa}\},
 \qquad
 \kappa=\frac{-\log\omega}{\log(tM)}
 \gg_\varepsilon \frac{q^{-1+\tau}}{\log^2(2q)}.              \tag{15}
$$

For (1) take $u=\sqrt{\log Q}$ and $C=c(Q)/2$. When $q\to\infty$
we have $q\le w(Q)^{1+o(1)}$, $\log s_0=O(\log(2q))$ and
$\log u\sim w(Q)/2$. Hence $\kappa\log(u/s_0)\to\infty$
for every fixed $\varepsilon>0$. For bounded $q$ the estimate
[SHORT-EQUATIONS (10)](SHORT-EQUATIONS.md#4-contraction-and-the-finite-cover)
already gives $f(u)=o(1)$. Applying these arguments along
subsequences and then letting $\varepsilon$ decrease to zero
gives $d(u)=o(u)$. The finite covering proof in
[SHRINKING §5](SHRINKING.md#5-from-finite-cuts-to-actual-denominators)
proves (1), including rational parameters by continuity.

For any fixed nondecreasing weight $W\ge1$ satisfying
$\limsup\log W(Q)/\log w(Q)\le1$, the dyadic argument therefore
gives $W(Q)m_p(x,Q)\to0$ outside a set of Hausdorff dimension zero.
Indeed a violation by at least $c>0$ in $[2^j,2^{j+1})$ forces
$m_p(x,2^j)\ge c/W(2^{j+1})$. The covers from (1) have summable
cost in every positive dimension. Also the set on which
$\liminf_b W(b)b|b|_p\|bx\|>0$ has packing dimension zero, by
countably many uniform lower bounds beginning at $b=1$ and the
upper box estimate (1). These statements hold simultaneously
for all primes for a fixed weight by a countable union. They
leave individual possible exceptions unresolved.

See [ANCHORS.md](ANCHORS.md) for a supplementary comparison of
missing classes at different scales.

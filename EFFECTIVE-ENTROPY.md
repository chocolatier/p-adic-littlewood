# Effective constants for the finite-cut entropy estimate

**Research draft.** This gives explicit constants for the exponent
in [QUANTITATIVE-DIMENSION.md](QUANTITATIVE-DIMENSION.md), using
the normalization in [C's entropy audit §§9–10](coordination/C/ENTROPY-AUDIT.md).
The calculation uses finite cuts and finite probability spaces.
It includes a comparison with [C's slope audit §§10–12](coordination/C/SLOPE-AUDIT.md)
below. The calculations have not been formalized.

**Main change.** Reveal a short real prefix of the current word
once in the entropy argument. In that context a single primitive
column supplies a missing class at about half the former depth.
This improves the dependence on $C$ in the exponent from fourth
to second power. Sections 4–6 use a further Fourier estimate for
nearby translations. It gives a dimension bound even for lower
bounds decreasing as $(\log\log q)^{-1/2+o(1)}$.

Let $p$ be prime and $0<C\le1/2$. At a reduced cut use
$\theta>1$ irrational and $-1<\beta<0$ with $\beta$ allowed to be
rational. Put
$$
 \alpha=1/\theta,\quad \rho=-\beta,\quad
 f=(\alpha,-1)/(1+\alpha\rho),\qquad g=(1,\rho).
$$
The rows have determinant one and entries bounded by one. The
normalized real product is
$$
 D(z)=|fz|\,|gz|
     =\frac{|s-t\theta|\,|s-t\beta|}{\theta-\beta}
     \le 2H(z)^2,\qquad z=(s,t)^{\mathsf T}.
$$
The last inequality follows from
$(1+\alpha)(1+\rho)\le2(1+\alpha\rho)$. Write $r$ for a primitive
projective row over $\mathbb Z_p$. A cut is good through $T$ if
$$
 D(z)|rz|_p\ge C
 \qquad(0<H(z)\le e^T,\ z\in\mathbb Z^2).                      \tag{1}
$$
Set
$$
 A=\lceil1/C\rceil,\quad \lambda=\log(A+1),\quad \sigma=C/2 .
$$
As in QUANTITATIVE-DIMENSION §2, let $\mathcal W_m$ be the first
$m$ digits of all cuts good through $2\lambda m$. Use
$d(m)=\log|\mathcal W_m|$ whenever the set is nonempty.
Then for the explicit $\kappa$ of §3,
$$
 \log(1+|\mathcal W_m|)=O_{p,C}(m^{1-\kappa}),\qquad
 \kappa\gg\frac{C^2}{p^2\log^3(p/C)}.                         \tag{2}
$$
All constants are effective. In particular the exponent need not
depend on any recurrence function, closure of a language or
continued-fraction reduction chosen by compactness.

As a reminder, testing $(1,0)$ gives $\theta-\beta\le C^{-1}$.
The shift by $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$,
$a=\lfloor\theta\rfloor$, changes $\alpha,\rho$ to
$1/\alpha-a,1/(a+\rho)$ respectively. The forms $fH(a),gH(a)$
are the new forms times $-1/(a+\rho),a+\rho$ respectively. Thus
(1) is retained with the same $C$ and logarithmic height reduced
by at most $\lambda$. This gives the digit cap $A$ and
$\mathcal W_{m+n}\subseteq\mathcal W_m\mathcal W_n$. If any length
is empty all larger lengths are empty, so the estimates below
can be applied whenever the longer word exists.

## 1. An explicit finite reduction

Let $N=p^h$ and let $\Lambda$ be the kernel of $r$ modulo $N$.
Its shortest nonzero column has height at most $\sqrt N$ by
pigeonholing, and at least $\sqrt{\sigma N}$ by (1) whenever
$e^T\ge\sqrt N$. There is an oriented basis $U$ of determinant
$N$ such that $B=U/\sqrt N$ has maximum entry at most
$B_0=2/\sqrt\sigma$. To see this take a shortest Euclidean
column, of length in $[\sqrt{\sigma N},\sqrt{2N}]$, and complete
to a basis. Reduce the parallel component of the other column
to at most half this length. Its perpendicular component is at
most $\sqrt{N/\sigma}$. The stated entry bound follows.

The following constants are polynomial in $1/C$.
$$
 F=2B_0,\qquad D_0=2F^2/C,\qquad V_0=4F^2D_0^3,\qquad K=2B_0 V_0 .
$$
Suppose $e^T\ge K\sqrt N$. The rows $\phi=fB,\ \psi=gB$
have determinant one and entries of size at most $F$. For
$H(z)\le V_0$ their product is at least $C$ on nonzero integral
columns. In fact $H(Uz)\le K\sqrt N$, and $|rUz|_p\le1/N$.
Use a signed coordinate permutation $D_1$ so that
$$
 \phi D_1=c(x,-1),\quad 0<x<1,\qquad
 \psi D_1(1,x)^{\mathsf T}=1/|c|>0 .
$$
The initial kernel is irrational, so this chart exists and $x$
is irrational. The last equality follows from the determinant
after choosing the common sign. Since $\psi D_1$ is bounded by
$F$ and $|c|\le F$, for $0<H(z)\le V_0$ we have
$$
 H(z)|(x,-1)z|\ge1/D_0 .
$$
Thus the convergent denominators of $x$ obey
$q_{i+1}\le D_0 q_i$ while $q_i\le V_0$.

Stop at the first $j$ with $q_j\ge4F^2$ and take
$V=D_1P_{j+2}(x)$ with $P_i$ the usual convergent matrix.
Then $q_{j+2}\le4F^2D_0^3=V_0$ by three applications of the
ratio bound. Both entries of $\psi V$ equal
$q_i/|c|+O(F)$ for $i=j+2,j+1$, with errors of absolute value
at most $F$ by the convergent identity. Their difference is at
least $q_j/F-2F\ge2F$, and the second entry is positive.
The two entries of $\phi V$ have opposite signs with first
absolute value strictly smaller. Hence
$$
 \psi V=w(1,\rho'),\qquad
 \phi V=\pm\frac{(\alpha',-1)}{w(1+\alpha'\rho')},
 \qquad w>1,\qquad 0<\alpha',\rho'<1.                        \tag{3}
$$
This is exactly a reduced cut, by the absolute determinant one
condition. Its first endpoint remains irrational.

Set $W=UV$ and $r'=N^{-1}rW$. This row is primitive since
$Ne_i\in\Lambda$ for an index with $r_i$ a unit. We have
$|\det W|=N$ and $W/\sqrt N$ and its inverse have entries at
most $K$. The new real product is $D(Wz)/N$ and
$|r'z|_p=N|rWz|_p$, so the transformed cut satisfies (1) through
$$
 T-\log(2K\sqrt N)
$$
at exactly the same lower bound. This gives a finite version of
the reduction in C's §10, including when the second endpoint
is rational. Only the first endpoint was used for the continued
fraction.

## 2. Explicit count at one depth

Suppose $b,h\ge1$ satisfy
$$
 2^{1-b}\le\frac{\sigma^2}{4096 K^8 N^4},\qquad
 T\ge 2\lambda b+\log(16K^4 N^2).                            \tag{4}
$$
Then among all cuts good through $T$ the number of depth-$h$
projective row residues is at most
$$
 400 K^4(h+1)|\mathcal W_b|^2 .                              \tag{5}
$$
To prove this, choose one representative per row residue.
Use §1 and group by determinant sign of $W$ and by the first
$b$ digits of both the original and transformed real endpoint.
These two blocks belong to $\mathcal W_b$ by (4). In a group
put $\epsilon=2^{1-b}$. The original real slopes differ by at
most $\epsilon$ and likewise for the new ones by the Fibonacci
bound for regular cylinders.

Use $M_i=W_i/\sqrt N$, $L_i=(\alpha_i,-1)$ and analogously
$L_i'$ for transformed slopes. In maximum entry norm
$$
 L_i M_i=t_i L_i',\qquad (2K)^{-1}\le |t_i|\le2K .
$$
Set $L=L_0$, $A_i=M_i M_0^{-1}$ and $s_i=t_i/t_0$. These
matrices have determinant one and $Q_i=NA_i$ is integral.
We get
$$
 \|A_i\|_{\max},\ \|A_i^{-1}\|_{\max}\le2K^2,\qquad
 |s_i|\le4K^2,\qquad \|LA_i-s_iL\|_\infty\le8K^2\epsilon .
$$
Indeed replace $L_i$ by $L$ and $L_i'$ by $L_0'$ at total
cost at most $4K\epsilon$ before multiplication by $M_0^{-1}$.

The integer columns of $Q_iQ_j-Q_jQ_i$ have height at most
$16K^4 N^2$ and real evaluation by $L$ at most
$128K^4 N^2\epsilon$. Their products are below $\sigma$ by (4).
On the other hand $H(z)|Lz|\ge\sigma$ through these heights by
(1), since $D(z)\le2H(z)|Lz|$. Hence the matrices commute.
If $\operatorname{tr} A_i=2s$, $s=\pm1$, apply $L$ to
$(A_i-sI)^2=0$. This gives $|s_i-s|^2\le80K^4\epsilon$.
The columns of $Q_i-sNI$ have height at most $3K^2 N$ and real
evaluation at most $17K^2 N\sqrt\epsilon$. Their products too
are below $\sigma$ by (4), so $A_i=sI$.

Unless all matrices are scalar they are now diagonal on two
common complex lines, with at most two possibilities per trace.
Each trace is rational with denominator dividing $N$. Those
integral at $p$ are bounded integers of absolute value at most
$4K^2$. For each fixed nonintegral norm $p^e$, $1\le e\le h$,
fix a reference $B$ with this trace norm. With $a,b_0$ the
traces of $A_i,B$ the two traces $X,Y$ of $A_iB^{-1},A_iB$
satisfy
$$
 X+Y=ab_0,\qquad XY=a^2+b_0^2-4.
$$
Thus at least one of $X,Y$ is integral at $p$, and therefore
an ordinary integer. Both have absolute value at most $16K^4$.
The product with integral trace determines $A_i$ given the
choice of product. This gives at most $4(32K^4+1)$ possibilities
per $e$, and at most $2(8K^2+1)$ in the integral class.
The scalar case costs at most two. Finally $A_i$ determines
$W_i$ and hence its lattice, which determines the row residue.
Multiplying by the two signs and the two word counts proves (5).

## 3. A uniform entropy contraction

### A shorter missing-class depth using a real prefix

Suppose a collection of cuts (1) has a common depth-$k$ row
residue, $k\ge1$, and all its real $\alpha$ lie in an interval
of length $C^2/36$. Write $N=p^k$. Assume the tests reach height
$3\sqrt N/C$. Then this collection misses some descendant at
relative depth
$$
 D=\lfloor\log_p(2/C)\rfloor+1 .                             \tag{6a}
$$
Indeed let $v$ be a shortest nonzero column of the common lattice,
$s=H(v)\le\sqrt N$. If $v$ is primitive at $p$ then $D(v)\le2N$
for every real pair of parameters, so the projective annihilator
of $v$ itself gives the required missing class. In this paragraph
$D(z)$ denotes the real product and $D$ without an argument an
integer depth.

If $p$ divides both coordinates of $v$, complete it to an oriented
lattice basis $[u,v]$. Now $u$ must be primitive at $p$, as the
kernel of one primitive row contains a column primitive at $p$.
Fix one representative real slope $\alpha$ from the collection
and put $L=(\alpha,-1)$. At this representative (1) applied to $v$
gives $2s|Lv|\ge CN$. Choose the integer $n_0$ nearest $-Lu/Lv$.
The column $z=u+n_0v$ is primitive at $p$, belongs to the common
lattice, and satisfies
$$
 H(z)\le N/|Lv|+s/2\le3\sqrt N/C.
$$
The first inequality follows since $u-(Lu/Lv)v$ lies in the
kernel of the max-norm-one row $L$ and has determinant $N$
with $v$.

Keep this $\alpha$ but allow **arbitrary** $0\le\rho\le1$. For
each pair of forms $f,g$ we have $|fz|\le|fv|/2$ and
$|(fz)(gv)-(fv)(gz)|=N$. Therefore
$$
 D_{\alpha,\rho}(z)\le N/2+D_{\alpha,\rho}(v)/4\le N.
$$
With $\rho$ fixed, both entries of $f$ vary by at most
$|\alpha'-\alpha|$ since its derivative is
$(1,\rho)/(1+\alpha\rho)^2$. Thus throughout the collection
$$
 D_{\alpha',\rho'}(z)\le N+4|\alpha'-\alpha|H(z)^2\le2N .
$$
The annihilator of $z$ is in the parent because $z$ is primitive
at $p$. In its depth-$(k+D)$ class the tested product would be
at most $2p^{-D}<C$, proving the assertion.

This proof uses the full real cut inequality. For rows subject
only to $H(z)^2|rz|_p\ge\sigma$ the previous missing-class depth
$2\lfloor\log_p(1/\sigma)\rfloor+1$ is still sufficient. One
cannot simply select a convenient real slope separately at each
row and then omit its information from the conditioning data.

### Choice of scales and entropy accounting

Here is a choice of constants. Natural logarithms are used except
for explicit bases. Put
$$
\begin{aligned}
 D&=\lfloor\log_p(1/\sigma)\rfloor+1,\qquad
 b_0=\lceil 1+\log_2(36/C^2)\rceil,\qquad M=(A+1)^m,\\
 n&=\min\{l>D:p^l>1024M^8/\sigma^2\},\qquad h=n+D,\\
 U_*&=\log1024+8\lambda+4\log(1/\sigma)+3\log p,\\
 J&=\left\lceil1+
  \frac{\log4096+8\log K+2\log(1/\sigma)+4U_*}{\log2}
  \right\rceil .
\end{aligned}
$$
Then $h\log p\le U_*m$. Take $b=Jm$ and let
$$
 t_0=\left\lceil 2J+\frac{\log16+4\log K+2U_*}{\lambda}\right\rceil .
$$
For a word in $\mathcal W_{tm}$ with $t\ge t_0$, follow a
witnessing cut in $t$ blocks of length $m$. Every boundary cut
is good through $\lambda tm$, as each shift costs at most $\lambda$.
These heights suffice for (4). By (5) and subadditivity the log
number of possible boundary residues at depth $h$, over all
positions together, is at most
$$
 r_m=2Jd(m)+E_0+\log m,\qquad
 E_0=\log(400 K^4(1+U_*/\log p)).                             \tag{6b}
$$
In particular $J$ and $E_0$ are independent of $t$. These heights
also suffice for $H(z)^2|rz|_p\ge\sigma$ up to
$\max(16 M^4,3p^{h/2}/C)$, since $J$ is larger than two and
$p^h\le \exp(U_*m)$.

Use the single-increment estimate
[DIRECTION-SEARCH.md (23)](DIRECTION-SEARCH.md#12-a-quantitative-finite-block-entropy-lemma)
and sum over the consecutive blocks directly, as in
[C's entropy audit §13](coordination/C/ENTROPY-AUDIT.md#13-fixed-ratio-contraction).
For $0<\eta<1$ put
$$
 A_\eta=1+4p^{2D}\{1+\log(p-1)+2\log2+\log(1/\eta)\}.
$$
There is no need to average the block position into a further
random variable. The resulting inequality is
$$
\begin{aligned}
 d(tm)\ \le\ &r_m+t C_m+2D\eta t\,r_m\\
 &+A_\eta\{2D(t d(m)-d(tm))+3D r_m\}.                        \tag{7}
\end{aligned}
$$
For completeness the following are the costs in this estimate.

* For $m\ge b_0$ choose a uniform long word and fix one path for
  each. Its initial
  depth-$h$ residue costs at most $r_m$. For each block record the
  first $b_0$ digits of the word, the matrix modulo $p^D$,
  the output row modulo $p^D$, and the index
  in the fiber with its two specified projective residues at
  depth $n$. The collision proof in [SECTOR-REVIEW.md §8](SECTOR-REVIEW.md)
  shows that it suffices to take
  $$
   C_m=b_0\log A+4D\log p+\log((p+1)p^{D-1})
        +\log\left(12+
        \frac{4\log(4 M^2)}{\log((3+\sqrt5)/2)}\right).
  $$
  The last quantity inside the logarithm bounds the number of
  choices in the fiber. Decode blocks in order. After the current
  word has been recovered one knows the next depth-$h$ row from
  the initial one by matrix multiplication.
* For the next output digits at depths $D\le k<n$ use the affine
  coordinate identity of [ENTROPY.md (2)](ENTROPY.md).
  Enlarge its conditioning data by the first $b_0$ digits of
  the current word. All data are available as soon as the preceding
  output digits have been decoded. The slopes at this context
  are confined to an interval of length
  $2^{1-b_0}\le C^2/36$ by the regular cylinder estimate.
  Thus (6a) gives the common missing child at these depths.
  The entropy of the next translation digit is at most $\eta$
  times the sum of the two child entropies plus $A_\eta$ times
  the sum of the two mutual informations. This is precisely
  DIRECTION-SEARCH (23) applied at each context. The child
  entropies sum to at most $2Dt\,r_m$ by including each one-digit
  entropy increment at most $D$ times.
* Write $Y,Z$ for the input and output of one block $W$. The
  mutual informations at depth $k$ sum to at most
  $$
   2I(Y_{k+D};W\mid Y_k)
      +H(Z_{k+D}\mid Z_k)-H(Y_{k+D}\mid Y_k)
  $$
  as checked in SECTOR-REVIEW §8. The enlarged context is still
  a function of $(Y_k,W)$ and contains $Y_k,Z_k$. Therefore the
  two conditional entropy subtractions after revealing $W$ are
  unchanged. The entropy differences cancel
  between consecutive blocks, leaving a total at most $D r_m$
  from the terminal row. At each block the depth increments
  of information sum to at most $D I(Y_h;W)$. The sum of those
  latter mutual informations over blocks is at most
  $td(m)-d(tm)+r_m$ since the initial row and previous blocks
  determine the current entrance. This proves (7).

Now take
$$
\begin{aligned}
 \eta&=1/(16DJ),\\
 t&=\max(t_0,\lceil8J(1+3D A_\eta)\rceil),\\
 \omega&=1-\frac1{2(1+2D A_\eta)},\qquad
 \boxed{\displaystyle\kappa=-\frac{\log\omega}{\log t}} .
\end{aligned}                                                    \tag{8}
$$
Indeed $2D\eta+(1+3DA_\eta)/t\le1/(4J)$, so (6b) and (7) give
$$
 d(tm)\le t\omega d(m)+t(E_0+C_1+2\log m).                    \tag{9}
$$
Here $C_m\le C_1+\log m$ follows directly from its formula.
If $m<b_0$, (9) follows immediately from
$d(tm)\le tm\log A\le t C_1$. No hole claim is needed then.
With $v=t\omega>1$, iteration at powers of $t$ gives
$$
 d(t^j)\le v^j
 \left(\log A+\frac{t(E_0+C_1)}{v-1}
       +\frac{2t\log t}{(v-1)^2}\right).
$$
The same bound with $v^j$ replaced by
$(1/\omega+(t-1)/(v-1))m^{1-\kappa}$ holds for every $d(m)$.
Indeed split according to the base-$t$ expansion of $m$. The
leading term $b t^j$ contributes at most
$b v^j\le b^\kappa m^{1-\kappa}\le m^{1-\kappa}/\omega$.
Smaller terms cost at most $(t-1)v^j/(v-1)$ by the geometric
sum. Each needed shorter length exists if $\mathcal W_m$ is
nonempty.

### Dependence on the prime and the lower bound

Write $L_*=\log(p/C)$. The displayed constants show
$$
 D\ll L_*/\log p,\quad p^D\le p/\sigma,\quad
 J,E_0,t_0\ll L_*,\quad C_1\ll L_*^2,\qquad
 A_\eta\ll p^{2D}(\log p+\log L_*),\qquad \log t\ll L_* .
$$
Since $-\log\omega\ge1-\omega$, this proves the slightly stronger
form of (2)
$$
 \kappa\gg
 \frac{C^2}{p^2 L_*^2 (1+\log L_*/\log p)} .                 \tag{10}
$$
The implicit constant in (2) for the count itself is
$O(L_*^2)$ by (8)–(9). The explicit formulas allow
using the actual integer $D$ instead of the worst-case estimate.

## 4. An estimate for groups of nearby translations

The following independent lemma allows revealing $D$ new digits at
a time. Write $q=p^D$ and $G=\mathbb Z/q^2\mathbb Z$. For a
probability law $\mu$ on $G$ require the following missing-class
condition. For every $0\le d<D$ and every residue modulo $p^d$
some refinement modulo $p^{d+D}$ has zero mass. This holds in a
child of length $2D$ if (6a) applies at all parent depths between
the current depth and $D-1$ levels further. The same hypothesis
holds after any unit multiplication or translation. No regularity
or independence of the laws is assumed.

Write $\tau_b\mu$ for translate by $b$ and use the squared
Hellinger distance with the convention
$$
 \mathfrak h^2(\mu,\nu)=\sum_x(\sqrt{\mu(x)}-\sqrt{\nu(x)})^2 .
$$
Its square root is a metric. Both this distance and total variation
decrease under projection by Cauchy–Schwarz, and
$$
 d_{\rm TV}(\mu,\nu)\le \mathfrak h(\mu,\nu),\qquad
 \mathfrak h^2(\mu,\nu)\le \mathrm{KL}(\mu\Vert\nu).
$$
For the latter use $-2\log y\ge2(1-y)$ at
$y=\sqrt{\nu(x)/\mu(x)}$ and sum with weights $\mu(x)$.

**Lemma.** For an arbitrary second law $\nu$ on $G$ and $s\ge0$
let
$$
 \mathcal A_s=\{b\bmod q:\ b\in G,\ 
             \mathfrak h^2(\tau_b\mu,\nu)\le s\},\qquad
 m=|\mathcal A_s|.
$$
If $m\ge2$ then
$$
 \boxed{\displaystyle m\le528 q^2s,\qquad
 H(\mu)\ge-\log(2\sqrt{s}).}                                \tag{11}
$$
In particular $s=0$ gives at most one residue. In the second
inequality one can use just the entropy of a suitable $D$-digit
refinement conditional on its parent.

### Proof of the rank estimate

Choose one lift per residue satisfying the distance bound.
Any two translates so obtained have squared distance at most
$4s$. Let $d$ be the least valuation of a pairwise difference,
so $0\le d<D$. Subtract a fixed one of the lifts, divide by
$p^d$ and reduce modulo $q$. These shifts form a set $A$ of
**$m$ distinct residues** in $\mathbb Z/q\mathbb Z$, since the
original residues were distinct modulo $q$. They include zero
and at least one unit $u$ by the definition of $d$.

Project $\mu$ to depth $d+D$. For $0\le r<p^d$ put
$$
 f_r(x)^2=\Pr_\mu\{Z\equiv r+p^d x\bmod p^{d+D}\},
 \qquad x\in\mathbb Z/q\mathbb Z,\qquad f_r(x)\ge0 .
$$
Each $f_r$ has a zero and $\sum_r\|f_r\|_2^2=1$. Here $\ell^2$
uses counting measure. For $f$ on this cyclic group write
$$
 \mathcal E(f)=
 \sum_x|f(x+u)-f(x)|^2+
 \frac1m\sum_{c\in A}\sum_x|f(x+c)-f(x)|^2 .
$$
Projection of each difference of translates gives
$\sum_r\mathcal E(f_r)\le8s$.

We show that every $f$ with a zero satisfies
$$
 \|f\|_2^2\le\frac{66q^2}{m}\mathcal E(f).                    \tag{12}
$$
Use the unitary discrete Fourier transform on $\mathbb Z/q$,
with characters $e(y)=\exp(2\pi i y)$. Its orthogonality follows
by summing a finite geometric series. At $k\ne0$ the multiplier
of the energy is
$$
 \lambda_k=|e(ku/q)-1|^2+
        \frac1m\sum_{c\in A}|e(kc/q)-1|^2 .
$$
Put $g=\gcd(k,q)$. Because $|e(y)-1|\ge4\|y\|$, the first
term is at least $16\|ku/q\|^2$. If $g>m/2$ this already
exceeds $m^2/(16q^2)$, since $ku$ is a nonzero multiple of $g$
modulo $q$. If $g\le m/2$, at most $m/4+g\le3m/4$ elements of
$A$ have $\|kc/q\|<m/(8q)$. Indeed the image residues are
multiples of $g$, each of multiplicity at most $g$. The other
quarter give the same lower bound $m^2/(16q^2)$ from the average.
Consequently
$$
 \sum_{k\ne0}\frac1{\lambda_k}
 \le 2q^2\left(\frac{16}{m}+
                 \frac1{16}\sum_{j>m}\frac1{j^2}\right)
 \le\frac{33q^2}{m}.
$$
Here multiplication by $u$ permutes the nonzero frequencies.
Translate a zero of $f$ to zero. The Fourier coefficients then
sum to zero. By Cauchy–Schwarz,
$$
 |\widehat f(0)|^2
 \le \left(\sum_{k\ne0}\lambda_k^{-1}\right)
      \sum_{k\ne0}\lambda_k|\widehat f(k)|^2 .
$$
The sum of squares at the other frequencies is bounded by the
same right side. Orthogonality proves (12). Summing (12) over
$r$ gives $1\le66(q^2/m)8s$, the first assertion of (11).

For the entropy assertion, translation by the chosen unit traces
one cycle in each $r$-fiber. Half the variation of $f_r^2$ around
that cycle is at least $\max_x f_r(x)^2$, because the minimum
is zero. The sum of these half-variations over $r$ is at most
$2\sqrt s$ by the Hellinger bound for that translate.
The conditional entropy of the refinement given $r$ is at least
the negative logarithm of its largest conditional mass. Averaging
and using Jensen gives a lower bound
$-\log\sum_r\max_x f_r(x)^2\ge-\log(2\sqrt s)$. This proves (11).

### Sharper rank bound by addition of low frequencies

In the range of small squared distances, the same setting gives
the stronger estimate
$$
 \boxed{\displaystyle m\le44 q\sqrt s\qquad
     (m\ge2,\quad 0<s\le1/(128q)).}                           \tag{12a}
$$
Keep $A,u,\lambda_k$ from the proof of (11), including
$\lambda_0=0$. Put
$S_x=\{k:\sqrt{\lambda_k}\le x\}$. The square root is subadditive
under addition of frequencies by the triangle inequality in
the weighted Euclidean space of the characters. In fact each
character satisfies
$e(y+z)-1=e(y)(e(z)-1)+(e(y)-1)$, with the multiplying factor
of modulus one.

For $0<x\le1/2$ take $l=\lfloor1/(2x)\rfloor$. The $l$-fold
sumset of $S_x$ is in $S_{1/2}$. Under multiplication by the
unit $u$, the centered representatives of $S_x$ lie in
$[-qx/4,qx/4]$, so the $l$-fold sums lie in $[-q/8,q/8]$.
There is no wraparound. The ordinary integer sumset bound
$|A_1+A_2|\ge |A_1|+|A_2|-1$ follows by adding the least
element of the second set to the first set and then adding
the greatest element of the first set to the remaining second
elements. We conclude
$$
 1+l(|S_x|-1)\le |S_{1/2}| .
$$
On $S_{1/2}$ the real part of
$m^{-1}\sum_{c\in A}e(kc/q)$ is at least $7/8$. Orthogonality
gives a sum of squared moduli $q/m$ over all frequencies, so
$|S_{1/2}|\le(64/49)q/m$. Since $l\ge1/(4x)$ we obtain
$$
 |S_x|-1\le6 x q/m .
$$
Order the positive $\sqrt{\lambda_k}$ increasingly. The $j$-th
one, when at most $1/2$, is at least $jm/(6q)$. Therefore
$$
 \sum_{k\ne0}\lambda_k^{-1}\le60q^2/m^2+4q
$$
using $\sum_{j\ge1}j^{-2}<5/3$, which follows by summing the
first six terms and bounding the remainder by $1/6$.
Repeating the Fourier argument of (12) gives
$1\le16s(60q^2/m^2+4q)$. The last term is at most $1/2$
under the hypothesis, whence $m^2\le1920q^2s$. This proves (12a).

**Sharpness for abstract laws.** On $\mathbb Z/q^2$ put
$f(j)=\sqrt{2/q}\sin(\pi j/q)$ for $0\le j\le q$ and zero
elsewhere, and let $\mu=\nu=f^2$. The sum of the squared sines
is $q/2$ by elementary character orthogonality. In the depth-zero
parent the residue zero modulo $q$ is missing. In each depth-$d$
parent with $1\le d<D$ fewer than $q$ refinements of relative
depth $D$ can be occupied, since the entire support has size
$q-1$. Thus the missing-class condition holds. Directly
$$
 \mathfrak h^2(\tau_1\mu,\mu)
 =\|\tau_1 f-f\|_2^2\le 2\pi^2/q^2
$$
by the Lipschitz bound for sine. The triangle inequality gives
the bound $2\pi^2 j^2/q^2$ at shift $j\ge1$. Taking
$0\le j\le q\sqrt{s}/(\sqrt2\pi)$ shows that the order
$q\sqrt s$ in (12a) cannot be reduced in general. This example
is a statement about probability laws, with no assertion of
realizability as continued-fraction paths.

### A coding consequence

Let $X'=aX+B$ in $G$ with $a$ a fixed unit and the law of $X$
satisfying the missing-class condition. Take
$\mu=\mathcal L(aX),\nu=\mathcal L(X')$ and put
$e_*=I(X;B)+I(X';B)$. Then
$$
 \mathbb E_B\mathfrak h^2(\tau_B\mu,\nu)\le2e_*.
$$
Indeed insert the law of $X'$ conditional on $B$, use the
triangle inequality, square, and bound the two squared distances
by the two relative entropies. Order the $q$ possible residues
by the smallest squared distance over their lifts, breaking ties
arbitrarily and numbering from zero. If $J$ is the rank of
$B\bmod q$, (11) implies $\mathbb E J\le1056q^2 e_*$. The
geometric law maximizes entropy on nonnegative integers of a
given finite mean, by nonnegativity of relative entropy. Thus
$$
 \boxed{\displaystyle
 H(B\bmod q)\le1+\log(1+1056q^2 e_*).}                       \tag{13}
$$
The same assertion holds conditional on extra data by applying
it in each context and using concavity of the logarithm. It also
holds after averaging over any list of contexts and positions.
For example average translation entropy at least $\xi\log q$
forces average information at least
$(q^\xi/\mathrm e-1)/(1056q^2)$. This is a gain over paying
$q^2$ uniformly for all amounts of translation entropy.

All estimates here require missing children only for the input
variable. When used with the projective affine action the starting
depth must be at least $2D$ and the matrix is revealed modulo
$p^{2D}$. The next $D$ output digits are then determined by the
input digits, the coarse context, and $B\bmod p^D$. Summing over
depths separated by $D$ charges each information increment at
most twice.

## 5. Uniform entropy at a prescribed logarithmic height

Here we use (13) directly, without requiring a power saving in
the count at every fixed parameter. This gives a useful estimate
as the original lower bound decreases. The choice of heights is
also suitable for a stronger information inequality in place of
(13).

Continue to write $q=p^D$, $D=\lfloor\log_p(2/C)\rfloor+1$.
This $q$ is a group order, distinct from the continued-fraction
denominators $q_j$. For a positive digit word $W$ let $Q(W)$
be its final convergent denominator, the top left entry of
$P(W)$. It satisfies
$$
 Q(U)Q(V)\le Q(UV)\le2Q(U)Q(V).
$$
For $L\ge L_0=\log(1024 K^4/\sigma)+\log p+\lambda$ let
$\mathcal U(L)$ consist of all prefixes ending at the **first**
$Q(W)\ge e^L$ among cuts good through $4L$. Put
$F(L)=\log|\mathcal U(L)|$ when nonempty. There are absolute
constants such that
$$
 \boxed{\displaystyle
 \frac{F(L)}L\ll
 \frac{1+\log\big(1+q^2(\log q)^2/\log L\big)}{\log q}
 \quad\text{if}\quad L\ge(q^4\max(L_0,q))^2 .}                \tag{14}
$$
Here $L_0\ll\log q$ since $q>2/C$, $q\ge p$ and $K$ is
polynomial in $1/C$. For fixed $q$ one may instead use §3 or
the fixed-$q$ variant below.

### Exact splitting and the residue count

At each prefix before crossing, shifting the entire prefix costs
at most $\log(2Q(W))$ in logarithmic height by the operator norm.
The next digit is therefore bounded by $A$. The crossing
denominator is at most $(A+1)e^L$, and the shift through a full
crossing costs at most $L+\lambda+\log2\le2L$. Counting the
possible reduced fractions, each with at most two finite regular
expansions, gives $F(L)\le 2L+2\lambda+\log2\le5L$.

For an integer $t\ge1$ take one cut realizing each word of
$\mathcal U(tL)$ and follow it for exactly $t$ consecutive
crossings of the smaller threshold, resetting denominators at
each block. There is enough height. The last entrance has at
least $4tL-2(t-1)L\ge4L$, and every boundary has at least $2tL$.
The concatenated denominator is at least $e^{tL}$, so the original
prefix is recovered by stopping at the first crossing of $e^{tL}$.
In particular
$$
 F(tL)\le t F(L).
$$
Continuing after the original stopping time is important. It
avoids a remainder of order $L$ per long word.

Take
$$
 n=D\left\lceil\frac{24L}{\log q}\right\rceil,\qquad
 h=n+D,\qquad N=p^h .
$$
We have $24L\le n\log p\le25L$ and $h\log p\le26L$.
For $t\ge160$, the number of possible boundary residues at
depth $h$ over the entire collection has logarithm at most
$$
 r=128 F(L)+\log(400K^4(h+1))\ll L .                         \tag{15}
$$
Indeed use §2 with the real intervals now determined by the
two first-crossing words at height $64L$. Their diameters are
at most $e^{-128L}\le \sigma^2/(4096 K^8 N^4)$. The available
height $2tL$ is at least $4(64L)+\log(16K^4 N^2)$, sufficient
to guarantee both words in $\mathcal U(64L)$. The proof of (5)
therefore applies with this word count. Now use
$F(64L)\le64F(L)$. This gives an absolute coefficient of $F(L)$
independent of $p,C$.

### Translation entropy and the information budget

Sample one long word uniformly, taking the path fixed above.
Write $Y,Z$ for the starting and ending row of a block $W$.
The entropy of the $t$ blocks together is exactly $F(tL)$ by
recoverability. As in §3, reveal the entrance row modulo $p^h$
once at the beginning, and for each block reveal the following
data.

* Record $P(W)\bmod p^{2D}$ and the output row at depth $2D$.
* Quantize the rational convergent of $W$ into bins of length
  $C^2/108$. Its distance from the real slope is at most
  $e^{-2L}\le C^2/108$. Thus the slopes in a common bin differ
  by at most $C^2/36$, as required by (6a). The bin is a function
  of the word, of cost $O(\log q)$.
* Record an index in the fiber with the two given depth-$n$
  residues. The logarithmic cost is $O(1+\log L)$ by the
  collision argument of [SECTOR-REVIEW.md §8](SECTOR-REVIEW.md)
  with $M=e^{2L}$, partitioning by the parity of the length.
  Indeed $p^n>1024M^8/\sigma^2$, and the required heights
  are available. The matrices are still distinct for different
  words of varying lengths. Cancel common first digits by acting
  on a positive irrational ratio larger than one. A leftover
  nonempty positive word cannot give the identity.

For $k=2D,3D,\dots,n-D$ condition on $Y_k,Z_k$, the matrix
reduction and the bin. The length-$2D$ child map has the affine
form of [ENTROPY.md (2)](ENTROPY.md), with fixed unit multiplier
and translation known given $(Y_k,W)$. For every intermediate
parent depth $k+d$ with $0\le d<D$, (6a) applies to the same
real bin. Its tests require height at most $3p^{h/2}/C$,
available here. Every populated coset thus has the missing class
needed for (11). This justifies using (13) in this context.

There are $s=n/D-2$ such increments in each block with
$$
 \frac{22L}{\log q}\le s\le\frac{24L}{\log q}.
$$
Let $\bar e$ be the average, over blocks and increments, of the
two conditional mutual informations in (13). The argument of
(7) now counts each increment at most twice, so
$$
 ts\,\bar e\le 4(tF(L)-F(tL))+6r .
$$
Indeed the two endpoint entropy differences telescope over
blocks and cost at most $2r$. The input information increments
sum to at most twice the block information and have coefficient
two. The boundary cost in the latter sum is at most $4r$.
Decoding the next $D$ digits from the translation modulo $q$
and then using (13) with Jensen gives
$$
 F(tL)\le r+O\big(t(\log q+\log L)\big)
       +ts\{1+\log(1+1056 q^2\bar e)\}.                       \tag{16}
$$
The constants in these inequalities are absolute.

### Choice of an intermediate scale

Take $t=q^4$ and write $f(L)=F(L)/L$. Starting at the height
$L$ in (14), divide successively by $t$ while the resulting
smaller height is at least $\max(q,L_0)$. There are at least
$\log L/(8\log q)$ such steps under the stated lower bound
on $L$. All shorter families exist, and the values $f$ are
nondecreasing during descent and bounded by five. At some step
with smaller height $l$ we have
$$
 0\le f(l)-f(tl)\le40\log q/\log L,\qquad f(L)\le f(tl).
$$
At this step (15) gives $r\ll l$, so
$\bar e\ll(\log q)^2/\log L+(\log q)/q^4$. The first two costs
in (16), divided by $tl$, are $O(1/q^4+(\log q)/q)$ because
$l\ge q>4$. This proves (14).

For bounded $q$, take instead $t=\max(160,\lceil\log L\rceil)$
and descend only down to $\sqrt L$. There are
$\gg\log L/\log\log L$ steps, and the same argument gives
$\bar e\to0$. Use the exact geometric entropy estimate
$(1+z)\log(1+z)-z\log z$ at $z=1056q^2\bar e$ in (16), which
tends to zero. It is concave and increasing by differentiation.
This proves $F(L)=o(L)$ also in this case.

Consequently along any sequence of parameters with $L\to\infty$,
$$
 \limsup\frac{\log q}{\log\log L}\le\frac12
 \quad\Longrightarrow\quad F(L)=o(L).                        \tag{17}
$$
For $q\to\infty$, when $q\le(\log L)^{1/3}$ the numerator
in (14) is bounded. Otherwise the hypothesis makes the numerator
$o(\log\log L)$ and the denominator is at least
$(\log\log L)/3$. These arguments cover arbitrary subsequences.

## 6. Slowly decreasing lower bounds

Consider the sector $W_{\delta,\eta}(Q)$ of
[SECTOR-REVIEW.md](SECTOR-REVIEW.md) with $0<\delta,\eta\le1$
allowed to depend on $Q$. Write $X=\log Q$ and assume
$$
 \limsup_{Q\to\infty}
 \frac{\log(p/\delta)}{\log\log\log Q}\le\frac12,\qquad
 \log(1/\eta)=o(\sqrt X).                                    \tag{18}
$$
The prime can even vary for the finite estimates. Then the number
of real intervals of length $Q^{-2}$ needed to cover the real
projection is $Q^{o(1)}$. The number of occupied projective
$p$-adic residues at depth $\lceil\log_p Q\rceil$ is also
$Q^{o(1)}$. Multiplying gives the same bound for the joint
rectangular cover. Here all little-oh estimates refer to
$Q\to\infty$ along the indicated sequence.

### Real projection

By a signed coordinate permutation take $L_\infty=(-x,1)$ with
$0<x<1$. As in QUANTITATIVE-DIMENSION §5, one may perturb a
rational $x$ to an irrational one and weaken both lower bound
and aperture by a factor two. There are only finitely many
columns through height $Q$, so a small perturbation suffices,
and a finite closed cover passes to the closure. Relabel these
parameters and take $C=\min(\delta,1/2)$.

Let $P_i$ be the convergent matrix and set $q_0=1$. Stop at the
first $q_l\ge Q$. Through the preceding denominators,
$q_{i+1}/q_i\le1/\delta_0$ with $\delta_0=\min(\delta,\eta)$
by the ordinary lower bound. At an interior position $i\ge2$
the cut
$$
 \theta_i=[a_{i+1};\ldots],\quad
 \beta_i=-q_{i-1}/q_i,\qquad r_i=rP_i
$$
is good through $T$ whenever
$$
 q_i\ge4e^T/\eta,\qquad q_i\le Q/(2e^T).                     \tag{19}
$$
Indeed if $P_i z=(a,b)$ then
$D_i(z)=|a|\,|ax-b|$ by the determinant identity for the two
endpoints. For $H(z)\le e^T$ we have
$H(P_i z)\le2q_i e^T$ and $|ax-b|\le2 e^T/q_i<1$, which forces
$H(P_i z)=|a|$ for a nonzero column and ensures the sector test.

Take $L=\sqrt X$. Count the initial prefix through the first
$q_i\ge4e^{4L}/\eta$ trivially. Its denominator is at most
$4e^{4L}/(\eta\delta_0)\le e^{6L}$ for large $Q$, so there are
at most $2e^{12L}$ choices by counting reduced fractions. This
index is at least two since the first digit is bounded by
$1/\delta_0$. While $q_i\le Q/(2e^{4L})$, append the next
first-crossing word from $\mathcal U(L)$, using (19) with
$T=4L$. Each such word increases the denominator by a factor
at least $e^L$ and at most $2(A+1)e^L$. Thus its endpoint is
still below $Q$. There are at most $X/L$ steps. The remaining
suffix up to $q_l$ has denominator at most
$q_l/q_i\le2e^{4L}/\delta_0\le e^{6L}$ and costs another
$O(L)$ in the logarithm. Therefore the log count of stopping
prefixes is at most
$$
 O(L+\log X)+(X/L)\log(1+|\mathcal U(L)|)=o(X).               \tag{20}
$$
Indeed $q=p^D\le2p/C$ in (17) and
$\log\log L=\log\log X+O(1)$. Each stopping cylinder has
diameter at most $Q^{-2}$.

### The other projection

First count depth $h=\lceil X/(100\log p)\rceil$ residues.
Take the first $i$ with $q_i\ge Q^{1/3}$. The preceding prefix
count at cap $Q^{1/3}$ gives $\exp(o(X))$ possibilities for
$P_i$, and $q_i\le Q^{1/3}/\delta_0$. This cut is good through
$X/4$ by (19). Use (5) with the real intervals determined by
first crossings in $\mathcal U(X/24)$, as in (15). Indeed
$$
 X/4\ge4(X/24)+\log(16K^4p^{2h}),\qquad
 2(X/24)\ge\log(4096K^8/\sigma^2)+4h\log p
$$
for all sufficiently large $Q$, by (18). Thus the number of
depth-$h$ residues of the shifted row is $\exp(o(X))$ by (17).
The prefix recovers the original residue. This gives the claimed
estimate for a first fixed proportion of the requested depth.

To extend the estimate use the relative inequality
[SECTOR-REVIEW.md (11)](SECTOR-REVIEW.md#3-counting-the-adjustments-by-looking-at-an-earlier-real-slope).
At a parent depth $k$ with remaining logarithmic height
$X-k\log p\asymp X$ the new cap in that inequality has logarithm
$X-k\log p+o(X)$. The new lower bound is at least a fixed multiple
of $\delta$, the new aperture at least a fixed multiple of $\eta$,
and the logarithm of the prefactor is $o(X)$. Thus (18) still
holds and the two global counts just proved give $\exp(o(X))$
descendants through an additional
$\lfloor(X-k\log p)/(200\log p)\rfloor$ levels. Every step uses
the original parameters and its current parent. After any fixed
number $b$ of steps the log cost is $o(X)$, and paying trivially
for the rest adds at most $(199/200)^b X+o(X)$. Let $b$ tend
to infinity after taking the limsup in $Q$. This proves the
second projection estimate.

### Homogeneous and cone consequences

Fix $p$. Let $w$ be nondecreasing, positive and at least one,
with
$$
 \limsup_{Q\to\infty}
 \frac{\log w(Q)}{\log\log\log Q}\le\tfrac12.
$$
In particular $w(Q)=\sqrt{\log\log Q}\,(\log\log\log Q)^B$
works for any fixed real $B$, after adjusting small arguments.
For every $c>0$ the set in $[0,1]$ satisfying
$$
 n|n|_p\|nx\|\ge c/w(n)\qquad(n\ge1)                         \tag{21}
$$
has upper box dimension zero. In fact at cap $Q$ use
$r=(1,0)$, $L_\infty=(-x,1)$, $\eta=1/2$ and
$\delta=\min(1,c/w(Q))$. The finite estimate above applies
even to the weaker test with $w(Q)$ for every $n\le Q$.
Using a countable union over smaller $c$ shows that
$$
 \left\{x:\liminf_{n\to\infty}w(n)n|n|_p\|nx\|>0\right\}
$$
has packing and Hausdorff dimension zero. All finitely many early
products are positive for an irrational, and rational numbers
cannot have positive liminf.

There is also a statement for every **large cap** outside a set
of Hausdorff dimension zero:
$$
 \lim_{Q\to\infty} w(Q)\min_{1\le n\le Q} n|n|_p\|nx\|=0.     \tag{22}
$$
Indeed a violation by at least $c>0$ at some
$2^j\le Q<2^{j+1}$ implies a lower bound $c/w(2^{j+1})$
through $2^j$. This exceptional set at index $j$ has a cover by
$2^{o(j)}$ intervals of length $2^{-2j}$. Their $s$-cost is
summable in $j$ for every $s>0$. Take the limsup and a countable
union over $c=1/k$. This argument gives Hausdorff dimension
zero for the limsup exceptional set. The packing statement above
uses the separate eventual lower bound (21).

The BBEK cone works with the same weight $w(H(a,b))$.
Indeed on height $Q$ its uniform lower bound
$\delta=\min(1,c/w(Q))$ implies the sector with
$\eta=\delta/2$ by the sign check of
[SECTOR-REVIEW.md §6](SECTOR-REVIEW.md#6-which-pair-problem-is-tested).
The joint upper box bound at radii $Q^{-1}$ follows by coarsening
the real cover. The dyadic Hausdorff argument is unchanged.
The conclusion concerns the size of these exceptional sets.
It does not rule out individual points satisfying (21).

## 7. Comparison with the two independent audits

### C's entropy proof

I find no substantive gap in
[coordination/C/ENTROPY-AUDIT.md §§9–13](coordination/C/ENTROPY-AUDIT.md#9-a-stronger-rate-by-keeping-the-same-parameters).
The following comparisons clarify why that proof and the finite
proof have compatible conclusions.

* For C's notation $\alpha=1/\theta,\ \rho=-\beta$ with the
  negative second endpoint $\beta$ of QUANTITATIVE-DIMENSION.
  The product in (1) is exactly the product of C's $f,g$.
  C's condition $|fz|\le R|gz|$ includes the real kernel
  of $f$, and with $R\le1$ the shift contracts its preimage
  since $a+\rho\ge1$. A BBEK input uses $\rho=0$, so that
  the initial aperture can be chosen from the tested cone.
  The notation $D_{\theta,\rho}$ there uses the positive
  past coordinate. In the negative-endpoint convention one
  writes $D_{\theta,-\rho}$.
* In C's (26), $|fw|<R/2$ gives $|a\alpha-b|<1$ since
  $1+\alpha\rho\le2$. Thus after common sign reversal $a\ge1$
  and $b\ge0$, whence $|gw|\ge1$. This is the reason an
  aperture test suffices for the later signed column tests.
* The compactness in C's (27) is valid in the infinite setting.
  Uniform invertibility gives the ordinary real lower bound
  for every fixed column and rules out rational limit kernels.
  In the finite setting §1 above gives explicit bounds and
  allows the second endpoint to be rational. For a sector
  $|fz|\le R|gz|$ in place of (1), one can use
  $D_0=2F^2/\min(C,R)$ in that construction. Indeed outside
  the transformed sector the inverse matrix gives
  $H(z)\le F(1+1/R)|\phi z|$, and inside use the product test.
  After (3) the factor $w>1$ only shrinks the pullback aperture.
* C's row count (29) is in the same family because (27) preserves
  both parameters. The real direction recorded at the input of
  the short-basis change is the unnormalized $(\alpha_j,-1)$.
  No precision in $\rho_j$ is required for that step. The
  trace comparison from ELEMENTARY-DIMENSION works for either
  sign of the scalar relating the real rows. The finite proof
  here uses full tests and no initial shift in that count.
* C's counterexample to a linear information estimate in §12
  works for a group of order at least three. Its two conditional
  distributions with the exceptional translation have one atom
  each in the two-point supports of the unexceptional distributions.
  Each information cost is $u\log2+O(u^2)$, while the translation
  entropy is of order $u\log(1/u)$. Charging the two endpoint
  entropies fixes this. In C's (32) the input information
  coefficient $3D$ can be reduced to $2D$, as in (7), by
  subtracting both conditional entropies after revealing the
  word. The endpoint accounting then costs $3D R_L$ instead
  of $4D R_L$. The original looser constants suffice.
* The first $s$ blocks in C's (32) cost only $sF(n)$ because
  every shift is still in the family. The row budget constant
  is independent of $t$, so one can choose the offset parameter
  first and then the block count. This independence is essential.
  In finite-height (7) we start at a cut where the tests are
  already signed, so no such deletion is needed.

### C's nonstationary slope proof

I also find no substantive gap in the deductions of
[coordination/C/SLOPE-AUDIT.md §§10–12](coordination/C/SLOPE-AUDIT.md#10-quantitative-depths-exclude-infinite-limits),
given the [RETURNS](RETURNS.md) hypotheses and the stated
Creutz–Pavlov presentation. The following points are useful
when checking the exponents and the logical dependencies.

**A weaker information bound suffices.** The local logarithmic
cover for the limiting row family only needs to be
$o(J/\log J)$ uniformly in the parent, where $J$ is the number
of extra digits. Indeed the independent suffixes and plateau
argument of RETURNS give at least $\exp(cL)$ outputs in a
bounded number of parents for a window of $L$ levels. If
$J=k_{i+L}-k_i+1=O(L\log L)$, the proposed upper bound would
give $\exp(o(L))$ outputs. Therefore uniformly on late windows
$$
 \frac{k_{i+L}-k_i+1}{L\log(L+1)}\longrightarrow\infty .
$$
This already contradicts the $O(L\log L)$ bound in C's §10
and the $O(L)$ bound in §11. The logarithmic count
$O(J\exp(-c(\log J)^{1/3}))$ of C's entropy audit §§1–7 is
sufficient. To localize it, the limiting cuts have a signed
bound and hence balanced parent lattices. Apply a common
short basis and a fixed weaker signed bound as in
[ELEMENTARY-DIMENSION §6](ELEMENTARY-DIMENSION.md#6-uniform-local-estimates-in-the-signed-setting).
Signed tests include C's tested cone after a coordinate
permutation, so the global estimate applies to the transformed
rows. Thus the nonstationary exclusion does not need the
power-saving argument in §§9–13. With that stronger argument
the power lower bound in C's (11) follows exactly as written.

**The infinite cyclic limit.** For any fixed operation window,
the column of exponents of the limiting generator starts at
$(0,1)^{\mathsf T}$ and remains primitive modulo $p$ because
the two powers generate the order-$p$ quotient. At a powered
coordinate with exponent $u>0$ divisible by $p^j$, the other
coordinate is therefore a unit. If this happens again, the
count entry from the other coordinate into the second marked
coordinate must vanish modulo $p^j$. A sufficiently long
intervening product makes that entry strictly positive, and
bounded operations make its logarithm $O(s+1)$ at level
distance $s$. Thus the number of visits at depth $j$ is
$O(1+L/j)$ including bounded clusters. Summing through the
maximum valuation $O(L)$ gives $O(L\log(L+1))$. Zero exponents
have to be excluded from this count, as in the draft. Their
Cayley–Hamilton coefficients have valuation just $v_p(e)$.
The argument fixes a finite window before approximating its
nonvanishing coefficients. There is no uniform continuity
claim over an unbounded set of powers.

**The finite cyclic limit.** The leading traceless expansion
in C's §9 is uniform for positive words because sums of the
higher-order terms obey the ultrametric bound independently
of their number. For fixed window length the adjugate of the
count matrix loses at most its determinant valuation
$O(L+1)$. The resulting leading perturbation moves the point
$q$ if $|S|>1$, since a generator then does not fix $q$ and
its traceless part has the same eigenlines. The powers in
C's §11 tend to the identity, so on the separated finite
orbit they must realize the identity permutation at the final
preservation depth. Combining these two estimates gives the
claimed contradiction. For a singleton the perturbation may
be invisible. No exclusion by this expansion is justified in
that case. The surviving cyclic quotient condition can also
be phrased simultaneously modulo every divisor of the cyclic
order. At a fixed finite reduction separating the whole group,
the generator images form a primitive column modulo that order,
updated by the count matrices. All its reductions are primitive.

**The slope estimate.** For $r>0$ in the tile recursion write
$B=V^{r-1}U$. Then $V'=V^{m-r}B^2$ and $U'=V^d V'$.
This factors into the permitted operations with only $2$ and
$d$ as possible nontrivial powering exponents. For odd $p$
the arithmetic obstruction thus forces infinitely many
$p\mid d$. The right-special word $s v^{n-2}t$ still occurs
with both extensions for $r>0$ by the first part of the long
tile. Before the shared $v^{m-1}t$ it ends in $v$, whereas
the nested comparison word ends there in $u$. The strict
suffix property in [FOURTH-FREE](FOURTH-FREE.md) gives exactly
$S+(m-1)a$ matching digits. In particular the first bound in
C's (14) uses the whole $(d-1)a$ interval and applies before
discarding the $r>0$ levels. In the separate case of slope
strictly below $4/3$, the latter levels are eventually absent.
There $3(d-1)a<Q$ implies $a'>h'$ and
$S'-Q=a'-(d-1)a>0$. This makes the positive increments of $h$
disjoint in complexity, even when $d>2$. The comparison with
the continued fraction in POWER-SLOPE uses
$|x_{i+1}-y_{i+1}|\le(d_i-1+y_{i+1}|x_i-y_i|)/(m_i+x_i)$,
valid for all $d_i\ge1$. The estimate of $h/a$ by the finite
plateau bound and the resulting second minimum in C's (14)
then follow. The fifth-power-free odd-prime conclusion already
uses just the first minimum.

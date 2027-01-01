# Sector tests, homogeneous approximation and local covers

**Research draft.** This note audits [ELEMENTARY-DIMENSION.md](ELEMENTARY-DIMENSION.md)
and [ENTROPY.md](ENTROPY.md). It gives a direct reduction from degenerating
$p$-adic approximation constants to a homogeneous counterexample, and
extends the local covering argument to thin lattices. The finite
covering deduction below states its quantitative inputs explicitly.
These arguments have not been formalized in Lean.

* A sequence in a fixed infinite sector family with degenerating
  $p$-adic badly approximable constants gives a **homogeneous
  counterexample at the same lower bound**. This includes a single
  non-badly-approximable row.
* Both projections and the pair family have **Assouad dimension zero**
  for the entire sector. Thin parent lattices can be included.
* The global estimates in [QUANTITATIVE-DIMENSION.md](QUANTITATIVE-DIMENSION.md)
  imply relative finite estimates down to $Q^{-2}$ on the real side
  and $Q^{-1}$ on the $p$-adic side. For $0<\eta<1$, going even a fixed
  power beyond $Q^{-1}$ at subpower cost is equivalent to excluding
  homogeneous counterexamples at the specified lower bound.

Fix a prime $p$ and put $H(z)=\max(|z_1|,|z_2|)$. Use real projective
rows $L$ of maximum norm one, up to sign, and primitive $p$-adic rows
$r\in\mathbb Z_p^2$, up to a unit. The distance between two primitive
projective rows at $p$ is the $p$-adic norm of their determinant. A
depth-$h$ ball means a residue class modulo $p^h$, with just one ball
at depth zero. For $\delta,\eta>0$ and $1\le Q\le\infty$ let
$W_{\delta,\eta}(Q)$ consist of pairs satisfying
$$
 H(z)|Lz|\,|rz|_p\ge\delta
 \quad\text{whenever }0<H(z)\le Q,\quad |Lz|\le\eta H(z),
 \quad z\in\mathbb Z^2.                                      \tag{1}
$$
Write $W_{\delta,\eta}=W_{\delta,\eta}(\infty)$,
$\rho=\min(1,\eta,\delta)$ and
$d(r)=\inf_{z\ne0}H(z)^2|rz|_p$ over integral columns.

## 1. A short column gives a homogeneous lower bound

Use the ordinary distance $\|\cdot\|$ to the nearest integer. Define
$$
\begin{aligned}
 \mu_k(x)
  &=\inf_{q\ge1}q\|qx\|p^{-\min(v_p(q),k)}
    =\min_{0\le j\le k}\inf_{n\ge1}n\|np^j x\|,\\
 \mu_\infty(x)&=\inf_{q\ge1}q\|qx\|\,|q|_p,\qquad
 M_k=\max_{x\in\mathbb R/\mathbb Z}\mu_k(x).
\end{aligned}
$$
All denominators here are positive integers. For the equality minimize
over the allowed factorizations $q=p^jn$. Each function is upper
semicontinuous since it is an infimum of continuous functions. Thus the
maxima exist and $M_k\downarrow M_\infty$, by compactness of the nested
superlevel sets. We have $M_k>0$ for finite $k$, by testing any ordinary
badly approximable $x$, and $M_k\le1/2$ by $q=1$.

**Theorem.** If there are $(L_i,r_i)\in W_{\delta,\eta}$ with
$d(r_i)\to0$, there is an irrational $x$ with $\mu_\infty(x)\ge\delta$.
In particular $L_p(x)=\liminf_{q\to\infty}q\|qx\||q|_p\ge\delta$.
This includes a single pair with $d(r)=0$. There is no loss in the
constant. Conversely, when $0<\eta<1$ and $\mu_\infty(x)\ge\delta$,
take $L=(-\{x\},1)$ and $r=(1,0)$. The sector excludes columns with
first coordinate zero, and all remaining columns satisfy (1), so
$(L,r)\in W_{\delta,\eta}$ with $d(r)=0$.

**Quantitative form.** For any finite $k$ with $M_k<\delta$ all pairs
in $W_{\delta,\eta}$ satisfy
$$
 d(r)\ \ge\ p^{-k}
 \min\left\{\frac{\eta}{2+\eta},\frac{\delta-M_k}{2 M_k^2}\right\}.
                                                                  \tag{2}
$$
In particular for $0<\eta<1$ a uniform positive bound on $d(r)$
over the sector family is equivalent to $M_\infty<\delta$,
including the vacuous case of an empty family. The strict inequality
at the threshold matters because the maximum is attained.

### Proof by a determinant identity

Every pair in (1) has $H(z)|Lz|\ge\rho$ for all tested heights, using
$|rz|_p\le1$ inside the sector and $H(z)\ge1$ outside. In the infinite
case $L$ thus has no nonzero rational kernel. It suffices to use
primitive integer columns $z$ in $d(r)$, since the factor incurred
on multiplying by an integer $a\ne0$ is $|a|^2|a|_p\ge1$.

For such a column put $s=H(z)$, $A=|Lz|>0$ and $e=s^2|rz|_p$.
Take $w\in\mathbb Z^2$ with $\det(w,z)=1$ and put $x=-Lw/Lz$.
The vector $w+xz$ is in the real kernel and has determinant one
with $z$, so
$$
 H(w+xz)=1/A.                                                  \tag{3}
$$
Here $H$ is extended to real columns. Indeed the real kernel is
spanned by $(L_2,-L_1)^{\mathsf T}$, of height one and determinant
$Lz$ with $z$.

Let $N=p^h$ with $h\ge0$, put $\tau=s^2/N$, and suppose
$$
 \tau\le\eta/(2+\eta),\qquad N|rz|_p\le p^{-k}.
$$
For any $q\ge1$, choose $b$ nearest to $qNx$ and set
$E=b-qNx$, $Z=Nqw+bz$. Then $Z$ is a nonzero integer column and
$$
 \frac{qN}{A}-s|E|\le H(Z)\le\frac{qN}{A}+s|E|,
 \qquad |LZ|=A|E|,\qquad
 |rZ|_p\le N^{-1}p^{-\min(v_p(q),k)}.                          \tag{4}
$$
The sector condition holds because
$(A^2+\eta sA)|E|\le(2+\eta)s^2\le\eta N\le\eta qN$.
Writing $P=q|E|p^{-\min(v_p(q),k)}$ gives $|E|\le P$ and
$$
 \delta\le P(1+sA|E|/(qN))\le P(1+2\tau P).
$$
Taking the infimum yields
$$
 \delta\le\mu_k(Nx)+2\tau\mu_k(Nx)^2\le M_k+2\tau M_k^2.       \tag{5}
$$
For $rz\ne0$ and $p^k e\le\eta/(2+\eta)$ take $h=v_p(rz)-k$.
This is nonnegative and $\tau=p^k e$. For $rz=0$ take $h$ arbitrarily
large. This proves (2). If $d(r_i)\to0$, no $M_k$ can be below
$\delta$. Hence $M_\infty\ge\delta$, proving the theorem.

One can also see the limiting rational row explicitly. Along columns
with $e\to0$, choose powers $N$ so $s^2/N\to0$ and $N|rz|_p\to0$.
When $e>0$, rounding $s^2/\sqrt e$ up to a power of $p$ suffices.
With $u=Nw+\lfloor Nx\rfloor z$ the transformed real slope is
$\{Nx\}$ and $N^{-1}r[u,z]$ tends projectively to $(1,0)$.
In fact $rw$ is a unit once $rz$ is divisible by $p$, by
unimodularity, and $N^{-1}rz$ tends to zero. Any accumulation point
of the real slopes satisfies the homogeneous bound by (4)–(5) at
each fixed $q$. No assertion that a sector with a closed boundary
is closed under arbitrary limits is needed.

For a finite height cap $Q$ the same calculation applies to every
$q$ with $qN/A+s/2\le Q$, provided $s\le Q$. In particular, if
$Q_i\to\infty$, $e_i\to0$ and $s_i=o(Q_i)$ for witnesses in the
finite sector families, the theorem still gives $\mu_\infty(x)\ge\delta$.
Indeed $A_i\ge\rho s_i$ for these columns once $e_i<\delta/2$,
because such a column cannot itself be in the sector. Choose $N_i$
with $N_i/s_i^2\to\infty$, $N_i|r_i z_i|_p\to0$ and
$N_i/(s_i Q_i)\to0$. Rounding up
$s_i^2\min(e_i^{-1/2},\sqrt{Q_i/s_i})$ works with the first entry
interpreted as infinite at zero. Then every fixed $q$ is eventually
admissible, and a subsequence of $\{N_i x_i\}$ gives the result.

## 2. A change of basis at any populated parent

For a fixed depth $h\ge0$ put $N=p^h$. All rows in one populated ball
give the same index-$N$ lattice
$$
 \Lambda_h=\{v\in\mathbb Z^2:rv\equiv0\bmod p^h\}.
$$
Take a shortest nonzero column $v$ of height $s$. Pigeonholing the
$(\lfloor\sqrt N\rfloor+1)^2$ integer points in a square gives
$s\le\sqrt N$. The column is primitive in the lattice, so it can
be completed to an oriented basis $[u_0,v]$ with determinant $N$.

In fact the next estimate works for **any** such basis with
$s=H(v)\le\min(\sqrt N,Q)$. Put $A=|Lv|$. If $v$ is in the sector,
then $\delta\le sA/N$ by (1) and $v\in\Lambda_h$. Outside it
$A>\eta s$. Thus
$$
 \rho s\le A\le2s.                                              \tag{6}
$$
Change the first column by an integer multiple of $v$ to obtain
$U=[u,v]$ with $\xi=-Lu/Lv\in[0,1)$. The required multiple is
$k=\lfloor-Lu_0/Lv\rfloor$. Define
$$
 r'=N^{-1}rU,\qquad L'=(-\xi,1),\qquad
 \gamma=\frac{\eta}{4+3\eta},\qquad
 \delta'=\frac{\delta}{1+2\gamma},\qquad
 a_*=\frac{\rho}{1+2\gamma}.
$$
The row $r'$ is integral at $p$, and primitive since $Ne_i\in\Lambda_h$
for an index with $r_i$ a unit. For $y=(a,b)^{\mathsf T}$ put
$H=H(y)$ and $E=b-\xi a$. If $|E|\le\gamma H$ then
$|a|\ge(1-\gamma)H$. The identity $H(u+\xi v)=N/A$ gives
$$
 (1-3\gamma)\frac{N}{A}H\le H(Uy)
 \le(1+2\gamma)\frac{N}{A}H,\qquad |LUy|=A|E|.                \tag{7}
$$
Here $sA/N\le2$. Thus $|LUy|/H(Uy)\le4\gamma/(1-3\gamma)=\eta$,
and $H(Uy)\le Q$ if $H\le Q'=a_*sQ/N$. Applying (1) and using
$|rUy|_p=N^{-1}|r'y|_p$ proves
$$
 (L',r')\in W_{\delta',\gamma}(Q'),\qquad
 Q'=a_* sQ/N\ge a_*Q/N .                                      \tag{8}
$$
When $Q'<1$ the statement simply imposes no tests. The columns satisfy
$H(v)=s\le N/s$ and $H(u)\le N/A+s\le(1+\rho^{-1})N/s$.
In particular these estimates apply even in a very thin lattice.

The adjustment $k$ can depend on the real row. The next step controls
that dependence, which is necessary for a relative $p$-adic estimate.
Before adjusting $u_0$, put $\bar r=N^{-1}r[u_0,v]$. For any two
rows in the parent their common unadjusted basis gives
$$
 \operatorname{dist}_p(\bar r_1,\bar r_2)
    =p^h\operatorname{dist}_p(r_1,r_2),\qquad
 r'=\bar r\begin{pmatrix}1&0\\ k&1\end{pmatrix}.              \tag{9}
$$
The first formula follows by taking the determinant of two rows.
Thus $[r]_{h+j}$ within the parent is determined by $[r']_j$ and
$k\bmod p^j$. It suffices to count the possible adjustments at
relative depth $j$.

## 3. Counting the adjustments by looking at an earlier real slope

Write $v=p^d z$, where $z$ is primitive over $\mathbb Z$.
No other prime can divide both coordinates of a shortest vector,
since division by it would preserve the lattice congruence. Write
$s_0=H(z)$, $m=h-d$, and choose $w$ with $\det(w,z)=1$.
As $\det(u_0,v)=p^h$ we have
$$
 u_0=p^m w+b_0 z,\qquad b_0\in\mathbb Z,\qquad
 T=N/s^2=p^{m-d}/s_0^2\ge1.
$$
All these choices are common to the entire parent ball. From (6),
$|Lz|\ge\rho s_0$. With $x=-Lw/Lz$ the adjustment is
$$
 k=\left\lfloor p^{m-d}x-\frac{b_0}{p^d}\right\rfloor .        \tag{10}
$$

**Short relative depths.** Put $J=\lfloor\log_p T\rfloor$.
For $0\le j\le J$, the earlier depth $a=m-d-j$ is nonnegative,
$p^a\ge s_0^2$, and $z\in\Lambda_a$, since $rz$ is divisible by
$p^m$. The columns $p^a w,z$ belong to this lattice and have
determinant $p^a$. They are a basis even if $z$ is not shortest
at this earlier level. By (8) applied there,
$$
 y=\{p^a x\}
$$
belongs to the real chart of $W_{\delta',\gamma}(a_*s_0Q/p^a)$.
In particular the height cap is at least $a_*Q/N$.
Now (10) reads
$$
 k\equiv\left\lfloor p^j y-b_0/p^d\right\rfloor \pmod{p^j}.
$$
Each interval of length $p^{-j}$ for $y$ thus accounts for at most
two residues of $k$. This argument includes the case $d>0$, when
the original shortest column is divisible by $p$. It does not require
the earlier lattice at depth $h-j$ to have the same shortest column.

**Long relative depths.** For two real rows in the parent, identity
(3) or a direct determinant calculation gives
$$
 |x_1-x_2|=\frac{|\det(L_1,L_2)|}{|L_1 z|\,|L_2 z|}
       \le\frac{2}{\rho^2 s_0^2}.
$$
Consequently the integers $k$ lie in an interval of length at most
$1+2T/\rho^2$. Since $p^J\le T<p^{J+1}$, each residue at depth $J$
has at most $2+2p/\rho^2$ possible integer lifts in this interval.
For $j>J$ it therefore suffices to count the adjustments at depth
$J$, including the possibility $J=0$.

### A relative covering inequality

For parameter pair $(\delta',\gamma)$ let $R(Q_0,j)$ be the covering
number of the real chart $L'=(-y,1)$, $0\le y\le1$, by intervals of
length $p^{-j}$, and let $P(Q_0,j)$ be the number of projective
$p$-adic residues at depth $j$. In both cases use the whole family
$W_{\delta',\gamma}(Q_0)$. For $Q_0<1$ allow every pair.
For the original family let $B(Q,h,j)$ denote the largest number of
depth-$(h+j)$ residues in a single depth-$h$ parent. If there are no
pairs, set it equal to zero.

Combining (8)–(10), for $\sqrt{p^h}\le Q$ and all $j\ge0$ we have
$$
 B(Q,h,j)\ \le\
 (4+4p/\rho^2)\,R(a_*Q/p^h,j)\,P(a_*Q/p^h,j).                 \tag{11}
$$
Here the count at $\min(j,J)$ was bounded by the count at $j$.
For $Q=\infty$ both arguments of the covers are interpreted as
infinite height caps. For finite $Q$ the bound can become trivial
when $p^h$ is close to or exceeds $Q$.

## 4. Consequences for Assouad dimension and finite heights

### Infinite sectors

The two global upper box estimates in
[ELEMENTARY-DIMENSION.md §§2–5](ELEMENTARY-DIMENSION.md) at the
fixed parameters $(\delta',\gamma)$ give
$R(\infty,j)P(\infty,j)=\exp(o(j))$. By (11) the relative count is
$\exp(o(j))$ uniformly in $h$. This proves **Assouad dimension zero
for the $p$-adic projection of every fixed sector**.

The following direct stopping argument gives the real assertion for
sectors too. By signed coordinate permutations use $L=(-x,1)$ with
$0<x<1$. All relevant convergents enjoy
$q_{n+1}/q_n\le1/\rho$ by $H(z)|Lz|\ge\rho$ at their heights.
For a real interval of length $0<R_0<1$, stop at the first $n$
with $q_n\ge R_0^{-1/2}$. Its continued-fraction cylinder has length
between $\rho^2R_0/2$ and $R_0$. These cylinders have disjoint
interiors, so only $O_\rho(1)$ of them can meet the given interval.

Use the prefix matrix $P_n$ in [ELEMENTARY-DIMENSION.md §2](ELEMENTARY-DIMENSION.md).
The elementary bounds
$$
 \frac{H(z)}{2q_n}\le H(P_nz)\le2q_nH(z),\qquad
 \|LP_n\|_\infty\le1/q_n
$$
give the transformed sector $(\delta/2,\eta/2)$ for
$(LP_n/\|LP_n\|_\infty,rP_n)$, at cap $Q/(2q_n)$ in the finite
case. In particular the transformed sector pulls back into the
original sector. Its real parameter is the tail in $[0,1]$ and the
inverse branch has derivative of magnitude at most $q_n^{-2}\le R_0$.
Thus the real global upper box estimate at relative scale $r_0/R_0$
covers the original interval at every scale $0<r_0<R_0$. This proves
Assouad dimension zero on the real side. Products of the two relative
covers prove the same for the pair set under the maximum metric.

### Quantitative input and geometric subdivision

Suppose for each fixed parameter pair there are constants
$C,c_0>0$, $0<\kappa<1$ such that the **global** finite-height
counts satisfy
$$
\begin{array}{ll}
 R(Q_0,j)\le C\exp(Cj^{1-\kappa})&
            (0\le j\le2\log_p Q_0),\\
 P(Q_0,j)\le C\exp(Cj^{1-\kappa})&
            (0\le j\le c_0\log_p Q_0).
\end{array}                                                    \tag{12}
$$
Endpoint scale estimates suffice by applying them at smaller height
caps, since the families shrink as the cap increases. Constants and
the smaller exponent may be adjusted for the finitely many parameter
pairs used here. These inputs are precisely
[QUANTITATIVE-DIMENSION.md (2), (10)](QUANTITATIVE-DIMENSION.md).
Parameters larger than one can first be decreased to one for these
upper estimates. The next conclusions require (12), whereas the
qualitative conclusions above only require the global box theorem.

Let $L_0=\log_p Q$. With $c=\min(1,c_0)/2$, equation (11) and (12)
give $B(Q,h,j)\le C'\exp(C'j^{1-\kappa})$ whenever
$0\le h\le L_0$ and $j\le c(L_0-h)$. Indeed
$\log_p(a_*Q/p^h)\ge (L_0-h)/2$ unless $L_0-h$ is bounded in terms
of $a_*$, in which case the trivial number of descendants suffices.

For an arbitrary target $h+j\le L_0$, start at $h$ and iterate this
estimate taking a step of $\lfloor c t\rfloor$ levels when $t$ levels
remain, until $t<2/c$. Then finish trivially. The successive remainders
are bounded by $j(1-c/2)^i$. The sum of the logarithmic costs is
$O(1+j^{1-\kappa})$ by the resulting geometric series. Hence
$$
 B(Q,h,j)\le C''\exp(C''j^{1-\kappa})\qquad(h+j\le\log_p Q).
                                                                  \tag{13}
$$
In particular the global resolution reaches $1/Q$. Rounding depths
costs only a constant factor.

For the real projection the preceding stopping argument also gives
the relative finite bound $C'\exp(C'(\log(R_0/r_0))^{1-\kappa})$
for $Q^{-2}\le r_0<R_0\le1$. Indeed
$Q/(2q_n)\ge(\rho/2)Q\sqrt{R_0}\ge(\rho/2)\sqrt{R_0/r_0}$.
The fixed factor in resolution costs only a bounded subdivision.
If the stopping denominator exceeds $Q$, then $R_0/r_0\le\rho^{-2}$,
so the trivial cover suffices. A rational $x$ of denominator at most
$Q$ is excluded by (1). With larger denominator its finite expansion
can be stopped as above, and when the last convergent would be used
the trivial case already applies. The case $R_0=1$ uses (12) directly.

## 5. A sharp distinction beyond the first $p$-adic scale

Assume (12). For $0<\eta<1$ and a fixed $1<b\le2$, let $D_b(Q)$
be the number of projective $p$-adic residues at depth
$\lfloor b\log_p Q\rfloor$ in $W_{\delta,\eta}(Q)$. Then
$$
 \lim_{Q\to\infty}\frac{\log(1+D_b(Q))}{\log Q}
 =\begin{cases}
  0 & M_\infty<\delta,\\
  b-1 & M_\infty\ge\delta .
 \end{cases}                                                   \tag{14}
$$
Thus for a **fixed** $\delta$ the obstruction is the existence of
an $x$ satisfying $q\|qx\||q|_p\ge\delta$ for every $q\ge1$. Upon
quantifying over $\delta>0$ it is exactly failure of homogeneous PLC.
For an irrational, positivity of the liminf gives a positive infimum
after decreasing the constant to include finitely many early terms.
There is no need for the infimum and liminf to be equal at a point.

### From a finite homogeneous upper bound to balance

For integers $k\ge0$, $R\ge1$ define
$$
 M_{k,R}=\max_{x\in\mathbb R/\mathbb Z}
       \min_{1\le q\le R}q\|qx\|p^{-\min(v_p(q),k)}.
$$
If $M_\infty<\delta$, compactness as in §1 gives finite $k,R$ with
$M=M_{k,R}<\delta$. For example one may first choose $k$ with
$M_k<\delta$, then increase $R$. In fact $M_{k,R}$ can be computed
by a finite comparison of rational breakpoints of piecewise linear
functions. Take
$$
 0<\tau_0<\min\{\eta/(2+\eta),(\delta-M)/(2M^2)\},\qquad
 a=\min(\delta/4,\tau_0 p^{-k-1}),\qquad
 b_0=(pR/(\rho\tau_0)+1/2)^{-1}.
$$
For every $(L,r)\in W_{\delta,\eta}(Q)$ we have
$$
 H(z)^2|rz|_p\ge a\qquad(0<H(z)\le b_0 Q).                    \tag{15}
$$
Indeed otherwise divide out the integer gcd and keep the notation
of §1. Since $e<a$, $z$ itself must be outside the sector by
$s|Lz||rz|_p\le2e$. Hence $A\ge\rho s$. Take $N$ the smallest
power of $p$ at least $s^2/\tau_0$. Then $N\le ps^2/\tau_0$,
$N|rz|_p\le p^{-k}$ and $RN/A+s/2\le Q$. Equations (4)–(5)
through $q=R$ give $\delta\le M+2\tau_0M^2$, a contradiction.

At depths $h\le 2\log_p(b_0 Q)$ the shortest column of the lattice
now has $s\ge\sqrt{a p^h}$, by (15) and the elementary upper bound
$s\le p^{h/2}$. In (8) the transformed height cap is at least
$a_*\sqrt a\, Qp^{-h/2}$. Moreover $T\le 1/a$ in (10), so the
total number of possible integer adjustments $k$ in a parent is
bounded. Thus (9) and the second estimate of (12) give the same
geometric subdivision argument as in §4, with $2\log_p Q-h$
remaining levels in place of $\log_p Q-h$. The last
$O_{p,\delta,\eta,k,R}(1)$ levels cost only a bounded factor.
We obtain the stronger relative bound
$$
 B(Q,h,j)\le C\exp(Cj^{1-\kappa'})\qquad(h+j\le2\log_p Q)       \tag{16}
$$
for some $\kappa'>0$. This direction holds for every $\eta>0$.

### A whole ball when the homogeneous threshold is attained

If $\mu_\infty(x)\ge\delta$ take $L=(-\{x\},1)$. For
$0<\eta<1$ a tested column $(q,n)$ has $q\ne0$, so
$|q|_p\ge1/Q$. For **every** $\theta$ with $|\theta|_p<1/Q$
we have $|q+\theta n|_p=|q|_p$. Thus the entire ball of rows
$(1,\theta)$ is admissible. It gives $\gg_p Q^{b-1}$ distinct
residues at the requested depth. Conversely simply subdividing the
depth-$\lfloor\log_p Q\rfloor$ cover of (13) gives at most
$Q^{b-1}\exp(O(1+(\log Q)^{1-\kappa}))$ residues, proving (14).
This explains why the two natural resolutions differ even though both
infinite projections have zero Assouad dimension.

## 6. Which pair problem is tested?

### Sectors and all signed columns

Let $S_\sigma$ test **all** nonzero signed integer columns at lower
bound $\sigma$ with normalized rows as in (1). We have
$$
 S_\sigma\ \Longrightarrow\ d(r)\ge \sigma/2,\qquad
 (L,r)\in W_{\delta,\eta},\ d(r)>0\
 \Longrightarrow\ (L,r)\in S_{\min(\delta,\eta d(r))}.        \tag{17}
$$
Use $|Lz|\le2H(z)$ in the first implication and $|Lz|>\eta H(z)$
on untested columns in the second. Thus in the absence of a homogeneous
counterexample at bound $\delta$, (2) upgrades **every** pair of
the sector to an all-column bound, uniformly. The sector can still
contain exceptional pairs with $d(r)>0$.

For a rational $p$-adic row there is also an explicit point. Let $z$
be its primitive integer kernel column and use $s,A,w,x$ as in §1.
Then $rw$ is a unit. Apply (4) with $N=1$ and nearest integer to
$qx$. The sector holds for $q\ge s^2(2+\eta)/\eta$. For these $q$,
$$
 q\|qx\||q|_p\ge \frac{\delta}{1+s^2/q}.
$$
Hence the specific $x=-Lw/Lz$ has $L_p(x)\ge\delta$.
For smaller $q$ the ordinary real bound gives
$\rho\le(q+sA/2)\|qx\|$. Since $q|q|_p\ge1$, these terms too have
a uniform lower bound $\rho/[s^2(2+2/\eta)]$. Irrationality follows
also from the absence of a rational real kernel.

### BBEK's nonnegative cone

The fixed-constant set of [BBEK, Theorem 4.2, (4.4)](https://arxiv.org/pdf/1405.5545#page=9)
is
$$
 E_\varepsilon=\{(\alpha,\beta)\in[0,1]\times\mathbb Z_p:
 H(a,b)|a\alpha-b|\,|a\beta-b|_p\ge\varepsilon
 \ \text{for every }a\ge1,\ b\ge0\}.
$$
Use $L=(-\alpha,1)$ and $r=(-\beta,1)$. The test at $(1,0)$
implies $\alpha\ge\varepsilon$. Every column with opposite signs
or on an axis has $|Lz|\ge\varepsilon H(z)$, so
$E_\varepsilon\subset W_{\varepsilon,\varepsilon/2}$. This includes
the analogous finite families at $Q\ge1$. Consequently §§1–5 apply
to the cone for all the upper estimates. In particular degeneration
of $d(r)$ gives a homogeneous counterexample at the same bound.

**Converse for the cone.** If $\mu_\infty(x)\ge\delta>0$, translate
and reflect so $0<x<1/2$. Set
$$
 \alpha=x/(1-x),\qquad \beta=-1 .
$$
For $q=a+b\ne0$,
$$
 H(a,b)|a\alpha-b|\,|a\beta-b|_p
 =\frac{H(a,b)}{1-x}|qx-b|\,|q|_p
 \ \ge\ \frac{\delta}{2(1-x)}.                              \tag{18}
$$
This proves membership in $E_{\delta/[2(1-x)]}$ with $d(r)=0$.
It even gives a sector up to $\eta=1$ since on $a+b=0$ one has
$|Lz|=(1+\alpha)H(z)$. At cap $Q$, every $\beta$ with
$|\beta+1|_p<1/(2Q)$ works on the cone by the same proof. Thus,
quantifying over the positive lower bound, the equivalence about
subpower counts beyond $Q^{-1}$ in §5 holds for the BBEK cone too.
The converse here changes the bound by at most a factor of two.

There is an axis issue in the sentence after
[BBEK (4.1)](https://arxiv.org/pdf/1405.5545#page=8).
The displayed cone includes $b=0$, which makes the proposed
$(1/x,0)$ give zero immediately. Formula (18) works with the
displayed cone. The convention excluding both axes below does
permit $(1/x,0)$.

### Signed EK and EK+

I use the formulations in [Bugeaud and de Mathan, pp. 1–3](https://arxiv.org/pdf/2507.16503#page=1).
Both restrict to $ab\ne0$. EK has weight $|a|$ while EK+ has
$H(a,b)$. A positive infimum for EK implies one for EK+. The
following distinctions concern **failure** of EK+, i.e. a positive
infimum with the larger weight.

* If $\alpha\beta\ne0$ the two omitted axes have products at least
  $\min(1,|\alpha||\beta|_p)$, by $|n|^2|n|_p\ge1$. Thus for each
  such pair a positive EK+ lower bound is equivalent to membership
  in some $S_\sigma$ after normalizing the rows. Divide the smaller
  of the given bound and the axis bound by
  $\max(1,|\alpha|)\max(1,|\beta|_p)$. In particular $d(r)>0$.
  Genuine examples occur for a real and a $p$-adic root of the
  same irreducible quadratic, by the integer norm argument in
  [Bugeaud and de Mathan, (1.1)–(1.2)](https://arxiv.org/pdf/2507.16503#page=2).
  Their existence does not force a homogeneous counterexample.
* If $\alpha\ne0,\ \beta=0$, failure of either EK or EK+ is equivalent
  to $\mu_\infty(1/\alpha)>0$. For EK+ the product is at least
  $|\alpha|\mu_\infty(1/\alpha)$. For EK use this bound divided
  by $2|\alpha|$ when $|b|\le2|a\alpha|$, and otherwise the product
  is at least $|a|/2$. For the reverse implication take $a$ nearest
  to $b/\alpha$ with $|b|\to\infty$, so $a\ne0$ eventually and
  $H(a,b)\ll_\alpha|b|$. Rational points use exact multiples.
* If $\alpha=0,\ \beta\ne0$, the EK+ product is
  $H(a,b)|b|\,|a\beta-b|_p$. The omitted horizontal axis is the
  real kernel, so (1) cannot apply directly. Here EK itself is
  the multiplicative problem with weight $|ab|$. The distinction
  between those two weights matters. We use only EK+ below.

In particular the two potentially degenerate axes of signed EK+
are mathematically different. Even the statement about the size
of a **fixed-constant** exceptional set depends on that choice.

## 7. What the omitted axes can do to dimension

Let $F_\varepsilon$ be the signed EK+ exceptional pairs at bound
$0<\varepsilon\le1$ in $[-1,1]\times\mathbb Z_p$, i.e.
$$
 H(a,b)|a\alpha-b|\,|a\beta-b|_p\ge\varepsilon
 \qquad(a,b\in\mathbb Z,\ ab\ne0).
$$
The origin may be discarded throughout. Write $F_\varepsilon^*$
for the part with $\alpha\ne0$. Assume (12), and use the maximum
metric on pairs. The conclusions are as follows.

1. The $p$-adic projection of $F_\varepsilon^*$ has Assouad
   dimension zero, **including as $\beta$ approaches zero**.
2. The pair set $F_\varepsilon$ has upper box dimension at most
   $1/2$. If $M_\infty<\varepsilon$, the part $F_\varepsilon^*$
   has upper box dimension zero. If $M_\infty>\varepsilon$,
   its real projection has box dimension $1/2$ and Assouad
   dimension one.
3. A single failure of EK+ at $(0,\beta_0)$ with $\beta_0\ne0$
   implies that for some $\varepsilon>0$ the $p$-adic projection
   of $F_\varepsilon$ has box dimension $1/2$ and Assouad
   dimension one.

Consequently **all** these fixed-constant signed sets have upper
box dimension zero if and only if homogeneous PLC holds and EK+
holds on the nonzero vertical axis. These are conditional
implications. No exceptional point on either axis is produced
unconditionally. At $M_\infty=\varepsilon$ the two strict
alternatives in item 2 leave the real lower bound undetermined.

### A reciprocal change for $\alpha\ne0$

By simultaneous sign change assume $0<\alpha\le1$. Put
$n=\lfloor1/\alpha\rfloor$, $x=1/\alpha-n$, and
$$
 U=\begin{pmatrix}n&1\\1&0\end{pmatrix},\qquad
 L'=(-x,1),\qquad r'=(1-n\beta,-\beta).
$$
If $y=(a,b)$ satisfies $0<H(y)$ and $|b-xa|\le H(y)/2$, then
$a\ne0$ and $na+b\ne0$. Indeed $b=-na$ would give
$|b-xa|\ge H(y)$. Thus both entries of $Uy$ are nonzero.
Since $H(Uy)\le(n+1)H(y)$ and $|(-\alpha,1)Uy|=\alpha|L'y|$,
$$
 (L',r')\in W_{\varepsilon/(\alpha(n+1)),1/2}
             \ \subset\ W_{\varepsilon/2,1/2}.                 \tag{19}
$$
The matrix is unimodular, so $r'$ is primitive even when its first
entry is a nonunit. All admissible $x$ thus belong to one fixed
zero-dimensional real set with the quantitative bounds of §4.

If $M_\infty<\varepsilon$, then $|\beta|_p$ is bounded away from
zero on $F_\varepsilon^*$. Otherwise take a sequence with
$\beta\to0$ and $\alpha$ convergent after reflection and extraction.
If $\alpha$ stays bounded away from zero, a fixed small sector
excludes both axes, giving (1) at $\delta=\varepsilon$ with
$d((-\beta,1))\le|\beta|_p$. This contradicts §1. If $\alpha\to0$,
then $\alpha(n+1)\to1$ and $d(r')\le|\beta|_p$. Apply §1 to
(19) with any fixed $M_\infty<\delta<\varepsilon$.

### Initial $p$-adic levels and the subsequent balanced levels

Write $t=v_p(\beta)$ for $\beta\ne0$. For $t\ge1$, the coordinate
of $r'$ in the first chart satisfies
$$
 \frac{-\beta}{1-n\beta}\equiv-\beta\pmod{p^{2t}}.
$$
By (19) and §4 the relative number of descendants in the projection
of $F_\varepsilon^*$ down to **any** depth at most $2t$ is at most
$C\exp(Cj^{1-\kappa})$ over $j$ levels, uniformly in $t$.

At depth $h\ge 2t$, let $N=p^h$. Here the following argument
works also for $\alpha=0$. All nonaxis columns of $\Lambda_h$
have height at least $\sqrt{\varepsilon N/2}$, by the EK+ bound.
The shortest nonzero axis columns have heights $p^{h-t}$ and $p^h$,
both at least $\sqrt N$. Thus the parent has a common oriented
basis $V$ of determinant $N$ with $V/\sqrt N$ and its inverse
bounded in norm by a constant depending only on $\varepsilon$.
For some fixed small $c>0$, every $y$ with
$0<H(y)\le c p^{h/2-t}$ has $H(Vy)<p^{h-t}$ and hence $Vy$
has both coordinates nonzero. The balanced change of basis in
[ELEMENTARY-DIMENSION.md §3](ELEMENTARY-DIMENSION.md) therefore
gives a **signed all-column** bound at a fixed positive constant
through that finite height, for
$$
 \left(\frac{(-\alpha,1)V}{\|(-\alpha,1)V\|_\infty},
                \ p^{-h}(-\beta,1)V\right).
$$
The $p$-adic distance is multiplied by $p^h$. Thus (12) supplies
the same relative estimate for a step of $j\le c_1(h-2t)$ levels,
with $c_1>0$ small. Bounded values of $h-2t$ cost only a fixed
factor.

This step can be repeated to any target depth. Starting at $h\ge2t$,
first pay trivially for boundedly many levels if necessary. At a
current depth $l$ use $\lfloor c_1(l-2t)\rfloor$ levels or the
remaining distance if smaller. The completed steps now grow
geometrically, so their costs in the logarithm still sum to
$O(1+j^{1-\kappa})$ over any total of $j$ levels. Each step uses
the original condition on the parent. Combining the estimates
on the two sides of $2t$ proves the relative estimate for a fixed
valuation throughout $F_\varepsilon^*$.

Finally a parent either fixes $t$ or is a ball about zero. In the
latter case there are at most $j$ emerging valuations before the
target depth and just one remaining zero residue. This extra
factor is absorbed by the same exponential estimate. Sign reflection
costs at most a factor two. This proves item 1.

### Upper box counts

At resolution $u=p^{-m}$ the real projection of $F_\varepsilon^*$
is covered by the images of the set in (19) under
$x\mapsto 1/(n+x)$ and reflections. For $n\le u^{-1/2}$ these maps
are 1-Lipschitz and there are $O(u^{-1/2})$ of them. Larger $n$
give a single interval of length $O(\sqrt u)$ around zero. Thus
the real cover costs at most $u^{-1/2}\exp(O(m^{1-\kappa}))$.
Multiply by the subpower $p$-adic count of item 1.

For the part $\alpha=0$, at valuation $t\le m/2$ pay trivially for
at most $p^t$ residues up to depth $2t$, then use the balanced
estimate above for the remaining levels. All $t>m/2$ together
lie in a ball with $O(p^{m/2})$ residues at the target. This gives
the same upper box bound $1/2$ for the vertical part and proves
the bound for the union.

When $M_\infty<\varepsilon$ the valuations on $F_\varepsilon^*$
are bounded by some $T$. Take the preceding common balanced bases
at depth $h=m+2T+O_\varepsilon(1)$. There are
$\exp(O(m^{1-\kappa}))$ choices of parent by item 1. For each
parent the transformed family has a fixed signed bound up to
height at least $p^{m/2}$. Its real count at $u$ is subpower
by (12). The normalized inverse map on real rows is uniformly
Lipschitz because $V/\sqrt N$ has bounded norm and inverse.
This proves the stronger real and pair bound for that case.

### Conditional lower bounds

Suppose $\mu_\infty(x)>\varepsilon$ with $0<x<1$. For every large
integer $n$ take $\alpha=1/(n+x)$ and $\beta=0$. Write $T=n+x$
and $\Delta=a-Tb$ for a test with $ab\ne0$. The product is
$H(a,b)|\Delta||b|_p/T$. If $|\Delta|\le1$, it is at least
$(1-1/T)\mu_\infty(x)$ since $H(a,b)\ge T|b|-1$. For
$1<|\Delta|\le T|b|/2$ it is at least $1/2$, and for
$|\Delta|>T|b|/2$ also at least $1/2$. Thus all large $n$ work.
The $n$ from $K$ to $2K$ give $\asymp K$ points in an interval
of length $O(1/K)$ with mutual spacing $\gg K^{-2}$. This proves
both lower bounds of item 2.

For item 3 first take a unit $\beta_0=1/v$ with EK+ lower bound
$\sigma>0$ at $\alpha=0$. Any nonzero exception scales to a unit
one, with a possible constant loss. Indeed for $\beta=p^e\beta_0$
use $(a,p^e b)$ in its inequality when $e\ge0$ and
$(p^{-e}a,b)$ when $e<0$. The new lower bound is at least
$p^{-|e|}$ times the old one. Now take
$$
 \beta_{t,M}=\frac{p^t}{M+v},\qquad 0\le M<p^t,\quad p\mid M.
$$
If $p^t\nmid b$ then $|a\beta_{t,M}-b|_p=|b|_p$ and the product
is at least one. Otherwise put $b=p^t n$. The product is
$$
 H(a,p^t n)|n|\,|a-Mn-vn|_p .
$$
If $a-Mn\ne0$ this is at least $\sigma/2$, using
$H(a-Mn,n)\le2H(a,p^t n)$. If $a-Mn=0$ it is at least one.
All these $\beta_{t,M}$ thus work at the same positive constant.
They lie in the depth-$t$ ball about zero and give $p^{t-1}$
distinct residues at depth $2t$, since the valuation of the
difference is $t+v_p(M-M')$. Taking consecutive $t$ proves box
dimension $1/2$ and Assouad dimension one.

## 8. Audit of the elementary proof and quantitative inputs

I find no substantive gap in the qualitative argument in
[ENTROPY.md](ENTROPY.md) and [ELEMENTARY-DIMENSION.md](ELEMENTARY-DIMENSION.md).
Here are the checks needed to apply the path criterion to arbitrary
sector pairs and to keep the quantitative deduction separate.

### Finite paths

Write $\sigma\in(0,1]$ for a lower bound on $H(z)^2|rz|_p$ on
all nonzero integer columns for the rows under consideration.
The qualitative path criterion needs no other property of the
rows. Its two hypotheses can be verified directly.

* **Holes.** Take $a=\lfloor\log_p(1/\sigma)\rfloor$, $D=2a+1$.
  In a populated depth-$k$ parent select a row $r$. Pigeonholing
  gives $z$ of height at most $p^{(k+a)/2}$ killed at depth $k+a$.
  Write $z=p^l z_0$ with $z_0$ primitive at $p$. We have
  $H(z_0)^2|rz_0|_p\le p^{-l}$, so $l\le a$. Consequently the
  projective annihilator of $z_0$ is in the parent. Its descendant
  at depth $k+D$ cannot be occupied, since the product there
  would be at most $p^{a-D}<\sigma$. This argument also proves
  the finite version whenever the displayed height is available.
* **Collisions.** For length $n$, digit cap $A$ and $M=(A+1)^n$,
  take $N>D$ with $p^N>1024 M^8/\sigma^2$, choosing the least such
  $N$ for linear growth. In a fiber fixing both **projective**
  residues choose one actual starting row $r$ and one word
  matrix $P_0$. All $G_i=P_iP_0^{-1}$ lie in
  $\mathrm{SL}_2(\mathbb Z)$, have entries of size at most $2M^2$
  and satisfy $rG_i\equiv u_i r\bmod p^N$ for units $u_i$.
  Each column of $G_iG_j-G_jG_i$ is killed at depth $N$ and
  has height at most $16M^4$. It vanishes by the lower bound.
  If $\operatorname{tr}G_i=2s$ for $s=\pm1$, then
  $(G_i-sI)^2=0$ gives $(u_i-s)^2\equiv0\bmod p^N$ by primitivity.
  Thus the columns of $G_i-sI$ are killed at depth $\lceil N/2\rceil$
  and have height at most $3M^2$, forcing zero again.

If there is a nonscalar member the family is diagonal on its two
complex eigenlines. In the nonreal case the eigenvalues have
modulus one, so integral traces give at most ten possibilities.
In the real case choose one eigenline. The logarithms of absolute
eigenvalues on that line lie in an interval of length $O_A(n+1)$,
since the matrices and their inverses have entries at most $2M^2$.
Different values differ by at least $\log((3+\sqrt5)/2)$.
Indeed the ratio matrix has integral trace and determinant one,
and unequal absolute eigenvalues force absolute trace at least
three. At most two matrices have any specified absolute eigenvalue
on the chosen line. This proves an $O_A(n+1)$ collision bound.
Distinct digit words of the same length give distinct matrices,
as their images of the column $(t,1)$ with irrational $t>1$
recover the successive digits by taking floors and reciprocals.
This proof is an alternative to the sign switch in ENTROPY §6.

### Information accounting

All random variables can be taken on finite sets. The needed facts
are the entropy chain rule from expanding the logarithm of a joint
probability, and nonnegativity of relative entropy from
$\log u\le u-1$. In particular conditioning reduces entropy, and
vanishing mutual information is independence. Compactness of a
finite probability simplex suffices for ENTROPY (3), since the
missing-value condition is a finite union of closed faces.

At depth $k\ge D$, the input and output charts are determined by
the residues, and the unit derivative modulo $p^D$ is fixed by
$\mathcal C_k=(Y_k,Z_k,P(W)\bmod p^D)$. This follows from the
exact fractional linear difference formula and $2k\ge k+D$.
The translation requires the full matrix but is known given
$(Y_k,W)$. The bounded cost of revealing $P(W)\bmod p^D$ is
paid only once for the whole block.

With the notation in ENTROPY (4), conditional on $(Y_k,W)$ the
child maps are bijections. Therefore
$$
 I(X;B\mid\mathcal C_k)+I(X';B\mid\mathcal C_k)
 \ \le\ 2I(Y_{k+D};W\mid Y_k)+d_k(Z)-d_k(Y).
$$
For the first term use $H(X\mid\mathcal C_k)\le d_k(Y)$ and for
the second $H(X'\mid\mathcal C_k)\le d_k(Z)$. In both subtractions
one may further reveal $W$, after which the subtracted entropy
is $H(Y_{k+D}\mid Y_k,W)$. The difference of the two $d_k$
terms has no individual sign and is kept until adjacent blocks
cancel it. The depth increments sum to at most
$D I(Y_{N+D};W)$ by telescoping in residue classes modulo $D$.
In decoding the next digit $Y_{k+1}$ is known from $Y_N$ and the
preceding output digits give $Z_k$. This checks the direction
of the conditioning inequality in ENTROPY (5).

For a uniform long word the start residue and previous blocks
determine the current entrance residue. Thus the sum of the
entrance mutual informations is at most
$m\log P(n)-\log P(mn)+O(N+D)$. With $m=n$ this is $o(n^2)$ by
subadditivity for the factorial language, and the final boundary
cost $ND\log p$ is also $o(n^2)$. This proves the claimed zero
entropy without a stationary process or an external entropy theorem.

### Passage to the pair set

The ordinary real lower bound in §1 gives a common finite alphabet.
For each **fixed** $z$, sufficiently long prefix matrices $P_n$
give $|LP_nz|\le2H(z)/q_n\le\eta$ while $H(P_nz)\ge1$. This
proves the row lower bound $\sigma=\delta/4$ eventually for that
column. For a word occurring arbitrarily far out, one convergent
subsequence of the entrance rows suffices. All rows along the word
then converge and the bound passes separately for every fixed $z$,
with the same limit. The word can come from different input pairs
on different occurrences. At fixed block length the omitted words
have a common last possible starting index by finiteness, so tiling
after that index is uniform over the full family. These observations
justify the use of the path criterion for the real projection.

For a balanced basis $U$ of determinant $N=p^h$, both $U/\sqrt N$
and its inverse have bounded norm and $N^{-1}rU$ is primitive.
In a group with both real row directions known to
$\epsilon=N^{-6}$ one has $LA_i=s_iL+O(\epsilon)$ for
$A_i=U_iU_0^{-1}$. Choosing signs independently only changes the
bounded scalars $s_i$. The integer commutator columns of $NA_i,NA_j$
then have $H(z)|Lz|=O(N^4\epsilon)$, and the repeated-root
deviation columns have $O(N^2\sqrt\epsilon)$. Both tend to zero.
For common eigenlines and equal nonintegral trace norm $p^e$,
the two product traces $X,Y$ in ELEMENTARY-DIMENSION §4 satisfy
$|X+Y|_p=p^{2e}$ and $|XY|_p\le p^{2e}$. Hence one is integral
at $p$, and integral over $\mathbb Z$ as its denominator is a
power of $p$. The bounded ordinary traces give $O(1)$ possibilities
per $e$ and $O(h+1)$ in all. No splitting-field estimate is needed.

The common shift in ELEMENTARY-DIMENSION §5 is valid. At depth $h$
choose $q_j\ge2p^{h/2}/\eta$ uniformly by Fibonacci growth. This
time the row estimate holds simultaneously through height $p^{h/2}$,
so the shifted lattice is balanced. The shifted sector follows
from the inverse prefix bound used in §4 above. Its residue count
uses the already established real theorem. The prefix choices
also have subexponential count, and each prefix is invertible
modulo $p^h$. This proves the second projection without circularity.

### Quantitative version

For (12) I checked [DIRECTION-SEARCH.md §12](DIRECTION-SEARCH.md)
and [QUANTITATIVE-DIMENSION.md §§2–5](QUANTITATIVE-DIMENSION.md).
The missing-value argument and collision proof above fit their
finite height $R$. In the one-increment estimate, a unit difference
of translations has probability at least the mode error $q$.
The cyclic variation of the translated distribution gives
$q\le4p^{2D}e$. If the two off-mode probabilities sum to
$s<1/2$, their common modal output is unique and its complement
forces at least one off-mode input or output. Projecting to those
two binary indicators gives $q\log(1/s)\le e+2q\log2$ as claimed.
The mixture correction $r/L+\log2$ in (25) is valid because the
two boundary distributions share $L-1$ mixture terms. The entropy
of the exceptional component is at most $r$. These facts give
the contraction with the stated order of choosing the constants.

In the finite cut count the bounded reduction uses compactness
only after the remaining height tends to infinity. Each fixed
column then excludes rational limit endpoints, so the strict
continued-fraction reduction at the limit works on a neighborhood.
The finite reference inequalities are needed through height
$O(p^{2h})$ for the commutator test, covered by increasing the
linear height budget. The transformed cut retains the same
constant because the real product gains the determinant and
the $p$-adic evaluation loses it. Thus the two real words used
in the residue count really belong to the same finite family.
The longer comparison length $Jm$ and all height coefficients
are fixed before choosing the contraction block count $L$. At
interior cuts the strict error $|ax-b|<1$ gives $H(a,b)=|a|$
for $0\le x\le1$. The dyadic subdivision then gives the asserted
global inputs. This completes the audit at the level of a written
proof. It does not supply a Lean verification or a numerical value
of the power saving.

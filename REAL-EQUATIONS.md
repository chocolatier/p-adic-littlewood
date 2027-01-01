# Short real equations for a change of lattice basis

**Research draft.** This note improves the coefficient $3/4$ in
[the three real samples bound](THREE-REAL-SAMPLES.md) to $3/5$.
It is the real analogue of the adaptive matrix recovery in
[SHORT-EQUATIONS](SHORT-EQUATIONS.md). The calculations are finite
and have not been formalized.

## 1. Statement and coordinates

Use the finite cut conventions of [ANCHORS §1](ANCHORS.md#1-definitions).
In particular $0<C\le1/2$, $\sigma=C/2$, $A=\lceil1/C\rceil$
and $B_0=\log(2p(A+1)K/\sigma)$ for the reduction constant $K$
of [EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction).
Write
$$
 s\ge500B_0,\qquad T=Ms,\qquad M\ge1000
$$
with $M$ an integer. An interval of projective digits is
$[a,b)$ with integers $0\le a\le b$ and $b\log p\le6.21T$.
We write $Y[j]$ for the depth-$j$ row residue, with depth zero
trivial. At each cut assume the tests through $200T$. Denote by
$d(u)$ the log number of first crossings at continuant $e^u$
among cuts good through $4u$, as in
[SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant).

Fix one oriented short basis $U_c$ of the depth-$c$ lattice for
each residue $Y[c]$, taking $U_0=I$. The normalized basis and
its inverse have maximum entry at most $2/\sqrt\sigma$ by
the finite reduction. Given the parent $Y[a]$ use
$$
 N=p^{b-a},\quad R=\sqrt N,\quad h=\log R,\quad
 A_0=p^{-a/2}U_a,\quad V=U_a^{-1}U_b,\quad B=V/R .
$$
The columns of $V$ are integral by the inclusion of lattices,
$\det V=N$, $\det B=1$ and $A_0 B=p^{-b/2}U_b$.
Both $B$ and $B^{-1}$ have Frobenius norm at most $16K^2$.
Below $|\cdot|$ denotes Euclidean norm on vectors and on their
exterior powers, and Frobenius norm on matrices. We identify
two-by-two matrices with four-vectors in a fixed order.

Three cuts with the same deeper residue have this same $B$.
For the $i$-th cut the finite reduction at depth $b$ supplies
a matrix $R_i$ with integer entries bounded by $K$ and determinant
$\pm1$ such that
$$
 L_i A_0 B R_i=c_i L'_i,\qquad
 L_i=(\alpha_i,-1),\quad L'_i=(\alpha'_i,-1),\qquad
 (2K)^{-1}\le |c_i|\le2K .                                  \tag{1}
$$
This follows from the bounded normalized matrix and inverse
in [THREE-REAL-SAMPLES (4)](THREE-REAL-SAMPLES.md#3-a-canonical-basis-and-three-images).
For $b=0$ the assertion is immediate. Each transformed cut
is good through $200T-\log(2K p^{b/2})$, in particular through
$100T$. Specifying all $R_i$ costs $O(B_0)$ in log count.

We are given the first two successive crossing words at height
$T$ of each original slope. This specifies each $\alpha_i$ to
an interval of length $e^{-4T}$ and gives its first crossing at
$s$. A sample is successful if those three first $s$-crossings
are pairwise different and the first avoids at most two further
such crossing words specified by $Y[b]$ and the depths $a,b$.
The latter restriction is needed only in the plane case of §4.

**Recovery bound.** Given these original words, $Y[a]$, and
success, one can recover $Y[b]$ with log cost at most
$$
 \left(\frac{12h}{5\cdot2s}+O(1)\right)d(s)
             +O(B_0+\log(2+T)).                              \tag{2}
$$
The constants are absolute. In particular the leading term is
$\frac35 ((b-a)\log p/T)\,M d(s)$. The entropy implication
conditional on cases and parents is given in §6.

## 2. Reading and predicting an interval of real digits

Log precision $r$ for a slope means an interval of length at
most $e^{-r}$ containing it. Given such an interval at $r_0$
and $0\le r_0\le r_1\le4T$, one can obtain precision $r_1$ for
any transformed slope in (1) at log cost
$$
 \left\lceil\frac{r_1-r_0}{2s}\right\rceil d(s)+O(B_0).      \tag{3}
$$
For $r_0>0$ specify its first crossing at $r_0/2$. These
cylinders are disjoint in their interiors and have lengths at
least $e^{-r_0}/(2(A+1)^2)$, giving the $O(B_0)$ cost in the
given interval. For $r_0=0$ start from the empty word. Now
append the indicated number of first crossings at $s$. All
tests are available by the height allowance after (1). The
continuants multiply supermultiplicatively, so the final
cylinder has the required diameter. This short argument
applies also when the initial interval has been predicted
by the other samples.

On success the slopes $\alpha_i$ are separated by
$$
 \Delta_0=\sigma e^{-2s}/(4(A+1)^2)\ge e^{-3s}.              \tag{4}
$$
Indeed two distinct stopping cylinders have disjoint interiors
and the ordinary part of the cut test separates each slope
from its rational endpoints as in
[THREE-REAL-SAMPLES (5)](THREE-REAL-SAMPLES.md#3-a-canonical-basis-and-three-images).
Suppose that we have read all three transformed slopes to
precision $r+100s\le4T$, besides the original slopes and
the matrices $R_i$. These data give a matrix $B_r$ with
$$
 \min_{\pm}|B_r\mp B|\le e^{-r-50s}.                          \tag{5}
$$
One can take any compatible matrix from successful realizations,
or any compatible matrix satisfying the separation (4).
Indeed the interpolation estimate in the cited calculation
gives a bound $960K^5e^{-r-100s}/\Delta_0^2$ in maximum entry
norm for the difference, up to sign, of the normalized
matrices $A_0B$. Multiplication by $A_0^{-1}$ and passage
to Frobenius norm give (5). The signs in (5) can be chosen
separately at different stages since all the tests below use
absolute values or projective directions.

We also use the following converse observation. If a known line
in the four-dimensional matrix space has distance at most
$\delta$ from $B$, projecting $B$ to that line gives a
representative with norm at most $16K^2$. Inserting it instead
of $B$ in (1), with the original slope known to precision
$4T$, changes the left row by at most
$$
 100 K^4(\delta+e^{-4T}).
$$
When this error is below $1/(4K)$ the resulting ratio giving
$\alpha'_i$ has error at most $800K^5(\delta+e^{-4T})$ by
the lower bound in (1) and $|\alpha'_i|\le1$. The ratio
depends only on the line. This gives a predicted interval of
length at most $e^s(\delta+e^{-4T})$ whenever
$\delta+e^{-4T}\le e^{-2s}$.

## 3. Adaptive choice of precision

For $h<1000s$ one may read all three outputs to precision
$h+101s$. The integer entries of $V$ and (5) recover it up
to sign, which determines its lattice and hence $Y[b]$.
This costs $O(d(s)+B_0)$ by (3). Suppose henceforth that
$h\ge1000s$. For $r$ a nonnegative multiple of $s$ define
$$
 \mathcal N_r(B)=\{v\in\mathbb Z^4:
      |v|\le e^{h-r},\quad |v\cdot B|\le e^{h-2r}\}.
$$
Rank is dimension of the real span. Set
$$
 n_0=s\left\lceil\frac{4h/5+30s}{s}\right\rceil,\qquad
 n=\min\{r\in s\mathbb Z:r\ge n_0,\
                     \operatorname{rank}\mathcal N_r(B)\le1\}.
$$
In particular $n\le h+s$ since the set has no nonzero member
when $r>h$. All required precisions through $n+100s$ fit under
$4T$ by $h\le3.105T$ and $M\ge1000$.

### Enough precision for exact recovery

If all three transformed slopes have been obtained through
$n+100s$, the remaining choices for $Y[b]$ are at most two.
Compare the true $V$ with any other compatible integral matrix
after choosing the closer sign. By (5), or its pairwise proof,
their difference $J$ satisfies $|J|\le e^{h-n}$. The common
determinant gives
$$
 \operatorname{tr}(\operatorname{adj}(B)J)=-\det J/R .
$$
The left side is a linear form in $B$ whose coefficients are
a signed permutation of the entries of $J$. Its absolute value
is at most $|J|^2/R\le e^{h-2n}$. Thus all such differences
lie in one line, by the rank condition. A line intersects the
determinant locus in at most two points unless it lies in it.

To exclude the latter case we rule out a nonzero singular $J$.
Choose a primitive integral column $z$ in its kernel with
$|z|\le|J|$, using a nonzero row. Since $V$ and $V+J$ have
the same determinant and agree on $z$, $Vz$ is parallel to
the image of $J$. The gcd of its entries divides
$|\det V|=p^{b-a}$ by primitivity of $z$. Write $Vz=p^e w$
with $w$ primitive, $0\le e\le b-a$ and $|w|\le|J|$ by a
nonzero column of $J$. Since $U_a Vz=U_b z$ belongs to
$\Lambda_b$, we have $U_a w\in\Lambda_{b-e}$. The signed
test at the original cut gives
$$
 \sqrt{\sigma}\,p^{(b-e)/2}\le H(U_a w)
        \le 4Kp^{a/2}|J|,\qquad
 p^e\le|Vz|\le16K^2 R|J|.
$$
The tested height is available since $b\log p\le6.21T$.
Combining the inequalities gives
$$
 R\le (256K^4/\sigma)|J|^3 ,
$$
which is impossible for $|J|\le e^{h-n}$ and $n\ge4h/5+30s$.
This proves the assertion about the final ambiguity. It also
handles the case $a=0$ by $U_0=I$.

For $n=n_0$ simply read all three outputs to $n+100s$.
Their total log precision is at most $12h/5+O(s)$, as
required by (2)–(3). In the remaining case there are at least
two independent normals one step earlier. We show that most
of the other two outputs after an initial segment can then
be predicted.

## 4. Recovering a line and a plane from approximate equations

Assume $n>n_0$ and put
$$
 n'=n-s,\qquad \ell=h-n',\qquad H=e^\ell .
$$
We have $n'\ge n_0$, so $n'-4\ell\ge150s$. Take independent
$v_1,v_2\in\mathcal N_{n'}(B)$ by a fixed rule and write
$$
 |v_1\wedge v_2|=H^2 e^{-m},\qquad 0\le m\le2\ell.
$$
The lower bound on the norm of the wedge is one by integrality.
Let $\mathcal P$ be the plane orthogonal to $v_1,v_2$. The
variables $n',m$ and the plane are functions of the actual
matrix $B$. We will transmit only a bounded number of rounded
depths, with no need to transmit the normals or the plane.

Use the true sets of normals of fixed size $H$,
$$
 \mathcal A_r=\{v\in\mathbb Z^4: |v|\le H,\quad
                         |v\cdot B|\le H e^{-r}\}.
$$
All ranks and choices of depths below use these true sets.
Write $\lceil x\rceil_s=s\lceil x/s\rceil$ and similarly for
the floor. Put
$$
 j_0=\lceil4\ell-m+10s\rceil_s,\qquad
 j_1=\lfloor n'-m-10s\rfloor_s .
$$
These satisfy $0<j_0<j_1<n'$. Both selected normals belong
to $\mathcal A_r$ for $r\le j_1$. Let $j$ be the first
multiple of $s$ in $[j_0,j_1]$ where the rank of
$\mathcal A_j$ is two, or $j_1$ if there is none. The first
transformed slope is always read through $n+100s$.

### The first segment and a possible gap

If $j=j_0$, read the two other transformed slopes through
$j+100s$. Suppose next that $j>j_0$. Take a third vector
$v_3\in\mathcal A_{j-s}$ independent of the pair, and write
$$
 |v_1\wedge v_2\wedge v_3|=H^3 e^{-d},\qquad m\le d\le3\ell .
$$
Use the precisions
$$
 l=\lceil4\ell-d+10s\rceil_s\le j_0,\qquad
 g=j-s-(d-m)\ge4\ell-d+10s.
$$
Read the other two transformed slopes through $l+100s$.
The matrix $B_l$ from (5) determines the span of the triple.
Indeed form the visible set
$$
 \{v\in\mathbb Z^4: |v|\le H,\quad |v\cdot B_l|\le2H e^{-l}\}.
$$
It contains the triple since $l\le j-s$ and (5) holds.
If $v_4$ belongs to it then $|v_4\cdot B|\le3H e^{-l}$.
Expanding the determinant of the four vectors along the
unit direction of $B$, using $|B|\ge1$, gives
$$
 |\det(v_1,v_2,v_3,v_4)|
 \le H^4(2e^{-n'}+e^{-(j-s)-m}+3e^{-l-d})<1.                \tag{6}
$$
Here the cofactor for $v_3$ has size at most $H^3 e^{-m}$
and that for $v_4$ at most $H^3e^{-d}$. The determinant is
an integer, so the visible set has rank exactly three.

Its orthogonal line has distance at most
$$
 2e^{-n'+d}+e^{-(j-s)+d-m}\le3e^{-g}
$$
from $B$. In fact the orthogonal projection of $B$ onto the
span of the triple is the sum of $(v_i\cdot B)$ times the
dual vectors in the span. Their norms are the areas of the
opposite pairs divided by the norm of the triple wedge, by
the base times height formula. This proves the displayed
bound using $j\le n'-m$.

The observation after (5) predicts the remaining slopes to
precision at least
$$
 r_0=\max(0,\lfloor g-10s\rfloor_s).
$$
Use (3) from the better of $r_0$ and $l+100s$ through
$j+100s$. The total precision paid per remaining slope
through this stage, including the first segment, is at most
$$
 l+100s+j+100s-r_0\le4\ell-m+O(s).
$$
For $j=j_0$ the direct reading has the same bound. The use
of $4\ell-d$ in (6) is important for cancelling the loss
$d-m$ in the line prediction.

### The plane and the last segment

If $j=j_1$ we can read the remaining digits directly through
$n+100s$ at an additional cost of at most $m+O(s)$ in
precision per slope. Suppose $j<j_1$. All three transformed
slopes are now known through $j+100s$. Form the visible set
$$
 \{v\in\mathbb Z^4: |v|\le H,\quad |v\cdot B_j|\le H e^{-j}/2\}.
$$
This set contains $v_1,v_2$ since $n'-j\ge10s$, and lies
inside $\mathcal A_j$ by (5). It has rank exactly two and
its orthogonal plane is $\mathcal P$. Thus the plane is
recovered from the data. The projection $B_*$ of $B$ onto
$\mathcal P$ satisfies
$$
 |B-B_*|\le2e^{-n'+m},                                      \tag{7}
$$
by the same dual-vector argument for the pair.

Take any canonical orthonormal basis $U_1,U_2$ of $\mathcal P$
as matrices. For $L_x=(x,-1)$ put
$$
 D(x)=\det\begin{pmatrix}L_x A_0 U_1\\L_x A_0 U_2\end{pmatrix}.
$$
At least one coefficient of this quadratic polynomial has
absolute value at least $e^{-7s}$. To check this, one may
rotate the orthonormal basis since the polynomial changes
at most by a sign. Take the first vector $U_1=B_*/|B_*|$.
By (7), $\det B=1$, $|B|\le16K^2$ and $n'-m\ge150s$,
we have $|\det B_*|\ge1/2$ and $|\det U_1|\ge e^{-3s}$.
Put $F=U_2 U_1^{-1}$. Then $|F-cI|\ge1$ for every real
$c$ since $|(F-cI)U_1|=|U_2-cU_1|\ge1$. Thus one of the
coefficients $F_{12},F_{22}-F_{11},-F_{21}$ of
$z\mapsto\det(z,zF)$ on row vectors has absolute value at
least $1/2$. Composing with $A_0$ and multiplying by
$\det U_1$ gives the homogeneous polynomial defining $D$.
Undoing that substitution increases the largest coefficient
by at most $6|A_0^{-1}|^2\le e^{2s}$. Evaluation at $(x,-1)$
keeps the absolute sizes of the three coefficients, proving
the stated lower bound.

Exclude for the first sample the crossing words at $s$
containing an eligible slope with $|D(x)|\le e^{-20s}$.
There are at most two. Indeed three slopes from distinct
such words satisfy (4). Quadratic interpolation then bounds
every coefficient by $6e^{6s}e^{-20s}<e^{-7s}$.
Eligibility only needs the ordinary finite test used in
(4), so the exclusion depends on $B$ and the parent, and
not on the three sampled slopes.

On success the map
$$
 (c_1,c_2)\longmapsto
    L_1 A_0(c_1 U_1+c_2 U_2)R_1
$$
is invertible with determinant of absolute value at least
$e^{-20s}$. Replacing $\alpha_1$ by any recorded approximation
in $[0,1]$ at precision $4T$ leaves the determinant at least
$e^{-20s}/2$, since the map and its derivative in the slope
have norm at most $e^s$. The inverse then has norm at most
$e^{22s}$. Apply this approximate inverse to the observed
first transformed row $(\widetilde\alpha'_1,-1)$ at precision
$n+100s$. The resulting line in $\mathcal P$ has distance
at most $e^{-n'+m+26s}$ from $B$. Indeed applying the
approximate map to $B_*$ gives $c_1^{\rm row}(\widetilde\alpha'_1,-1)$ with error at most
$$
 e^{3s}(e^{-n'+m}+e^{-4T}+e^{-n-100s}),
$$
where $c_1^{\rm row}$ denotes the first scalar of (1).
This follows by (7) and the entry bounds in (1). Applying
the approximate inverse and then (7) gives the claim.

The line predicts the other two transformed slopes through
$r_2=\lfloor n'-m-40s\rfloor_s$ by the observation after
(5). Use (3) from the better of this prediction and the
precision already obtained, up to $n+100s$. The additional
precision is at most $m+O(s)$ per slope. This proves the
same cost as for the case $j=j_1$.

## 5. Total precision and side information

Each of the last two samples has used precision at most
$4\ell-m+O(s)+m+O(s)=4\ell+O(s)$. Including the full first
sample, the total is at most
$$
 n+8\ell+O(s)=8h-7n+O(s)\le12h/5+O(s).
$$
This also bounds the direct readings of §3. The remaining
ambiguity costs at most one bit by the determinant argument.
There are only a bounded number of precision intervals and
discrete branches. We can specify the branch, $n,j,l,r_0,r_2$
when applicable, and the other rounded endpoints, at log cost
$O(\log(2+T))$. All of them are multiples of $s$ of size
$O(T)$, or endpoints already fixed by $h,s$. In particular
no exact real number such as $d$ or $m$ is transmitted.
Together with (3) and the matrices $R_i$, this proves (2).
All predicted intervals are computed from the preceding
observations, and the proof of (3) bounds their costs even
when a predicted interval overlaps what was already read.

## 6. Conditional entropy consequence

Here is the precise version for use in
[MULTISCALE §1](MULTISCALE.md#1-an-experiment-with-two-scale-parameters).
Use the experiment at one fixed pair of scale parameters and
write $h_{\max}$ for the largest row depth there, to distinguish
it from $h=(b-a)\log p/2$ above. There are $t$ successive
crossing words $W_i$ at $T$, and boundary rows $Y_i$, all
good through $2tT$ with $t\ge100$. Write
$$
 \begin{gathered}
 \mathcal F_i=(Y_0[h_{\max}],W_0,\ldots,W_{i-1}),\qquad
 e_i=d(T)-H(W_i\mid\mathcal F_i),\\
 \mathcal D=M d(s)-d(U)/t,\qquad
 \Delta=t\mathcal D+r+r_*,\qquad E=B_0+\log(2+U),
 \end{gathered}
$$
where $U=tT$, $r=20d(T)+O(E)$ bounds the logarithm of the
support of each $Y_i[h_{\max}]$, $r_*$ is the initial entropy
loss, and $H(W_0,\ldots,W_{t-1})\ge d(U)-r_*$.
We use $d(U)\le td(T)\le tM d(s)$, so $\sum_i e_i\le\Delta$.
This allows the changed initial basis in MULTISCALE and the
original experiment of SHORT-EQUATIONS with $r_*=0$.

Let $J_i$ be a function of $W_i$ of entropy $O(E)$.
Write $H_{ij}$ for entropy given $J_i=j$ and
$p_{ij}=\Pr(J_i=j)$. Select an interval $[a,b)$ of depths
in $[0,h_{\max}]$ for each $i,j$, allowing empty intervals.
Assume $h_{\max}\log p\le6.21T$. Then
$$
 \boxed{\begin{aligned}
 &\sum_{i,j}p_{ij}H_{ij}(Y_i[b]\mid Y_i[a])\\
 &\quad\le\sum_{i,j}p_{ij}
     \left(\frac35\frac{(b-a)\log p}{T}+O(1/M)\right)d(T)
                 +O_M(\Delta+tE).
 \end{aligned}}                                                \tag{8}
$$
The first implicit constant is absolute.

For $i<t-1$ work conditional on the case and the parent at
$a$, then draw three independent copies of the actual finite
experiment given the deeper $Y_i[b]$ and the case. For each
sample the two-word record $Q_i=(W_i,W_{i+1})$ gives the
original slope information required for (2). By conditional
independence the information in the three records about the
deeper residue is bounded by three times that in one such
record. The parent is a projection of the deeper residue and
the depths are functions of the case. Thus the total charge
for this information is at most
$$
 3\sum_{i<t-1} I(Y_i[h_{\max}];Q_i\mid J_i)
 \le3\sum_{i<t-1} I(Y_i[h_{\max}];Q_i)
 \le6\Delta .
$$
The first inequality uses that $J_i$ is a function of $Q_i$.
For the last, $Y_i[h_{\max}]$ is determined by $\mathcal F_i$
and each $I(Y_i[h_{\max}];Q_i)$ is at most $e_i+e_{i+1}$ by
the chain rule.

Let $V_i$ be the first smaller crossing at $s$. Each $W_i$ is
determined by $V_i$ and $M-1$ further crossings at $s$, by
[the splitting rule](THREE-REAL-SAMPLES.md#2-splitting-at-real-valued-heights).
It follows that
$$
 \sum_{i<t}\{d(s)-H(V_i\mid Y_i[h_{\max}],J_i)\}
 \le\Delta+\sum_{i<t}H(J_i).
$$
Indeed $\sum_i(d(s)-H(V_i\mid\mathcal F_i))\le\Delta$
by the same rule and the lower bound on the joint word
entropy. Replacing the full depth by the requested depth
$b$ in each case only decreases the averaged deficit.

Given the deeper residue and the case, write $\pi$ for the
largest mass of one $V_i$. The bad sample probability is at
most $5\pi$ by the three pair comparisons and the two
excluded classes for the first sample. Splitting off a mode
gives
$$
 \pi\,d(s)\le\log2+d(s)-H(V_i\mid\text{this conditioning}).
$$
Announce failure with one bit and use the whole residue on
failure. Its log cost is at most $r\le20M d(s)+O(E)$, so the
total cost of failure is $O_M(\Delta+tE)$ including the bits.
This argument permits the excluded classes to depend on
the unknown residue. When $d(s)=0$ the support bound already
gives the claim.

On success use (2), which costs at most
$$
 \left(\frac35\frac{(b-a)\log p}{T}+O(1/M)\right)M d(s)+O(E).
$$
As $M d(s)\le d(T)+\mathcal D$ and $t\mathcal D\le\Delta$,
we obtain (8), paying at most $r$ for the unused last block.
The construction only uses conditional laws of the finite
experiment. No assumption is made about independent
occurrences along any one continued fraction.

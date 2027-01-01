# Recovering the word at a variable projective depth

The [combined bound in §5](#5-using-the-same-argument-for-the-real-basis) gives every exponent below $18/11$. Sections 1–4 first prove the intermediate $9/8$ bound using a simpler real estimate.

**Research draft.** Here is a refinement of [SHORT-EQUATIONS §2](SHORT-EQUATIONS.md#2-recovery-using-short-equations) for the [multiple-scale argument](MULTISCALE.md). At each depth we ask which short linear equations the matrix satisfies. The first depth at which at most one equation remains tells us where to stop sampling. Together with [Fourier projection](SPECTRAL-TRUNCATION.md) this gives the proposed bound
$$
 \boxed{\qquad
 (\log\log Q)^\xi\min_{1\le b\le Q} b|b|_p\|b x\|\ \longrightarrow 0
 \quad(0\le \xi<9/8)
 \qquad}                                                       \tag{1}
$$
outside a common Hausdorff-dimension-zero set, simultaneously for all primes. There is also a finite cover and a packing-dimension conclusion in §4. These are mathematical drafts, separate from the Lean results for a fixed lower bound.

## 1. Selecting the depth

Use the parameters of [MULTISCALE §1](MULTISCALE.md#1-an-experiment-with-two-scale-parameters). At a block of height $T=Ms$ let $P=P(W)$ be the matrix of its first crossing. Its largest entry is at most $H_*=(A+1)e^T$. As before set
$$
 k=\left\lceil (6s+50B_0)/\log p\right\rceil,\qquad b_0=3k+2.
$$
For every integer $v\ge1$ put
$$
 H_v=\lfloor 2H_*p^{-v}\rfloor,\qquad
 \mathcal N(v)=\{u\in\mathbb Z^4:\|u\|_\infty\le H_v,\
                    u\cdot P\equiv0\bmod p^v\}.
$$
Use the same ordering of the four entries in all dot products. Define
$$
 n_0=\left\lceil(4T/5+100B_0)/\log p\right\rceil,\qquad
 n_*=\min\{v\ge1:p^v>2H_*\}.
$$
Let $n$ be the **first** integer $v\ge n_0$ with $\operatorname{rank}_{\mathbb Q}\mathcal N(v)\le1$. It exists since $H_{n_*}=0$, and $n_0<n_*$. All the parameters selected by the word cost $O(B_0+\log(2+T))$ in log count.

Use the common input depth
$$
 h=n_*+b_0+(L+3)D.
$$
In [MULTISCALE](MULTISCALE.md) this changes the estimate $h\log p<T$ to $h\log p\le(1+20/M)T<2T$. The support bound (3) there is unchanged, as the relevant proof permits $6.21T$. In (5) the range of absolute depths is now at most $3B_*$ and the count of pairs per depth is at most $2T/\log p$, changing only an absolute factor. The group decoding uses starting depths $v<n_*+b_0$ with the same overlap count. All required tests are available.

Given $P\bmod p^n$ up to sign and the determinant sign, the word costs a bounded number of further bits. Indeed choose the lift sign separately and apply [the rank-one argument](SHORT-EQUATIONS.md#rank-at-most-one) with $H=H_n$. A difference of two same-sign determinant matrices in the same residue is $p^n J$ with $\|J\|_{\max}\le H_n$. Hence it gives a normal in $\mathcal N(n)$. The singular case is excluded by $2H_n^2e^{-T}<\sigma$ (or $J=0$ when $H_n=0$). There are at most two remaining candidates. The sign choices and final ambiguity may depend on the observations, and are not included in the word-determined case.

Three histories are sampled independently conditional on $W$, as in [MULTISCALE §3](MULTISCALE.md#3-the-information-estimate-with-the-past-available). Suppose the three inputs are pairwise distinct projectively modulo $p^k$. We can recover the projective class of $P$ through any depth $v$ if all three outputs are given through $v+b_0$, by quadratic interpolation. The surplus of two digits after interpolation also gives the matrix up to sign modulo $p^v$ when its determinant sign is specified, including for $p=2$.

If $n=n_0$, read the three outputs through $n+b_0$ and finish. The sum of read lengths, multiplied by $\log p/T$, is at most $12/5+O(1/M)$. The point is to achieve the same cost also when more than one short equation persists past $n_0$.

## 2. Two equations and a third one at a lower precision

Suppose $n>n_0$. Put
$$
 N=n-1,\qquad H=H_N\ge1,\qquad
 a=\lceil\log_p(16H)\rceil .
$$
Then $N>4a+1$ and
$$
 a\log p\le T-N\log p+O(B_0).
$$
Indeed $a\log p\le T-N\log p+\log(32p(A+1))$ and $N\ge n_0$. In this section use the **fixed** bound $H$ even as precision varies, writing
$$
 \mathcal N_j=\{u:\|u\|_\infty\le H,\ u\cdot P\equiv0\bmod p^j,\ u\in\mathbb Z^4\}.
$$
The rank at $N$ is at least two, by minimality of $n$. Choose two independent vectors $v_1,v_2$ there with the smallest possible $p$-valuation $m$ of the gcd of the six two-row minors. Write
$$
 R=4a-m,\qquad b=N-m,\qquad 0\le m\le 2a,\qquad R<b .
$$

Read the entire **first** output through $n+b_0$. We will show that for each of the other two samples a total length at most $4a+O(k+1)$ suffices. All intervals are prescribed by the word in advance, though some intermediate output parents are recovered only after observing other intervals.

### Learning a plane, or reaching depth $b$

If the rank at $R$ is two, read all three outputs through $R+b_0$. The plane $S=\operatorname{span}_{\mathbb Q}\mathcal N_N$ is then known, being the span at $R$. Otherwise let $j$ be the first depth in $(R,b]$ at which rank is two, or $b$ if no such depth exists. Choose $v_3\in\mathcal N_{j-1}$ independent of $v_1,v_2$. Put $d$ equal to the valuation of the gcd of the four three-row minors. As in [the normal calculation](SHORT-EQUATIONS.md#rank-at-least-two), the primitive normal $F$ to this triple satisfies
$$
 m\le d\le3a,\qquad P\sim F\bmod p^g,\qquad g=j-1-(d-m).
$$
Indeed each component of the wedge with the signed minor vector is divisible by $p^{\min(N,j-1+m)}=p^{j-1+m}$. Here $\sim$ denotes equality up to a unit.

We can identify the rational line of $F$ at the shorter precision
$$
 l=4a-d\le g .
$$
In fact all three vectors belong to $\mathcal N_l$. For any $w\in\mathcal N_l$ consider the integer determinant with rows $v_1,v_2,v_3,w$. Replace a column by the product of the four-row matrix with the column of entries of $P$, choosing an index where the entry of $P$ is a $p$-unit. This multiplies the determinant by that unit. Expansion down this column shows divisibility by
$$
 p^{\min(N,\ j-1+m,\ l+d)}=p^{4a}.
$$
The terms using the first two dot products have valuation at least $N$. The term using $v_3$ contains a minor with the first two rows, and the last term contains a minor of the triple. But the absolute determinant is at most $24H^4<p^{4a}$. It must vanish. Thus $\mathcal N_l$ has rank exactly three, so its span determines $F$ up to sign. The decoder does not need any of the chosen vectors.

Read the other two outputs through $l+b_0$ and use the resulting projective matrix at $l$ to compute $\mathcal N_l$. The predicted $F$ gives both outputs through $g$, since it is projectively equal to $P$ there. Now read just the digits from $g$ to $j+b_0$. The total length for each of the other two samples up to this stage is at most
$$
 l+b_0+j+b_0-g=4a-m+1+2b_0 .
$$
Overlaps may be read once. The projective matrix at $j$ is recovered. Either $j=b$, or the plane $S$ is known from the rank-two span at $j$.

### Restoring the last digits

When the plane is known, the two true normals annihilate $P$ modulo $p^N$. Their saturation therefore annihilates $P$ modulo $p^{N-m}=p^b$. As proved in [SHORT-EQUATIONS, a single image](SHORT-EQUATIONS.md#a-single-image-on-a-known-plane), within this integral two-dimensional solution space the first sample gives $P$ projectively through $b-3k$, except when the input is in at most two projective classes modulo $p^k$ determined by the plane. Mark those cases as failures. If $j=b$, the same projective precision is already available without the extra test. All failure costs are covered by the modal estimate in [MULTISCALE §3](MULTISCALE.md#3-the-information-estimate-with-the-past-available).

Use this matrix to predict the second and third outputs through $b-3k$. For each of them read the last interval up to $n+b_0$. This costs at most
$$
 (n+b_0)-(b-3k)=1+m+b_0+3k
$$
digits. Thus the earlier saving of $m$ digits pays for the loss in saturation. We now have all three outputs through $n+b_0$ and hence the required matrix up to sign through $n$. Section 1 finishes the recovery without transmitting any part of the word beyond the short records for the entropy estimate.

## 3. Cost of recovery

There are at most seven requested intervals, including the full first output. In the second case the total length times $\log p/T$ is at most
$$
 \frac{(n+8a+O(k+1))\log p}{T}
 \le 8-7\frac{N\log p}{T}+O(1/M)
 \le \frac{12}{5}+O(1/M).                                    \tag{2}
$$
The same bound held in the first case. All auxiliary integer choices are depths of order $O(T)$, or taken from a bounded set. In particular, the actual normals, their span and the terminal residue of the word are never recorded at full cost. One can order the choices deterministically to make all case labels and requested interval endpoints functions of the word. The final ambiguity bits and the failure bit are sent separately.

The input entropy estimate in [MULTISCALE (9)](MULTISCALE.md#4-summation-and-contraction) uses the three-real-sample coefficient $3/4$. Combining it with (2), the coefficient before the small overheads is
$$
 \frac{12}{5}\cdot\frac34\,\beta=\frac95\beta .
$$
This is strictly less than one for every $\beta<5/9$.

## 4. Consequences for the rate

Fix any $0<\tau<1/9$. Replace the constants in [MULTISCALE §§2–3](MULTISCALE.md#2-omitted-classes-and-a-bound-for-exceptional-blocks) by
$$
 \gamma=0.15,\qquad \gamma'=0.20,\qquad
 0<\eta<1/9-\tau,\qquad (1+\tau+\eta)/2<\beta<5/9 .
$$
The exception bound there uses just $\gamma<\gamma'<1$. The rich-class calculation requires $\tau+\eta<\gamma$. At each translation node with $m'$ children, to distinguish this number from the valuation $m$ above, we have
$$
 x=\frac{\log m'}{\log q}\le \frac{1+\tau+\eta}{2}.
$$
For rich depths this follows from the energy estimate on the omitted classes. For other depths it follows from $m'\le q^{\gamma'}$ on the unmarked outcomes with fixed history.

Use [SPECTRAL-TRUNCATION (2)](SPECTRAL-TRUNCATION.md#1-setup-and-conclusion) in place of MULTISCALE (8). Its assumptions hold with $s_*=2^{-16}q^{-1+\tau}$ by the pairwise Hellinger bounds. Uniformly at every node,
$$
 H_d\ge\min\{1,x+(1-\tau)/2\}\log q-O(\log\log q+1).
$$
The ratio of $x$ to the minimum is at most $(1+\tau+\eta)/2$ since it is increasing. Consequently $\log m'\le\beta H_d$ for all sufficiently large $q$. This proves (7) there with the new $\tau,\beta$. Taking $L,M$ large enough depending on the gap from $5/9$ gives a genuine contraction by (2). Equations (11)–(12) of MULTISCALE now give an exponent $\kappa\gg_\tau q^{-1+\tau}/\log^4 q$ with a uniform additive error tending to zero.

For each fixed $0\le\xi<9/8$ choose $\tau<1/9$ so that $(1-\tau)\xi<1$. For each fixed $c>0$ the set
$$
 \{x\in[0,1]:m_p(x,Q)\ge c/(\log\log(e^e Q))^\xi\}
$$
is covered by $Q^{o(1)}$ intervals of length $Q^{-2}$, by [the deduction from (12)](MULTISCALE.md#4-summation-and-contraction). It follows by summing over dyadic $Q$ and using monotonicity that (1) holds off a set of Hausdorff dimension zero. The set with positive weighted liminf over single denominators has packing dimension zero by countably many all-denominator lower bounds, each of upper box dimension zero. The two assertions use countable unions over primes, reciprocal positive integer constants and exponents increasing to $9/8$. This does not establish an assertion at the endpoint $9/8$.

## 5. Using the same argument for the real basis

There is a further improvement by applying the short equations method also to the **real** observations. [REAL-EQUATIONS §§1–5](REAL-EQUATIONS.md) does this for the relative lattice matrix $U_a^{-1}U_b$ of determinant $p^{b-a}$. It uses the same adaptive rank change at four fifths of the logarithmic size, replacing valuations of minors by sizes of exterior products. Its [conditional entropy bound (8)](REAL-EQUATIONS.md#6-conditional-entropy-consequence) replaces $3/4$ by $3/5$ on every requested interval. It permits the same case labels and initial entropy loss as in MULTISCALE. Only this coefficient and the constants in the error change in [MULTISCALE (9)](MULTISCALE.md#4-summation-and-contraction).

Consequently the proposed strengthened conclusion of this note is
$$
 \boxed{\quad 0\le\xi<18/11\quad\text{in (1) and the finite and packing statements of §4}.\quad}
$$
Indeed fix $0<\tau<7/18$, take $0<\eta<7/18-\tau$ and choose
$$
 \gamma=0.41,\quad\gamma'=0.45,\quad
 \frac{1+\tau+\eta}{2}<\beta<\frac{25}{36}.
$$
We still have $\tau+\eta<\gamma<\gamma'<1/2$. The proof in §4 of $\log m'\le\beta H_d$ therefore applies unchanged. At the two rank stages the product of the coefficients is now
$$
 \frac{12}{5}\cdot\frac35\,\beta=\frac{36}{25}\beta<1.
$$
The small overheads can be absorbed by first taking $L$, then $M$ sufficiently large for the fixed $\beta$. Thus for every $0\le\xi<18/11$ one can take $\tau$ with $(1-\tau)\xi<1$ and use [MULTISCALE (12)](MULTISCALE.md#4-summation-and-contraction). The same proof even gives the finite cover for positive functions $c(Q)\le1/2$ satisfying $\limsup \log(1/c(Q))/\log\log\log Q<18/11$. A bounded subsequence of $q$ uses the fixed-constant argument. There is no assertion at equality.

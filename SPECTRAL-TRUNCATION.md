# Entropy of the child digits from a Fourier projection

**Research draft.** This improves the local entropy estimate in
[MANY-HOLES §3](MANY-HOLES.md#3-translation-entropy-when-many-zeros-occur).
The calculation is finite and the constants below are explicit.

## 1. Setup and conclusion

Let $q=p^D\ge3$ be a prime power, let $Z$ be a random residue
with at least $d+D$ digits and write $Z[j]$ for its first $j$
digits. Put
$$
 f_r(x)^2=\Pr(Z[d+D]=r+p^d x),\qquad f_r\ge0,
 \qquad 0\le r<p^d,\quad x\in\mathbb Z/q .
$$
Let $\mathcal A\subset\mathbb Z/q$ have $m\ge2$ elements including
zero and a unit $u_0$. With $e(y)=\exp(2\pi i y)$ use the
unitary Fourier transform for counting measure on $\mathbb Z/q$,
and put
$$
 \lambda_j=|e(ju_0/q)-1|^2+
   \frac1m\sum_{c\in\mathcal A}|e(jc/q)-1|^2,\qquad
 \mathcal E(f)=\sum_j\lambda_j|\widehat f(j)|^2.
$$
Assume
$$
 \sum_r \mathcal E(f_r)\le8s_*,\qquad
 s_*>0,\qquad u=\sqrt{8s_*}\log q\le1/2.                      \tag{1}
$$
For example suppose the original translates of the law of $Z$
are pairwise within squared Hellinger distance $4s_*$, agree
on their shift modulo $p^d$, and subtracting one shift and
dividing by $p^d$ gives the residues $\mathcal A$ modulo $q$.
Projection to $d+D$ digits and Parseval give the energy bound
in (1). This applies at each branching node of the translation
tree, and a fixed unit multiplying the original input preserves
the conditional entropies.

We claim
$$
 \boxed{\displaystyle
 H_d:=H(Z[d+D]\mid Z[d])
 \ \ge\
 \log\frac{q}{1+6u q/m}-1-\log2.}                            \tag{2}
$$
There is no missing-class assumption in (2). The inequality
uses only the group of shifts and their distances. In particular
it holds for a group of shifts selected by an extra history,
with $H_d$ still computed in the original law used for the
distances.

## 2. Number of retained frequencies

For $0<x\le1/2$ put $S_x=\{j:\sqrt{\lambda_j}\le x\}$. We have
$$
 |S_x|\le1+6xq/m,\qquad
 \sum_{0<\lambda_j\le1/4}\lambda_j^{-1}\le60q^2/m^2.           \tag{3}
$$
For clarity, the argument from
[EFFECTIVE-ENTROPY §4](EFFECTIVE-ENTROPY.md#sharper-rank-bound-by-addition-of-low-frequencies)
is included here. The square root of $\lambda_j$ is subadditive
in $j$ by the triangle inequality for the vector of character
differences, since multiplication by a character has modulus
one. Put $l=\lfloor1/(2x)\rfloor\ge1/(4x)$. The $l$-fold sumset
of $S_x$ lies in $S_{1/2}$. After multiplying by the unit $u_0$,
the centered representatives of $S_x$ lie in $[-qx/4,qx/4]$ by
$|e(y)-1|\ge4\|y\|$. Their $l$-fold sums have no wraparound.
The integer sumset inequality $|A+B|\ge |A|+|B|-1$ therefore
gives $1+l(|S_x|-1)\le|S_{1/2}|$. For $j\in S_{1/2}$ the
average of $e(jc/q)$ over $\mathcal A$ has real part at least
$7/8$. Orthogonality gives a sum of squared moduli $q/m$ over
all $j$. Thus $|S_{1/2}|\le(64/49)q/m$, proving the first
bound. Zero is the only frequency of eigenvalue zero.
Ordering the positive square roots increasingly, the $j$-th
one when at most $1/2$ is at least $jm/(6q)$. Summing the
inverse squares and using $\sum_{j\ge1}j^{-2}<5/3$ proves
the second bound.

## 3. Projection and conditional entropy

Project each $f_r$ orthogonally onto the span of the frequencies
in $S_u$ to obtain $g_r$. The total discarded squared norm is
$$
 \sum_r\|f_r-g_r\|_2^2\le8s_*/u^2=(\log q)^{-2}.
$$
For each nonzero fiber write $w_r=\|f_r\|_2^2$ and
$\delta_r=\|f_r-g_r\|_2^2/w_r$. The original conditional law is
$\pi_r=f_r^2/w_r$. Compare it to
$\nu_r=|g_r|^2/\|g_r\|_2^2$ when $g_r\ne0$, and to the uniform
law otherwise. Every atom of $\nu_r$ is at most $|S_u|/q$ by
Fourier inversion and Cauchy–Schwarz. Also
$$
 \sum_x\sqrt{\pi_r(x)\nu_r(x)}
 \ \ge\ \frac{|\langle f_r,g_r\rangle|}
                  {\|f_r\|_2\|g_r\|_2}
 \ =\ \sqrt{1-\delta_r}
$$
when $g_r\ne0$, by orthogonal projection. For $g_r=0$ the
lower bound on the left is simply zero. Applying Cauchy–Schwarz
to the product of the sum and difference of the two square
roots gives
$$
 d_{\rm TV}(\pi_r,\nu_r)\le\sqrt{\delta_r},\qquad
 \sum_r w_r d_{\rm TV}(\pi_r,\nu_r)
 \le\sqrt{\sum_r w_r\delta_r}\le1/\log q.
$$
If two laws on $q$ points have total variation $z$, couple
their common masses identically and the remaining masses
arbitrarily. The samples differ with probability $z$. Recording
the disagreement indicator and the second sample on disagreement
shows that the first entropy is at least the second minus
$\log2+z\log q$. Consequently
$$
 H_d=\sum_r w_r H(\pi_r)
 \ge \log(q/|S_u|)-\log2-1.
$$
This proves (2). Performing the comparison in each fiber keeps
the additive error independent of the parent depth $d$.

## 4. Application with many holes on a small fraction of fibers

Take $s_*=2^{-16}q^{-1+\tau}$ with $0<\tau<1$. For sufficiently
large $q$ condition (1) on $u$ is automatic. Write
$x=\log m/\log q$. Since $6\sqrt{8}\,2^{-8}<1$, (2) gives
$$
 H_d\ge
 \min\{1,x+(1-\tau)/2\}\log q
      -\log(1+\log q)-1-\log2 .                              \tag{4}
$$
In particular if $m\le q^{\gamma'}$, then asymptotically
$\log m/H_d\le\gamma'/\min\{1,\gamma'+(1-\tau)/2\}+o(1)$
for fixed $\tau,\gamma'>0$.

Suppose instead that fibers with at least $q^\gamma$ missing
classes have total mass at least $q^{-\eta}$, where
$0\le\eta$ and $\tau+\eta<\gamma<1$. We claim
$$
 m\le q^{(1+\tau+\eta)/2},
 \qquad \log m\le\left(\frac{1+\tau+\eta}{2}+o(1)\right)H_d .
                                                               \tag{5}
$$
Indeed if $f$ vanishes on a set $\mathcal H$ of at least
$q^\gamma$ points, average Fourier inversion there. With
$\omega_j=|\mathcal H|^{-1}\sum_{z\in\mathcal H}e(jz/q)$ this
gives $\widehat f(0)=-\sum_{j\ne0}\omega_j\widehat f(j)$.
We have $|\omega_j|\le1$ and $\sum_j|\omega_j|^2=q/|\mathcal H|$.
Use Cauchy–Schwarz with the weights $\lambda_j$, (3) on the
frequencies of eigenvalue at most $1/4$ and
$\lambda_j^{-1}\le4$ on the others. This gives
$$
 \|f\|_2^2\le
   (120q^2/m^2+4q^{1-\gamma}+4)\mathcal E(f)
$$
including the nonconstant Fourier coefficients. Summing over
the specified fibers proves
$$
 q^{-\eta}\le 8s_*(120q^2/m^2+4q^{1-\gamma}+4).
$$
For $m>q^{(1+\tau+\eta)/2}$ the right side is bounded above
by $8\cdot128\cdot 2^{-16}q^{-\eta}<q^{-\eta}$, a contradiction.
Finally $x/\min\{1,x+(1-\tau)/2\}$ is increasing for $x\ge0$.
Its value at $x=(1+\tau+\eta)/2$ is precisely
$(1+\tau+\eta)/2$. This proves (5), with a uniform error of
order $O_\tau(\log(1+\log q)/\log q)$.

For instance with $\gamma=1/10$, $\gamma'=1/8$ and
$0<\tau<1/99$, choose a fixed $\eta>0$ with
$\tau+\eta<1/99$. Both alternatives permit a fixed
$\beta<50/99$ in $\log m\le\beta H_d$ for all large $q$.
The proof of (4)–(5) applies equally to larger $\tau$ under
the displayed inequalities on $\gamma,\eta$.

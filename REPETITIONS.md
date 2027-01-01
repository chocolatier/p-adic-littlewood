# Recurrent patterns at prime powers from long periodic blocks

**Research draft, 31 December 2026.** The argument below is independent of the large numerical computations. It is a proposed result, not a peer-reviewed or Lean-checked theorem. Its main external input is the quadratic theorem of Aka and Shapira.

## Statement and relation to earlier work

Let $p$ be any prime. Let $x$ be irrational and suppose its regular continued fraction, beyond the integer part, contains $W^m$ for arbitrarily large $m$, for one **fixed nonempty** finite word $W$ of positive digits. For any fixed nonempty finite word $w$ of positive digits, put
$$
F_w(x)=\{k\ge0 : w\text{ occurs only finitely often in the continued fraction of }p^k x\}.
$$

**Claim.** The exceptional exponents have upper Banach density zero. In formulas,
$$
\lim_{L\to\infty}\ \sup_{h\ge 0}\frac{\#(F_w(x)\cap[h,h+L))}{L}=0,
$$
where $h,L$ are integers. In particular, for each fixed $C$, $B(p^kx)>C$ outside such a set, with $B(y)=\limsup_i a_i(y)$. It suffices to take $w$ to be a single digit greater than $C$.

* [Bugeaud–Drmota–de Mathan, Theorem 1](https://www.impan.pl/shop/publication/transaction/download/product/82088#page=3) already prove the ordinary mixed Littlewood conclusion, even with a $p$-adic shift, for badly approximable numbers with these repetitions. The question here is which **fixed multiples** see a whole word infinitely often.
* [Aka–Shapira, Theorem 1.2 and Corollary 2.10](https://arxiv.org/pdf/1201.1280#page=6) give convergence of the **period frequencies** for $p^k z$ when $z$ is real quadratic. We use the consequence that each fixed word occurs infinitely often for all sufficiently large $k$. This settles the eventually periodic case of the claim.
* [Aka–Gonen Cohen, Theorem 1.4](https://arxiv.org/pdf/2611.15558#page=4) establish a density-one conclusion under a positive entropy hypothesis. The proof here makes no entropy assumption. An example in its scope is the continued fraction with successive blocks $1^{2^j}2$, $j=1,2,\ldots$. Its length-$n$ factors starting before the first gap of size at least $n$ number $O(n)$, and each later factor contains at most one 2. Thus its entropy is zero.
* The [Bugeaud–de Mathan quadratic results](https://arxiv.org/pdf/2507.16503#page=3) and [Peronvuo's AI-assisted preprint, §3](https://hexagonmath.org/pdf/2612.10101v1#page=2) suggest using both the real and the $p$-adic quadratic directions. We give the details needed here, including a lattice construction for the split case. The conclusion concerns infinitely many positions at each good exponent. It gives no uniform lower frequency of occurrences along an individual continued fraction.

## 1. A criterion for a word at a fixed exponent

Use $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ acting by $z\mapsto a+1/z$, with products in reading order. Let
$$
G_n=H(a_0)\cdots H(a_n)=
\begin{pmatrix}b_n&b_{n-1}\\q_n&q_{n-1}\end{pmatrix},
\quad \theta_n=[a_{n+1};a_{n+2},\ldots],\quad \eta_n=-q_{n-1}/q_n.
$$
Thus $x=G_n\theta_n$ in projective notation. Let $\ell_n=(q_n,q_{n-1})$, a row primitive at $p$. Pass along $n_i\to\infty$ to limits
$$
(\theta_{n_i},\eta_{n_i},[\ell_{n_i}])\ \longrightarrow\ (\theta,\eta,[\ell])
$$
in two real projective lines and one $p$-adic projective line. We allow $\theta=\infty$. Choose a primitive $p$-adic row for the last coordinate. For $k\ge0$ define the index-$p^k$ lattice
$$
\Lambda_k(\ell)=\{v\in\mathbb Z^2 : \ell v\equiv0\pmod{p^k}\}.
$$
It depends only on the projective class modulo $p^k$. The index follows because one coordinate of $\ell$ is a unit.

Call $k$ **good for the triple** if some integer basis matrix $U$ of this lattice, with vectors as columns, satisfies
$$
U^{-1}\theta\in I_w,\qquad U^{-1}\eta\in(-1,0). \tag{1}
$$
Here $I_w$ is the open interval $H(w)(1,\infty)$ of complete quotients with the given prefix, starting at the integer part. Membership for irrational numbers has the usual continued-fraction meaning. For fixed $k$ this test is open in the triple, because the lattice is locally constant.

**Transfer.** If $k$ is good for such a limit triple then $k\notin F_w(x)$. For all large $i$ the matrix
$$R_i=\operatorname{diag}(1,p^{-k})G_{n_i}U$$
is integral by the congruence, with determinant $\pm1$ by the index. If its bottom row is $(c,d)$ then $-d/c=U^{-1}\eta_{n_i}\in(-1,0)$. Up to simultaneous sign this gives $c>d>0$. Also $c\to\infty$ because $(1,-\eta)U$ has nonzero first entry and $q_{n_i}\to\infty$.

Every such unimodular integer matrix is a continued-fraction prefix up to sign. Expand $c/d$ as a finite regular continued fraction, choosing the terminal-1 alternative to obtain the required parity. Reverse its digit list to prescribe the positive digits after the integer part. This gives the desired bottom row. The determinant fixes the top row up to addition of an integer multiple of the bottom row, exactly the choice of integer part. Hence
$$p^k x=R_i(U^{-1}\theta_{n_i})$$
is a regular prefix followed by a complete quotient in $I_w$. Its prefix lengths tend to infinity since these are prefixes of the *same irrational* and their denominators tend to infinity. This proves the transfer.

Two elementary observations about (1) will be useful.

1. **Change of coordinates.** For $A\in\mathrm{GL}_2(\mathbb Z)$, replace the triple by $(A\theta,A\eta,[\ell A^{-1}])$. Its lattice is $A\Lambda_k(\ell)$, so goodness is unchanged, using the basis $AU$.
2. **Reduction.** Suppose $V$ is a real nonsingular matrix and $\gamma=V^{-1}\theta$ is irrational with infinitely many occurrences of $w$. If $\theta\ne\eta$, then there is $S\in\mathrm{GL}_2(\mathbb Z)$ for which $VS$ satisfies the real conditions (1). Take $S$ to be a sufficiently long continued-fraction prefix of $\gamma$ ending just before an occurrence. For any $\delta=V^{-1}\eta\ne\gamma$, the inverse prefix sends $\delta$ to
$$
-\frac{Q_{j-1}}{Q_j}+O_{\gamma,\delta}(Q_j^{-2}),
$$
where $Q_j$ are the convergent denominators of $\gamma$. Indeed the correction for finite $\delta$ has absolute value $1/(Q_j^2|\delta-B_j/Q_j|)$, with $B_j/Q_j$ the convergent, and it vanishes at infinity. The distance of $-Q_{j-1}/Q_j$ to either endpoint of $(-1,0)$ is at least $1/Q_j$ for large $j$.

## 2. A cut at the end of a repetition

Suppose $x$ is not eventually periodic. Extend each occurrence of $W^m$ to the right in the periodic pattern until the first mismatching digit. Such a mismatch exists. By taking a subsequence we may fix its phase. Replace $W$ by the corresponding cyclic rotation, so that the cut is preceded by arbitrarily many full copies of $W$ and the next digit differs from its first digit $w_1'$.

Write $P=H(W)$. It is hyperbolic, in the sense of two real eigenvalues of distinct absolute values, with irrational fixed points
$$
\xi_+=[\overline W]>1,\qquad
\xi_-=-[0;\overline{W^{\rm rev}}]\in(-1,0).
$$
These statements follow by periodic continued fractions and transposition of the word matrix. At the cuts, extract a limit triple as in §1. Then
$$
\eta=\xi_-,\qquad
\theta\in[1,\infty]\setminus(w_1',w_1'+1).
$$
In particular $\theta$ is neither fixed point. We will prove the claim for every triple satisfying these conditions, distinguishing the possible $p$-adic row $[\ell]$.

## 3. A row which is not an eigenline

The closure of $[\ell P^{-j}]$, $j\ge0$, contains a $p$-adic ball and therefore a rational projective line. Here is an elementary verification, related to [Peronvuo, Lemma 3](https://hexagonmath.org/pdf/2612.10101v1#page=2). Choose $m>0$ with $A=P^{-m}\equiv I\bmod p^2$ by finiteness. Since the two real eigenvalues of $P$ have different absolute values, each nonzero power has the same eigenlines over an algebraic closure. Thus $e=v_p(\det(\ell,\ell A))$ is finite, where the determinant uses rows.

Write $A=I+p^2 T$. For every integer $h>0$ the binomial expansion gives
$$
v_p(\det(\ell,\ell A^h))=e+v_p(h).
$$
Indeed $\det(\ell,\ell T^j)$ is an integral $p$-adic multiple of $\det(\ell,\ell T)$ by Cayley–Hamilton. Terms with $j\ge2$ have strictly higher valuation than the linear term since $v_p\binom hj\ge v_p(h)-v_p(j)$ and $2(j-1)>v_p(j)$. This works at $p=2$ as well.

The first $p^a$ powers give $p^a$ distinct classes modulo $p^{e+a}$ in the class of $[\ell]$ modulo $p^e$, exhausting that ball at this resolution. This uses invariance of the projective metric under integral matrices of unit determinant. The ball has $p^a$ classes by normalizing a common unit coordinate. The same count holds in every tail of the powers. Choose $j\to\infty$ so $[\ell P^{-j}]$ tends to a rational line $[r]$. Since $P^j\theta\to\xi_+$, our changed triples approach $(\xi_+,\xi_-,[r])$.

Choose $r$ primitive integral, and $T_0\in\mathrm{GL}_2(\mathbb Z)$ with $rT_0=(1,0)$. Then $V_k=T_0\operatorname{diag}(p^k,1)$ is a basis for $\Lambda_k(r)$. Its inverse sends $\xi_+$ to $z/p^k$ with $z=T_0^{-1}\xi_+$ real quadratic. The sign of the second column can arrange $z>0$. By the quadratic theorem of Aka and Shapira applied to $p^k/z$, and taking reciprocals, $z/p^k$ contains $w$ infinitely often for all sufficiently large $k$. The reduction observation gives (1) at that limiting triple. Openness for each fixed $k$ and change of coordinates give (1) at the original triple. This case has only finitely many exceptional exponents.

## 4. A row which is an eigenline

Now $\ell P=\lambda\ell$ for a $p$-adic unit $\lambda$, so $P\Lambda_k=\Lambda_k$ for every $k$. We describe the normalized lattices $p^{-k/2}\Lambda_k$ without a class group calculation.

**Bounded bases.** For $0\ne v\in\Lambda_k$, the determinant $\det(v,Pv)$ is a nonzero multiple of $p^k$. Nonvanishing follows from the absence of rational eigenlines. Hence $\|v\|\gg_P p^{k/2}$ in Euclidean norm. A shortest vector has length $O(p^{k/2})$ by pigeonholing integer vectors in a square modulo $\Lambda_k$. Complete it to a positively oriented basis and subtract a multiple of the first vector from the second so the projection onto the first has length at most half its length. The perpendicular length is the covolume divided by the first length. Thus basis matrices $U_k$ exist with determinant $p^k$ and with $p^{-k/2}U_k$ and its inverse uniformly bounded.

The matrices $U_k^{-1}PU_k$ are integral and bounded. A repetition at $a<b$ gives $B=U_bU_a^{-1}$ commuting with $P$ and mapping $\Lambda_a$ bijectively to $\Lambda_b$. Since the eigenvalues are distinct, $\ell B=\mu\ell$. The minimum valuation of $\ell v$ over $v\in\Lambda_j$ is exactly $j$ (use $p^j$ times a standard basis vector with unit coefficient). Thus $v_p(\mu)=b-a$. Restricting the bijection to vectors of larger valuation shows $B\Lambda_j=\Lambda_{j+b-a}$ for every $j\ge a$.

Replace $B$ by its square, and put $s=2(b-a)$. Now $\det B=p^s$, $B$ has positive real eigenvalues, $B\Lambda_j=\Lambda_{j+s}$ and the row eigenvalue has valuation $s$. In a fixed real eigenbasis of $P$, denote $\operatorname{diag}(\exp t,\exp(-t))$ by $g_t$ in the original coordinates. Order the basis so that
$$P^2=g_T,\quad T>0,\qquad p^{-s/2}B=g_u.$$
Then $u/T$ is irrational. Otherwise $mu=nT$ with $m>0$ would give the rational matrix identity $B^{2m}=p^{sm}P^{4n}$. On the row $\ell$ the valuations are $2ms$ and $ms$, respectively.

**Rotation and patterns.** On each residue class $k=r+js$, $a\le r<a+s$, $j\ge0$, the normalized lattice is
$$
p^{-k/2}\Lambda_k=g_{ju}\,p^{-r/2}\Lambda_r.
$$
Write $V=p^{-r/2}U_r$. Since $g_T=P^2$ preserves $\Lambda_r$, the property that $g_t V S$ meets (1) for some $S\in\mathrm{GL}_2(\mathbb Z)$ is open and periodic of period $T$. Scaling a basis by a nonzero real scalar does not affect the real test. Thus the test at $t=ju\bmod T$ means precisely goodness at level $k$.

For almost every $t$ the real number $V^{-1}g_{-t}\theta$ is irrational with infinitely many occurrences of $w$. Indeed, $\theta$ is neither fixed point, so this function of $t$ is a nonconstant fractional linear function of $\exp(2t)$ with nonzero derivative away from a possible pole. The assertion follows from the ordinary almost-everywhere recurrence of continued-fraction cylinders. Alternatively every conditional probability of the next $|w|$ digits forming $w$ is bounded below by a positive constant depending only on $w$, by the distortion bound of 4 for inverse continued-fraction branches on $(0,1)$. Iterating on disjoint blocks gives the same almost-everywhere conclusion. The reduction observation now gives (1) almost everywhere.

The complement of the good parameters on this circle is closed of measure zero. Its indicator is majorized by continuous functions of arbitrarily small integral. For an irrational rotation, averages of continuous functions converge uniformly in the starting point to the circle mean, as follows by approximation by trigonometric polynomials and the geometric sum formula. The visits to that closed null set therefore have upper Banach density zero. The finite union over the residue classes, and the finitely many $k<a$, preserve this conclusion. Transfer proves the claim.

## 5. Consequences and limitations

1. A counterexample even to the tail version cannot have arbitrarily long powers of a fixed word. In particular no two-sided continued-fraction limit of such a counterexample can have an eventually periodic left or right half. The standard direct conjecture for this repetition class was already known.
2. For fixed $p,W,w$ there is a finite exponent cutoff for the **nonperiodic cut** argument. With phase fixed, the parameters $\theta$ outside the open first-digit interval and $[\ell]$ arbitrary form a compact space with $\eta=\xi_-$. The open sets of goodness, over all $k$, cover it. A finite subcover suffices. Take the maximum over phases. This does not give a common cutoff over all words $W$.
3. In the non-eigenline case, arbitrarily high **fixed** tail thresholds can also be obtained with the elementary estimate in [the projective note](PROJECTIVE.md). The full word statement there uses the quadratic theorem of Aka and Shapira. The split case uses the mismatching digit essentially. Attempting to apply its generic-rotation argument at $\theta=\xi_+$ would give a constant function.
4. The claim does not handle arbitrary zero-entropy continued fractions. An aperiodic uniformly recurrent system may contain no high powers of a fixed word. A general proof still needs an obstruction for those systems.

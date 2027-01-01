# A finite-entropy route to the upper box theorem for pairs

**Research draft for independent review.** This combines the [finite path entropy criterion](ENTROPY.md) with short bases and an integer commutator argument. The [Lean proof](TRACK3.md#formal-verification) establishes the fixed-constant upper box conclusion of [Badziahin, Bugeaud, Einsiedler and Kleinbock, Theorem 4.2](https://people.brandeis.edu/~kleinboc/Pub/bbekjournal.pdf#page=8) (BBEK) as `TrackThree.uniformBBEK` without a homogeneous dynamics hypothesis. The [expanded statement](VerifyCoordinator.lean) gives the precise tests and cover quantifiers. The stronger sector and relative estimates discussed here have separate proof obligations.

## 1. A sector of tests

Write $H(z)=\max(|z_1|,|z_2|)$ for the height of an integer column, and give real rows the maximum norm. Use primitive representatives $r$ of projective $p$-adic rows. Let $\delta,\eta>0$ be fixed. Consider pairs of a real projective row $L$ of norm one and a projective row $r\in\mathbb P^1(\mathbb Q_p)$ such that
$$
 H(z)|Lz|\,|rz|_p\ \ge\ \delta
 \quad\text{for all }0\ne z\in\mathbb Z^2
 \text{ satisfying } |Lz|\le\eta H(z). \tag{1}
$$
Real projective rows use the minimum of the two sign distances on norm-one representatives. Projective $p$-adic distance is the $p$-adic absolute value of the determinant of primitive representatives. We may decrease both parameters to at most 1.

**Claim.** Both projections of this set have upper box dimension zero. Consequently so does the set of pairs for the maximum metric. In the variant with the lower bound on **all** nonzero integer columns, both projections have Assouad dimension zero.

For the BBEK set in [Track 3](TRACK3.md), take $L=(-\alpha,1)$ and $r=(-\beta,1)$. The test at $(1,0)$ gives $\alpha\ge\delta$, and $\alpha\le1$. For $\eta=\delta/2$, the sector consists only of columns which after global sign change have $z_1\ge1,z_2\ge0$. Indeed if the entries have opposite signs then $|Lz|\ge\delta H(z)$, and the same lower bound holds on either axis. Thus the full BBEK set lies in this class with uniform parameters. The two coordinate charts here are bi-Lipschitz on the indicated sets.

## 2. The real projection from long paths

The sector bound implies the ordinary real badly approximable inequality
$$
 H(z)|Lz|\ge\delta_0:=\min(\delta,\eta)
 \quad(0\ne z\in\mathbb Z^2). \tag{2}
$$
For columns in the sector use $|rz|_p\le1$. Outside it use $H(z)\ge1$. By finitely many signed coordinate permutations, applied simultaneously at both places, write $L=(-x,1)$ with $0<x<1$. The endpoints and rational $x$ are excluded by (2).

Write $x=[0;a_1,a_2,\ldots]$, with convergents $b_n/q_n$ and $b_0/q_0=0/1$. Set
$$
 H(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\qquad
 P_n=H(a_1)\cdots H(a_n)=
 \begin{pmatrix}q_n&q_{n-1}\\ b_n&b_{n-1}\end{pmatrix}.
$$
By (2) and the convergent errors, $q_{n+1}/q_n\le1/\delta_0$ for all $n\ge0$. All digits lie in a common finite alphabet. For $n\ge1$ we have
$$
 H(P_n z)\le2q_n H(z),\quad
 \|LP_n\|_\infty\le 1/q_n,\quad
 |LP_n z|\le 2H(z)/q_n .
$$
For **each fixed** integer $z\ne0$, eventually $P_n z$ belongs to the sector, uniformly in the pair. This follows from the last estimate, the Fibonacci growth of $q_n$ and $H(P_nz)\ge1$. Therefore
$$
 H(z)^2 |rP_nz|_p\ \ge\ \delta/4 \tag{3}
$$
for all sufficiently large $n$ depending on $z$. There is no assertion that the same $n$ works for every $z$.

Consider the factorial language of blocks occurring arbitrarily far from the start among these continued fractions, allowing the input pair to vary. Each word has a witnessing path of projective rows satisfying (3) **for all columns**. Indeed take occurrences at positions tending to infinity. Pass to a subsequence on which the entrance rows converge projectively. At every position of this finite word the row also converges, by the digit action. For any fixed column the bound holds eventually there, and passes to the limit. This argument holds separately for every column, with the same limiting rows.

The [finite entropy criterion, `1–6](ENTROPY.md) applies to this language. The hypothesis needed for its holes and collision bounds is precisely a fixed positive lower bound in (3). See also the [independent multiplicity argument](ENTROPY-AUDIT.md#multiplicity-by-two-column-tests). The number $P(m)$ of these length-$m$ words is $\exp(o(m))$.

To count **all prefixes** in the family, fix $m$. There is a common index $R(m)$ after which every length-$m$ word is in this language, since only finitely many words lie outside it and each of those has a bounded starting position across the family. Thus the number of length-$n$ prefixes is at most $A^{R(m)+m}P(m)^{n/m}$ for $n\ge R(m)$, with $A$ a digit cap. First let $n\to\infty$, then $m\to\infty$. The number is $\exp(o(n))$. Regular cylinders of length $n$ have diameter $O(2^{-n})$ by the Fibonacci estimate. This proves the real upper box assertion for every fixed sector and lower bound.

## 3. Count balanced lattices by two real lines

For $h\ge0$ let $N=p^h$ and
$$
 \Lambda_h(r)=\{z\in\mathbb Z^2: rz\equiv0\bmod p^h\},\qquad
 \lambda_h(r)=\min_{0\ne z\in\Lambda_h(r)} H(z).
$$
The lattice has index $N$. For $h\ge1$ it determines $[r]_h$ uniquely, since primitive rows inducing the same kernel modulo $N$ differ by a unit. Fix $0<c\le1$. Call the lattice balanced at level $h$ if $\lambda_h(r)\ge c\sqrt N$.

A balanced lattice has an integral basis matrix $U$ with $\det U=N$ and all entries $O_c(\sqrt N)$. For example take a shortest Euclidean vector, bounded above by pigeonholing in a square and below by the assumed inequality. It is primitive in the lattice. Complete it to a basis and subtract an integer multiple from the second vector so its parallel component is at most half the shortest length. The perpendicular component has length $N$ divided by that length. Orient the basis positively.

Write $M=U/\sqrt N$. Both $M$ and its inverse are uniformly bounded. The transformed pair
$$
 L'=\frac{LM}{\|LM\|_\infty},\qquad r'=N^{-1}rU \tag{4}
$$
satisfies (1) with constants depending only on $c,\delta,\eta$. Indeed $r'$ is integral by the lattice condition and primitive because $Ne_i$ is in $\Lambda_h$ for a unit coordinate $r_i$. There are uniform constants $K\ge1$ with
$$
 K^{-1}H(z)\le\|Mz\|_\infty\le K H(z),\qquad
 K^{-1}\le\|LM\|_\infty\le K.
$$
If $|L'z|\le(\eta/K^2)H(z)$ then $Uz$ lies in the original sector. In its inequality the two real factors contribute a combined $N$ and the $p$-adic factor contributes $N^{-1}$. Hence $H(z)|L'z||r'z|_p\ge\delta/K^2$.

By §2 both $[L]$ and $[L']$ range over real sets of upper box dimension zero. At resolution $\epsilon=N^{-6}$ there are only $\exp(o(h))$ pairs of covering sets. For each populated $[r]_h$ choose one representative pair and one small basis, and group the choices by these two covering sets. The next section shows there are only $O_{c,\delta,\eta}(h+1)$ basis matrices in each group, uniformly in the group. Thus the total number of balanced residues at depth $h$ is $\exp(o(h))$.

## 4. Multiplicity for two small real intervals

Use $M_i,L_i,L'_i$ for members of one group and write $L=L_0$. Choose signs of the two real rows separately so $L_i=L+O(\epsilon)$ and $L'_i=L'_0+O(\epsilon)$. Equation (4) then reads $L_i M_i=t_i L'_i$ for some $|t_i|\asymp_c1$. Consequently
$$
 A_i=M_i M_0^{-1}=U_i U_0^{-1},\qquad
 LA_i=s_i L+O_c(\epsilon),\qquad s_i=t_i/t_0.
$$
These are bounded real determinant-one matrices with bounded inverses, and $Q_i=NA_i=U_i\operatorname{adj}(U_0)$ is integral.

**Commutation.** An integer column $v$ of $Q_i Q_j-Q_j Q_i$ has $H(v)=O_c(N^2)$ and $|Lv|=O_c(N^2\epsilon)$ by cancellation of $s_i s_j L$. The product is $O_c(N^{-2})$. Equation (2) forces both columns to vanish for large $h$.

**Repeated roots.** If $\operatorname{tr}(A_i)=2s$ for $s=\pm1$, then $(A_i-sI)^2=0$. Applying $L$ and using the approximate eigenrow relation gives $(s_i-s)^2=O_c(\epsilon)$. Each integer column of $Q_i-sNI$ has height $O_c(N)$ and real evaluation $O_c(N\sqrt\epsilon)$. Equation (2) again forces zero. Thus a repeated-root matrix is scalar. There are only boundedly many exceptional small levels and their constants can be absorbed.

**Counting.** If every $A_i$ is scalar there is nothing further to prove. Otherwise the commuting family is diagonal on the same two complex eigenlines. For a specified trace at most two matrices are possible. All entries lie in $\mathbb Z[1/p]$ with denominator dividing $N$. If all traces are $p$-adic integers they are ordinary bounded integers, proving a constant bound.

Group the remaining matrices by the integer $e$ given by $|\operatorname{tr}A_i|_p=p^e$, $1\le e\le h$. For fixed $e$ choose a reference $B$ in that group. For any $A$ there write $a=\operatorname{tr} A$, $b=\operatorname{tr}B$, $X=\operatorname{tr}(AB^{-1})$, $Y=\operatorname{tr}(AB)$. Direct multiplication of the diagonal entries in the common eigenbasis gives
$$
 X+Y=ab,\qquad XY=a^2+b^2-4 .
$$
Thus $\max(|X|_p,|Y|_p)\ge p^{2e}$ and $|XY|_p\le p^{2e}$. At least one of $X,Y$ is $p$-integral and therefore integral in the ordinary sense. Both products have bounded real norm and the common eigenlines. There are only $O_c(1)$ possibilities for the product with integral trace and hence for $A$ at this $e$. Summing proves the required bound. This trace calculation and the next common shift are simplifications from the parallel bounds review.

## 5. Passing to balanced lattices by a common shift

At target depth $h$ take a single $j=O_{\eta,p}(h+1)$ large enough that $q_j\ge2p^{h/2}/\eta$ for every $x$ in §2. Equation (3) now holds for all nonzero columns of height at most $p^{h/2}$. Thus $\Lambda_h(rP_j)$ is balanced with $c=\sqrt{\delta}/2$. The shifted pair $(L P_j/\|L P_j\|_\infty,rP_j)$ satisfies (1) with $\eta/2,\delta/2$. Indeed $\|LP_j\|_\infty\le1/q_j$ and the inverse matrix bound gives $H(P_jz)\ge H(z)/(2q_j)$. The new sector therefore implies the old one. Also $H(P_jz)\|LP_j\|_\infty\le2H(z)$.

By §§3–4 the transformed rows have $\exp(o(h))$ possible residues. By §2 the number of possible $P_j$ is also $\exp(o(h))$. Each is invertible modulo $p^h$ and hence recovers the original residue. This proves the upper box assertion for the second coordinate. Multiplying the two projection covers proves the claim for pairs.

### Alternative count using the two ends of a thin excursion

The sector condition need not bound $\lambda_h$ from below at every depth. This is the reason for retaining both sides of an excursion. Choose a shortest nonzero column $v$ in the maximum norm, and put $s=H(v)$. We only have to count the case $s<p^{h/2}$, since the other lattices are already balanced. Write $v=p^d z$ with $z$ primitive over the integers. No prime different from $p$ divides both coordinates of a shortest vector, by the lattice congruence.

**If $d=0$**, take $k=\lceil 2\log_p s\rceil\le h$. The column $v$ belongs to $\Lambda_k$. Every independent column $w\in\Lambda_k$ has
$$
 2s H(w)\ge|\det(v,w)|\ge p^k.
$$
Every collinear nonzero integer column has height at least $s$. Since $p^{k/2}/\sqrt p\le s\le p^{k/2}$, this level is balanced with a constant depending only on $p$. For a given balanced lattice at $k$, there are only $O_p(1)$ possibilities for $v$ of height at most $p^{k/2}$, by separation in the maximum norm. Each primitive $v$ determines the original depth-$h$ projective row by $rv=0\bmod p^h$. This includes $k=0$, with the full integer lattice.

**If $d>0$**, then $v_p(rz)=h-d$ exactly, since otherwise $v/p$ would belong to $\Lambda_h$. For $k\ge h$ the shortest nonzero column in $\Lambda_k$ parallel to $v$ has height $s p^{k-h}$. Every other nonzero column has height at least $p^h/(2s)$ by taking its determinant with $p^{k-h}v$ at depth $k$. Take
$$
 k=\lfloor 2h-2\log_p s\rfloor,\qquad h\le k\le 2h.
$$
Then $s p^{k-h}\ge p^{k/2}/\sqrt p$ and $p^h/(2s)\ge p^{k/2}/2$. Thus the **later** lattice is balanced. Its row residue determines the earlier residue just by reduction.

Taking $c=\min(1/2,1/\sqrt p)$, the total number of possible residues at depth $h$ is at most a constant times the sum of the counts of balanced residues at depths $0$ through $2h$. This is $\exp(o(h))$ by §3, proving upper box dimension zero in the $p$-adic factor. The product of the two projection covers proves the claim for pairs.

## 6. Uniform local estimates in the signed setting

Suppose (1) holds on all columns, which is automatic if the constant $\eta$ used for the sector is at least 2. Every level is balanced since $|Lz|\le2H(z)$ gives $\lambda_h\ge\sqrt{\delta p^h/2}$. On any one depth-$h$ ball take the same $U$ for all parameters in the ball. The transformed $p$-adic distance in (4) is exactly $p^h$ times the old distance by the determinant formula. All transformed pairs have the same lower bound $\delta/K^2$ on all columns. Thus the count of residues at relative depth $j$ in any populated parent ball is $\exp(o(j))$ uniformly in its depth. This gives Assouad dimension zero.

For the real projection stop the regular continued fraction at the first $n$ with $q_n\ge R^{-1/2}$ for any $0<R<1$. The lengths of the stopping cylinders are between $\delta_0^2R/2$ and $R$, so any interval of length $R$ meets $O_{\delta_0}(1)$ relevant interiors. Normalize $L P_n$ to have norm one. With $rP_n$ the signed bound remains true at constant $\delta/2$ since $\|L P_n\|_\infty\le 1/q_n$ and $H(P_n z)\le2q_nH(z)$. The tail parameter in this chart is $[0;a_{n+1},\ldots]$. Its inverse branch into the original cylinder has derivative bounded by $q_n^{-2}\le R$. Apply §2 to the transformed family at scale $r_0/R$ to cover the interval at scale $r_0<R$. For every $\varepsilon>0$ this takes $O_{\delta,\varepsilon}((R/r_0)^\varepsilon)$ intervals, as required.

**Scope.** The relative $p$-adic assertion above uses the signed lower bound. For the original BBEK cone the proof gives the uniform upper box conclusion, without needing relative bounds in a thin parent. Neither conclusion by itself proves the nonexistence of a zero-dimensional infinite exceptional set.

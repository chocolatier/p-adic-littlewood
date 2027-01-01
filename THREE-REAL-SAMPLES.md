# Three real samples at one boundary residue

**Research draft.** This is an entropy bound for the boundary
residues in [SHRINKING.md](SHRINKING.md). Three independent real
samples conditional on one residue allow us to recover a normalized
lattice basis to the precision of its integer entries. Their cost
is a multiple of the logarithmic height $h\log p$ of the row
residue, with leading coefficient $3/4$. All random choices below
are on finite probability spaces. No independence of the original
path is assumed.

## 1. Parameters and statement

Use $p,C,\sigma,A,K,B_0$ from [SHRINKING §2](SHRINKING.md),
so $\sigma=C/2$, $A=\lceil1/C\rceil$. Here it suffices to take
any fixed threshold $T_0$ as below, including a larger one used
for digit groups.
$$
 B_0=\log(2p(A+1)K/\sigma),\qquad T_0\ge500 B_0 .
$$
At logarithmic height $L\ge T_0$, the words $\mathcal U(L)$ are
the first crossings of continuant $e^L$ at cuts with the full
real product test through $4L$. Let $d(L)=\log|\mathcal U(L)|$,
using zero if empty. Choose an integer $M\ge16$ and real heights
$$
 T\ge M T_0,\qquad s=T/M .
$$
Let $t\ge100$ be an integer. Assume $\mathcal U(tT)$ nonempty.
Choose its word uniformly and one witnessing cut for each word.
Follow the cut for $t$ successive first crossings at $e^T$,
writing $W_i$ for the crossing word and $Y_i$ for its entering
row, $0\le i<t$, with $Y_t$ the final row. All boundary cuts
are good through $2tT$. The entropy of the entire list of $W_i$
is $d(tT)$.

Take an integer $h\ge1$ with $h\log p\le 6.21T$ and put
$$
 N=p^h,\qquad E=B_0+\log(2+T),\qquad
 \mathcal D=M d(s)-d(tT)/t\ge0 .
$$
There is an absolute choice $r=20d(T)+O(E)$ bounding the log
number of possible depth-$h$ residues over the whole chain.
The sharper assertion concerns the **average of the entropies**
at the individual boundaries. For either $a=0$ or $a=1$,
$$
 \boxed{\displaystyle
 \frac1t\sum_{i=0}^{t-1} H(Y_{i+a}[h])
 \le \left(\frac{3h\log p}{4T}+\frac{18}{M}\right)d(T)
       +80M\{\mathcal D+r/t\}+O_M(E).}                       \tag{1}
$$
The term $\mathcal D$ compares entropy rates at the smaller
and larger heights,
$$
 \mathcal D/T=d(s)/s-d(tT)/(tT).
$$
At $h\log p\le (1+\xi)T$ the leading coefficient in (1) becomes
$3(1+\xi)/4+18/M$. One can take $M$ as large a fixed integer
as needed. The constants charged to the entropy difference then
grow, as indicated.

## 2. Splitting at real-valued heights

For a word $U$ write $l(U)=P(U)_{11}$ for its continuant.
The inequalities
$$
 l(U)l(V)\le l(UV)\le2l(U)l(V)
$$
follow from the nonnegative entries and the maximality of
the first entry. A first crossing at $e^s$ costs at most
$s+\log(2(A+1))\le 2s$ in logarithmic test height, since all
digits up to crossing are bounded by $A$. These observations
give
$$
 d(L)\le\lceil L/s\rceil d(s)\qquad
                  (L=s\ \text{or}\ L\ge3s/2).                \tag{2}
$$
Indeed for $m=\lceil L/s\rceil$ continue the actual cut for
exactly $m$ shorter crossings. The last entrance has test
height at least $4L-2(m-1)s\ge4s$. To see the last inequality
use $L\ge3s/2$ for $m=2$ and
$2L/s>2(m-1)\ge m+1$ for $m\ge3$.
The concatenated continuant reaches $e^L$, so the original
prefix is recovered by stopping it at the first crossing.
All choices of $L,s,T$ here are real. The ceiling in (2)
and the continuation past the original stopping prefix avoid
any monotonicity assumption on $d$.

In particular $d(T)\le M d(s)$ and $d(tT)\le t d(T)$. Each
actual $W_i$ is determined by $M$ successive smaller words of
$\mathcal U(s)$ at its entrance, by the same continuation.
The first small word $V_i$ is a prefix of $W_i$ and is a
function of $W_i$. For $Z_i=Y_i[h]$ the chain rule gives
$$
 \begin{aligned}
 H(W_i\mid Z_i)&\le H(V_i\mid Z_i)+(M-1)d(s),\\
 \sum_{i<t}\{d(s)-H(V_i\mid Z_i)\}
       &\le t M d(s)-d(tT)+r=t\mathcal D+r.                 \tag{3}
 \end{aligned}
$$
Indeed $Z_i$ is determined by $(Z_0,W_0,\ldots,W_{i-1})$.
Thus the sum of the input-conditional word entropies is at least
$d(tT)-r$.

## 3. A canonical basis and three images

The crude bound $r$ follows by the proof of
[SHRINKING §3, boundary residues](SHRINKING.md), grouping at
the simpler common crossing $10T$ in both real variables.
Indeed $2tT\ge40T+\log(16 K^4N^2)$ and
$8192K^{10}N^3e^{-20T}<\sigma$ since $h\log p\le6.21T$.
Each crossing costs at most $10d(T)$ by (2).
Fix **one** small oriented basis $U(Z_i)$ of the
index-$N$ lattice defined by the residue. The lattice determines
that residue uniquely. Put $B=U/\sqrt N$. By
[EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction)
we can and do choose $U$ depending only on the residue with
$B,B^{-1}$ of maximum entry at most $2/\sqrt\sigma$.
For each actual cut at that residue there is a further
unimodular matrix $R_j$ from a list of log cardinality $O(B_0)$,
possibly depending on the cut, such that
$$
 L_j B R_j=c_j L'_j,\qquad
 L_j=(\alpha_j,-1),\qquad L'_j=(\alpha'_j,-1),\qquad
 (2K)^{-1}\le |c_j|\le2K .                                   \tag{4}
$$
Here $\alpha_j$ and $\alpha'_j$ are its original and transformed
real slopes. Both $BR_j$ and its inverse have entries bounded
by $K$. The log cardinality bound holds because every entry
of $R_j$ is bounded by $K$. The new cut is good through
$2tT-\log(2K\sqrt N)$, with unchanged lower bound.

Take
$$
 l=\left\lceil\frac{h\log p}{4s}\right\rceil+5,\qquad
 R=ls,\qquad \epsilon=e^{-2R}.
$$
In particular $R\le h\log p/4+6s<2T$ since $M\ge16$.
This ensures $4R$ test height for every transformed cut.
The word in $\mathcal U(R)$ of the original cut is determined
by $W_i,W_{i+1}$ when $i<t-1$, and the transformed word
belongs to the same family $\mathcal U(R)$. Each word confines
the corresponding real slope to an interval of length at
most $\epsilon$.

Consider **three** such cuts with the same $Z_i$. Suppose their
first crossing words $V_i$ at height $s$ are pairwise different.
These words are prefix-free as a set by the stopping rule.
Their cylinder interiors are disjoint, and each cylinder
endpoint has denominator at most $2(A+1)e^s$. The ordinary
inequality
$H(z)|(\alpha_j,-1)z|\ge\sigma$ follows from the full cut test
at these heights. Hence the three original slopes satisfy
$$
 |\alpha_j-\alpha_k|\ge \Delta_0=
 \frac{\sigma e^{-2s}}{4(A+1)^2}\qquad(j\ne k).               \tag{5}
$$
Indeed each slope has at least this distance from either rational
endpoint of its own cylinder.

**Recovery.** The three original words at $R$, the three
transformed words at $R$, and the three matrices $R_j$ determine
the residue $Z_i$ under this separation condition. To prove it,
compare two realizations $B,\widetilde B$ of the same data and
use the original slopes of the first. Put
$A_1=B\widetilde B^{-1}=(a_{kl})$. For each $j=1,2,3$ we have
$A_1=(BR_j)(\widetilde B R_j)^{-1}$, so (4) gives
$$
 \|L_j A_1-u_j L_j\|_\infty\le8K^2\epsilon
$$
for a scalar $u_j$, by replacing both slopes of the second
realization at cost at most $\epsilon$ each. Thus
$$
 \left|-a_{12}\alpha_j^2+
             (a_{22}-a_{11})\alpha_j+a_{21}\right|
 \le16K^2\epsilon
$$
by taking a determinant. Quadratic interpolation at the three
points of (5) bounds all three coefficients in absolute value by
$$
 b_*=96K^2\epsilon/\Delta_0^2 .
$$
In fact each of the three Lagrange basis polynomials has
coefficients at most $2/\Delta_0^2$ since the slopes are in $[0,1]$.
As $\det A_1=1$ and its entries are at most $2K^2$ in absolute
value, $|a_{11}^2-1|\le4K^2 b_*$. For some common sign this gives
$\|A_1\mp I\|_{\max}\le5K^2 b_*$. Consequently
$$
 \|U\mp\widetilde U\|_{\max}\le
 960 K^5\sqrt N\,\epsilon/\Delta_0^2<1 .
$$
Indeed $2R\ge(h\log p)/2+10s$, whereas
$\log(15360K^5(A+1)^4/\sigma^2)<6s$ by $s\ge500B_0$.
Integer entries imply equality up to sign. This proves recovery
of the lattice and hence of $Z_i$.

## 4. Entropy cost of the three samples

Write $U_i=(W_i,W_{i+1})$ for $i<t-1$ in this section only.
Condition on $Z_i$ and take three independent copies of the
whole original finite experiment with this conditioning. Denote
their two-word records by $U_i^{(1)},U_i^{(2)},U_i^{(3)}$ and
their joint record by $\mathbf U_i$. Then
$$
 I(Z_i;\mathbf U_i)\le3I(Z_i;U_i).
$$
Indeed the conditional entropies add by construction while the
unconditional joint entropy is at most the sum of the marginal
entropies. This construction uses the actual conditional laws.
It imposes no constraint on what words may follow one another
in a single path.

Call a triple bad if two of its first small words $V_i$ agree.
If the greatest conditional mass of one $V_i$ given $Z_i=z$
is $b_z$, the conditional probability of a bad triple is at most
$3b_z$ by the union bound. Splitting off a mode gives
$$
 H(V_i\mid Z_i=z)\le\log2+(1-b_z)d(s).
$$
Thus for $d(s)>0$ the bad probability $\pi_i$ satisfies
$$
 \pi_i\le3\frac{\log2+d(s)-H(V_i\mid Z_i)}{d(s)}.            \tag{6}
$$
Badness is determined by $\mathbf U_i$. On a good triple,
conditional on that record, the recovery proof costs at most
$3d(R)+O(B_0)$ in entropy to specify the residue, by recording
the three transformed words and matrices. On a bad triple the
support estimate costs at most $r$. Hence
$$
 H(Z_i)\le3 I(Z_i;U_i)+3d(R)+O(B_0)+\pi_i r .                \tag{7}
$$
If $d(s)=0$, then $d(T)=0$ and $H(Z_i)=O(E)$ immediately.

The two-word observations cost very little in total information.
Put $\mathcal F_i=(Z_0,W_0,\ldots,W_{i-1})$. Then
$$
 \begin{aligned}
 \sum_{i<t-1} I(Z_i;U_i)
 &\le\sum_{i<t-1}\{2d(T)-H(U_i\mid\mathcal F_i)\}\\
 &\le2\sum_{j<t}\{d(T)-H(W_j\mid\mathcal F_j)\}\\
 &\le2\{td(T)-d(tT)+r\}.
 \end{aligned}                                                \tag{8}
$$
The middle inequality expands each two-word entropy by the
chain rule. Each nonnegative single-word deficit is counted at
most twice.

Finally use $r=20d(T)+O(E)$, $d(T)\le M d(s)$ and (3), (6) to get
$$
 \frac1t\sum_{i<t-1}\pi_i r
 \le 60M\{\mathcal D+r/t+\log2\}+O(E).
$$
Here the $O(E)$ part of $r$ is charged only once on average,
using $\pi_i\le1$. This avoids any division of the error term
by a small $d(s)$. Also, by (2),
$$
 3d(R)\le3l\,d(s)
 \le\left(\frac{3h\log p}{4T}+\frac{18}{M}\right)
      (d(T)+\mathcal D).
$$
Combine this with (7)–(8), adding at most $2r/t$ for the unused
endpoints in either average. Since $3h\log p/(4T)+18/M<6$
and $M\ge16$, this proves (1). The explicit term $60M\log2$
is absorbed into $O_M(E)$.

## 5. Use in a scale iteration

The additional term in (1) is a difference of entropy rates at
two heights. For example, if an argument yields
$$
 f(tT)\le c f(T)+C_1\{f(T/M)-f(tT)\}+\operatorname{err}(T),
 \qquad f(T)=d(T)/T,\qquad c<1,
$$
then $f(T)\le f(T/M)$ by (2), and therefore
$$
 f(tT)\le
 \left(1-\frac{1-c}{1+C_1}\right)f(T/M)
 +\frac{\operatorname{err}(T)}{1+C_1}.
$$
This is a single contraction by the height ratio $Mt$. The
threshold $T\ge M T_0$ is compatible with iteration down to
$T_0$. In particular no separate regularity assumption on the
variation of $f$ between scales is needed.

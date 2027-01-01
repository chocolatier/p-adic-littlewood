# Nested words, selected parents and information sums

**Research draft.** This gives the probability and counting
estimates for sampling projective matrix actions on balls of
rows. All sources of randomness are finite. The Fourier and
matrix recovery steps are separate.

## 1. Parameters and finite cuts

Fix a prime $p$ and $0<\delta<1$. Use the real forms and
finite cut test of [ANCHORS §1](ANCHORS.md#1-definitions).
Thus the two real parameters satisfy $0<\alpha,\rho_{\rm real}<1$,
with $\alpha$ irrational. The cut has a primitive projective
$p$-adic row $Y$. Goodness through logarithmic height $u$
means that for nonzero integer columns $z$ of maximum norm
at most $e^u$,
$$
 \frac{|(\alpha,-1)z|\,|(1,\rho_{\rm real})z|}
      {1+\alpha\rho_{\rm real}}\,|Yz|_p\ge C .
$$
Write $Y[v]$ for projective reduction modulo $p^v$, with depth
zero trivial. For $v\ge1$ use the common unit chart of all
rows over this parent. The notation $Y[v:v+j]$ means the
next $j$ digits, taking the representative in $[0,p^v)$
for the preceding affine digits.

Write $P(W)$ for the product of digit matrices of a regular
continued-fraction word $W$, and $l(W)=P(W)_{11}$ for its
continuant. As in [SHRINKING §2](SHRINKING.md#2-stopping-at-a-continuant),
let $\mathcal U(x)$ consist of the first crossings of $e^x$
at cuts good through $4x$, and put $d(x)=\log|\mathcal U(x)|$
with zero for the empty family. Use $0<C\le1/2$,
$\sigma=C/2$, $A=\lceil1/C\rceil$, $K$ as in
[EFFECTIVE-ENTROPY §1](EFFECTIVE-ENTROPY.md#1-an-explicit-finite-reduction)
and set
$$
 \begin{gathered}
 B_0=\log(2p(A+1)K/\sigma),\qquad
 D=\lfloor\log_p(256/C)\rfloor+1,\qquad q=p^D,\\
 b=\delta/1000,\qquad \rho=\lfloor\delta D/10^6\rfloor,
 \qquad r_1=\lfloor\delta D/16\rfloor,\\
 r_{j+1}=\min(\lfloor0.999D\rfloor,\lfloor1.002r_j\rfloor)
 \quad\text{until }r_J=\lfloor0.999D\rfloor .
 \end{gathered}                                                 \tag{1}
$$
Use sufficiently large $q$ for the fixed $p,\delta$, so that
$\rho\ge1$ and $J$ is bounded in terms of $\delta$ alone.
Indeed until the cap is reached each full step grows by a
factor at least $1.001$. Fix large integers $L$, then $M$,
and put
$$
 F=(L+2)D,\qquad s\ge\max(q^3,500(M+L+J+100)B_0),\qquad
 T_j=M^{j+1}s,\quad m_j=M^j,\quad
 h_j=\lfloor 2T_j/\log p\rfloor\quad(0\le j\le J).
$$
All constants below can depend on these fixed parameters.
Where the main coefficient has an error $O(1/M)$ coming from
the real recovery, its implied constant is absolute.

## 2. Common starting positions at all lengths

Let $U$ be an integer multiple of $T_J$ with $U\ge q^4 T_J$.
Put $E=B_0+\log(2+U)$, and assume
$q^\delta(\log q)^k E/T_0=o(1)$ for every fixed $k$ used
in a group estimate. The scale choice in §7 satisfies this.
Take a uniform word in $\mathcal U(U)$ when nonempty and
fix one witnessing cut per word. An optional initial change
of basis at depth $b_{\rm init}$ as in
[ANCHORS §2](ANCHORS.md#2-transport-in-both-coordinates)
is allowed, with $0\le b_{\rm init}\log p\le T_{\max}$
and $T_J\le T_{\max}\le U/q^4$. Use the identity at depth
zero. Otherwise use a canonical short oriented basis for
the initial parent, followed by a deterministic reducing
matrix for the cut. All its extra entries are bounded by $K$.

From the resulting cut follow $U/T_0$ successive first crossings
of $e^{T_0}$, denoted by $W_i^0$ with entering rows $Y_i$.
Every boundary is good through $2U$. Indeed the initial cost
is at most $\log(2K)+T_{\max}/2$, and each step costs at
most $T_0+B_0$. For $0\le j\le J$ define
$$
 W_i^j=(W_i^0,\ldots,W_{i+m_j-1}^0),\qquad
 Z_i^j=Y_{i+m_j}=Y_iP(W_i^j)
$$
whenever the tuple fits. Products and real digits of a tuple
refer to its concatenation, which determines the tuple by
successive first crossings. We have
$$
 e^{T_j}\le l(W_i^j)\le e^{T_j+m_jB_0},\qquad
 \log|\operatorname{supp}W_i^j|\le m_j d(T_0)\le
       \mathfrak d_j:=M^{j+1}d(s).
$$
Here and below we use the exact integer splitting inequality
of [THREE-REAL-SAMPLES §2](THREE-REAL-SAMPLES.md#2-splitting-at-real-valued-heights).
All real heights may be nonintegral. A tuple is not required
to be the shortest crossing at its total nominal height.

Set
$$
 n=U/T_0-m_J,\qquad t_j=n/m_j,\qquad
 \mathcal I_{j,e}=\{e+\ell m_j:0\le\ell<t_j\},
 \quad 0\le e<m_j .
$$
These tilings have three useful properties.

1. For each $j$ the sets $\mathcal I_{j,e}$ partition the same
   set of starts $0\le i<n$ exactly. Thus $W_i^{j+1}$ exists at
   every such start for $j<J$. Each tiling has $t_jT_j=U-T_J$.
2. At fixed $j,e$, the tuple blocks are consecutive, with
   the output row of one the input row of the next.
3. Each tiling uses all except exactly $m_J$ of the basic
   crossings. The history
   $$
    \mathcal F_i=(Y_0[h_J],W_0^0,\ldots,W_{i-1}^0)
   $$
   determines every preceding parent and the current entrance
   through $h_J$. Advancing by a tuple appends that tuple to
   the history. This includes the unused basic words before
   the initial offset.

Take a common nonnegative error budget
$$
 \Delta=(U/s)d(s)-d(U)+C_1(T_{\max}+E)                         \tag{2}
$$
with a sufficiently large absolute $C_1$. For each fixed
$j,e$ one has
$$
 \begin{aligned}
 H((W_i^j)_{i\in\mathcal I_{j,e}})&\ge d(U)-O(T_{\max}+E),\\
 \sum_{i\in\mathcal I_{j,e}} e_i^j
 :=\sum_{i\in\mathcal I_{j,e}}
     \{\mathfrak d_j-H(W_i^j\mid\mathcal F_i)\}&\le\Delta,\\
 \sum_{i\in\mathcal I_{j,e}} I(W_i^j;\mathcal F_i)&\le\Delta .
 \end{aligned}                                                  \tag{3}
$$
To prove the first bound, specifying the initial residue costs
at most $T_{\max}+\log2$ by counting projective classes. The
further reducing matrix costs $O(B_0)$. Given the resulting
basis, all basic words specify the original slope to diameter
at most $4K^2e^{-2U}$ by the determinant comparison in
[MANY-HOLES §2](MANY-HOLES.md#tiling-and-passage-back-to-the-original-slope).
The original crossing cylinders have disjoint interiors and
length at least $e^{-2U}/(2(A+1)^2)$, so their additional log
count is $O(B_0)$. Omitting $m_J$ basic words costs at most
$m_J d(T_0)=O(T_J)$ by the rational convergent count.
The initial history costs another $O(T_J)$ by the trivial
projective count at $h_J$ and the omitted words. The chain
rule now gives the other two estimates, since each
$e_i^j\ge0$ and $t_j\mathfrak d_j\le (U/s)d(s)$.

For $j<J$ put $\Omega_i=W_i^{j+1}$ at the same start. For
later use,
$$
 \sum_{i\in\mathcal I_{j,e}} I(Y_i[h_j];\Omega_i)
           \le O(M\Delta).                                   \tag{4}
$$
Indeed each full tuple consists of $M$ consecutive $j$-words.
Its information is at most the sum of their history deficits,
by the chain rule. Each deficit is charged at most $M$ times.
For the final at most $M-1$ tuples extending past this tiling
use $H(Y_i[h_j])\le2T_j+\log2$ directly. This proves (4).

## 3. Selection of parents and the weight at each length

Set $G_i^0$ equal to the whole sample space and $G_i^{J+1}$
empty. For $1\le j\le J$ let $G_i^j$ be the event that for
at least one integer $a\in[F,h_{j-1}]$ the following inequality
holds at the actual values of the conditioning data,
$$
 d_{\rm TV}\left(
 \mathcal L(Y_i[a:a+r_j]\mid Y_i[a],W_i^j),\
                 {\rm Unif}(\mathbb Z/p^{r_j})\right)
                    \le q^{-b}.                               \tag{5}
$$
Take $d_0=d_{i,j}$ to be the first such $a$, or zero on failure
and at $j=0$. Put
$$
 E_i^j=G_i^j\setminus G_i^{j+1},\qquad
 B_i=({\bf1}_{E_i^j},d_0),\qquad
 \pi_{j,e}=t_j^{-1}\sum_{i\in\mathcal I_{j,e}}\Pr(E_i^j).
$$
The events $G_i^j$ need not be nested. At each fixed start
and outcome there is at least one transition from true to false.
The common starts imply
$$
 \sum_{j=0}^{J}\frac1{m_j}\sum_{e=0}^{m_j-1}\pi_{j,e}\ge1 .
                                                               \tag{6}
$$
The label $B_i$ has entropy $O(E)$ even though it may depend
on the next longer tuple.

### The law on a selected ball

For $j\ge1$ the event $d_0=a>0$ is determined by $(Y_i[a],W_i^j)$.
Indeed the earlier parents are already specified. Thus (5)
continues to hold on $G_i^j$ given the selected depth, its
parent and the word. The further restriction $E_i^j$ need
not preserve (5). Instead use the following weighted statement.
For any sets $\mathcal A$ of $r_j$-digit residues determined by
$(d_0,Y_i[d_0],W_i^j)$ on the branch $E_i^j$,
$$
 \begin{aligned}
 &\Pr(E_i^j,\ Y_i[d_0:d_0+r_j]\in\mathcal A)\\
 &\quad\le
 \mathbb E\left[{\bf1}_{G_i^j}
        \left\{\frac{|\mathcal A|}{p^{r_j}}+q^{-b}\right\}\right].
 \end{aligned}                                                  \tag{7}
$$
Extend the rule for $\mathcal A$ to all $G_i^j$ using the
same specified data, with empty sets where necessary. Then
drop the further restriction and apply (5). In particular
there is no factor counting the possible stopping depths.
The same statement holds for tests taking values in $[0,1]$,
by integrating their level sets.

### Short word records

Use any word-determined case $J_i$ of entropy $O(E)$, which
may specify the requested depth intervals. For $j\ge1$ the
first crossing at $T_{j-1}$ is determined by the first
$W_i^{j-1}$ of the tuple. Its log cost is at most
$d(T_{j-1})\le\mathfrak d_j/M$. At $j=0$ use the first
crossing at $s$, with the same allowance. Include the short
terminal suffix of [ANCHORS §5](ANCHORS.md#5-the-anchor-near-the-end-of-a-word)
and $P(W_i^j)\bmod p^{F+1}$. Together these two cost
$O_L(B_0)$. Write $V_i$ for the combined word records,
and set
$$
 J_i^*=(J_i,V_i,B_i).
$$
The first crossing is charged only as a short word record.
It is a function of the word, so it incurs no additional
cost in the information inequalities of §4. For the
weighted real entropy estimate we drop $V_i$ before
applying the bound.

## 4. The matrix and row information sums

Fix $j,e$ and a start $i\in\mathcal I_{j,e}$. Write
$W=W_i^j$, $Y=Y_i$, $Z=Z_i^j$ and $B=B_i$.
For fixed $d_0,Y[d_0]$ let $\mathcal M_v$ be the action of
$P(W)$ on that entire parent ball with output known modulo
$p^v$. At depth zero the ball is the whole projective line.
Only three properties are needed here. The actions are a
nested sequence, each determined by the word and that parent.
They give $Z[v]$ from $Y[v]$ when $v\ge d_0$. Finally an
action through $v+F$ identifies the refinements of length
$F$ above any fixed input parent bijectively with those above
its image, since $P(W)$ is unimodular.

Use group starts $v$ divisible by $D$ with $v\ge d_0+F$ and
$v+F\le h_j$. Over any one of the $L$ offsets take steps
of $LD$. Write $\sum^{\rm av}$ for the total over all
offsets divided by $L$. Each depth belongs to at most
$1+2/L$ groups in this averaged sense. The same estimates
apply to any shorter list by extending nonnegative charges.
Use the two contexts
$$
 \mathcal B_v=(J_i^*,Y[d_0],\mathcal M_v),\qquad
 \mathcal C_v=(\mathcal B_v,Y[v]),\qquad
 X=Y[v:v+F],\quad X'=Z[v:v+F].
$$
The first context allows the conditional matrix child law
to be compared with a history drawn independently in that
context. The second also fixes both row parents.

### Matrix child against the history

For the first context one has
$$
 \sum_{i,v}^{\rm av}
 I(\mathcal M_{v+F};\mathcal F_i\mid\mathcal B_v)
 \le (1+2/L)\left(\Delta+\sum_i H(B_i)\right).                 \tag{8}
$$
All conditional information sums at depth-dependent starts
are weighted by the probabilities of the specified contexts.
To prove (8), first fix the labels and selected parent in
$\mathcal B_v$ before the matrix action. Chain information
along the nested actions. The resulting sum at that start
is bounded by $1+2/L$ times
$I(W;\mathcal F_i\mid J_i^*,Y[d_0])$ after averaging.
The parent is determined by the history and $B_i$,
while $(J_i,V_i)$ is determined by $W$. Therefore
$$
 I(W;\mathcal F_i\mid J_i^*,Y[d_0])
 \le I(W;\mathcal F_i\mid B_i)
 \le I(W;\mathcal F_i)+H(B_i).
$$
Now use (3). This argument does not condition the history
on the input refinement before comparing it with the matrix.

In each context $\mathcal B_v$ let $\mu$ be the joint
conditional law of the matrix child and history, and $\nu$
the product of its conditional marginals. The mean of
$\mathrm{KL}(\mu\Vert\nu)$ is the corresponding summand in
(8). The squared Hellinger distance with convention
$\mathfrak h^2(\mu,\nu)=\sum_x(\sqrt{\mu(x)}-\sqrt{\nu(x)})^2$
is bounded by this divergence. For any bad event $A$,
$$
 \mu(A)\le2\nu(A)+2\mathfrak h^2(\mu,\nu),\qquad
 \nu(A)\le2\mu(A)+2\mathfrak h^2(\mu,\nu).
$$
This follows from the triangle inequality for the square
roots restricted to $A$.

### Hellinger estimate with both parents known

For the second context let
$$
 e_{i,v}=I(X;\mathcal M_{v+F}\mid\mathcal C_v)
           +I(X';\mathcal M_{v+F}\mid\mathcal C_v).
$$
Then
$$
 \sum_{i,v}^{\rm av} e_{i,v}=O(\Delta+t_j E).                 \tag{9}
$$
Here it is essential to extend the sums across all starts
before telescoping. At every fixed $F\le v\le h_j-F$,
even where the chosen $d_0$ is too deep, define a context.
On the unused event $d_0+F>v$ replace the ball and its action
by dummies, include $Y[v],Z[v]$ explicitly and use the full
word as child. This context and its child are still functions
of $(Y[v],W,B)$. Both row refinements are still identified
by a bijection given these data.

For these extended contexts, writing $A$ for the child, the
sum of the two mutual informations is at most
$$
 2 I(Y[v+F];W,B\mid Y[v])
   +H(Z[v+F]\mid Z[v])-H(Y[v+F]\mid Y[v]).                    \tag{10}
$$
Indeed $H(X\mid\mathcal C_v,A)=H(X'\mid\mathcal C_v,A)$,
and each is at least $H(Y[v+F]\mid Y[v],W,B)$. In the
two positive entropy terms retain just the respective
parent. This proves (10). Chain the first term over depths
and use
$I(Y[h_j];W,B)\le I(\mathcal F_i;W)+H(B)$.
The last two terms telescope over successive starts in the
tiling, leaving at most $(1+2/L)H(Y_{\rm last}[h_j])$
at the terminal row after averaging over offsets. This is
$O(T_j)$, covered by (2). Thus (9) follows. In particular
one pays for $B_i$ once up to the overlap constant, even
though that label may use a future word.

In an actual context let $\mu,\nu$ denote the two marginal
laws of $X,X'$, and let $f_A$ be the refinement bijection
associated with the actual child. The mean over contexts
and children satisfies
$$
 \mathbb E\,\mathfrak h^2((f_A)_*\mu,\nu)\le2 e_{i,v}.
$$
Insert the law of $X'$ conditional also on $A$, use the
triangle inequality, square, and use the two relative
entropies. Consequently the total rejection probability
for a squared-distance threshold $q^{-\delta/2}$ is
$O(q^{\delta/2}(\Delta+t_j E))$ in the averaged group sum.
The same bound (9) holds with the affine translation parameter
in place of the child if it is determined by the context and
child, by data processing.

## 5. Transfer to the next longer tuple

Fix $j<J$. At a depth $a=v+d'$ with $0\le d'<(L+1)D$
compare the conditional laws of $T'=Y[a:a+r_{j+1}]$ in
the following two experiments at their actual data:
$$
 \mu_{i,v,d'}=\mathcal L(T'\mid\mathcal C_v,Y[a]),\qquad
 \nu_{i,v,d'}=\mathcal L(T'\mid Y[a],\Omega_i),
 \qquad\Omega_i=W_i^{j+1}.
$$
The first is the conditional refinement of the group law
at the indicated intermediate digits. In particular it uses
the input parent, not the actual history. The second is
the law in (5) at the next length, with no extra labels.
The depth $a$ is in $[F,h_j]$ and $a+r_{j+1}\le v+F$.
The allowed range includes $d'=d+\rho$ for every $d<LD$.

The following estimate permits choosing a different tested
depth in each context:
$$
 \sum_{i,v}^{\rm av}\sum_{0\le d'<(L+1)D}
 \mathbb E\,d_{\rm TV}(\mu_{i,v,d'},\nu_{i,v,d'})^2
       \ll_{M,L} D\,(\Delta+t_j E).                           \tag{11}
$$
Use the extension at unused starts from (10). The intermediate
law $\mathcal L(T'\mid Y[a],\Omega_i,B_i)$ has finer
conditioning than either law being compared, because the
longer tuple includes $W_i^j$ and all word records. By
$d_{\rm TV}^2\le\mathrm{KL}$ and the triangle inequality,
the summand in (11) is at most
$$
 2I(T';\Omega_i,B_i\mid Y[a])
       +2I(T';B_i\mid Y[a],\Omega_i).
$$
For the first term one may discard $\mathcal C_v$ in the
conditioning after writing the relevant divergence as
$I(T';\Omega_i,B_i\mid\mathcal C_v,Y[a])$, since the
discarded data are a function of the retained data and the
variables following the semicolon in the mutual information.
Each absolute start $a$ occurs at most $L+1$ times before
averaging over offsets. The chain rule charges every digit
at most $D$ times over these consecutive $a$. The total is
therefore bounded by a constant times
$$
 D\sum_i\{I(Y_i[h_j];\Omega_i)+2H(B_i)\},
$$
proving (11) by (4). This also proves the bound if only the
terms on $E_i^j$ are needed, by restriction of nonnegative
terms.

On $E_i^j$ every $\nu_{i,v,d'}$ has total variation greater
than $q^{-b}$ from uniform by failure of $G_i^{j+1}$. Thus
the total probability, in the same sum, of $E_i^j$ together
with $\mu_{i,v,d'}$ within $q^{-b}/2$ of uniform is
$$
 O_{M,L}\bigl(q^{2b}D(\Delta+t_jE)\bigr).                    \tag{12}
$$
No union over histories or possible stopping depths is used.
If uniformity is known in mean over the intermediate digits,
Markov's inequality handles the exceptional fibers separately.

## 6. Entropy on selected intervals

At fixed $j,e$ write $s_j=T_j/M$ and
$\Lambda_i=(J_i,B_i)$. More generally this section allows
**any** labels $\Lambda_i$ of entropy $O(E)$ at each start,
including labels taken from a preceding block. Specify
intervals $[a_i,c_i)$ of
depths between zero and $h_j$, with both endpoints functions
of $\Lambda_i$. One may take the empty interval when the
case is unused. We have
$$
 \begin{aligned}
 &\sum_{i\in\mathcal I_{j,e}}
    H(Y_i[c_i]\mid Y_i[a_i],\Lambda_i)\\
 &\quad\le
 \mathfrak d_j\sum_{i\in\mathcal I_{j,e}}\mathbb E\left[
  \frac35\frac{(c_i-a_i)\log p}{T_j}
      +O(1/M){\bf1}_{a_i<c_i}\right]
       +O_{M,J}(\Delta+t_j E).
 \end{aligned}                                                \tag{13}
$$
When using this for group input entropies first discard the
extra conditioning, retaining only $\Lambda_i$ and the input
parent. In particular the short word records $V_i$ and the
selected parent are absent from the label in (13).

### Proof for tuples and labels depending on the future

We give the details adapting
[REAL-EQUATIONS §6](REAL-EQUATIONS.md#6-conditional-entropy-consequence).
There is a log support bound
$$
 \log|\operatorname{supp}Y_i[h_j]|
 \le20d(T_j)+O(E)\le20\mathfrak d_j+O(E)
$$
by the residue count in
[SHRINKING §3](SHRINKING.md#3-two-multiplicity-estimates).
The cuts have tests through $2U>200T_j$, so this estimate
and the deterministic real recovery in
[REAL-EQUATIONS (2)](REAL-EQUATIONS.md#1-statement-and-coordinates)
are available.

Let $V'_i$ denote the actual first crossing at $s_j$.
It has log support at most $d(s_j)\le\mathfrak d_j/M$. The
word $W_i^j$ can be specified by $V'_i$, the following $M-1$
such crossings, and an additional log count $O_{M,J}(E)$.
Indeed both the tuple and these $M$ crossings are prefixes of
the same continued fraction reaching $e^{T_j}$. If the tuple
ends earlier, give its length, with $O(\log(2+U))$ log cost
by the Fibonacci lower bound. If the tuple ends later, the
remaining word has continuant at most $e^{m_j B_0}$ by
supermultiplicativity. Counting the possible first columns
and the two rational expansions costs $O(m_jB_0+1)$. These
arguments apply even if a shorter tuple crosses its stated
height strictly before its end.

The chain rule and (3) therefore give
$$
 \sum_i\left\{\mathfrak d_j/M-
      H(V'_i\mid Y_i[h_j],\Lambda_i)\right\}
       \le\Delta+O_{M,J}(t_j E).
$$
Indeed one can first condition on the larger history and
the labels, paying at most $H(\Lambda_i)$ in the word deficit.
For each nonterminal $i$ the record
$Q_i=(W_i^j,W_{i+m_j}^j)$ gives the original slope to precision
$4T_j$ in the logarithmic convention of REAL-EQUATIONS, and
also gives $V'_i$. The records satisfy
$$
 \sum_i I(Y_i[h_j];Q_i\mid\Lambda_i)
    \le\sum_i\{e_i^j+e_{i+m_j}^j+H(\Lambda_i)\}
    \le2\Delta+O(t_j E),
$$
where the sums here omit the terminal position. This pays
for the possible dependence of the labels on the future.

Given the label and $Y_i[c_i]$, draw three independent
copies of the finite experiment. The information in the
three records about this residue given the label and
$Y_i[a_i]$ is at most three times the one-record bound by
conditional independence. If $\pi$ is the largest conditional
mass of $V'_i$ given the label and $Y_i[c_i]$, the probability
of a coincident pair or of the first sample lying in one of
the two excluded classes in REAL-EQUATIONS is at most $5\pi$.
Splitting off the largest atom gives
$$
 \pi\mathfrak d_j/M\le\log2+\mathfrak d_j/M
        -H(V'_i\mid\text{these data})
$$
in that conditional law. Averaging and using the preceding
deficit bound shows that paying for the entire row on failure
costs $O_{M,J}(\Delta+t_j E)$ in total. This uses the support
bound above and includes the case $\mathfrak d_j=0$.

On successful nonempty intervals use REAL-EQUATIONS (2) at
$s_j,T_j$ with $d(s_j)\le\mathfrak d_j/M$. Its leading cost
is exactly the bracketed expression in (13) times
$\mathfrak d_j$. The terminal position alone costs at most
$2T_j+\log 2$ by the projective count. This proves (13).

For example, take group starts $v$ in $[a_i,c_i)$ subject to
the requirements of §4. At each such group the input entropy
in $\mathcal C_v$ is bounded in mean by that given just
$Y_i[v],\Lambda_i$, using that group membership is decided
by the label. After averaging over offsets and chaining, the
sum is bounded by $1+2/L$ times (13) with the right endpoint
enlarged by $F$ on nonempty intervals, truncated at $h_j$.
The enlargement contributes only $O_L(B_0/T_j)$ in the
coefficient.

The same estimate applies to an output interval in place
of an input interval, by shifting its labels and endpoints
forward one position and using $Z_i^j=Y_{i+m_j}$. Take
the empty interval at the first position and pay at most
$2T_j+\log2$ separately at the last output, covered by
$\Delta$.

### Word entropy with the same weight

If $\mathcal E_i$ is any event specified by $\Lambda_i$,
the entropy available on this event satisfies
$$
 \begin{aligned}
 \sum_i\Pr(\mathcal E_i)
 H(W_i^j\mid\mathcal F_i,\Lambda_i,\mathcal E_i)
 \ \ge\ \mathfrak d_j\sum_i\Pr(\mathcal E_i)
              -\Delta-O(t_j E).
 \end{aligned}                                                \tag{14}
$$
Here a zero-probability term is zero and the entropy in
each summand is in the law restricted to $\mathcal E_i$.
Indeed the deficits relative to $\mathfrak d_j$ are
nonnegative for every conditioning value. Extend them to
all outcomes and apply (3) with a cost at most
$\sum_i H(\Lambda_i)$. If $N$ histories are drawn
independently given the word and label, their total information
about the word given the label is at most $N$ times the
conditional one-history information. Hence (14) holds for
this larger observation with error $O_N(\Delta+t_j E)$,
by $I(W_i^j;\mathcal F_i\mid\Lambda_i)\le I(W_i^j;\mathcal F_i)+H(\Lambda_i)$.

## 7. Counting the exceptions for the omitted classes

Use the following choices, keeping a common word of height
$U$ and its original cut for all the experiments. Write
$s_{\min}$ for any lower scale satisfying §1. There are
$S=\lceil\log^2 q\rceil$ scales, indexed by $0\le\ell<S$.
Set
$$
 \begin{gathered}
 G=100M^{J+2} q^2,\qquad s=G^\ell s_{\min},\qquad
 T_{\max}=M^{J+1} G^{S-1}s_{\min},\qquad U=q^4 T_{\max},\\
 B_*=\lceil T_{\max}/\log p\rceil,\qquad
 0\le b_{\rm init}<B_* .
 \end{gathered}
$$
Thus $U/s_{\min}$ is an integer independent of $s_{\min}$,
$\log U=\log s_{\min}+O_{M,J}(\log^3 q)$ and the error
assumption of §2 follows uniformly for $s_{\min}\ge q^3$.
The proof also works with the smaller $G=100M q^2$ because
it compares scales at a fixed level $j$.

Fix $j,e$ and a relative depth $1\le a'\le h_j$. Set
$a=b_{\rm init}+a'$. In the original coordinates let
$S_a(I)$ be the following set of classes above the parent
$Y_{\rm orig}[a]$. For $N=p^a$ and the original real forms
$f=(\alpha,-1)/(1+\alpha\rho_{\rm real})$, $g=(1,\rho_{\rm real})$,
take the annihilators through depth $a+D$ of columns $z$
primitive at $p$ satisfying
$$
 Y_{\rm orig}z\equiv0\bmod p^a,\qquad
 |fz|\,|gz|\le16N,\qquad \log(|gz|/\sqrt N)\in I .
$$
Each direction contributes at most once. The transport in
[ANCHORS (2)](ANCHORS.md#absolute-time-after-a-change-of-depth)
gives the same sets in the coordinates at $i$ at depth
$a'$ after subtracting a time $\theta_i$. This is the
initial shift of size $O(B_0)$ plus the sum of the logarithms
of the first entries of the rows $gP$ for the preceding
basic words in their respective cuts. In particular
$$
 T_j\le\theta_{i+m_j}-\theta_i\le T_j+m_jB_0,\qquad
 |\theta_i|\le2U.
$$
Write $s_j=T_j/M$ and
$$
 I_i=[\theta_i+4,\theta_i+s_j-5B_0],\qquad
 I_i^+=[\theta_i-3qT_j,\theta_i+3qT_j].
$$

* In the current coordinates every member of $S_a(I_i)$
  is absent from the support of the refinement of the input
  parent $Y_i[a']$ under any conditioning which fixes that
  parent and its first crossing at $s_j$. This is
  [ANCHORS §3](ANCHORS.md#3-a-common-family-determined-by-a-short-real-prefix).
* The class of [ANCHORS §5](ANCHORS.md#5-the-anchor-near-the-end-of-a-word)
  is determined by $Z_i^j[a']$ and the short terminal suffix.
  Its original time is within $12B_0$ of $\theta_{i+m_j}$.
  In current input coordinates the preceding at most $q$
  such classes from ends in this tiling form a list known
  from $\mathcal F_i$. Transport uses the intervening basic
  words. The new class and every listed class belong to
  $S_a(I_i^+)$ in the original coordinates.

For fixed $0<\gamma<\gamma'<1$ call the outcome exceptional
at $i,a'$ if $|S_a(I_i)|<q^\gamma$ and either
$|S_a(I_i^+)|>q^{\gamma'}$, or the larger set has size at
most $q^{\gamma'}$ and the new class is absent from the
preceding list in the same coordinates. Write $P_{i,a'}$
for this probability, with the scale and tiling understood.
Then
$$
 \operatorname{avg}_{\ell,b_{\rm init}}
 \frac{\log p}{t_jT_j}
   \sum_{i\in\mathcal I_{j,e}}\sum_{a'=1}^{h_j} P_{i,a'}
   \ll M/S+q^{\gamma'-1}.                                    \tag{15}
$$

To prove this, work pointwise in the original experiment.
For the second possibility split the consecutive ends of this
tiling into groups of at most $q$, using full groups except
possibly the last. Each counted end is a first occurrence in
its group. Through the last such end there are at most
$q^{\gamma'}$ distinct classes by the larger time window
there. This gives $O(q^{\gamma'-1})$ after normalization
since $t_j\ge q$.

For the first possibility use the indicator $F_{\ell,a}(x)$
on $[-3U,3U]$ of the conjunction
$$
 |S_a([x-s_j/4,x+s_j/4])|<q^\gamma,\qquad
 |S_a([x-4qT_j,x+4qT_j])|>q^{\gamma'} .
$$
Here $j$ stays fixed as $\ell$ varies. These sets require
log height at most
$3U+4qT_{\max}+1.5T_{\max}+O(1+\log p)<4U$ by
[ANCHORS §1](ANCHORS.md#1-definitions), since $a\le3B_*$.
At each $a,x$ at most one $\ell$ qualifies, by monotonicity
under inclusion and $G s_j/4\ge4qT_j$. A counted end forces
the indicator to be one throughout
$[\theta_i+s_j/3,\theta_i+2s_j/3]$. These intervals are
disjoint over $i$ for fixed tiling and initial depth. Since
$t_jT_j=U-T_J\ge U/2$, the proportion of such ends at
fixed $a'$ is at most $(6M/U)\int F_{\ell,a}$. Each
original $a$ is reached by at most $2T_j/\log p$ pairs
$(b_{\rm init},a')$ at the given scale. Consequently
the contribution to (15) is at most
$$
 \frac{12M}{U S B_*}\sum_{a=1}^{3B_*}
             \int_{-3U}^{3U}\sum_{\ell<S} F_{\ell,a}(x)\,dx
 \le 216M/S .
$$
Taking expectations proves (15).

For a group at $v$, mark exceptions at any of the depths
$v+d'$ with $0\le d'<(L+1)D$. This includes every depth
$v+d+u$ with $0\le d<LD$ and $0\le u\le\rho$. Sum over
the distinct depths, counting each depth at most $L+1$
times even over all offsets since $D\mid v$. Hence charging
$O_L(\log q)$ per marked group gives $o(t_jT_j)$ averaged
over the scale and initial depth, by (15). One must avoid
counting the same depth separately for each pair $(d,u)$.

## 8. The initial level without a uniform probe

Here $j=0$, $E_i^0$ is the failure of $G_i^1$ and $d_0=0$.
Use the coarser contexts
$$
 \mathcal C'_v=(J_i^*,Y_i[v],Z_i^0[v])
$$
so that the decoder needs only the preceding output parent.
At $v\ge F$ with $v+F\le h_0$ and $D\mid v$, the two
refinements satisfy
$$
 X'=uX+B'\pmod {p^F}
$$
for a unit $u$ fixed by the context and a translation $B'$
determined by the input parent and word. Indeed the projective
action has unit denominator in the chosen output chart.
Its change at increment $p^v X$ is given, after division
by $p^v$, by its derivative times $X$ modulo $p^F$ since
$v\ge F$. The derivative uses only the recorded matrix residue
and the input parent. Thus (9)–(12) hold with this coarser
context and child $B'$, since (10) uses only the two fixed
parents, the bijection, and measurability in $(Y[v],W,B_i)$.

In each context on $E_i^0$ accept a value of $B'$ when
$$
 \mathfrak h^2(\mathcal L(uX+B'\mid\mathcal C'_v),
              \mathcal L(X'\mid\mathcal C'_v))\le q^{-\delta/2},
$$
where $B'$ in the first argument is that fixed value.
If two accepted values disagree modulo $p^{LD}$, choose
one such pair by a fixed rule. Write $d<LD$ for the
valuation of their difference. By the triangle inequality
and $d_{\rm TV}\le\mathfrak h$, the law of $X$ is within
$2q^{-\delta/4}$ in total variation of its translate by a
unit times $p^d$. Project to $d+r_1$ digits and average
the first $p^{r_1}$ powers of this translation. The resulting
law has the same first $d$ digits and uniform next $r_1$
digits in every fiber. Thus in this context
$$
 \mathbb E\left[
 d_{\rm TV}\bigl(\mathcal L(Y_i[v+d:v+d+r_1]\mid
             \mathcal C'_v,Y_i[v+d]),{\rm Unif}\bigr)
            \mid\mathcal C'_v\right]
 \le2p^{r_1}q^{-\delta/4}\le2q^{-3\delta/16}.
$$
At least half the fibers by mass are within $q^{-b}/2$
of uniform for large $q$. Hence (12) bounds the total
probability of these ambiguous contexts by
$O_{M,L}(q^{2b}D(\Delta+t_0E))$ in the averaged group sum.
No factor counting the possible pairs is needed.

In every remaining context acceptance gives at most one
translation modulo $p^{LD}$. Given the history, this
determines the next $LD$ output digits. Charge a bit per
group and $L\log q$ on ambiguity or rejection. Equation
(9) bounds the total rejection probability by
$O_L(q^{\delta/2}(\Delta+t_0 E))$.

### Decoding the basic word

Put
$$
 k_0=\Big\lceil\frac{6s+50B_0}{\log p}\Big\rceil,\qquad
 n_0=\Big\lceil\frac{T_0+3k_0\log p+5B_0}{\log p}\Big\rceil .
$$
On $E_i^0$ draw three histories independently given $W_i^0$
and the label $\Lambda_i$, which at this level consists of
word data and the event indicator. The individual weighted
marginals are the original ones restricted to $E_i^0$.
Let failure mean that two input rows agree through $k_0$.
The total failure cost satisfies
$$
 \mathfrak d_0\sum_i\Pr(E_i^0)\Pr(\text{failure}\mid E_i^0)
             \ll_M\Delta+t_0 E .                             \tag{16}
$$
Indeed for each word the probability of the event times
the greatest mass on the event of an input class is at
most the greatest unrestricted mass given the word.
Independent draws coincide with probability at most the
greatest mass. It therefore suffices to use three times
the latter unrestricted bound.

For completeness, at $i>0$ decompose the preceding basic
word into the first $M-1$ crossings at $s$ and a final
suffix $V$. The first part ends strictly before the
crossing at $T_0$ since $(M-1)(s+B_0)<T_0$. The suffix is
a prefix of a crossing at $s$ and has log support
$d(s)+O(E)$ as an upper bound. Given $\mathcal F_{i-1}$,
that first part and $W_i^0$, its conditional entropy is
at least $d(s)-e_{i-1}^0-e_i^0$ by the chain rule.
Its entering row is fixed and giving $Y_i[k_0]$ leaves
$O(1+T_0)$ possibilities by
[the fixed endpoint bound](THREE-PADIC-SAMPLES.md#2-three-input-rows-usually-separate).
Hence the mean greatest mass of $Y_i[k_0]$ under this
conditioning times $d(s)$ is at most
$e_{i-1}^0+e_i^0+O(E)$ by splitting off a mode. Conditioning
just on $W_i^0$ can only decrease this mean greatest mass.
Sum, use $\mathfrak d_0=M d(s)$ and pay $\mathfrak d_0$
for the first position, covered by $\Delta$. This proves (16).

On success the three outputs through $n_0$ with determinant
sign recover the word. Indeed the quadratic interpolation
in [THREE-PADIC-SAMPLES §3](THREE-PADIC-SAMPLES.md#3-recovery-from-three-projective-images)
identifies its matrix up to sign modulo $p^{n_0-3k_0-1}$,
which exceeds twice the entry bound. Distinct stopping words
have disjoint cylinder interiors and so cannot have the same
matrix. At each offset send the short records once, the first
$O_L(D)$ output digits raw for each history, then groups
of $LD$ digits through $n_0$. The needed starts satisfy
$v+F\le h_0$ since $n_0+F\le h_0$. The decoder has both
parents in $\mathcal C'_v$ at each step. Averaging over
offsets is valid since each offset separately bounds the
same conditional entropy. All nonnegative group charges
may be extended over failures as well.

The short records cost at most $\mathfrak d_0/M+O_L(B_0)$
on each selected word. The bits cost $O_L(t_0T_0/\log q)$
in total, since group starts are multiples of $D$. Applying
(14) to the three histories and using (16) and the preceding
group charges proves
$$
 \begin{aligned}
 t_0\pi_{0,0}\mathfrak d_0
 &\le t_0\pi_{0,0}\mathfrak d_0/M
       +O_{M,L,\delta}\bigl(q^\delta(\Delta+t_0E)\bigr)
       +O_L(t_0T_0/\log q).
 \end{aligned}                                                \tag{17}
$$
Here $(q^{\delta/2}+q^{2b}D)\log q=O_\delta(q^\delta)$.
The argument used no assumption of a uniform interval on
entry to this first level.

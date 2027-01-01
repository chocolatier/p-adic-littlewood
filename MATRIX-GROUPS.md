# Counting a common matrix with many input rows

**Research draft.** We allow a loss of $q^\delta$ in the finite information
inequality for **arbitrarily small** fixed $\delta>0$. The estimate below
replaces three separate charges for projective outputs by a charge of
$2.04$ times the entropy of one input. Its application uses
[a sequence of tilings](MATRIX-TILINGS.md) and [variable-depth recovery](ADAPTIVE.md).
The argument is outside Lean.

At a split of the matrix the change of its value on a residue ball is a
quadratic polynomial in the input coordinate, up to a known unit. If the
short prefixes of this polynomial have sufficiently small probabilities,
Plancherel in three variables gives small Fourier coefficients of its values
at nearly all inputs. A small information cost then forces nearly uniform
input digits over a longer interval. Either we obtain a short description
of the matrix or we produce this longer interval. At the last length we
rule out the latter alternative using [the transport of missing classes](MULTISCALE.md#2-omitted-classes-and-a-bound-for-exceptional-blocks).

## 1. Parameters and laws

Fix $p$, $0<\delta<1$, $q=p^D$ and take $D$ sufficiently large. Write
$[j]$ for reduction modulo $p^j$, with $[0]$ trivial. All entropies use
natural logarithms. Put
$$
 \begin{gathered}
 b=\delta/1000,\quad \alpha=\delta/10^8,\quad
 m=\lfloor\delta D/4096\rfloor,\quad
 \rho=\lfloor\delta D/10^6\rfloor,\quad \zeta=\delta/10^7,\\
 \gamma=1-\delta/256,\qquad \gamma'=1-\delta/512,\qquad
 F=(L+2)D .
 \end{gathered}                                                    \tag{1}
$$
Here $L$ is a large fixed integer. The available probe length is
$r\ge\lfloor\delta D/16\rfloor$. At an intermediate stage choose a
desired length $r<r'\le1.002r$ with $r'\le D$. At the terminal stage
$r=\lfloor0.999D\rfloor$ and $r'=D$. Write $K=r'+\rho$, so $K/r<1.003$.

Each sample has an input row $Y$, a history $\mathcal F$ determining that
row to all required depths, a word $W$ and the projective output
$Z=YP(W)$. The integral matrix $P(W)$ has determinant $\pm1$. Fix
$d_0\ge F$, a ball $Y[d_0]=y_0$ and $v\ge d_0+F$. The common data $S$
are the following.

* The ball, $P(W)[F+1]$, and the full **function** $M_v$ sending every
  point of the ball to its projective output at depth $v$.
* The word case, a short initial crossing and a short terminal suffix as
  in [the anchor argument](ANCHORS.md), and the branch and depth labels
  of [MATRIX-TILINGS](MATRIX-TILINGS.md).

The $M_v$ form a nested sequence. Further conditioning on $y=Y[v]$
determines $Z[v]$. Use fixed affine charts on both balls, writing
$Y=y_0+p^{d_0}x$ in the first chart with a canonical lift of $y_0$.
The coordinate $x[r]$ is known from $y$. In the law conditional on
$S$ require, for every set $B$ of probe residues,
$$
 \Pr(x[r]\in B\mid S)\le q^\alpha(|B|/p^r+q^{-b}).               \tag{2}
$$
Indeed first select the earliest depth $d_0$ at which the next $r$
digits given $W,Y[d_0]$ are within total variation $q^{-b}$ of uniform.
Selection of this depth is determined by $W,Y[d_0]$. Every further
restriction determined by those data preserves the total variation bound
after mixing. If a further event excludes histories with a longer such
interval, condition on that event only when its conditional probability
is at least $q^{-\alpha}$. The other cases have total probability at
most $q^{-\alpha}$ before conditioning. This gives (2) even with $M_v$
specified.

Let $A=M_{v+F}$, let $\lambda$ be its law given $S$, and let $\omega$
be the law of $\mathcal F$ in this same conditional experiment. The
marginal of $y$ under $\omega$ is used for **all** counts in the group.
Given $S,y$ the next $F$ input and output digits $X,X'$ satisfy
$$
 X'=u_y X+B_A(y)\pmod{p^F},                                     \tag{3}
$$
where $u_y$ is a fixed unit. This follows by differencing the fractional
linear action on two lifts of $y$. The denominator is a unit in the
output chart, $v\ge F$ and the derivative modulo $p^F$ is known from
the short matrix. Use $\mu_y=\mathcal L(u_yX\mid S,y)$ and
$\nu_y=\mathcal L(X'\mid S,y)$. Unit multiplication preserves every
conditional digit entropy and the comparison with uniform over refinements.

### Passing to independent histories

At the chosen value $S=s$ suppose
$$
 I(A;\mathcal F\mid S=s)\le q^{-3\delta/4},\qquad
 \mathbb E_{y\mid s}\{I(X;B_A\mid s,y)+I(X';B_A\mid s,y)\}
          \le q^{-3\delta/4}.                                   \tag{4}
$$
All variables here have the actual joint law. Markov's inequality charges
the failed contexts with multiplier $q^{3\delta/4}$ in the summation.

Let $\mathfrak h^2$ denote the sum of squares of differences of square
roots of masses. By (3), conditioning on $B_A$, using $\mathfrak h^2\le {\rm KL}$ and the triangle inequality gives
$$
 \mathbb E_{A,y\mid s}\mathfrak h^2(\tau_{B_A(y)}\mu_y,\nu_y)
       \le 2q^{-3\delta/4}.
$$
Under the actual joint law the probability of squared distance above
$q^{-\delta/2}$ is at most $2q^{-\delta/4}$. Replacing the joint law of
$A,\mathcal F$ by $\lambda\otimes\omega$ changes this probability by
$O(q^{-3\delta/8})$ by (4) and Pinsker's inequality. Delete from
$\lambda$ all values $A$ for which this test fails on more than
$q^{-\delta/8}$ of $\omega$. Deleted mass is $O(q^{-\delta/8})$.

At the last stage one more deletion will be made in §5. The important
point is that **each remaining lift individually** passes for all but
$q^{-\delta/8}$ of the original histories. Thus this same average
failure bound holds under *any* probability law supported on the
remaining lifts. A node of the counting tree may have arbitrarily
small probability.

## 2. A split gives polynomial coefficients

Take any nonempty subset of the remaining lifts. Stop if its functions
through $v+LD$ agree. Otherwise let $d<LD$ be their first disagreement.
Their functions agree through $v+d$ on the ball and differ through
$v+d+1$. Fix one member $A_0$ and define
$$
 z_A(y)=\frac{B_A(y)-B_{A_0}(y)}{p^d}\pmod{p^K}.
$$
There are coefficients $a_A=(a_{A,0},a_{A,1},a_{A,2})\bmod p^K$ and
a unit $c_y$ common to all lifts such that
$$
 z_A(y)=c_y\left(a_{A,0}+a_{A,1}x+a_{A,2}\binom{x}{2}\right)
             \pmod{p^K}.                                       \tag{5}
$$
For $p=2$ take one further digit of $x$ to evaluate the binomial
coefficient. All required digits are known since $K+1\le F$.

Write the two actions in the chosen charts as $N_A/R_A$ and $N_0/R_0$
at $y_0+p^{d_0}x$. The numerator $N_A R_0-N_0 R_A$ of their difference
is quadratic. Its denominator is a unit and modulo $p^K$ is common to
all choices of $A$ since their matrices agree modulo $p^{F+1}$. The
numerator is divisible by $p^{v+d}$ at every integer $x$. Its values
at $0,1,2$ show by successive finite differences that it has
coefficients divisible by $p^{v+d}$ in the basis $1,x,\binom x2$.
Divide the coefficients by $p^{v+d}$. Evaluation at the chosen
representative of $y$ gives (5). The coefficients are determined
modulo $p^j$ by the relative function through $v+d+j$ for $j\le K$,
again by those three evaluations. The converse follows directly.
A split of length $j$ has at most $p^{3j}$ children.

Choose two lifts differing as functions at the first digit. For all
but $o(1)$ of the $y$ their difference in (5) has valuation
$\ell<\rho$. In fact a polynomial in that basis taking a unit value
has, after multiplying by two, an ordinary coefficient of valuation
at most one. Three roots modulo $p^\rho$ distinct modulo
$p^{\lfloor\rho/4\rfloor}$ would force every ordinary coefficient of
this doubled polynomial to have valuation larger than one by the
Vandermonde determinant. The root set therefore lies in two such
classes. By (2) its mass is at most
$q^\alpha(2p^{-\lfloor\rho/4\rfloor}+q^{-b})=o(1)$.
This pair is fixed before averaging over inputs.

## 3. The Fourier estimate

Let $\pi$ be an arbitrary probability law on this node. For an integer
$m-1\le h\le K$ assume that for every $m\le j\le h$,
$$
 \max_a\pi\{a_A[j]=a\}\le\zeta^{-1}p^{-2.016j}.                 \tag{6}
$$
Let $\sigma_y$ be the law of $z_A(y)$ under $\pi$. Its Fourier
coefficients at characters of conductor $p^j$ are
$$
 \widehat{\sigma_y}(t/p^j)
   =\mathbb E_\pi e^{2\pi i t z_A(y)/p^j},\qquad p\nmid t .
$$
For all but $o(1)$ of the original $y$ we have
$$
 \sum_{j=m}^{h}\sum_{\substack{t\bmod p^j\\p\nmid t}}
       |\widehat{\sigma_y}(t/p^j)|^2\le1/4.                    \tag{7}
$$

Here is the count. In the inner sum the factor $c_y$ permutes the
units $t$. By (5) the remaining characters in three variables are
$$
 (t,tx,t\binom x2)\pmod{p^j}.
$$
The first two coordinates determine both $t$ and $x\bmod p^j$.
Allowing $x$ modulo $p^{j+1}$ gives multiplicity at most $p$, even for
$p=2$. Plancherel for the probability mass of $a_A[j]$ gives total
squared Fourier mass at most
$p^{3j}\zeta^{-1}p^{-2.016j}$. Consequently the average of the inner
sum, over **uniform** $x[r]$ and taking the supremum over its further
digits, is at most
$$
 p\zeta^{-1}p^{3j-2.016j-\min(j,r)}
       \le p\zeta^{-1}p^{-0.013j}.                              \tag{8}
$$
Indeed for $r<j+1$ bound a supremum by the sum over possible lifts.
For $r\ge j+1$ use the uniform projection to $j+1$. The inequality
uses $j\le1.003r$. Apply Markov's inequality to the sum of these
suprema and then (2). The lost mass is
$O_p(q^\alpha(\zeta^{-1}p^{-0.013m}+q^{-b}))=o(1)$.
In particular this argument needs no information about the distribution
of the high digits of $x$.

## 4. How a small Fourier sum forces uniform digits

Assume (6). Let $\ell<\rho$ be as in §2. On all but $o(1)$ of the
original $y$, both fixed lifts and $A_0$ pass the individual distance
test, and the $\pi$-mass failing it is at most $q^{-\delta/16}$ by
Markov's inequality. Require also (7). For each such $y$ let
$$
 f_a(w)^2=\mu_y\{X_{\rm chart}[d+h]=a+p^d w\},
 \qquad 0\le a<p^d,\quad w\bmod p^h,\quad f_a\ge0,
$$
where $X_{\rm chart}$ denotes the coordinate with law $\mu_y$. By the
triangle inequality through $\nu_y$ and projection of distributions,
$$
 \mathbb E_{\pi}\sum_a\|\tau_{z_A(y)}f_a-f_a\|_2^2
      \le4q^{-\delta/2}+2q^{-\delta/16}.
$$
For the difference of the two fixed lifts, of valuation $\ell$, the
same sum without averaging is at most $4q^{-\delta/2}$.

Use the unitary Fourier transform of $f_a$. On each frequency of
conductor $p^j$ for $m\le j\le h$, the multiplier of the averaged
energy is $2-2\Re\widehat{\sigma_y}(t/p^j)\ge1$ by (7). On conductors
$p^\ell<p^j<p^m$ the multiplier for the fixed difference is at least
$16p^{-2m}$, by $|e^{2\pi i z}-1|\ge4\|z\|$. Thus the sum of squared
norms discarded on projecting each $f_a$ to functions of $w[\ell]$
is $O(q^{-\delta/16}+p^{2m}q^{-\delta/2})$.
The projected functions are the averages within the classes modulo
$p^\ell$. Squaring them gives a measure within twice the square root
of that error in $\ell^1$ by Cauchy–Schwarz. It is already uniform
within those classes. Restoring the true class masses costs at most
the same $\ell^1$ difference again. Undo the unit multiplier $u_y$.

It follows, for these $y$, that the conditional law of $X[d+h]$ given
$X[d+\ell]$ is within **mean** total variation $O(q^{-\delta/32})$
of uniform on the refinements. The same is true after replacing
$\ell$ by $\rho$, at a cost of a factor two by projecting and restoring
the masses of the smaller classes. In particular, for every
$m-1\le j\le h$,
$$
 H(X[d+j]\mid X[d],S=s,Y[v]=y)
       \ge (j-\rho)\log p-o(\log q).                           \tag{9}
$$
For example the entropy loss on each fiber is at most $\log2$ plus
its total variation distance times $j\log p$ by coupling. Inequality
(9) remains true after averaging over all $y$, including those
discarded. All the $o(1)$ errors are uniform in the node and the
choice of $\pi$. In particular conditioning the selection of a node
on seeing an extremely unlikely prefix causes no deterioration.

## 5. There must be concentration at some length

We next exclude (6) with **$h=K$** at any node, for any law on its
remaining lifts. Two final tests on the original context are needed,
according to the stage.

### Intermediate stage

Here the branch excludes a longer interval of nearly uniform digits.
In detail, at all depths $a=v+d+\rho$ for $0\le d<LD$ the law of the
next $r'$ digits given $Y[a]$ and the next longer word $\Omega$ has
total variation **larger** than $q^{-b}$ from uniform at every actual
sample in this branch. This law is computed before restricting to the
branch. We use only groups with these depths in the range defining
the next event. End groups outside that range can be charged directly.

At $S=s$ require the following for every one of those $a$. Compare the
law just described with the law given $S=s,Y[a]$, evaluated at the
actual values of the conditioning variables. Their mean squared total
variation distance, in this conditional experiment, must be at most
$q^{-4b}$. These are the comparison tests of
[MATRIX-TILINGS](MATRIX-TILINGS.md). Summing their failures costs at
most $q^{4b}$ times the sum of the squared distances. They apply to
every possible $d$ before any choices made in a tree.

If (6) holds through $K$, §4 shows that for all but $o(1)$ of $y$,
the second law at $a=v+d+\rho$ is within mean total variation
$O(q^{-\delta/32})$ of uniform. Indeed $K-\rho=r'$ and $Y[a]$
includes $y$. On this set integrate the triangle inequality. Its left
side is at least $(1-o(1))q^{-b}$, whereas its right side is
$O(q^{-\delta/32})+q^{-2b}$ by Cauchy–Schwarz for the comparison
test. This is impossible.

### Terminal stage

At this stage use the three observations of
[MULTISCALE §2](MULTISCALE.md#common-time-coordinate) with the
parameters $\gamma,\gamma'$ in (1). The following version allows for
the extra conditioning.

For each $a=v+d'$ with $0\le d'<(L+1)D$, look at the $q$ refinements
of $Y[a]$ in its next $D$ digits, in the law conditional on $S,Y[a]$.
Except for the transport exception of that section, at least one of
the following holds for the sample.

1. At least $q^\gamma$ refinements have zero conditional mass.
2. A list of at most $q^{\gamma'}$ input refinements, known from the
   history, contains a member carried to a specified output refinement
   determined by the output parent $Z[a]$ and the short suffix in $S$.

Indeed all the short forward omissions are common to cuts with that
parent and initial crossing. The second option uses just the **distinct**
transported classes in the preceding list. If the list is too large
we can replace it by the empty list, since the bound on the larger
interval in MULTISCALE holds whenever the second option is needed
outside the exception. On a history with $Y[a]$ known, the second
option is a relation involving only $A$ and the history. Formula (3)
holds also on every listed refinement, with $a+D\le v+F$.

Require the conditional probability that one of these alternatives
fails to hold, meaning that **both** are absent at some depth, to be
at most $\epsilon_0$ at $S=s$. Here $\epsilon_0=o(1)$ can tend to zero
arbitrarily slowly. The averaged failure cost is at most the sum of
transport exception probabilities divided by $\epsilon_0$. Under the
product law $\lambda\otimes\omega$ the probability rises by at most
$O(q^{-3\delta/8})$ by (4). Delete lifts for which the relation fails
somewhere on more than $(\epsilon_0+O(q^{-3\delta/8}))^{1/2}$ of the
histories, taking a sufficiently large fixed constant in this expression.
This is the further deletion announced in §1. It removes $o(1)$ mass,
and under every law $\pi$ on the remaining lifts both alternatives
are absent somewhere with probability $o(1)$ under $\pi\otimes\omega$.

Suppose now (6) holds through $K=D+\rho$. Use the good $y$ of §4 and
choose $d'=d+\ell(y)$. The probability under $\omega$ of the first
option is $o(1)$. In fact the mean total variation of the next $D$
digits above this parent from uniform is $O(q^{-\delta/32})$ by §4
**at $\ell$**. The first option would cost at least
$q^{\gamma-1}=q^{-\delta/256}$ in total variation. We may discard
the $o(1)$ of bad $y$ outright.

For the second option fix the history. As $A$ varies in the node,
the first $d$ digits of $B_A$ agree. There are at most $p^\ell$
possible output parents at $a$. For each such parent, each specified
input refinement gives just one possible value of $B_A$ through
$d+\ell+D$ by the fixed multiplier in (3). Thus the second option
restricts $z_A(y)[\ell+D]$ to at most $p^\ell q^{\gamma'}$ values.
By (7), the Fourier mass of its law under $\pi$ at conductors at least
$p^m$ is at most $1/4$. There are at most $p^m$ other frequencies
and each squared coefficient is at most one. Plancherel on the cyclic
group and Cauchy–Schwarz give an upper bound for the probability of
the second option of
$$
 \left(\frac{p^\ell q^{\gamma'}(p^m+1)}
                   {p^\ell q}\right)^{1/2}=o(1),
$$
since $m/D\le\delta/4096<1-\gamma'$. Both probabilities therefore
tend to zero, contradicting the deletion property. Using the shift
valuation $\ell$ here avoids any assumption of uniformity on the
first $\ell$ digits.

## 6. A variable-length prefix code

At any node as in §2 let $\lambda_0$ be the conditional distribution
of its full lifts, using the original $\lambda$ after the deletions.
Call a prefix of length $j$ of the polynomial coefficients **heavy**
if
$$
 m\le j\le K,\qquad \lambda_0\{a_A[j]=a\}\ge p^{-2.016j}.
$$
There is a least $J\in[m,K]$ for which the mass with **no** heavy
prefix through $J$ is below $\zeta$. Otherwise normalize the mass
with no heavy prefix through $K$, obtaining a law $\pi$ satisfying
(6) at $h=K$, contrary to §5. Normalize instead the mass with no
heavy prefix through $J-1$. This is at least $\zeta$ and gives (6)
at $h=J-1$, including when $J=m$. Therefore (9) holds simultaneously
for $m-1\le j\le J-1$. For $j=J$ it holds with a further loss of at
most $\log p$ by monotonicity.

Split the node by the first heavy prefix of each member through $J$,
using its length-$J$ prefix if there is none. These children are
prefix-free. Let $j_C$ be the length of a child $C$ and $\bar j$ its
conditional mean. The entropy of this split is at most
$$
 2.016\,\bar j\log p+3\zeta K\log p+\log 2 .                    \tag{10}
$$
Indeed each heavy child has self-information at most
$2.016 j_C\log p$. The other children together have mass below
$\zeta$ and there are at most $p^{3K}$ of them. At the same time,
with probabilities of children independent of the marginal used
inside the entropies, (9) gives
$$
 \sum_C \lambda_0(C)
 H(X[d+j_C]\mid X[d],S=s,Y[v])
       \ge(\bar j-\rho-1)\log p-o(\log q).                     \tag{11}
$$
The ratio of (10) to (11) is less than $2.04$ for all sufficiently
large $q$. Indeed $\bar j\ge m$, $\rho/m\to0.004096$, and
$\limsup 3\zeta K/m\le0.00123$.

Recurse on every child. The next disagreement comes at or after
$d+j_C$. Along each path the charged intervals are disjoint and
contained in $[0,F)$. For a **fixed path**, their conditional entropies
in the original law sum to at most $H(X\mid S=s,Y[v])$ by the chain
rule. Now average over the paths of the tree. This order is possible
because the marginal inside every term of (11) is exactly the same.
The tree determines $M_{v+LD}$ and its entropy is the sum of its
probability-weighted split entropies. Restoring deleted lifts costs
a bit and at most $3LD\log p$ times their probability. The latter
bound follows from (5) with $d=0$ and length $LD$ in place of $K$,
using $LD+1\le F$. We conclude
$$
 \boxed{\quad H(M_{v+LD}\mid S=s)
       \le2.04\,H(X\mid S=s,Y[v])+o(\log q).\quad}             \tag{12}
$$
The error is uniform for contexts passing the stipulated tests at the
given stage. Failed contexts cost at most $3LD\log p$ each. The
estimate is for a **matrix function** on one ball. It is not a bound
on the entropy of an arbitrary triple of separately sampled outputs.

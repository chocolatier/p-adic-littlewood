# Quadratic periods, their largest digits and the number of classes

This is a mathematical review of [QUADRATIC.md](QUADRATIC.md), with several
extensions. The arguments below are on paper. The computations use exact
integers. Neither has been formalized in Lean.

Write $N_\ell$ for the number of qualifying classes of **least** period
$\ell$, and $M_\ell$ for the largest periodic digit among them when the set
is nonempty. A class qualifies if some representative satisfies
$\alpha\sim\alpha/2\sim(\alpha+1)/2$.

* **Largest digit.** For every $\ell\ge3$ the largest digit is attained by
  a unique class. Except for $M_7=11$, the three families in the draft
  attain the exact maxima
  $$
  M_{2m+1}=2^m+1,\qquad
  M_{2m}=\begin{cases}
    2^{m-1}+3 & m\text{ even},\\
    3\cdot 2^{m-2}+1 & m\text{ odd}.
  \end{cases}
  $$
* **Abundance.** Two families indexed by coprime positive integers give
  $N_\ell\ge (1-o(1))(\varphi(\ell)+\varphi(\ell+2))/6$.
  There is a further contribution $\varphi((\ell+2)/3)-1$ when
  $\ell\equiv1\bmod3$. In particular $N_\ell\to\infty$.
  Allowing general factorizations of $2^g-1$ gives a much faster rate.
  Section 5 proves $N_\ell/\ell^A\to\infty$ for every fixed $A$, with
  a quantitative bound valid at every sufficiently large length.
* **Prescribed maximum.** For each fixed $H\ge1$, the positive integers
  occurring as periodic maxima of at least $H$ distinct qualifying
  nonprincipal classes have natural density one. This includes a
  relative density-one subset of the even integers.
* **Arithmetic check.** For nonsquare $\Delta\equiv1\bmod8$, qualification
  is equivalent to the occurrence of leading coefficient $2$ in the
  reduced principal cycle of discriminant $\Delta$. This gives a direct
  enumeration of the principal classes.
* **Upper bound.** A generating function for the transition counts
  gives $N_\ell\le(1+o(1))(1+\sqrt2)^{\ell+1/2}/(2\sqrt{\pi\ell})$.

## 1. What the two questions ask

[Vitorino and Vukusic, pp. 7 and 17](https://arxiv.org/pdf/2506.04110#page=17)
use equivalence by determinant $\pm1$, or, equivalently, equality of
continued-fraction tails after deleting finite prefixes. Problem 3 concerns
classes admitting a suitable representative. Problem 4 counts inequivalent
examples of each period length. Once a class has a suitable representative,
every representative has the same least period length. Thus counting each
primitive period up to cyclic rotation answers the stated counting question.
Reversing a period is an extra operation and can change its class. The two
length-23 cycles of discriminant $2089$ are an example.

I find the lattice argument, the cutoff, the finite count and the three
displayed families in [the draft](QUADRATIC.md) valid. The following details
clarify potential pitfalls.

1. The two sublattices are distinct because their lines modulo $2$ are
   distinct. Their integral multipliers commute. A product of the two
   reductions has image in both lines, so it vanishes. Each reduction is
   therefore a projection with the other line as kernel. The primitive
   polynomial $Ax^2+Bx+C$ gives the full multiplier ring
   $\mathbb Z+\mathbb Z A\alpha$ even if its discriminant is nonfundamental.
   The trace-discriminant identity gives
   $t^2-\Delta u^2=\pm8$ with odd $t,u$. Conversely an odd solution and
   its conjugate give complementary projections. For a specified
   representative the omitted line is the one spanned by $1$ precisely
   when $A$ is odd. One can always arrange this by a unimodular basis
   change. The transpose in §2 of the draft is essential when acting on
   the slope column.
2. For a commuting odd-trace matrix $T$ of absolute determinant $2$,
   the period matrix $P$ reduces to $I$ modulo $2$. Over $\mathbb F_2$
   the only invertible matrix preserving both one-dimensional eigenspaces
   is $I$. Thus $T P^j$ retains odd trace for **every** integer $j$.
   If $\epsilon>1$ is the expanding eigenvalue of $P$, normalize by
   $P^j$ as in the draft. With $e=\det P=\pm1$ the trace then satisfies
   $$
   t^2\le2(\epsilon+\epsilon^{-1}+2)
       =2\operatorname{tr} P+4+2(1-e)/\epsilon
       \le2\operatorname{tr}P+8 .
   $$
   Hence $\Delta u^2\le2\operatorname{tr}P+16$ in both determinant
   signs. There is no need to assume that $P$ generates the full unit
   group for this estimate.
3. In the five-state test the next digit selects $F,S$. The preceding
   digit distinguishes $A,D$ at a cyclic cut. The matrix $M$ at a cut
   agrees with the prescribed kernel there, since
   $M H(a)=H(v)N$ transports it by $H(a)^{-1}$. For an entire period,
   $P\equiv I\bmod2$ returns the kernel. If $T$ has that kernel then
   $M\operatorname{adj}(T)$ is even and $MT^{-1}$ is unimodular.
   Consequently the nonempty output period is a power of a rotation of
   the input, with exponent exactly one by equality of expanding
   eigenvalues. For the prefix matrix $R$ of that rotation,
   $RMT^{-1}$ commutes with $P$, hence with $T$ in their common real
   eigenbasis, so $RMT^{-1}\equiv I\bmod2$. This justifies both directions
   of the odd trace test. In [periods.cpp](search/periods.cpp) positivity
   and integrality of each variable output enforce the digit restrictions
   on $F,W$. A free affine cycle can be shifted by $2^{\ell+1}$ at its
   starting digit. All changes propagate by positive powers of two or
   their reciprocals, so each changed digit still has the same parity.
   This contradicts the bound for periods of length at most $\ell$ if
   even one such assignment passes the trace test.
4. The first family is the classical Shanks sequence. A precise reference
   for its expansion and period $2r+1$ is
   [Patterson, printed pp. 28–29](https://arxiv.org/pdf/math/0703519#page=34).
   Section 4 below gives the three families together with additional ones.
   I make no priority claim about the general continued-fraction families.

## 2. Leading coefficients and a short discriminant test

Let $d=\sqrt\Delta$. At each cut of the purely periodic expansion write
the complete quotient as
$$
\xi_i=\frac{d+B_i}{2A_i},\qquad
\xi_i>1,\quad -1<\xi_i'<0,\qquad a_i=\lfloor\xi_i\rfloor.
$$
The primitive defining equation has leading coefficient $A_i>0$. Here
$B_i$ is the **negative** of its linear coefficient. The reduction
inequalities and the transformation $\xi_{i+1}=1/(\xi_i-a_i)$ give
$$
|d-2A_i|< B_i<d,\qquad A_i<d,\qquad
B_{i+1}=2A_i a_i-B_i,\qquad
\Delta=B_{i+1}^2+4 A_i A_{i+1}.                     \tag{6}
$$
The identity for the discriminant follows by unimodular substitution, so
no common factor is lost. Indices are cyclic. Different cuts of a least
period give different pairs $(A_i,B_i)$.

Call a class *principal* here if some $A_i=1$. There is at most one such
class for a given $\Delta\equiv1\bmod8$. Its reduced quotient for $A_i=1$
is $(d+M)/2$ for the unique odd integer $d-2<M<d$. Conversely this
quotient is reduced for every positive nonsquare discriminant
$\Delta\equiv1\bmod8$. Its digit is $M$. As $d>4$ and all other cuts
have $A_i\ge2$, all other digits are $<d/2<M$.

For the prefix column $v_i=H(a_0\cdots a_{i-1})(1,0)^{\mathsf T}$, the
quantity $R$ of [QUADRATIC.md §2](QUADRATIC.md) is $R(v_i)=d/A_i$.
Recall the two facts used there. A primitive column with $R>2$ is
equivalent to a prefix column up to sign and powers of $P$, by Legendre's
criterion after applying a large power of $P$. For a qualifying class the
projective iterates of $T$ on a rational line are all distinct modulo
powers of $P$. Indeed $T^jP^k$ for $j>0$ would otherwise be scalar. It has
absolute determinant $2^j$ and is nonzero modulo $2$, which excludes an
integral scalar.

**Principal cycle criterion.** For each positive nonsquare
$\Delta\equiv1\bmod8$, the equation $t^2-\Delta u^2=\pm8$ in odd
integers is solvable if and only if $A_i=2$ somewhere in the principal
cycle.

To see necessity, take $A_0=1$. The first column of the transposed
multiplier $T$ has odd lower entry $u$ and coordinate gcd dividing $2$,
so is primitive. Its $R$ equals $d/2>2$, hence some cut has $A_i=2$.
For sufficiency, the value at $v_i=(a,b)^{\mathsf T}$ of
$X^2-MXY+(M^2-\Delta)Y^2/4$ is $\pm A_i$, by the leading coefficient
after the prefix substitution. If $A_i=2$ then $a-b(d+M)/2$ has norm
$\pm2$ in the multiplier ring. Its trace is odd. Otherwise the
trace-discriminant equation would also force the square-root coefficient
to be even, and division by four would give a difference of two squares
congruent to $2$ modulo $4$. This proves the criterion.

**Restriction on nonprincipal classes.** Rotate the period so that
$A=A_0$ is minimal and put $R_*=d/A$. Let
$j=\lfloor\log_2 R_*\rfloor$. In a qualifying class $A$ is odd.
If $A$ were even, the initial column $e_1=(1,0)^{\mathsf T}$ would
be an eigenline of $T$ modulo $2$. Either $T$ or $\operatorname{adj}(T)$
would then send it to an even column. After removing the gcd, its $R$
would be $2R_*>2$, impossible at a cut.

For odd $A$ the lower-left entry $Au$ of $T$ is odd, so $e_1$ lies on
neither eigenline modulo $2$. All columns $T^h e_1$ and
$\operatorname{adj}(T)^h e_1$ for $h\ge1$ are primitive, since the two
reductions are projections and the only possible common prime divisor
is $2$. Their $R$ values are $R_*/2^h$. For $j\ge1$ we obtain at least
$2j-1$ distinct cuts with $R>2$, taking $h=1,\ldots,j-1$ on both sides
and including the initial column.

Every one of these prefix columns belongs to
$\mathbb Z\times A\mathbb Z$. Indeed $T,\operatorname{adj}(T),P,P^{-1}$
all have lower-left entry divisible by $A$, since each is the transpose
of a multiplier at this cut. Two consecutive prefix columns have
determinant $\pm1$, including across the period boundary after applying
$P$ to the first column. Therefore if $2j-1>\ell/2$, the class is
principal. In particular, for **every nonprincipal qualifying class**
$$
\max_i a_i<R_*<2^{1+\lfloor(\ell+2)/4\rfloor}.                 \tag{7}
$$

## 3. Exact maximum and its unique class

The three families in [QUADRATIC.md §4](QUADRATIC.md), also proved in
§4 below, give the asserted lower bounds. The exceptional value at
length seven comes from $x^2-11x-4$ with $(r,g)=(2,3)$ in the first
family below. For lengths at most six one can enumerate the words
allowed by the draft's bound (4) directly. For lengths seven through
seventeen, (7) excludes every nonprincipal class from equality or
improvement. The principal cycle test of §2 then gives the short table
below. The discriminants needed for this table are $<1024^2$ by the
$R>2$ argument, since $2\lfloor\log_2 d\rfloor-1\le\ell$.
The last row counts classes attaining the maximum.

| $\ell$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $M_\ell$ | 3 | 5 | 5 | 7 | 11 | 11 | 17 | 25 | 33 | 35 | 65 | 97 | 129 | 131 | 257 |
| Multiplicity | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 |

For the rest of the proof let $\ell\ge18$. Take any class attaining or
exceeding the proposed value. It is principal by (7). Set
$$
n=\lfloor\log_2 d\rfloor,\qquad Q=2^n,\qquad Q<d<2Q .
$$
If $\ell=2m+1$ then $n\ge m$, and if $\ell=2m$ then $n\ge m-1$.
In both cases $n\ge8$. Choose $A_0=1$, so $B_0=M$ is the largest
digit and $d-2<M<d$.

### How many cuts have power-of-two coefficients?

There is one cut with $A_i=1$ and there are exactly two with
$A_i=2^k$ for each $1\le k\le n-1$. The lower bound follows from
the two directions of the column orbit in §2. For the upper bound,
$B_i^2\equiv\Delta\bmod 2^{k+2}$ by (6). For two such odd roots
$b,c$, one of $b-c,b+c$ is divisible by $2^{k+1}$ since the other
is exactly divisible by $2$. Thus at most two residues modulo
$2^{k+1}$ can occur, and the interval in (6) has length at most
$2^{k+1}$.

At $k=n$ the count is either zero or two. In fact
$-1/\xi_0'=\xi_1$ and reversing the continued-fraction steps gives
$-1/\xi_i'=\xi_{1-i}$ for all $i$. This follows by applying the step
$\xi_i=a_i+1/\xi_{i+1}$ to the conjugate and observing that
$-1/\xi_{i+1}'=a_i+1/(-1/\xi_i')$. Consequently $A_{-i}=A_i$
and $B_{-i}=B_{i+1}$. If $A_i=2^n$ and $-i=i$ modulo the period,
then $B_i=B_{i+1}=A_i a_i$, impossible since $B_i$ is odd. Larger
powers cannot occur because $A_i<d$.

Write $K=n$ or $n-1$ for the largest exponent occurring, and
$z=\ell-(2K+1)$ for the remaining cuts. The lower bounds on $n$ give
$0\le z\le3$ and $K>z$.

### Adjacent powers restrict the discriminant

There are at least $2K+1-z$ directed edges of the period on which
both coefficients are powers of two. For each such edge,
$$
A_i=2^k,\quad A_{i+1}=2^h,\quad
\Delta=B_{i+1}^2+4\cdot 2^e,\quad e=k+h\ge1.               \tag{8}
$$
Here $e=0$ is excluded by $\Delta\equiv1\bmod8$. For each exponent
$e$ there is just one possible positive $B_{i+1}$, so each ordered
pair $(k,h)$ occurs at most once.

* For $e\le n$ the odd integer $b=B_{i+1}$ satisfies
  $b^2>Q^2-4Q$, hence $b\ge Q-1$. Then $2^e\le Q\le b+1$,
  and equality $2^e=b+1$ is impossible since $\Delta$ is nonsquare.
  It follows that $d<b+2$, so $b=M$. There is at most one such $e$,
  say $r$, and $A_1=(\Delta-M^2)/4=2^r$ by (6), giving $r\le K$.
* For $e\ge n+1$ there is also at most one exponent, say $s$.
  Two different positive roots from two exponents would give
  $2^{n+2}\mid b\pm c$ for one choice of sign. This is impossible
  since $b+c<2d<4Q$.

Either exponent alone can provide at most $K+1$ edges, while
$2K+1-z>K+1$. Both are present. Counting ordered pairs with the two
possible sums gives
$$
2K+1-z\le(r+1)+(2K-s+1),\qquad
1\le g=s-r\le z+1\le4.                                   \tag{9}
$$
Write $B$ for the positive root belonging to $s$. Factoring the
difference of squares gives
$$
\frac{M-B}{2}\frac{M+B}{2}=2^r(2^g-1).
$$
The two factors have opposite parity. The even one is $t2^r$, the
odd one $u$, where $tu=2^g-1$. Since $r\ge n-3\ge5$ and $u\le15$,
$$
 M=t2^r+u,\qquad B=t2^r-u .
$$
In fact $t2^r\ge Q$. Otherwise the gap to $Q$ would be at least
$2^r\ge32$, contradicting $M>d-2>Q-2$.

**The top power occurs.** If $K=n-1$, then $j=s-n$ lies between
$1$ and $n-2$. We have $d+B>M+B=2t2^r\ge2Q$ and hence
$$
 d-B=\frac{4Q\,2^j}{d+B}<2\cdot 2^j.
$$
Thus $B$ belongs to the admissible interval in (6) for $A_i=2^j$,
and it satisfies the necessary square congruence. Both possible
residues for this interval are already represented by the two known
cuts of exponent $j$. Their roots are distinct and the interval contains
at most one representative of each residue, so $B$ is one of them.
The preceding coefficient is then $2^s/2^j=Q$ by (6), a contradiction.
This proves $K=n$.

### The only candidates at the maximum

For $\ell=2m+1$ we now have $n=m$ and $z=0$. Then (9) forces
$g=1,r=n,t=u=1$, so $M=2^m+1$.

For $\ell=2m$ we have $n=m-1$ and $z=1$. If $g=1$, then
$r=n,t=u=1$, which gives the odd least period $2n+1$ and is
impossible here. If $g=2$ then $r\in\{n-1,n\}$, $tu=3$. The bounds
$Q\le t2^r<2Q$ leave just two possibilities
$$
 (r,t,u)=(n,1,3),\quad (n-1,3,1).
$$
Only the triple with odd $r$ can qualify. Indeed, writing $x=2^r$,
the discriminants are $(x+1)(x+9)$ and $(x+1)(9x+1)$ respectively.
For even $r$ one has $x\equiv\pm1\bmod5$, so $5\mid\Delta$ in
either case. Neither $8$ nor $-8$ is a square modulo $5$.
For odd $r$ the families in §4 give the claimed periods. In both
parities of $\ell$, the data $(M,r)$ now determine the unique
discriminant $M^2+4\cdot 2^r$ and hence the unique principal class.

## 4. Two families for all coprime positive parameters

Let $r,g\ge1$ be coprime, $q=2^r$ and $c=2^g$. For the positive
root of $x^2-mx-q=0$ the following are **least** period lengths.
The maximum is $m$ and occurs only once in the period.

| $m=tq+u$ | $(t,u)$ | Least period |
|---|---|---|
| $q+c-1$ | $(1,c-1)$ | $\max(2r+g,3g-2)$ |
| $(c-1)q+1$ | $(c-1,1)$ | $2r+3g-2$ |

The two rows agree at $g=1$. Setting $g=1,2$ gives exactly the three
families in [QUADRATIC.md](QUADRATIC.md).

### Qualification

Write $\alpha$ for the positive root and $\delta=\alpha-m=q/\alpha$.
Then $0<\delta<1/t$, the conjugate is $-\delta$, and the root is
irrational since a rational algebraic integer would be integral.
The polynomial is primitive with odd $m$. The norms are
$$
N(\alpha)=-q,\qquad N(1+t\alpha)=1+tm-t^2 q=c.
$$
Choose integers $a\ge1,b\ge0$ with $ar-bg=1$. Then
$$
\gamma=2^{-bg}\alpha^a(1+t\alpha)^b\in\mathbb Z[\alpha],\qquad
N(\gamma)=(-1)^a2.
$$
To prove integrality when $b>0$, reduce modulo $2^{bg}$. The defining
polynomial has two roots modulo $2$, one even and one odd. Each lifts
uniquely through every power of two since the derivative is odd.
Evaluation at those roots identifies the quotient ring with a product
of two copies of $\mathbb Z/2^{bg}\mathbb Z$, as the difference of
the roots is a unit. At the even root $x$ we have $x(x-m)=q$ with
$x-m$ odd, hence $x^a$ vanishes. At the odd root $y$ the factor
$1+ty$ times the unit $1+tx$ equals $c$ modulo $2^{bg}$, so
$(1+ty)^b$ vanishes. This proves integrality. The trace
$\operatorname{Tr}(\gamma)$ is odd by the
difference-of-squares argument in §2. The criterion of the draft now
gives qualification, including the specified representative because
its leading coefficient is one.

### Complete quotients

Put $\beta=u+\delta$ and $X_k=\alpha/2^k$ for $0\le k\le r$.
The digit $m$ at $X_0$ leads to $X_r$. At $1\le k\le r$ put
$D=2^k$. In either family
$$
X_k=\frac{tq}{D}+\frac{\beta}{D},\qquad
\frac{D}{\beta}=\frac{tD}{c}+\frac{D\delta}{cq}.
$$
The second identity follows from $\alpha\delta=q$ and $tu=c-1$.
When $k\ge g$ the two integer parts $tq/D,tD/c$ send $X_k$ to
$X_{k-g}$. Both remainders are strictly between zero and one.

Suppose $k<g$ and put $i=g-k$, so $1\le i<g$. The following lists
give the emitted digits in order.

**First family.** Here $t=1$. At $X_k$ the digits
$$
q/D+c/D-1,\quad 1
$$
leave the quotient
$$
Y_i=2^{g-i}-1+\frac{q+\delta}{2^i}.
$$
Indeed the remainder after the first digit is $(D-1+\delta)/D$,
and $D/(1-\delta)-1=Y_i$ since $1/(1-\delta)=1+(q+\delta)/c$.

* While $i>r$, emit $2^{g-i}-1,\ 2^{i-r}-1,\ 1$ and replace
  $Y_i$ by $Y_{i-r}$. After the first digit the quotient is
  $2^{i-r}-2^{i-r}/(\alpha+1)$, since $\delta/q=1/\alpha$.
  The correction lies in $(0,1/2)$, so the next two digits give
  $(\alpha+1)/2^{i-r}-1=Y_{i-r}$.
* At $1\le i\le r$, the single digit $2^{g-i}-1+2^{r-i}$
  leaves $X_{r-i}$.

**Second family.** Now $u=1$ and $t=c-1$. At $X_k$ the digits
$$
tq/D,\quad D-1,\quad 1,\quad 2^i-1
$$
leave $Z_i=(\alpha-1)/2^i$. Indeed the quotient after one digit
is $D-(1-1/\alpha)/2^i$. The correction is in $(0,1/2)$, so taking
the next two digits gives $2^i-1+2^i/(\alpha-1)$. Here
$2^i<\alpha-1$.

* While $i>r$, emit $2^{g-i+r}-1,\ 1,\ 2^{i-r}-1$ and replace
  $Z_i$ by $Z_{i-r}$. This uses the same computation, since
  $Z_i=2^{g-i+r}-(1-1/\alpha)/2^{i-r}$.
* At $1\le i\le r$, the single digit $t2^{r-i}$ leaves
  $X_{r-i}$.

All emitted digits after the initial one are positive and strictly
less than $m$. In either family the next index reached from $k$ is
the residue of $k-g$ in $0,\ldots,r-1$. Coprimality therefore visits
all $k=r,1,\ldots,r-1$ in some order before the first return to zero.
Put $h=\min(r,g-1)$. There are $r-h$ ordinary pairs and $h$ passages
starting with $k<g$. The total number of repetitions of the
$i>r$ step is
$$
\sum_{k=1}^{h}\left\lfloor\frac{g-k-1}{r}\right\rfloor
   =g-1-h ,
$$
by sorting $1,\ldots,g-1$ according to their residues represented by
$1,\ldots,r$. The lengths in the two rows are respectively
$$
1+2(r-h)+3h+3(g-1-h)=2r+3g-2-2h,\qquad
1+2(r-h)+5h+3(g-1-h)=2r+3g-2 .
$$
These are the stated formulas. The single occurrence of $m$ proves
minimality.

### Counting distinct examples

The discriminant $m^2+4q$ recovers $m$ as the unique odd integer in
$(\sqrt\Delta-2,\sqrt\Delta)$, then $q$ and $r$. With $r$ fixed each
row determines $g$ from $m$. Equality between the two rows would
require $2^g-2=(2^{g'}-2)q$. For $g,g'\ge2$ the two sides have
different valuations at $2$. Thus only the coincident row at $g=1$
needs removal.

For every $\ell\ge3$ this yields the explicit lower bound
$$
\begin{aligned}
N_\ell\ \ge {}&
 \#\{r:(\ell-1)/3\le r\le(\ell-1)/2,\ (r,\ell)=1\}\\
 +{}&\#\{j:(\ell+3)/3\le j\le\ell/2,\ (j,\ell+2)=1\}\\
 +{}&\begin{cases}
 \varphi((\ell+2)/3)-1 & \ell\equiv1\bmod3,\\
 0 & \text{otherwise}.
 \end{cases}
\end{aligned}                                                    \tag{10}
$$
The first term is the first family with $g=\ell-2r$ and $r\ge g-1$.
The second is the second family with $g\ge2$ and $j=r+g$, so
$g=\ell+2-2j$ and $r=3j-\ell-2$. The last term is the first family
with $1\le r<g-1$ and $\ell=3g-2$.

Inclusion-exclusion over prime divisors of $n$ counts integers
coprime to $n$ in either interval of length $n/6+O(1)$ as
$\varphi(n)/6+O(2^{\omega(n)})$. Here $\omega(n)$ is the number of
distinct prime factors. The estimate $2^{\omega(n)}=o(\varphi(n))$
follows directly from
$\varphi(n)/2^{\omega(n)}=\prod_{p^a\parallel n} (p^{a-1}(p-1)/2)$.
Only the factor at $2$ can be less than one, and boundedness of this
product allows only bounded primes and bounded exponents. This proves
the asymptotic lower bound stated above.

## 5. Faster than any power at every sufficiently large length

Put $\phi=(1+\sqrt5)/2$. We will prove
$$
\log\log N_\ell \ \ge
\left(\log\phi-o(1)\right)
\frac{\log\ell}{\log\log\ell}.                                \tag{11}
$$
Here $\log$ without a base is natural. The construction uses principal
classes alone. It allows the period to be prescribed exactly.

### A period formula for all factorizations

Keep the notation of §4 but now require $r\ge g$ and allow **every**
ordered factorization $tu=2^g-1$ into positive integers. The norm and
integrality proof of §4 uses only $tu=2^g-1$ and $(r,g)=1$, so it
still applies. The step from $X_k$ for $k\ge g$ is unchanged.

For $1\le k<g$, write $D=2^k$, $b=u\bmod D$ and $B=t\bmod D$.
Let $v_k$ be the unique **even-length** finite simple continued fraction
of $D/b$, allowing a final digit $1$. Put $n_k=|v_k|$. Its matrix has
the form
$$
H(v_k)=\begin{pmatrix}D&B\\ b&J\end{pmatrix}.
$$
Indeed its determinant is one, so its upper right entry is the unique
integer in $(0,D)$ satisfying $bB\equiv-1\bmod D$, as does $t$.
Transposition shows that the even-length word for $D/B$ is the
reversal of $v_k$. In particular $n_k$ is unchanged by swapping $t,u$.
Also $2\le n_k\le2k$, since each consecutive pair of digit matrices
has upper left entry at least two.

The first digit of $X_k$ is $a=tq/D+\lfloor u/D\rfloor$, leaving
$D/(b+\delta)$. The determinant identity gives
$$
\frac{D}{b+\delta}=H(v_k)\,y,\qquad
y=\frac{1/\delta-B}{D}=\lfloor t/D\rfloor+\frac1Z,\qquad
Z=\frac{qD}{\beta}=\frac{tqD}{c}+\frac{D\delta}{c}.
$$
Here $H(v_k)\,y$ denotes the fractional linear action. Write
$s=tqD/c$, a positive integer. If $t\ge D$, the block consists of
$a$, the word $v_k$, then $\lfloor t/D\rfloor,s$. If $t<D$, then
$y=1/Z$, so the last digit of $v_k$ absorbs $s$ by
$H(v_{\rm last})(1/Z)=v_{\rm last}+Z$. The block consists of
$a$ and $v_k$ with its final digit increased by $s$. In either case
the quotient left is $X_{r+k-g}$. The possible enlarged digit is
at most $D+tq/2<m$, using $D\le q/2$ and $m=tq+u$. All other digits
after the initial $m$ are also smaller than $m$.

Thus every $k=1,\ldots,r$ is visited once, by the same coprimality
argument as in §4. The least period is
$$
\ell=2r+C_g(t),\qquad
C_g(t)=2-g+\sum_{k=1}^{g-1} n_k + 2\lfloor\log_2 t\rfloor.
$$
It satisfies
$$
g\le C_g(t)\le g^2,\qquad C_g(t)\equiv g\bmod2.
$$
Since $tu=2^g-1$ we have
$\lfloor\log_2 t\rfloor+\lfloor\log_2 u\rfloor=g-1$.
Indeed if $2^h\le t<2^{h+1}$ then
$2^{g-h-1}\le u<2^{g-h}$ by integrality. For even $g$ it follows that
$$
C_g(t)-C_g(u)
  =2(\lfloor\log_2 t\rfloor-\lfloor\log_2 u\rfloor)
  \equiv 2\bmod4 .
$$
The discriminant recovers $m$ and $q$ as in §4. Since $u<2^g\le q$,
it then recovers $t=\lfloor m/q\rfloor$. Thus distinct $t$ give
distinct classes even when $r,g$ are allowed to vary.

### Scaling the period offset

For a fixed odd divisor $t$ of $2^g-1$ define $n(k)$ for every $k\ge1$
to be the even continued-fraction length of
$2^k/(t\bmod 2^k)$. For $k<g$ this is $n_k$ by transposition.
The offset has a scaling identity and a useful upper bound
$$
C_{wg}(t)=w C_g(t)\quad(w\ge1),\qquad
C_g(t)\le g(1+2\log_2 t).
$$
For the first, $n(g)=2$ since $2^g/t=u+1/t$ for $t>1$, with the
even expansion of the integer $2^g$ used when $t=1$. For $k\ge1$,
$$
n(k+g)=n(k)+2\,\mathbf{1}_{2^k<t}.
$$
Indeed $2^{k+g}/t$ differs from $2^k/t$ by an integer. When $2^k>t$,
only the first integer part changes. When $2^k<t$, the first two
digits of $2^{k+g}/t$ are $\lfloor 2^{k+g}/t\rfloor$ and
$\lfloor t/2^k\rfloor$, after which the quotient is
$2^k/(t\bmod 2^k)$. Both digits are positive, and appending the even
expansion gives the required parity. For $t=1$ all lengths are two.
Thus each additional complete block of $g$ indices contributes
$2+\sum_{k<g}n_k+2\lfloor\log_2 t\rfloor=C_g(t)+g$ to the sum of
lengths, proving the scaling formula.

For the second inequality the lower left entry of a product of
$n(k)$ digit matrices is at least $2^{n(k)/2-1}$. To see this,
group the digits into pairs. The first pair has lower left entry
at least one, and each subsequent pair at least doubles this entry.
Since here the lower left entry is $t\bmod 2^k\le t$, we have
$n(k)\le 2+2\log_2 t$. Substitution gives the stated bound.

### Choosing a multiplier to hit the required length

Suppose $g$ is odd and coprime to $\ell$, and write $C=C_g(t)$.
For a positive integer $w$ take
$$
g'=wg,\qquad r=\frac{\ell-wC}{2},\qquad u'=\frac{2^{g'}-1}{t}.
$$
As long as $r$ is an integer with $(r,g')=1$ and $r\ge g'$, the
factorization $tu'=2^{g'}-1$ gives least period
$2r+C_{g'}(t)=\ell$. We explain how to meet the congruences with
a small $w$.

* Since $C$ is odd, impose $wC\equiv\ell-2\bmod4$. This makes
  $r$ odd and integral.
* For each odd prime $p\mid\ell$, forbid $w\equiv0\bmod p$.
  Then no odd prime dividing $w$ divides $r$.
* For each prime $p\mid g$ with $p\nmid C$, forbid
  $w\equiv\ell C^{-1}\bmod p$. A prime dividing both $g$ and $C$
  cannot divide $r$, since $(g,\ell)=1$.

These prescriptions ensure $(r,wg)=1$. If $s$ odd primes have
forbidden residue classes, there is such a $w$ with
$$
1\le w\le4(s+1)2^{s+1}.
$$
Indeed among $L$ consecutive positive terms in the chosen class
modulo four, inclusion-exclusion gives at least
$L\prod_p(1-1/p)-2^s$ admissible terms. Ordering the $s$ primes
gives $\prod_p(1-1/p)\ge1/(s+1)$. Take $L=(s+1)2^{s+1}$.
It remains to ensure $w(C+2g)\le\ell$, so $r\ge g'$.

### Getting many small divisors

For sufficiently large $\ell$ set
$$
y=\log\ell,\qquad Z=y(\log y)^2,\qquad
U=\left\lfloor\frac{y}{\log Z+10}\right\rfloor
   =(1-o(1))\frac{y}{\log y}.
$$
Choose $0\le j\le U/2$ maximizing $\binom{U-j}{j}$, and set
$k=U-j$. The identity
$\sum_j\binom{U-j}{j}=F_{U+1}$ counts decompositions of $U$
into ones and twos, where $F_1=F_2=1$. Thus
$$
L=\binom{k}{j}\ge F_{U+1}/(U+1),\qquad
\log L\ge U\log\phi-O(\log U).
$$
In particular $j>0$ for large $U$.

Choose $k$ distinct primes in $(y,Z]$ avoiding the prime factors of
$\ell$, and let $g$ be their product. There are enough primes by
$\pi(z)\gg z/\log z$. The elementary bounds
$4^n/(2n+1)\le\binom{2n}{n}\le(2n)^{\pi(2n)}$ suffice,
since each prime power in the factorial valuation sum contributes
at most one to the binomial valuation. Also
$\omega(\ell)\le(1+o(1))y/\log y$ by
$(\omega(\ell)+1)!\le\ell$. Thus $s\le k+\omega(\ell)\le3U$
for large $\ell$, and the preceding construction gives $w\le e^{4U}$.

For each product $d$ of exactly $j$ of the chosen primes, the
[Bang–Zsigmondy theorem, as stated by Glasby et al., p. 2](https://arxiv.org/pdf/1504.02598#page=2)
gives a prime $\rho_d\mid 2^d-1$ dividing no earlier term, since
$d>6$. These $L$ primes are distinct and all divide $2^g-1$.
Form $t$ from any subset of them, including the empty subset. Then
$$
\log_2 t\le \sum_d d\le L Z^j\le2^k Z^j,\qquad g\le Z^k.
$$
Consequently $C\le g(1+2\log_2 t)\le3\cdot2^k Z^U$. The bound on
$w$ gives
$$
w(C+2g)\le 5e^{4U}2^k Z^U \le e^{10U}Z^U\le\ell .
$$
We may choose $w$ separately for each $t$. The discriminant recovers
$t$ in every case, so $N_\ell\ge2^L$. Taking two logarithms proves
(11).

For a numerical illustration take $\ell=2^{50}$ and
$g=3^3\cdot5^2\cdot7\cdot11\cdot13=675675$. Each of the 95 divisors
$d>1$ of $g$ supplies a primitive prime divisor of $2^d-1$.
These 95 distinct primes all divide $2^g-1$.
Here $s\le5$, so $w\le1536$ suffices for every subset product $t$.
Since $C_g(t)\le g^2$ and
$1536(g^2+2g)=701242455513600<2^{50}$, we obtain
$N_{2^{50}}\ge2^{95}$ without enumerating any periods of that length.

## 6. Prescribing the maximum instead of the length

[Vitorino and Vukusic, pp. 12–13 and 17](https://arxiv.org/pdf/2506.04110#page=12)
show that every odd integer $m\ge3$ occurs as a periodic maximum.
Here we allow the period length to vary. For each fixed $H$, almost
every positive integer $m$ occurs as the maximum in at least $H$
inequivalent qualifying nonprincipal classes.

Choose a prime $p\equiv1\bmod56$, and let $m\ge p$,
$\epsilon=m\bmod2\in\{0,1\}$. Set
$$
t=p(m+1)-\epsilon,\qquad \Delta=t^2-8,\qquad d=\sqrt\Delta .
$$
Then $t$ is odd, $t-1<d<t$, and the discriminant criterion holds
with $u=1$. Both $-8$ and $-7$ are nonzero squares modulo $p$ by
quadratic reciprocity. Choose the root $b$ of
$b^2\equiv\epsilon^2-8\bmod p$ in $1,\ldots,p-1$ of parity opposite
to $m$. Such a root is unique because the two roots add to $p$.
We have $b\le p-2$ in the even case. In the odd case $b=p-1$
would imply $1\equiv-7\bmod p$, so $b\le p-3$.

Put $B=pm+b$ and $C=(\Delta-B^2)/(4p)$. The latter is an integer
since $B$ is odd and $B^2\equiv\Delta\bmod p$. The form
$$
F(X,Y)=pX^2-BXY-CY^2
$$
is primitive since $p\nmid B$. The root $(d+B)/(2p)$ is reduced.
Indeed both $pm+b$ and $pm-b$ are in $(d-2p,d)$ by the bounds on
$b$. They are the only odd roots of $B_i^2\equiv\Delta\bmod p$ in
that interval. Each gives digit $m$, since
$0<d-pm\pm b<2p$. Thus every cut of leading coefficient $p$ has
digit $m$. Any cut with $A_i>p$ has digit
$<d/(p+1)<p(m+1)/(p+1)\le m$.

To exclude smaller coefficients, take primes $\lambda$ in a single
reduced residue class specified as follows. Require $\lambda\equiv1$
modulo $8$ and modulo every odd prime below $p$, and fix the residue
modulo $p$ to be any nonzero nonsquare. The Chinese remainder theorem
allows this. By quadratic reciprocity, $-1$ and every integer from
$1$ to $p-1$ are squares modulo $\lambda$, while $p$ is a nonsquare.
If one such $\lambda$ divides $\Delta$, then
$$
4p F(X,Y)=(2pX-BY)^2-\Delta Y^2
$$
excludes all values $\pm1,\ldots,\pm(p-1)$ of $F$. The value at a
prefix column equals $\pm A_i$, so the minimum coefficient is $p$.
The class is nonprincipal, qualifies by its discriminant, and the
specified root itself satisfies both equivalences since $p$ is odd.

For either fixed parity of $m$, precisely two residue classes of
$m$ modulo each $\lambda$ give $\lambda\mid\Delta$. This follows
from $t=p(m+1)-\epsilon$, $\lambda\ne p$ and the fact that $8$ is
a nonzero square modulo $\lambda$. For any finite collection of
these primes, the relative density within this parity avoiding all
of them is exactly $\prod_\lambda(1-2/\lambda)$ by the Chinese
remainder theorem. This tends to zero since the reciprocal prime
sum in a reduced arithmetic progression diverges, by
[Dirichlet's theorem in its density form](https://math.mit.edu/classes/18.785/2021fa/LectureNotes18.pdf#page=7).
Thus for each fixed $p$ the construction succeeds for a density-one
set of $m$. Intersect the sets for $H$ distinct primes
$p\equiv1\bmod56$. Their discriminants are distinct for the same
$m$, which proves the claim.

For a small explicit even example take $p=3$, $\epsilon=0$,
$b=1$ and $\lambda=17$. This choice satisfies the proof's square
conditions for even $m$ alone. It gives $F=3X^2-(3m+1)XY-mY^2$.
All $m\equiv12,20\bmod34$ work, starting with $m=12$ of
discriminant $1513$ and period length 24.

## 7. Counting the transition sequences

The balanced paths in the draft admit a check independent of both
implementations. Give each transition of the five-state table a weight
$z^{j-1}$ for its output length $j$, treating the fixed and variable
rules as distinct letters. In the order $D,A,F,S,W$ the matrix is
$$
U(z)=\begin{pmatrix}
 0&0&1&1&0\\
 0&0&1&1&0\\
 1&0&0&0&z\\
 0&0&0&0&z^{-1}\\
 z&z^{-1}&0&0&1+z^2
\end{pmatrix}.
$$
The number of rooted paths with $n$ steps, equal input and output
lengths and a return to the starting state is
$a_n=[z^0]\operatorname{tr}(U(z)^n)$. A rotation by $j$ steps fixes
exactly the repetitions of rooted balanced paths of length $(n,j)$.
Thus the number of transition necklaces, including imprimitive ones,
is
$$
 S_n=\frac1n\sum_{j=0}^{n-1}a_{\gcd(n,j)} .
$$

Set $D=1-x-x^2-x^3$. Direct calculation gives
$\det(I-xU)=D-xz^2-x^3z^{-2}$. Take
$E=(D+\sqrt{D^2-4x^4})/2$ with constant term one. The determinant
factors as $E(1-xz^2/E)(1-x^3z^{-2}/E)$, so the constant term in
$z$ of its formal logarithm is $\log E$. By the trace identity,
$\sum_{n\ge1}a_n x^n/n=-\log E$. Differentiation gives
$$
\sum_{n\ge1}a_n x^n
 =\frac{2-x+x^3}{\sqrt{(1-x^4)(1-2x-x^2)}}-2 .                 \tag{12}
$$

A rooted path and a specified output shift give at most one qualifying
word passing the trace test, by the affine dependency argument in §1.
Conversely each primitive qualifying class gives $n$ different rooted
words, each with at least two paths, one from the projection $T$
and the other from its complementary projection
$\operatorname{adj}(T)$ modulo $2$. Their initial kernels are distinct.
Hence $2nN_n\le n a_n$.

For $\lambda=1+\sqrt2$ we have
$1-2x-x^2=(1-\lambda x)(1+x/\lambda)$. The factor
$$
H(x)=\frac{2-x+x^3}{\sqrt{(1-x^4)(1+x/\lambda)}}
$$
is analytic for $|x|<1$ and $H(1/\lambda)=\sqrt\lambda$. Expanding
$H(x)=H(1/\lambda)+(1-\lambda x)G(x)$ with $G$ analytic on the same
disk, the second term in $H(x)/\sqrt{1-\lambda x}$ has coefficients
$O(\lambda^n n^{-3/2})$ by the binomial expansion and the exponential
decay of the coefficients of $G(x/\lambda)$. The main term uses
$\binom{2n}{n}/4^n\sim1/\sqrt{\pi n}$. Thus
$$
N_n\le a_n/2\sim\frac{\lambda^{n+1/2}}{2\sqrt{\pi n}}.
$$
This estimates the size of the candidate search. The observed class
counts are far below the upper bound.

## 8. Independent computations

The [discriminant scan](search/quad_review/principal.rs) enumerates
nonsquares $\Delta\equiv1\bmod8$ by $d_0=\lfloor\sqrt\Delta\rfloor$.
For maximum period $L$ it suffices to have
$4\le d_0<2^{\lceil L/2\rceil+1}$ by the principal orbit in §2.
Start at $A=1$ with $B$ the largest odd integer at most $d_0$ and
iterate (6) for at most $L$ steps. The floor uses $d_0$ in place of
$d$ exactly, since numerator and denominator otherwise have integral
coefficients. Keep returns to $A=1$ that visited $A=2$. There are
8,384,512 candidate discriminants through $L=24$ and 134,201,344 through
$L=27$. The scan uses signed 64-bit integers with $d_0<32768$ at both
limits. This method uses no transducer.

The [second cycle enumeration](search/quad_review/cycles.rs) uses the
six-state table in [TAIL-BOUND.md §1](TAIL-BOUND.md), retaining $V$.
Collapsing $V=H(1)W$ by moving that leading digit to the preceding
transition gives the draft's five-state cycles. Conversely the incoming
transition determines whether $W$ arose by collapsing $V$, so the
cyclic lift is well defined. This only moves a digit across a cut.
At a cut in $D,A,F,S$ the kernel argument from §1 applies without
any need to distinguish $V$ and $W$ at the cut.
Any cycle lacking all four states stays in $V,W$ and can have equal
input and output length only by repeating $W$ on input $2$. This
cannot pass the odd trace test for a primitive word.

The Rust implementation generates transition necklaces by the
prefix-period recursion, before the rotation and digit tests. To see
why no least rotation is lost, maintain a prefix with period $p$ whose
first $p$ letters are strictly smaller than all their nontrivial
rotations. The next letter cannot be below the corresponding letter
$p$ positions earlier, since the shift by $p$ would then be smaller.
Matching it continues the period. Increasing it gives a prefix strictly
smaller than every proper nonempty suffix in lexicographic order.
Indeed comparison with a suffix either finds the same strict inequality
as in the periodic extension or breaks the tie at the increased letter
at the end of the suffix. Such a prefix is smaller than all nontrivial
rotations, permitting a reset of $p$ to its length. At completion, if
$p$ does not divide the length, the leftover prefix of the period moved
to the front would give a smaller rotation. This is the usual necklace
recursion restricted to adjacent transition types, with the final edge
also required to close.

For each output shift the code propagates the variable equations
**backwards**, starting at the fixed input digits. On unassigned
cycles it composes the inverse affine maps. The same free-cycle argument
as in §1 applies. The slope coefficients after at most $L$ steps
are bounded by $2^L$ and the absolute translation numerator by
$2L\,2^L$. The code supports $L\le28$ with signed 64-bit arithmetic.
The odd trace test is applied directly. The redundant period parity
test is performed in the separate verifier.

The [Python audit](search/quad_review/audit.py) uses only the standard
library. It verifies each supplied witness and independently finds a
commuting witness on the canonical rotation, normalizes the trace,
checks the primitive discriminant and all reduced coefficient steps,
and tests qualification again on the principal cycle. It compares the
complete set of rotations with [periods.csv](results/periods.csv) and
the principal subset with the independent scan. The optional brute
check takes all words with the least digit first through length six
and applies the finite norm cutoff. The family tests compute every digit
from (6) and independently from the block formulas of §4. They also
construct $\gamma$ in the integral quadratic ring, checking its
denominator, trace and norm. The audit computes (12) with rational
arithmetic, checks all transition counts by Burnside's formula and
tests the two even progressions of §6 through $m<400$. It also
compares the blocks in §5 with all factorizations for $1\le g\le32$
and $r=g+1,2g+1,3g+1$, including the offset parity test. Further
checks cover 2,160 offset scalings and 204 choices with target
lengths from 4,095 to 4,098.

| Lengths | Cyclic transition types at last length | Classes | Principal classes | Maximum at last length |
|---|---:|---:|---:|---:|
| 1–24 combined | 11,370,481 | 165 | 155 | 2,051 |
| 25 | 25,826,939 | 19 | 19 | 4,097 |
| 26 | 58,806,328 | 35 | 32 | 6,145 |
| 27 | 134,189,497 | 17 | 15 | 8,193 |

All 165 class keys and all transition-necklace counts through length
24 agree with the draft. The extended run gives 236 classes of which
221 are principal. The grid $1\le r,g\le64$ yields 4,974 distinct
family discriminants, including 96 of the 236 classes. Completeness for
the nonprincipal counts beyond the short brute check rests on the
cyclic enumeration argument and implementation. The maximum theorem
uses none of the long transition searches.

Run from the workspace root, with Rust 2021 and Python 3.10 or newer.
Use the same output directory for all three programs.

~~~sh
mkdir -p .work/quad_review
rustc --edition=2021 -C opt-level=3 -C codegen-units=1 -C overflow-checks=yes search/quad_review/principal.rs -o .work/quad_review/principal
rustc --edition=2021 -C opt-level=3 -C codegen-units=1 -C overflow-checks=yes search/quad_review/cycles.rs -o .work/quad_review/cycles
.work/quad_review/principal 24 > .work/quad_review/principal.csv
.work/quad_review/cycles 24 > .work/quad_review/cycles.csv 2> .work/quad_review/cycles-count.csv
python3 -B search/quad_review/audit.py --brute 6 --grid 48
.work/quad_review/principal 27 > .work/quad_review/principal27.csv
.work/quad_review/cycles 27 > .work/quad_review/cycles27.csv 2> .work/quad_review/cycles27-count.csv
python3 -B search/quad_review/audit.py --top 27 --suffix 27 --grid 64
~~~

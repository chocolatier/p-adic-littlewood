# Nonsingular letter-count matrices without a factorization hypothesis

Research draft. The example in §1 is a family of primitive substitutions generating **continued-fraction digits**. The conclusion concerns a word in the shift limit and an arbitrary initial row. The proof uses [the return-depth argument](RETURNS.md), [the displacement derivative](JACOBIAN.md#1-matrices-acting-on-small-balls) and a variation of [the rank-one averaging argument](../DIRECTIONS5.md#4-a-test-for-a-single-direction-when-the-incidence-matrix-has-rank-one). No hypothesis of three initial lines is needed.

## 1. Statement

Let $\sigma$ be a primitive substitution with a one-sided infinite fixed word $s$, on an alphabet of $r\ge2$ letters. Use a nonerasing coding by positive digit blocks and assume the coded word $w$ is not eventually periodic. Write
$$
 M_{ij}=\#\{\text{occurrences of letter }j\text{ in }\sigma(i)\}.
$$
For a primitive substitution without a one-sided fixed word one can first take a power that is prolongable on a letter. The matrix conditions below pass to powers.

**Theorem.** Suppose $p$ is a prime with $p\not\equiv\pm1\bmod5$ and
$$
 \det M\ne0,\qquad
 M\ \text{is nilpotent modulo each prime dividing }6(p^2-1).
\tag{1}
$$
Then for every word $w'$ in the shift-orbit closure of $w$ and every primitive $p$-adic row $u$, the prefix products $P_i$ of $w'$ satisfy
$$
 \inf_{i\ge0,\ 0\ne z\in\mathbb Z^2} H(z)^2|u P_i z|_p=0,\qquad
 H(z)=\max(|z_1|,|z_2|).
\tag{2}
$$
Consequently any irrational with bounded continued-fraction digits and arbitrarily long factors in common with $w$ has
$$
 d(K)=C_p=L_p=0
$$
by [the limiting-cut argument](LIMITS.md#1-result) and [the projective comparison](../../PROJECTIVE.md#2-a-characterization-by-the-denominator-directions-alone). Unbounded digits already imply $C_p=L_p=0$.

At $p=2,3,5,7,17$ the congruence condition in (1) is simply nilpotence modulo 6. For two letters it says $6\mid\operatorname{tr}M$ and $6\mid\det M$ by Cayley–Hamilton. In particular at 5 this proves a one-line analogue of [DIRECTIONS5 §3](../DIRECTIONS5.md#3-an-exclusion-that-tolerates-singular-letter-count-matrices) for nonsingular $M$. The determinant can be divisible by $p$. No factorization of the substitution into swaps, concatenations and powers as in [STATIONARY](../../STATIONARY.md) is required.

**Example.** For each integer $k\ge1$ take
$$
 a\mapsto a^6 b^6,\quad b\mapsto b^{6(k+1)}a^6,\qquad
 M=6\begin{pmatrix}1&1\\1&k+1\end{pmatrix}.
$$
The determinant is $36k$ and the eigenvalues are $3(k+2\pm\sqrt{k^2+4})$. The discriminant factor $k^2+4$ lies strictly between consecutive squares for $k\ge2$, and is 5 for $k=1$. Thus the limiting letter frequencies along the prefix iterates are irrational, by diagonalizing the symmetric positive matrix and normalizing its positive eigenvector to have sum one. This proves nonperiodicity. Every pair of noncommuting positive digit blocks preserves it by the [prefix-code argument](LIMITS.md#2-word-and-return-properties). Both the first letters and the last letters of the two images are distinct. In the elementary operation list the first concatenation would create a common first or last letter, which all later operations preserve. Without a concatenation the substitution could not be primitive. The example therefore lies outside that construction. At $k=5$ the matrix has rank one modulo 5 and nonzero determinant over $\mathbb Q$.

**A three-letter example.** Take
$$
 a\mapsto a^{12}b^6c^6,\qquad
 b\mapsto b^{12}c^6a^6,\qquad
 c\mapsto c^{54}a^6b^6 .
$$
Code the three letters by distinct single digits. No power has a common first letter. Here $M=6\left(\begin{smallmatrix}2&1&1\\1&2&1\\1&1&9\end{smallmatrix}\right)$ has eigenvalues $6,6(6\pm\sqrt{11})$, seen by splitting off $(1,-1,0)^{\mathsf T}$. The irrational Perron root implies at least one irrational limiting frequency, excluding eventual periodicity. The determinant is $5400$ and the characteristic polynomial modulo 5 is $T(T-1)(T-2)$. Thus two dimensions survive modulo 5 even though the determinant vanishes there.

## 2. Reduction to a common fixed line

Suppose (2) fails. By primitivity the coded word is uniformly recurrent, so the admissible row can be transported to $w$ by taking a limit of shifts with their corresponding rows. Write $B_{n,i}$ for the transfer matrix of the coded block $\sigma^n(i)$. We use the following consequences of [RETURNS](RETURNS.md).

* There is a compact projective group $R$ with a finite orbit $E$ of the initial line. Every joint limit of $(B_{n,i})_i$ belongs to $R^r$ and generates $R$ topologically. The same holds at every later iterate of a limiting tuple.
* The minimum depth $\epsilon_n$ of agreement of the letters with their permutations on $E$ is finite at late levels and tends to infinity. There are no arbitrarily late windows of unbounded length on which $\epsilon_{n+h}-\epsilon_n=O(h)$ with one uniform implied constant.

### Why the original alphabet suffices

We extend [the binary return comparison](JACOBIAN.md#2-passing-between-binary-letters-and-returns). Let $a$ be the first letter of $s$ and let $H$ be the subgroup of the free group on the alphabet generated by the return words from $a$ up to but excluding the next $a$. We show
$$
              \sigma^b(i)\in H\quad\text{for every letter }i
$$
for some common $b$.

Take the bipartite graph with two copies $i_L,i_R$ of each letter, joining $i_L$ to $j_R$ for every legal pair $ij$. This is the extension graph of the empty word in [COMPLEXITY-GAP §2](../../COMPLEXITY-GAP.md#2-disconnections-are-necessary-at-arbitrarily-large-lengths). Write $c_L(i),c_R(i)$ for the two components containing the copies of $i$. If the graph is disconnected, there exists a letter with $c_L(i)\ne c_R(i)$. Otherwise the legal pairs and a word containing every letter would put all vertices in one component.

Choose an integer function $h$ on components so that the column $v_i=h(c_R(i))-h(c_L(i))$ is nonzero. Summing the entries along any legal word telescopes to a difference of two values of $h$. Hence $M^n v$ stays bounded in ordinary integer coordinates, since each $\sigma^n(i)$ is a legal word. Two values repeat. Invertibility over $\mathbb Q$ gives $M^j v=v$ for some $j>0$. This is impossible since $M^j-I$ is invertible modulo 2 by nilpotence of $M$ there. This proves connectivity.

Choose $b$ so every $\sigma^b(i)$ contains $a$. Write $\sigma^b(i)=L_i C_i R_i$, where $L_i$ precedes the first $a$, $R_i$ starts at the last $a$, and $C_i$ is a concatenation of whole returns, possibly empty. Then $L_a$ is empty, and $R_i L_j$ is a return word for every legal pair $ij$. Thus $R_i\in H$ if and only if $L_j\in H$ on each edge. Starting at $a_R$ and using connectivity proves that all $R_i,L_j$ belong to $H$, as claimed.

Apply [RETURNS](RETURNS.md#1-word-assumptions) on the fixed alphabet of returns with its induced stationary substitution. Every return transfer limit belongs to $R$, so the fixed free-group expressions above place every limiting original tuple in $R^r$ by passing to predecessors $b$ levels earlier. Conversely, modulo any fixed $p$-power the group generated by the level-$n$ letters contains the image of $R$, since each legal return prefix is a word in those letters. Pass to any joint limit, then use every modulus, to get topological generation.

Write $\delta_n$ for the stationary return depths. Agreement with a permutation on $E$ at any sufficiently large depth is preserved by taking products and inverses of isometries, with the corresponding permutations composed or inverted. The return words and the free-group expressions give
$$
            \epsilon_n\le\delta_n\le\epsilon_{n+b}.
$$
The $\epsilon_n$ tend to infinity by compactness, and are finite since a positive power of a nonempty digit transfer cannot fix a nonquadratic line. The [stationary plateau and branching bounds](RETURNS.md#4-what-growth-is-necessary) give uniformly superlinear growth of $\delta_n$ over long intervals. A window of length $h>b$ with $\epsilon_{n+h}-\epsilon_n\le Ch$ would give $\delta_{n+h-b}-\delta_n\le Ch$. This proves the two facts.

### Reducing the limiting group

There is no continuous quotient of $R$ of prime order $\ell\mid6(p^2-1)$. A limiting tuple generates the quotient and so does each later tuple. The values in the quotient evolve by $M$ modulo $\ell$, contradicting nilpotence.

This implies $E$ is a singleton. A two-element orbit would give a quotient of order two. An orbit of size at least three would make $R$ finite, since a projectivity fixing three points is the identity. To check the finite case, use the [fixed-point count](CYCLIC.md#3-finite-noncyclic-possibilities). The signatures $(2,2,n),(2,3,3),(2,3,4)$ give a quotient of order two or three. For $(2,3,5)$ an element of order five is required. For $p\ne5$ this is impossible by the pro-$p$ reduction kernel and $|\mathrm{PGL}_2(\mathbb F_p)|=p(p^2-1)$. At $p=5$ a primitive fifth root cannot be the ratio of the two eigenvalues over a field of degree at most two, by Eisenstein after translation. The same argument with $p$ in place of 5 excludes order $p$ for every $p\ge5$. Hence a nontrivial finite cyclic group also gives a forbidden prime quotient, since at 2 and 3 the prime $p$ itself is on the list.

Let $\chi$ be the derivative character of $R$ at its fixed line, using a primitive integral determinant-one chart. Its values are units. Put $b_p=1$ for odd $p$ and $b_2=2$. Reduction modulo $p^{b_p}$ has trivial image, since any prime divisor of the order of this finite abelian image would give a forbidden quotient. Thus all derivative values are in $1+p^{b_p}\mathbb Z_p$.

## 3. What must happen to the derivative determinant

For $x=(x_j)_j$ put
$$
 T_{ij}(x)=\sum_{\sigma(i)=V j W}\prod_{a\ \mathrm{in}\ W}x_a,\qquad
 D(x)=\det T(x).
$$
The product counts occurrences with multiplicity in the suffix $W$. In particular
$$
 D(1,\ldots,1)=\det M\ne0 .
\tag{3}
$$
For each actual late tuple write the chart action of its $i$th generator as $s\mapsto b_{n,i}+x_{n,i}s+O(s^2)$ about the fixed line. The denominator is a unit and the Taylor coefficients are integral. We have $\epsilon_n=\min_i v_p(b_{n,i})$. By [the displacement calculation](JACOBIAN.md#1-matrices-acting-on-small-balls),
$$
 b_{n+1}=T(x_n)b_n+O(p^{-2\epsilon_n})
$$
in maximum norm. Since the adjugate matrix is integral,
$$
 \epsilon_{n+1}-\epsilon_n\le v_p(D(x_n))
 \quad\text{if }\epsilon_n>v_p(D(x_n)).
\tag{4}
$$

Let $\mathcal X$ be the compact set of character tuples $x$ at limiting generator tuples. The map
$$
 \Phi(x)_i=\prod_j x_j^{M_{ij}}
$$
takes $\mathcal X$ onto itself, by taking subsequences and their immediate predecessors. We will show that $\mathcal X$ carries an invariant probability measure with
$$
 \int v_p(D(x))<\infty .
\tag{5}
$$
This is already a contradiction. For each $h$ there is a starting tuple in $\mathcal X$ with the first $h$ determinant valuations finite and summing to at most $Ch$, with fixed $C$, by invariance and averaging. Choose an actual joint limit realizing this tuple. For arbitrarily late windows of $h$ steps the actual derivatives are close enough to give these exact finite valuations, by continuity for the fixed window. The starting levels can be taken sufficiently large for (4) throughout the window. Summation contradicts §2.

In particular the unipotent case poses no problem here. If a limiting tuple has only character values 1, the point mass at $(1,\ldots,1)$ gives (5) directly. If $p\nmid\det M$ then every determinant in (3)'s residue neighborhood is a unit. The remaining proof addresses $p\mid\det M$ with nontrivial principal-unit characters.

## 4. An elementary two-letter proof of (5)

Use the convergent logarithm and exponential on $1+p^{b_p}\mathbb Z_p$ and $p^{b_p}\mathbb Z_p$ componentwise. Let $v=p^{-b_p}\log x$ for any $x\in\mathcal X$. The logarithm changes $\Phi$ to $v\mapsto Mv$. Arbitrarily deep predecessors give
$$
 v\in L:=\bigcap_{j\ge0}M^j\mathbb Z_p^r .
$$
The submodule $L$ is finite free and $M$ is an automorphism on it. Indeed $M$ is injective and for $v\in L$ the unique $M^{-1}v$ also lies in $L$. If $p\mid\det M$, the rank of $L$ is at most $r-1$, for $r$ independent vectors in $L$ would have determinant divisible by every power of $\det M$.

For $r=2$ the only remaining case is rank one and $v\ne0$. Then $Mv=\lambda v$ with $\lambda\in\mathbb Z_p^\times$. This unit cannot be a root of unity since $M^j-I$ is invertible modulo 2 for every $j\ge1$ by (1). Choose $q$ with $\lambda^q\equiv1\bmod p^{b_p}$. The forward powers $\lambda^{i+qn}$ for $n\ge0$ are dense in the ball
$$
 \lambda^i + p^{v_p(\lambda^q-1)}\mathbb Z_p .
$$
Indeed the valuation of the difference at distinct indices $n,n'$ is $v_p(\lambda^q-1)+v_p(n-n')$ by the binomial expansion. Thus every class in that ball at any finite depth is attained.

On the entire unit disk $s\in\mathbb Z_p$ the function
$$
 s\longmapsto D\big(\exp(p^{b_p}s v)\big)
$$
is a convergent restricted power series and is nonzero at $s=0$ by (3). A nonzero restricted series has finitely many zeros on $\mathbb Z_p$, counted with multiplicity. For example dividing by each linear root factor reduces the last index of maximal coefficient norm by one, as in [the power-series zero bound](RUN-CURVE.md#3-the-transcendental-case-has-a-uniform-zero-estimate). The remaining factor is bounded away from zero by compactness. The valuation of the distance to any fixed root has finite mean on a ball by the geometric tail. The function therefore has integrable valuation on every ball above. The uniform measures of those $q$ balls are cycled by multiplication by $\lambda$. Their average, pushed forward under $s\mapsto\exp(p^{b_p}s v)$, gives (5) on $\mathcal X$ by closedness. This completes the binary proof.

## 5. Higher rank by exponential polynomials

For arbitrary rank choose $q$ so $B=M^q|_L$ is the identity modulo $p^{b_p}$ in a basis of $L$. Let $C=\log B$ in that basis. The logarithm and exponential series converge and are inverse here, by the same power-series identities as for scalars applied to a single matrix. In particular $C$ is invertible over $\mathbb Q_p$. Otherwise a vector in its kernel would be fixed by $B$, excluded by nilpotence of $M$ modulo 2. Take $v\in L$ as in §4. For $0\le i<q$ define
$$
 x_i(s)=\exp\big(p^{b_p} M^i\exp(s C)v\big),\qquad s\in\mathbb Z_p ,
\tag{6}
$$
where $\exp(s C)v$ is included back in $\mathbb Z_p^r$ and the outer exponential is componentwise. The series converge on the whole closed disk with coefficients tending to zero. On nonnegative integers these are $\Phi^{i+qs}(x)$. Thus all $x_i(s)$ belong to $\mathcal X$, and $\Phi$ carries one parameterized family to the next, with $s\mapsto s+1$ at the last step. The average of the pushforwards of uniform measure on $\mathbb Z_p$ is invariant.

It remains to show that $D(x_i(s))$ is not identically zero for each $i$. The following formal observation proves this without assuming that the interpolation passes through $(1,\ldots,1)$.

**Lemma.** Let $g_1,\ldots,g_l$ be distinct finite sums of terms $P(s)e^{\alpha s}$ with $P$ a polynomial over $\overline{\mathbb Q}_p$ and $\alpha\ne0$. Allow the zero sum. Suppose the nonzero formal series $y_j$ satisfy $y_j'=g_j' y_j$. They are linearly independent over the field generated by $s$ and the exponentials of the frequencies.

**Proof.** Choose a $\mathbb Z$-basis $\beta_1,\ldots,\beta_d$ of the additive subgroup generated by the finitely many frequencies. The series $T_k=e^{\beta_k s}$ are algebraically independent over $\overline{\mathbb Q}_p(s)$. Indeed distinct monomials have distinct frequencies. A sum $\sum_\alpha P_\alpha(s)e^{\alpha s}=0$ with polynomial coefficients forces each term to vanish. To isolate one, apply sufficiently large powers of $\partial_s-\alpha$ for every other frequency. On the chosen frequency these act by invertible triangular maps on polynomials of bounded degree.

Work in $K=\overline{\mathbb Q}_p(s,T_1,\ldots,T_d)$ with derivation $\partial s=1$, $\partial T_k=\beta_k T_k$. If there is a shortest nonempty relation, divide by one coefficient to make it 1. Differentiate and subtract $g_1'$ times the relation, taking the normalized term to be the first. Minimality forces, for every other nonzero coefficient $a_j$,
$$
 \frac{\partial a_j}{a_j}=g_1'-g_j'.
$$
The left side has no pole at $T_k=0$ or $T_k=\infty$ for **each** $k$ with all other variables treated as coefficients. Indeed this derivation neither lowers the least power nor raises the degree of a polynomial in $T_k$, and one applies the quotient rule. The right side is a Laurent polynomial in the $T_k$ with no constant monomial. Having no poles at any of these zero or infinity divisors would force it to vanish. But distinct such $g_j$ cannot differ by a constant, by the same independence of frequencies including frequency zero. This is a contradiction.

To apply the lemma, put $C$ into Jordan form over $\overline{\mathbb Q}_p$. All its eigenvalues are nonzero. The exponent attached to any monomial of $D(x_i(s))$ is therefore a sum of the specified kind, by (6). Group monomials giving identical exponents. Their exponentials agree, including the constant terms, since the exponents take values in the convergence disk. At least one grouped coefficient survives, since the sum of all coefficients is $D(1,\ldots,1)\ne0$. The lemma now proves nonvanishing as a power series. The same valuation integral as in §4 proves (5) and the theorem.

## 6. Scope

The analytic step needs only a nonsingular $M$ without root-of-unity eigenvalues and a singleton orbit with principal-unit derivatives. The congruences in (1) ensure those hypotheses and exclude the finite-group alternatives. They are sufficient conditions. The [two-run calculation](SPLIT-RUNS.md) treats additional torsion and finite-group cases, giving the binary example of §1 at **every** prime. The proofs give no general conclusion for singular $M$. There the unipotent character can make the displacement determinant vanish exactly, as in the remaining case of [RUNS](RUNS.md). None of these conditions is asserted for the continued fraction of the original Lai–Sprang real lift.

## 7. Arithmetic checks

From this directory run the [standard-library checker](incidence.py). To supply a substitution yourself, list the images in order on the first letters of the lowercase alphabet.

~~~text
python -B incidence.py --check
python -B incidence.py --prime 5 abbbbb bbbbbaaaaaaa
~~~

The second command uses $M=\left(\begin{smallmatrix}1&5\\7&5\end{smallmatrix}\right)$ of determinant $-30$ and trace 6, with eigenvalues $3\pm\sqrt{39}$. Its distinct single-digit codings are nonperiodic by the frequency argument. The [log](incidence.txt) also checks all 20,736 positive two-by-two count matrices with entries from 1 to 12, of which 514 pass at 5. For these matrices it checks the pair graph on the two-run images starting and ending in distinct letters. The checker verifies the algebraic hypotheses. It does not decide aperiodicity for an arbitrary coding or verify the analytic argument.

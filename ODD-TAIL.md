# Tail digits for odd prime multipliers

Let $B(x)$ be the limsup of the partial quotients of the simple continued fraction of $x$. These are **local computer-assisted bounds**. We use finite graph calculations and a theorem on recurrent continued fractions. There is no Lean proof of the graph computations.

For each row in the table and every irrational $x$, at least one $p^j x$ has a partial quotient $\ge C+1$ infinitely often. For nonquadratic irrationals, one can take $0\le j\le N$ and restart at any exponent. For instance, for $p=3$ every block of 26 consecutive exponents contains such a multiple with tail limsup at least 13. This is the tail-digit question of [Vitorino and Vukusic](https://arxiv.org/pdf/2506.04110) with a general prime multiplier. [Direct upper bounds for the original problem](RESULTS.md) use a separate argument.

| $p$ | Cap $C$ | Tail bound $C+1$ | Last level $N$ | Matrices | Rust terminal vertices | C++ terminal vertices |
|---:|---:|---:|---:|---:|---:|---:|
| 3 | 12 | **13** | 25 | 11 | 34,436 | 34,436 |
| 5 | 11 | **12** | 15 | 27 | 22,562 | 22,562 |
| 7 | 9 | **10** | 11 | 45 | 8,366 | 8,366 |
| 11 | 8 | **9** | 9 | 85 | 7,248 | 6,226 |
| 13 | 8 | **9** | 9 | 108 | 4,800 | 4,800 |
| 17 | 7 | **8** | 8 | 156 | 4,680 | 4,680 |
| 19 | 7 | **8** | 8 | 178 | 6,658 | 6,148 |
| 23 | 6 | **7** | 8 | 230 | 8,504 | 8,504 |
| 29 | 5 | **6** | 7 | 308 | 16,994 | 7,024 |
| 31 | 5 | **6** | 6 | 340 | 5,768 | 5,642 |

The caps are successful computations. They need not be optimal. An attempt at $p=7,C=10$ hit the configured work limit after level 9 and is inconclusive. [Rust log](results/odd-cascade.csv) and [C++ log](results/odd-audit.csv) give every level. Both finish at the indicated level with edges equal to vertices and in- and out-degree one throughout. The computations share the underlying set of matrices. The C++ program rederives the transitions and implements graph pruning separately.

## 1. Certifying an unbounded alphabet

The [doubling proof](TAIL-BOUND.md) explains the motivation and graph construction, building on [Niedbala Giraudin's finite graph idea](https://hexagonmath.org/pdf/2611.00009v1). Here $D=\operatorname{diag}(p,1)$, $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$, and $H(w)$ is the product in reading order. Translate $x$ by an integer to make it greater than 1. This preserves every $B(p^j x)$.

A state $M=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)$ acts on complete quotients. Its domain is the open interval of $z$ with $z>1$, $cz+d>0$ and $(a-c)z+b-d>0$. The image is the domain of the inverse, represented by the adjugate multiplied by the sign of the determinant. Both domains involve only linear inequalities with integer coefficients. Only irrational inputs matter.

A transition reads a digit $i\ge1$, emits a possibly empty word $w$, and enters $N$. We require

$$M H(i)=H(w)N,\qquad z\in\operatorname{dom}(N)$$

for the remaining input $z$. This means the transformed value has precisely the indicated *prefix* $w$ and then the complete quotient $N(z)>1$. The [Python generator](search/transducer.py) starts at $D$. For $M H(i)$ it removes any forced output digits until the possible image is unbounded above, or there is a choice of first digit. In the latter case it branches on that digit and stops. Only the following checks of the resulting finite data matter.

1. Discover states by closure for digits $1$ to $3p$. Check every determinant has absolute value $p$.
2. For each state and each $i$ through $\max(C,3p)$, check every displayed identity and every output digit. Check that all target domains partition the domain of $M H(i)$, apart from rational endpoints. An empty row requires an empty domain. These checks take place **before** filtering the table by the cap.
3. For each $i$ in $2p+1,\ldots,3p$ verify the extension to $i+kp$ for all $k\ge0$. An empty row must have one domain inequality impossible for every larger digit. Otherwise the domain is all $z>1$. At $i+p$ verify the row identities again, with exactly the same targets and word lengths. For each output word precisely one digit increases by a positive integer $s$. Increase just that digit by $ks$ at $i+kp$. The two sides of the matrix identity are affine in $k$ and agree at 0 and 1, so they agree for all $k$. The target domains are unchanged and partition all irrational $z>1$.

The third check is essential. The hypothesis restricts tails, so even a very large digit in an initial prefix has to be handled. This verifies the property for the specific finite state sets constructed here. The argument does not assume the discovery procedure terminates for arbitrary multipliers.

There is no cycle with empty output throughout. Such a cycle would give $MH(v)=M$ for a nonempty word $v$. As $M$ is nonsingular this requires $H(v)=I$, impossible since the bottom left entry is positive. Infinite inputs therefore produce infinite outputs.

## 2. The second transition rule

The [Rust implementation](search/cascade.rs) consumes the cap-filtered rows. The [C++ cross-check](search/audit.cpp) reads only the header and state matrices. For each possible $M,i,N$ it independently tests whether $M H(i)N^{-1}$ is a product of positive digit matrices with all digits $\le C$. The factorization argument is given in [the doubling calculation](TAIL-BOUND.md#4-the-finite-computation-and-the-infinite-conclusion).

If two feasible output words are $u$ and $uv$, the C++ program retains the shorter option. This is safe. The residuals are related by $N_u=H(v)N_{uv}$, so every allowed remaining input for the longer emission is allowed for the shorter one. The next step can continue from that state by the domain certification above. More explicitly, imagine first doing this for the unrestricted alphabet and then removing outputs with a digit larger than the cap. A prefix of a capped word is always capped, so the algorithm that computes only capped candidates and then selects shortest prefixes retains the same options. The no-empty-cycle argument still applies. Moving the time at which a digit is emitted explains why the terminal vertex counts can differ.

## 3. From a finite graph to an infinite statement

At each lift keep all adjacent residuals $M_i,M_{i+1}$ for which $M_{i+1}M_i$ is nonzero modulo $p$. For input prefix $U_0$ with emitted prefixes $U_i$ there is an identity

$$D^j H(U_0)=H(U_j)M_j\cdots M_1.$$

The left side is nonzero modulo $p$ by unimodularity of $H(U_0)$. Thus the test cannot discard a true trajectory. Every edge retains the identity of an original digit, with multiplicities, and carries the complete latest output word. The [induction through graph pruning](TAIL-BOUND.md#3-why-it-suffices-to-prune-finite-graphs) applies unchanged.

If $B(p^i x)\le C$ for $0\le i\le N$, a tail of the true input trajectory survives in the final graph. Only cycles remain, so $x$ has an eventually periodic continued fraction. This rules out nonquadratic irrationals. If $x$ is quadratic, use [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 3.3](https://arxiv.org/pdf/1405.5545#page=7). For a recurrent tail after the $m$-th partial quotient and its convergent denominator $q_m$, it gives $c(nx)\le8q_m^2/n$, where $c(y)=\liminf_d d\Vert dy\Vert$. If $p^j>8q_m^2(C+2)$, this contradicts $B(p^jx)\le C$, which implies $c(p^jx)\ge1/(C+2)$. The exponent in this last argument may depend on the quadratic irrational.

## 4. The window lengths in this table are sharp

For the **listed** thresholds $C+1$, the least sufficient window length for nonquadratic irrationals is exactly $N+1$ in every row. A second [SCC computation](results/odd-scc.csv) discarded edges between distinct strongly connected components and all single cycles before every lift. It returned the same stopping levels. For instance at $p=31$ the graph after five lifts contains 22 branching components with 42,587 vertices. At six lifts there are 154 cycles and no branching component.

The lower witnesses are [short pairs of blocks and determinant-$p$ matrices](results/odd-loops.json). They do not require trusting the graph computation. For each row the [verifier](search/odd_loops.py) starts with noncommuting words $U,V$ and checks $N-1$ successive **simultaneous** conjugations by integer matrices $M_j$ of determinant $\pm p$. In every conjugation both resulting word matrices have nonempty positive digit expansions with every digit at most $C$. For $P_j=M_j\cdots M_1$ one also checks $P_j\not\equiv0\bmod p$ at every level. The factors are explicit integer matrices and the test multiplies the digit products back out.

The [binary witness proof](WINDOWS.md#1-an-explicit-obstruction-through-exponent-40) applies with two changes. First, use a primitive row of $P_{N-1}$ at $p$ and append an entrance prefix matching it projectively modulo $p^{N-1}$. The elementary-shear proof works over $\mathbb Z/p^{N-1}\mathbb Z$ for every prime. Then $D^j G P_j^{-1}$ is unimodular for $D=\operatorname{diag}(p,1)$. Second, each $M_j$ comes from a state with a nonempty domain. Even without that domain check, two positive hyperbolic word matrices conjugated by $M_j$ have corresponding attracting directions. For infinite concatenations use any fixed input complete quotient in the domain and take limits of whole blocks as in the binary argument. Thus the first $N$ multiples all obey the cap. Independent choices of $UV$ or $VU$ give uncountably many slopes. Removing the quadratic irrationals leaves the required nonquadratic witnesses.

## Reproduction

Generate the state file afresh before every run. The matrix identities alone would not detect an arbitrarily deleted transition. Use the Python certification and the C++ reconstruction as well as the Rust check.

~~~sh
mkdir -p .work
rustc --edition=2021 -O -C overflow-checks=yes search/cascade.rs -o .work/cascade
c++ -std=c++17 -O3 search/audit.cpp -o .work/audit
python3 -B search/transducer.py 3 12 > .work/t3.txt
.work/cascade --table .work/t3.txt 490000000
.work/audit --table .work/t3.txt
python3 -B search/odd_loops.py
python3 -B search/transducer.py 3 12 > .work/new-t-3.txt
.work/cascade --scc --table .work/new-t-3.txt 490000000 .work/odd3.txt
python3 -B search/odd_loops.py --extract 3 --file .work/test-3.json
~~~

Replace 3 and 12 with the first two columns of another row. The optional Rust limit here bounds the previous size (vertices plus edges) times the number of matrices. This differs from its six-state command-line mode. Use the smaller cap $C=6$ at $p=3$ for an inexpensive first check. All calculations use integers, including the certification of domain endpoints by exact rational arithmetic. Durations are merely diagnostics.

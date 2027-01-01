# Tail digits of successive doubles

**Computer-assisted results.** Every irrational $x$ has infinitely many $j$ with
$$
 B(2^j x)\ge18,\qquad B(y)=\limsup_{i\to\infty} a_i(y).
$$
For every nonquadratic irrational $x$ and $n\ge0$,
$$
 \max_{n\le j<n+44} B(2^j x)\ge17.
$$
The window length **44 is optimal**. In fact, if its first 43 values are all at most 16, [the last is at least 19](BURSTS.md). For quadratic irrationals the values tend to infinity.

The [three-direction calculation](DIRECTION-SEARCH.md#32-excluding-cap-17-at-every-exponent) gives the global bound 18. It changes the central continued fraction, so its cutoffs alone give no specific length on the original orbit. Both the [first determinant class](results/compact/final17-0.csv) and [second class](results/compact/final17-1.csv) were run until even the periodic cycles disappeared. See [the construction and separate last lifts](COMPACT.md#9-cap-17-with-the-three-direction-assumption), the [integer check on the lower witnesses](results/compact/star17.log) and the [rounding tests](results/compact/equi16-rounding.log).

Here $a_i$ denotes a partial quotient of the simple continued fraction. This is a bound for the **tail** problem in [Vitorino–Vukusic](https://arxiv.org/pdf/2506.04110), Problem 5. It has a different quantifier from the bound on the supremum of *all* partial quotients. The arguments below use exact finite graph calculations and an existing theorem on recurrent continued fractions. The graph result is not formalized in Lean.

The idea of lifting a finite graph and pruning it to cycles comes from [Niedbala Giraudin, Hexagon 2611.00009v1, §§3–6](https://hexagonmath.org/pdf/2611.00009v1). That preprint works with Raney transducers for $2^j$, including counters for output runs, and reports the bound 12. Here we cascade just one digit transducer for multiplication by 2. An edge represents one **original** digit, even when the highest row emits no digit or several. The residual matrices at each stage have determinant of absolute value 2, irrespective of the height of the cascade. This makes larger caps accessible.

## 1. A one-step transducer

An integer shift of $x$ does not change $B(2^j x)$ for any $j$. Arrange $x>1$. For $a\ge1$ let $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$, acting on $z$ by $a+1/z$. For a finite word $w$, $H(w)$ is the product in reading order and $H(\varnothing)=I$. Write $z=[a;b,\ldots]$ for the current input complete quotient. The six states are

| Index | Name | Matrix in row order | Action | Domain of $z$ |
|---:|---|---|---|---|
| 0 | $D$ | $(2,0;0,1)$ | $2z$ | $z>1$ |
| 1 | $A$ | $(2,1;0,1)$ | $2z+1$ | $z>1$ |
| 2 | $F$ | $(1,0;0,2)$ | $z/2$ | $z>2$ |
| 3 | $S$ | $(1,0;-1,2)$ | $z/(2-z)$ | $1<z<2$ |
| 4 | $V$ | $(2,0;1,1)$ | $2z/(z+1)$ | $z>1$ |
| 5 | $W$ | $(1,1;1,-1)$ | $(z+1)/(z-1)$ | $z>1$ |

All images are $>1$. Each move consumes $a$, emits a word $w$, and changes $M$ to $N$ with $M H(a)=H(w)N$. Here is the complete table. In the first two rows $D_0=D$, $D_1=A$. In the last three rows the prefix $r$ is the single digit 1 for $V$ and empty for $W$. Square brackets indicate words, with juxtaposition meaning concatenation.

| State | Condition | Output $w$ | New state |
|---|---|---|---|
| $D_i$ | $b\ge2$ | $[2a+i]$ | $F$ |
| $D_i$ | $b=1$ | $[2a+i+1]$ | $S$ |
| $F$ | $a\ge2$ even | $[a/2]$ | $D$ |
| $F$ | $a\ge3$ odd | $[(a-1)/2]$ | $V$ |
| $S$ | $a=1$ | empty | $W$ |
| $V,W$ | $a=1$ | $r$ | $A$ |
| $V,W$ | $a=2$ | $r[2]$ | $W$ |
| $V,W$ | $a\ge3$ | $r[1,\lfloor(a-1)/2\rfloor]$ | $D$ for odd $a$, $V$ for even $a$ |

The identities follow by multiplying the displayed matrices. For example $S H(1)=W$, $W H(1)=A$, $V=H(1)W$, and $W H(a)=H(1)F H(a-1)$ for $a\ge3$. The input domain determines the admissible row. The first two rows choose the new state according to the complete quotient beginning with $b$. Thus the next residual is always defined on the remaining input and is $>1$. This proves the emitted digits are actual regular continued-fraction digits. No loss of an infinite tail can occur, since only $S\to W$ and $W\to A$ have empty output and $A$ always emits. Starting from $D$ gives the digits of $2z$.

For a finite word, keep both first-row choices whenever the next digit is unknown. If an $F$ or $S$ state subsequently sees a digit outside its domain the path dies. Permitting extra choices can enlarge the finite graph. The proof only needs inclusion of every true path.

## 2. Why an adjacent pair of states can be excluded

Start each row at $D$. After $m$ original input digits let $U_0$ be that prefix, $U_i$ the total word emitted in row $i$, and $M_i$ the current state of that row. At the same instant the rows satisfy

$$D H(U_{i-1})=H(U_i)M_i,\qquad D^j H(U_0)=H(U_j)M_j\cdots M_1.$$

Since $H(U_i)$ is invertible modulo 2 and $D^j$ is nonzero modulo 2, the product on the right is nonzero modulo 2. Thus $M_{i+1}M_i$ cannot have all entries even for any $i$. This is only a necessary test. With the six-state table it leaves exactly four choices of next state for each previous state.

## 3. Why it suffices to prune finite graphs

Fix an integer digit cap $C$. Begin at level zero with one vertex and one separate loop for each digit $1,\ldots,C$. Retain the following invariant. A vertex remembers the complete tuple of residuals implicitly by its identity, and carries the last state as its tag. Each edge still represents one original input digit and carries the full current output word. **Parallel edges are counted separately**, even if their current outputs coincide.

To add a row, replace a vertex $v$ by pairs $(v,M)$ surviving the adjacent-pair test. Use all six choices at the first lift. For each old edge $v\to u$ with label $w$, enumerate every way $M$ can read the whole of $w$ with the table, ending at $N$ and emitting $w'$. Keep the edge $(v,M)\to(u,N)$ labelled $w'$ if both endpoints exist and every emitted digit is $\le C$. The empty word keeps the state unchanged. Recursively delete vertices with no incoming or no outgoing edge, retaining the induced graph. Only labels are interned. Distinct edges and surviving vertices are never identified.

Suppose $B(2^i x)\le C$ for $0\le i\le n$. Since the digits are integers, only finitely many exceed $C$ in each of these finitely many rows. Each row reads and emits infinitely many digits. Consequently after some original input position all rows through $n$ obey the cap. The trajectory need not start with the initial states there, which explains allowing all states at a lift. An infinite path in a finite graph eventually stays within the vertices it visits infinitely often. Each such vertex has a predecessor and a successor among those vertices, so this tail survives the deletion rule. Inducting on rows proves that a tail of the true trajectory occurs in the final pruned graph, even though pruning takes place *before* the next lift.

If the graph is empty the trajectory cannot exist. Otherwise, when edges equal vertices, minimum in-degree and out-degree one imply both degrees are exactly one everywhere. The graph consists of cycles. A tail of the original input path must therefore be periodic. This conclusion uses the fact that each lifted edge has an unambiguous original input digit. Forgetting its value in computer storage does not affect the count because edges are never merged.

## 4. The finite computation and the infinite conclusion

The [Rust calculation](search/cascade.rs) explicitly builds the product, removes sources, then removes sinks. Removing sinks cannot create a new source among the remaining vertices. The [C++ calculation](search/audit.cpp) instead uses **five** states. It eliminates $V$ by immediately emitting a further 1 and entering $W$ wherever the table goes to $V$. This is valid since $V=H(1)W$. It derives the possible single-digit emissions by factoring $M H(a) N^{-1}$ as a nonnegative word matrix and deletes both types of dead vertices using the previous graph's incidence lists. In this factorization the first digit equals the smallest top-to-bottom ratio rounded down over columns with positive bottom entry. Indeed the residual word matrix after removing the first digit has at least one column with top strictly greater than bottom (this also holds for the identity), and all entries are nonnegative. Thus the factorization cannot miss a valid emission. It is sufficient for either computation that all true paths are present.

| Cap $C$ | First level where the Rust computation has only cycles | Remaining vertices |
|---:|---:|---:|
| 1 | 1 | 0 |
| 2 | 1 | 3 |
| 3 | 3 | 6 |
| 4 | 5 | 6 |
| 5 | 5 | 24 |
| 6 | 8 | 66 |
| 7 | 15 | 412 |
| 8 | 21 | 1,092 |
| 9 | 29 | 3,762 |
| 10 | 30 | 6,908 |
| 11 | 31 | 12,204 |
| 12 | 41 | 23,464 |
| 13 | 41 | 41,742 |
| 14 | 41 | 82,686 |

For $C\le11$ the levels agree with the [Hexagon table, §6](https://hexagonmath.org/pdf/2611.00009v1#page=4). Our graphs do not carry the extra left/right parity of a run. No assertion that these levels are minimal for the actual dynamical problem is needed. At cap 14, the largest pruned graph in the Rust run had 58,015,333 vertices. At level 40 it still had 84,491 vertices and 84,501 edges. At level 41 both counts are 82,686. See the [full Rust log](results/cascade.csv) and [C++ log](results/audit.csv).

**Cap 15.** With [SCC pruning and forced-path compression](WINDOWS.md#4-compressing-forced-paths) we can go further. At cap 15 the [compressed five-state calculation](results/branch15.csv) peaks at 103,457,089 vertices at level 31. At level 42 just one branching component remains, with 211 vertices and 219 edges after compression. At level 43 the only cyclic components are two simple cycles with 202 vertices in total before their removal. Thus bounded tail digits through $2^{43}x$ at cap 15 force an eventually periodic continued fraction.

An [independent six-state calculation](WINDOWS.md#5-compressing-twice-without-a-length-cutoff) using two successive path contractions also stops at 43. Its [last nonempty graph](results/fold.csv) has two vertices and ten edges at level 42.

**Cap 16.** The [packed calculation](COMPACT.md#unrestricted-cap-16) implements the same test with reversal symmetry, path contraction and a memory-mapped restart. Following [level 33](results/compact/packed16.csv), the [level-34 checkpoint](COMPACT.md#unrestricted-cap-16) has 1,258,209,006 directed edges. The [continuation](results/compact/resume16-34.csv) leaves 94 vertices in 17 branching components at level 40, 22 in six at level 41 and eight in five at level 42. At level 43 the six remaining vertices have only six edges and all are pruned. A [separate Python replay](search/compact/check_finish.py) checks the last three lifts from the saved level-40 graph.

For **every nonquadratic irrational** we therefore have a digit $\ge17$ infinitely often in some row $0\le j\le43$. Multiplying by any power of 2 preserves nonquadratic irrationality, giving every translate. For a quadratic irrational, [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 3.3](https://arxiv.org/pdf/1405.5545#page=7) gives $c(mx)=O_x(1/m)$ with $c(z)=\liminf_q q\|qz\|$. This applies to the fractional part because the theorem requires a recurrent tail. For any fixed $C$, the inequality $B(2^jx)\le C$ implies $c(2^jx)\ge1/(C+2)$ by the continued-fraction inequalities. Thus all sufficiently large exponents exceed $C$.

**Optimality.** The [window calculation](WINDOWS.md) gives nonquadratic examples for which $0\le j\le42$ all have $B(2^j x)\le15$. Thus the 44-exponent window is sharp for thresholds 16 and 17. The same argument shows that 42 exponents suffice and are optimal for the lower targets 13, 14 and 15. See also the [two-hit calculation](FREQUENCY.md) and [exact minima after maximal runs](BURSTS.md).

## Reproduction

Use Rust 2021 and C++17. The caps are positional arguments. The final Rust argument limits the sum of vertices and edges of a preceding graph before another lift. Reaching a resource limit is inconclusive.

~~~sh
rustc --edition=2021 -O -C overflow-checks=yes search/cascade.rs -o cascade
./cascade 1 14 280000000 > cascade.csv
c++ -std=c++17 -O3 search/audit.cpp -o audit
./audit 1 14 > audit.csv
c++ -std=c++17 -O3 search/branch.cpp -o branch
./branch 15 15 5 155000000 > branch15.csv
~~~

At cap 14 allow several GB of memory. The compressed cap-15 run used approximately 8 GB of peak working memory here. For cap 16 use the [instructions and resource estimates here](COMPACT.md#unrestricted-cap-16). Use caps 1 through 11 first for a small regression check. All choices in the graph computation are integer operations. The floating-point durations on standard error play no part in deciding success.

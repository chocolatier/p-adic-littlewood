# Which doubling windows are sharp?

**Local computer-assisted result.** Write $B(x)$ for the limsup of the regular continued-fraction digits of an irrational $x$. For $C\ge1$ let $N_C$ be the least nonnegative $N$ such that for every **nonquadratic** irrational $x$,
$$
\max_{0\le j\le N} B(2^j x)>C .
$$
A window contains $N+1$ exponents. Multiplication by $2^h$ preserves nonquadratic irrationality, so every translate of the window works. The lower witnesses concern finite windows only.

| Largest allowed digit $C$ | Least last exponent $N_C$ | Shortest sufficient window | Lengths of two witness words |
|---:|---:|---:|---:|
| 1 | 0 | 1 | no shorter nonempty window |
| 2 | 1 | 2 | 1, 1 |
| 3 | 3 | 4 | 3, 4 |
| 4–5 | 5 | 6 | 3, 6 |
| 6 | 8 | 9 | 3, 21 |
| 7 | 15 | 16 | 8, 21 |
| 8 | 21 | 22 | 21, 45 |
| 9 | 29 | 30 | 24, 66 |
| 10 | 30 | 31 | 40, 50 |
| 11 | 31 | 32 | 8, 238 |
| 12–14 | **41** | **42** | **41, 57** |
| 15 | **43** | **44** | 374, 376 |
| 16 | **43** | **44** | **76, 86** |

The [upper bound](TAIL-BOUND.md) is by finite graphs. Cap 1 is immediate by eventual constancy. For each other row the [small certificates](results/loops.json) and [cap-16 pair](results/compact/verified16.json) exhibit **two freely concatenable blocks** that survive for exactly the number of exponents in the second column. The example for the lowest cap in a range suffices for the larger caps. The graph approach builds on [Niedbala Giraudin, §§3–6](https://hexagonmath.org/pdf/2611.00009v1), who reports upper stopping levels through cap 11. The question originates in [Vitorino and Vukusic, Problem 5](https://arxiv.org/pdf/2506.04110#page=17).

## 1. An explicit obstruction through exponent 40

The following example can be checked without constructing a large graph. In the two strings below each character is one partial quotient, with a, b, c denoting 10, 11, 12.

~~~text
U = 141511131262c3121135b121a5161411223223221
V = 141615a121b5212511252123212521152125b121a5161411223223221
~~~

Start with the continued-fraction prefix
$$
[0;2,10,4,3,2,1,1,2,6,3,6,1,4,\ldots].
$$
Continue it by any infinite concatenation of $U$ and $V$. All the resulting slopes satisfy
$$
B(2^jx)\le12\qquad(0\le j\le40).
$$
For an explicit nonquadratic example take $U V U^2 V U^3 V U^4 V\cdots$. If this tail were eventually periodic, its arbitrarily long powers of $U$ would force the eventual period to agree with $U^\infty$ at the start of each sufficiently long power. At the end of such a power the next digit stream would still be $U^\infty$. But $U$ and $V$ disagree in their fourth digits. This contradiction proves nonperiodicity.

More generally, $UV$ and $VU$ are distinct words of equal length, so independent choices give continuum many distinct slopes. Only countably many can be quadratic.

**Checking the example.** As in the [transducer table](TAIL-BOUND.md#1-a-one-step-transducer) write $H(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$, and $H(w)$ for its product over a word. Let $D=\operatorname{diag}(2,1)$. The string below gives the successive matrices $M_1,\ldots,M_{40}$ in the notation of that table.

~~~text
WFWSDAFWSFWFWSDDWDDAFWSDAFWSFWFWSDDWDDAF
~~~

With $U_0=U,V_0=V$, the [integer checker](search/loops.py) performs the following tests for each $j=1,\ldots,40$.

* Find nonempty words $U_j,V_j$ with digits in $[1,12]$ and verify the two identities
  $$M_j H(U_{j-1})=H(U_j) M_j,\qquad
    M_j H(V_{j-1})=H(V_j) M_j.$$
* Verify $P_j=M_j\cdots M_1$ has determinant of absolute value $2^j$ and at least one odd entry.

In the real projective line the initial infinite concatenation of complete quotients at level zero is sent by $M_1$ to the corresponding infinite concatenation at level one. Indeed apply the identities to finite prefixes of whole blocks, completing each input with any fixed $z>1$ with $M_1 z>1$. Both prefix lengths tend to infinity and continued-fraction cylinders shrink to points. The matrices act continuously on the projective line. Repeat at each level. Thus $P_j$ carries the level-zero infinite word to the level-$j$ infinite word.

The matrix $G$ of the entrance prefix, including the initial zero, and the final product are
$$
G=\begin{pmatrix}1387313&285260\\2910201&598397\end{pmatrix},\qquad
P_{40}=\begin{pmatrix}137185&406021\\1949906&-2243750\end{pmatrix}.
$$
The bottom row of $G$ is $(7,1)P_{40}$. It is therefore an integer row times $P_j$ for every earlier $j$. Consequently
$$
G_j=D^j G P_j^{-1}\in\mathrm{GL}_2(\mathbb Z).
$$
Indeed the factor $2^j$ clears the top-row denominators, and the row identity clears the bottom. The determinant has absolute value one. If $\theta$ denotes the initial infinite complete quotient after the prefix, then $2^j x=G_j(P_j\theta)$. A unimodular fractional linear transformation preserves the continued-fraction tail up to dropping finite prefixes (Serret's theorem). Thus every $2^jx$ through level 40 has tail digits at most 12.

The other [certificates](results/loops.json) work the same way. Choose a primitive projective row of the final product modulo $2^{N_C-1}$ and attach a continued-fraction prefix with that bottom row projectively. Existence is proved in §3 below. In each case use arbitrary concatenations of $UV,VU$ to get uncountably many examples and discard the countably many quadratic irrationals.

**Lean check.** [Circuits.lean](PadicLittlewood/Circuits.lean) defines a ladder of two blocks with a unimodular basis $G_j$ at each level. It demands the two word identities above and $D G_{j-1}=G_j M_j$. [Ladder12.lean](PadicLittlewood/Ladder12.lean) supplies the actual words and bases and proves `Circuits.Cap12.certified` using kernel reduction. This route checks the needed integrality directly. [Axiom output](results/core-axioms.log) lists only `propext` and `Quot.sound` for that theorem. The continuation argument, Serret's theorem and the graph-based upper bound are outside this Lean statement.

### The longer example at cap 15

The [last certificate](results/loops.json) has 43 levels, indexed from 0 through 42. The noncommuting words of lengths 374 and 376 begin with different digits, 4 and 6. Prepend
$$[0;2,2,2,4,2,2,5,9,74,1,1,2,\ldots]$$
and use any infinite concatenation of the two words. The 74 lies in the finite prefix and has no effect on the digit limsup. For a particular nonquadratic example take the same sequence $UVU^2VU^3V\cdots$ as before. The residuals, from the lowest level upward, are

~~~text
FWADWDWADWDWFSDDWSDWSDWSDDWSDDWSDWSDWSSDWA
~~~

[Ladder15.lean](PadicLittlewood/Ladder15.lean) encodes each long word as a hexadecimal integer with the first digit at the least significant end. The kernel unpacks them and checks all 42 doublings including the unimodular bases, with the same axiom report as for cap 12. Consequently the first **43** multiples all have tail digits at most 15. The [upper bound](TAIL-BOUND.md#4-the-finite-computation-and-the-infinite-conclusion) shows that at exponent 43 the limsup must exceed 15 for every nonquadratic member of this family.

### A shorter example at cap 16

The [packed graph](COMPACT.md#unrestricted-cap-16) gives the same last exponent 43 for cap 16. Here the following two shorter blocks suffice. Use base-36 digits, so $g$ denotes 16. The entrance prefix and the two words are
$$[0;130,1,1,4,1,14,7,1,10,\ldots],$$

~~~text
U = 4141171225211112162126121111252217114143711c1417115111252d2521115117141c1173
V = 5gd111161c2521252111511127225112221211121112123313361111438121a1219211a1151216141c1173
~~~

They begin with distinct digits, so $UVU^2VU^3V\cdots$ again gives a particular nonquadratic example. [Ladder16.lean](PadicLittlewood/Ladder16.lean) encodes the digits in five bits and the Lean kernel checks [all 42 steps](results/core-axioms.log). The [continuation test](BURSTS.md) implies that this particular slope has $B(2^{43}x)\ge19$. There is no claim that it attains 19.

## 2. Pruning strongly connected components

Work with the directed **multigraph** in the [doubling calculation](TAIL-BOUND.md#3-why-it-suffices-to-prune-finite-graphs). At each lift decompose it into strongly connected components (SCCs). Apply the following rule before lifting again.

1. Delete every edge between different SCCs.
2. For each component count only **internal** edges, with multiplicity. Delete a singleton without a loop. Delete any component with as many internal edges as vertices.
3. Keep the induced internal edges of every remaining component. Stop successfully if there are none.

Here is the quantifier that makes the rule work. A *finite* path can visit many SCCs. An infinite path eventually stays in just one, since the graph obtained by contracting SCCs is finite and acyclic. Inside a nonsingleton SCC every vertex has at least one internal successor and one internal predecessor. Equality of edges and vertices forces exactly one of each, so the component is a single cycle. A singleton with just one loop has the same property. Any infinite path eventually staying there would give an eventually periodic sequence of original input digits. By Lagrange's theorem the real input would be quadratic. Thus a nonquadratic trajectory has a tail in a retained component. The induction works at every finite lift because only a finite initial segment of the real path is lost at each stage.

**Lean proof.** [SCC.lean](PadicLittlewood/SCC.lean) treats vertices and edges as separate finite types. `Walk.eventually_internal` proves eventual confinement. `Walk.periodic_of_le` uses surjectivity of the internal source map and the count inequality to force equal infinite tails. `Walk.keep_branching_blocks` proves the strict edge surplus even for variable-length labels spelling a nonperiodic word, including empty labels if the cumulative length is unbounded. The proof covers the abstract pruning rule. Application to actual continued fractions and the computed graphs still uses the other arguments in these notes.

The [Rust implementation](search/components.rs) uses a path-based SCC algorithm with an explicit stack, after the older source and sink removal. At $C=14$, compare the [original log](results/cascade.csv) with the [SCC log](results/scc.csv).

| Level | Original six-state vertices | Six-state after SCC | Branching SCCs |
|---:|---:|---:|---:|
| 28 | 58,015,333 | 58,011,907 | 1 |
| 32 | 1,210,819 | 1,095,804 | 20 |
| 33 | 110,106 | 31,523 | 20 |
| 38 | 84,054 | 2,480 | 5 |
| 40 | 84,491 | 1,191 | 3 |
| 41 | 82,686 | 0 | 0 |

At the peak just one SCC accounts for almost everything. Late in the computation the cycle removal is substantial. The last six cycles removed at level 41 contain 1,110 vertices in total. They are all that remains from the three branching components at level 40.

## 3. Why the uncompressed doubling graph is exact at finite depth

This sufficiency argument in the reverse direction matters if one wants to interpret a graph that still branches. Use the six-state table with no merging of edges or vertices.

Suppose a branching SCC remains at level $n$. There are uncountably many infinite paths starting at some fixed vertex. For example, choose two outgoing internal edges at a branch and for each a path back to that vertex with no earlier return. Read any infinite sequence of the two first returns.

Each vertex corresponds to a specific tuple $M_1,\ldots,M_n$ of residual states. For a path starting there, the original infinite digit sequence determines all its edges. The only ambiguous rule in a row out of $D,A$ is resolved by the next digit of the input to that row, since the two possible targets $F,S$ have disjoint domains. Every row emits infinitely many digits by the empty-output bound. Thus the first row is determined by the input, the second by its output and so on. Distinct paths from the vertex give distinct original words. Starting each row at its given state, the table is valid on the whole infinite input because every occurrence of $F,S$ sees a digit in its domain. Therefore for the original complete quotient $\theta$, each $P_j\theta$ has all digits at most $C$, with $P_j=M_j\cdots M_1$ and $P_0=I$.

Every $M_i$ has rank one modulo 2, and the adjacent-pair test says $M_{i+1}M_i$ is nonzero modulo 2. Writing the rank-one matrices as columns times rows shows that their entire product is nonzero modulo 2. Choose a row $r$ of $P_n$ primitive at 2. Then $r\,\operatorname{adj}(P_j)$ vanishes modulo $2^j$ at every earlier level.

Choose a finite prefix matrix $G$ with bottom row projectively congruent to $r$ modulo $2^n$. This is always possible, even after prescribing some initial digits. Modulo $2^n$ the positive semigroup generated by $H(1),H(2)$ contains their inverses by finiteness. The products $H(2)H(1)^{-1}$ and $H(1)^{-1}H(2)$ give the two elementary shears. Their powers act transitively on primitive projective rows, since one coordinate is a unit and the other can be cleared. For $n=0$ no congruence is needed.

It follows as in §1 that $G_j=D^j G P_j^{-1}$ is integral and unimodular. Each $x=G\theta$ satisfies all tail caps through level $n$. Only countably many of these uncountably many irrationals are quadratic. This proves the converse. In particular the first empty level for this SCC test is **exactly** the least last exponent for a uniform window off the quadratics. The [compactness argument](RIGIDITY.md) addresses the separate question of whether a uniform window must exist if the threshold holds individually.

The short certificates in §1 provide another way to prove sharpness that does not rely on this converse or on the internals of the SCC search.

## 4. Compressing forced paths

The [second implementation](search/branch.cpp) uses the **five** states of the C++ audit. It computes SCCs on an implicit product graph, then shortens paths whose internal vertices have only one outgoing edge. In a retained SCC every forced path eventually reaches a branch, since a closed forced cycle could not reach any other vertex. Start at every branch and follow each internal outgoing edge until reaching another retained vertex. It is harmless to stop earlier and retain extra vertices. In particular we limit how many output digits an edge stores.

An edge of this graph carries a finite block of digits at the **highest level reached**. It may represent many original input steps. Concatenating its labels along a true path still gives a tail of the actual continued fraction at that level. An eventual cycle would give periodic digits at the highest level, which again implies quadraticity at level zero by rational scaling. A cycle with empty total output cannot support a true path with infinite output. This proves the cycle rule even for the compressed graph.

Only the **image line modulo 2** of the current residual is needed for the next adjacent-pair check. If $M H(u)=H(w)N$, then
$$\mathrm{im}(M\bmod 2)=H(w)\,\mathrm{im}(N\bmod 2).$$
Along a forced path this identity composes. For a block $w=w_1 w_2$ too long to store on one edge, split it with a new private intermediate vertex and assign that vertex the line $H(w_2)\mathrm{im}(N\bmod 2)$. This is valid even if the split is internal to the output of a single move. In the next lift a new state $A$ at this split is admissible exactly when it does not kill the assigned line. Indeed if $A H(w_2)=H(v)A'$ then $A H(w_2)\mathrm{im}(N)$ is nonzero exactly when $A'\mathrm{im}(N)$ is. Thus splitting preserves real trajectories, and forgetting intermediate states cannot discard a real trajectory.

The program stores at most five digits per edge using four bits per digit. The expanded word before splitting has at most 15 digits and fits a 64-bit unsigned integer. It uses all five states on the first lift and at most four admissible states per vertex thereafter. In the [five-state uncompressed calculation](results/audit.csv) at cap 14 the peak was 37,224,994 vertices. With SCC pruning and path compression it was [13,951,555 vertices](results/branch.csv). Both stopped at level 41. At that level the first computation retains cycles and the second has discarded all of them.

## 5. Compressing twice without a length cutoff

There is an independent six-state calculation in [fold.rs](search/fold.rs). At each step it first removes sources and sinks in the product. It then contracts forced paths in each direction, retaining whole words even if they are very long. Here is the inclusion argument, which does not require computing SCCs.

* **Outgoing pass.** Retain the vertices with two or more outgoing edges. Follow each outgoing edge until the next retained vertex, concatenating all its outputs. Drop the path if it enters a directed cycle of vertices with just one outgoing edge. Every infinite walk spelling a non-eventually-periodic digit stream visits the retained vertices infinitely often. Otherwise its tail is forced in a finite set and eventually repeats. A repeated cycle with no output would contradict the unbounded number of output digits.
* **Incoming pass.** In the resulting graph retain vertices with two or more incoming edges. Enumerate the paths from each retained vertex to its first subsequent retained vertex. A reachable internal vertex has just one incoming edge. Tracing backwards gives a unique path to the retained source, so this traversal is a forest. It cannot enter a cycle of internal vertices, since entrance would add a second incoming edge. To see that infinitely many visits survive, suppose the walk eventually uses only vertices with at most one incoming edge. In its graph of infinitely recurring vertices and edges each vertex has at least one predecessor and one successor. Counting gives exactly one of each. The walk is again eventually periodic.

Both passes keep parallel paths separate, record the actual output on every traversed edge, and preserve the last transducer state at the two retained ends. The true next row can read the entire concatenated label in one step, including any empty label. Tests at just the two ends may keep extra paths. A true trajectory passes the tests at both ends by [the adjacent-pair argument](TAIL-BOUND.md#2-why-an-adjacent-pair-of-states-can-be-excluded). At each lift a nonquadratic input has an infinite non-eventually-periodic output since multiplication by 2 preserves nonquadratic irrationality. This proves the induction needed for an upper bound.

For efficiency each vertex after the first lift has four possible next states. A 16-bit mask represents the relation between the two lists of four states along one edge. All digits but the last have their lookahead fixed. For the last digit take the union for both lookaheads. Where the two possibilities differ their targets are distinct ($F$ and $S$), so the output is recovered uniquely from the targets. No two distinct edges of the preceding graph share a mask **entry** in storage. The implementation aborts on an index, degree or resource overflow. It never discards an edge for exceeding a word-length cutoff.

The [results](results/fold.csv) agree with the stopping levels from caps 1 through 15. At cap 15 the largest layer by edge count was level 29, with 47,846,870 vertices and 221,874,289 edges. Label storage peaked at 1,512,026,260 digits. The longest label had 824 digits. Only two vertices and ten edges remained at level 42, and none at 43. This calculation uses a different set of vertices and edges from the five-state SCC calculation, so only the stopping levels need agree.

## Reproduction

~~~sh
mkdir -p .work
python3 -B search/loops.py
lake build
lake env lean Verify.lean

rustc --edition=2021 -O -C overflow-checks=yes search/cascade.rs -o .work/cascade
.work/cascade --scc 1 14 280000000 > .work/scc.csv
.work/cascade --fold 1 15 300000000 > .work/fold.csv
c++ -std=c++17 -O3 search/branch.cpp -o .work/branch
.work/branch 1 14 5 50000000 .work/loops > .work/branch.csv
.work/branch 15 15 5 155000000 .work/loops > .work/branch15.csv
python3 -B search/loops.py --from-graph .work/loops12.txt --file .work/cap12.json
python3 -B search/loops.py --from-graph .work/loops15.txt --file .work/cap15.json
python3 -B search/export_loops.py 12 .work/Ladder12.lean
python3 -B search/export_loops.py 15 .work/Ladder15.lean
lake env lean .work/Ladder12.lean
lake env lean .work/Ladder15.lean
python3 -B search/loops.py --file results/compact/verified16.json
lake env lean PadicLittlewood/Ladder16.lean
~~~

The first check reads only the short [witness file](results/loops.json). The later commands perform the searches and demonstrate independent extraction of the cap-12 example. The compressed program writes candidate pairs of closed walks on the final nonempty graph. The extractor tries them as input words, looks for successive conjugations by the five determinant-two matrices and checks every resulting identity. It can reverse the direction of the search because its output is a stand-alone list of identities. Correctness of the extracted example is independent of how the words were found.

In the Rust command the limit is the previous number of vertices plus edges. In the C++ command the third parameter is the maximum word length and the fourth is the limit on previous vertices. Any limit or index failure is inconclusive.

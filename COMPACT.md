# Reversal and memory-bounded doubling graphs

This is a second implementation of the [finite-window search](WINDOWS.md). The same five determinant-two residuals give an exact symmetry of the directed multigraph. It recovers incoming adjacency from outgoing adjacency, so pruning needs only one family of degree counters. Suppressing paths between a merge and the next split reduces both the vertex count and the number of times a long label has to be stored.

The [plain program](search/compact/mirror.cpp) implements the graph argument. The [packed program](search/compact/packed.cpp) uses it for the first two lifts, then switches representations. The [witness checker](search/compact/recover.py) tests the two closed walks by integer matrix identities, independently of the graph that suggested them. The graph computations are outside Lean.

## 1. Reversal

Use the five states $D,A,F,S,W$ in [TAIL-BOUND.md](TAIL-BOUND.md), emitting the extra 1 immediately whenever the six-state version enters $V=H(1)W$. Define

$$
M^*=2M^{-T},\qquad D^*=F,\quad A^*=S,\quad W^*=W.
$$

This is an involution. Transposing $M H(a)=H(w)N$ gives

$$N^* H(a)=H(\operatorname{rev} w)M^*.$$

In fact reversal preserves the table itself. Write $D_0=D,D_1=A$ and $Y_0=F,Y_1=S$. Here $r\ge1$ and brackets give the emitted word.

| Move | Reversed move on the same input |
|---|---|
| $D_i\to Y_j$ on $a$ with $[2a+i+j]$ | $D_j\to Y_i$ with the same output |
| $F\to D$ on $2r$ with $[r]$ | The same move |
| $F\to W$ on $2r+1$ with $[r,1]$ | $W\to D$ with $[1,r]$ |
| $S\to W$ on $1$ with empty output | $W\to A$ with empty output |
| $W\to W$ on $2$ with $[2]$ | The same move |
| $W\to W$ on $2r+2$ with $[1,r,1]$ | The same move |

Thus the cap is preserved in both directions. Write a nonzero line over $\mathbb F_2$ as $x+2y$ for its column $(x,y)^T$ and let $\tau$ exchange 1 and 2, fixing 3. Both image and kernel lines of $M^*$ are obtained by applying $\tau$ to the corresponding lines of $M$. This follows directly from the five matrices. Hence the admissibility test $M t\ne0$ for a preceding line $t$ is equivalent to $M^*\tau(t)\ne0$.

At level zero the single vertex is its own reverse and every digit edge is its own reverse. Inductively a vertex $v$ has a partner $v^*$ with reversed line. For every edge $v\xrightarrow{w}u$ there is a corresponding edge $u^*\xrightarrow{\operatorname{rev}w}v^*$ with the same multiplicity. Lift by $(v,M)^*=(v^*,M^*)$. The table proves that the full edge correspondence holds again, including empty words. No two parallel edges are identified. After two lifts there are no fixed vertices. A fixed pair would require both the latest residual and its predecessor to be $W$, which fails the adjacent-line test.

## 2. Pruning in pairs

The internal indegree of $v$ equals the internal outdegree of $v^*$ on every set closed under the involution. When $v$ has outdegree zero, delete $v$ and $v^*$ together. For each outgoing edge $v^*\to u$ to an active pair, decrement the outdegree of $u^*$. These are exactly the edges $u^*\to v$ that disappear. If a counter falls to zero, queue that pair. Already queued pairs can be treated as inactive, since their other orientation will still be processed. A pair with both initial counters zero needs no further work.

This implements repeated dead-end deletion. Any infinite trajectory eventually stays in the vertices visited infinitely often. These vertices have predecessors and successors in that set, so all of them survive. One may also apply [SCC pruning](WINDOWS.md#2-pruning-strongly-connected-components) at any level. Reversal exchanges entire SCCs and preserves their internal edge counts. The packed implementation uses Kosaraju's algorithm below an optional size limit. In the transpose pass an outgoing edge $v^*\to u$ gives the incoming edge $u^*\to v$. Only internal edges of components with strictly more edges than vertices are retained. No second adjacency array is needed.

## 3. Which paths to suppress

In the surviving graph call a vertex with indegree at least two a merge and one with outdegree at least two a split. A vertex of both types is retained. Also consider every path starting at a merge that is not a split and ending at a split that is not a merge, with all internal vertices of both degrees one. Retain one endpoint of this path. The reversed path must use the reverse of this choice. For a path that equals its own reverse retain both endpoints. The implementation makes this choice by comparing the vertex index of the split with the index of the reverse of the merge. The actual ordering of indices is immaterial.

Starting from a retained vertex, follow all directed paths until the next retained vertex, concatenating their output labels. Make a separate edge for each such path. This is well-defined even if the graph has transient connections between components.

* A directed cycle without any retained vertex cannot contain both a merge and a split. Otherwise some consecutive merge and split in their cyclic order give one of the paths just described.
* A cycle without a split has outdegree one everywhere. An infinite trajectory entering it is eventually periodic. A cycle without a merge has indegree one everywhere, so it cannot be entered from outside.
* Consequently no path between consecutive retained vertices repeats an internal vertex. When the traversal encounters a repeated forced vertex, that continuation can be discarded. A nonperiodic infinite digit trajectory must visit retained vertices infinitely often, since in a finite graph it would otherwise eventually be confined to one of the simple cycles just described.

Every compressed path has a reverse with the reversed label. The line at the starting vertex is $H(w)$ times the line at the ending vertex modulo 2 for the concatenated label $w$. This follows by composing the one-step identities. For the next lift this is exactly the transport rule in [WINDOWS.md §4](WINDOWS.md#4-compressing-forced-paths). If the new residual does not kill the initial line, the word identity forces it not to kill any intermediate line either.

There is a useful bound on the number of edges created. Suppose the live graph has $n$ vertices and $m$ edges, and $r$ vertices are retained. Partition the other vertices into $L$, those from which a split can be reached through unretained vertices, including a possible path of length zero, and $R$, the rest. Each vertex of $L$ has indegree one. Indeed an unretained merge preceding a split would force a retained endpoint in between, using the first subsequent split and the last merge before it. Each vertex of $R$ has outdegree one. There are no edges $R\to L$. The $|L|$ edges entering $L$ and the $|R|$ edges leaving $R$ are therefore disjoint. A path between consecutive retained vertices uses exactly one of the remaining edges, with a uniquely forced backward prefix in $L$ and forward suffix in $R$. Thus the compressed graph has at most

$$m-|L|-|R|=m-n+r$$

edges. Both programs check this bound.

For an irrational trajectory all lifted rows emit infinitely many digits. A periodic path in a compressed graph would give eventually periodic digits in its highest row and hence a quadratic input. The preceding pruning and contraction therefore preserve a tail of every actual nonquadratic trajectory. An empty graph gives an upper bound. For sharpness one still needs a lower witness, since pair deletion can retain connections between different SCCs.

## 4. Packed representation

The packed implementation labels partners by consecutive indices $2i,2i+1$. It orders the four possible residual slots so that matching slots in opposite orientations are dual. A vertex with only three legal choices has an unused fourth slot. The partner of product index $x$ is obtained by toggling the bit of value 4.

For each old vertex pair the auxiliary table uses 12 bytes. Eight one-byte outdegree counters use a separate overflow table from degree 254 on. A 32-bit word contains four selection bits and the number of retained pairs before this pair, so the identifier of a retained vertex can be recovered by counting the lower selection bits.

For word labels the five-state relation records which starting and ending states are connected by the whole word. Every internal move from $D$ or $A$ is settled by the next digit, including choices determined by the domain of $F$ or $S$. Only the last move can have two outcomes, and these have different endpoints. Hence a specified pair of states determines at most one output for that input word. The code enumerates the finite set of relations by starting with the identity and closing under single-digit extension. It also tracks the ending image line by $H(a)^{-1}$ over $\mathbb F_2$. It checks that every attainable relation on the legal slots has a 7-bit identifier. The actual words are still stored and emitted during contraction.

Each vertex uses one 32-bit row offset, with the two high bits of a pair's offsets storing the first image line. Each directed edge takes 64 bits including 29 bits of target index, 7 bits of relation identifier and 28 bits for the label. Short labels use a prefix code with lengths $1,3,4,5,6$ for digits $1,2,3$–$4,5$–$8,9$–$16$, respectively. A terminal marker gives 26 bits of inline payload. Long labels use an offset to a length followed by two digits per byte, storing each digit minus one. Offsets are relative to the start of a block of 32,768 edges. All index, code and length limits are checked. A failure is inconclusive.

The optional disk handoff writes a new layer sequentially in bounded chunks. The old layer is released before the new one is read. Even and odd levels use separate files. An incomplete marker and per-file length and checksum tests detect interrupted writes and accidental changes. These are local restart files, not mathematical certificates.

Compiling with `-DCOMPACT_MAPPED` uses [read-only file mappings](search/compact/mapped.hpp) for the two largest checkpoint arrays. The input checksums are still verified. This reduces private memory charged to the process. Efficient access still requires physical memory for these arrays. The soft memory estimate counts the mapped arrays at full size.

## 5. Runs and checks

The plain implementation matched the earlier doubling calculation through cap 14. The packed implementation matched through cap 15. At cap 1 the graph test stops at level 1, whereas eventual constancy already settles the problem at level 0.

| Cap | Method | Peak vertices | Peak edges | First empty level |
|---:|---|---:|---:|---:|
| 13 | [Five-state SCC, length limit 5](results/branch.csv) | 1,785,998 | 3,349,960 | 41 |
| 13 | [Plain reversal](results/compact/mirror12-13.csv) | 545,692 | 2,260,944 | 41 |
| 13 | [Packed reversal](results/compact/packed12-13.csv) | 545,640 | 2,260,696 | 41 |
| 14 | [Plain reversal](results/compact/mirror14.csv) | 3,816,452 | 16,337,038 | 41 |
| 14 | [Packed reversal with SCC filtering](results/compact/packed14.csv) | 3,816,546 | 16,336,958 | 41 |
| 15 | [Five-state SCC, length limit 5](results/branch15.csv) | 103,457,089 | 181,635,489 | 43 |
| 15 | [Packed reversal](results/compact/packed15.csv) | 25,943,258 | 114,142,864 | 43 |
| 16 | [Packed reversal](results/compact/packed16.csv) with [mapped restart](results/compact/resume16-34.csv) | 284,889,894 | 1,258,209,006 | 43 |

The two reversal variants can place the retained cut at different endpoints of a forced path because they index vertices differently. Their edge labels and even the sizes of subsequent layers can therefore differ. The upper-bound argument applies to either choice.

The [plain audit](results/compact/mirror1-11.csv) and [packed audit with SCC filtering](results/compact/packed1-11.csv) cover caps 1 through 11. A separate [prefix audit at cap 16](results/compact/audit16-prefix.csv) covers the first 17 levels and reaches outdegree 317, exercising the overflow table. The prefix alone gives no upper bound.

At cap 15 the packed search took about 397 seconds on this machine, using a disk handoff above 95 million previous edges. The largest saved layer occupied 1,235,876,930 bytes at level 31. A [replay from level 32](results/compact/scc15.csv) with SCC filtering on layers of at most 500,000 edges and vertices gave the same late branching-component counts as the earlier five-state implementation.

| Level | 35 | 36 | 37 | 38 | 39 | 40 | 41 | 42 | 43 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Branching SCCs | 5 | 39 | 10 | 7 | 9 | 5 | 1 | 1 | 0 |

The [level-42 graph](results/compact/scc15.42.graph) had two vertices and ten edges. Weighted shortest returns from that graph recovered a [pair of lengths 374 and 376](results/compact/verified15.json). The Python checker verified every matrix link and produced a fresh base-32 encoding of the finite ladder. Lean 4.37.1 accepted both the differing orders and the 42 links by kernel evaluation. These checks agree with [the existing lower witness](WINDOWS.md#the-longer-example-at-cap-15).

### Unrestricted cap 16

The ordinary search at cap 16 retained five branching strongly connected components at level 42 and none at 43. The [level-42 witness](results/compact/verified16.json) has two noncommuting words of lengths 76 and 86, with all 42 transitions checked by the [integer verifier](search/compact/recover.py). Thus this finite window has the same sharp cutoff as cap 15. Neither calculation uses the three-direction assumption below.

The [first log](results/compact/packed16.csv) ends at level 33. Level 34 completed and was saved just before the next memory estimate exceeded the original limit of 15,360 MiB. The [checkpoint record](results/compact/checkpoint16-34.info) gives the four array lengths and checksums. Its 284,889,895 row offsets give 284,889,894 vertices, and there are 1,258,209,006 edges. The four arrays occupy 14,015,374,130 bytes. The [restarted run](results/compact/resume16-34.csv) verified this checkpoint and used mapped input with a limit of 17,000 MiB. Level 35 had the largest array footprint of 14,405,109,794 bytes. Total running time was about 83 minutes on this machine.

| Level | Vertices | Edges | Branching SCCs |
|---:|---:|---:|---:|
| 34 | 284,889,894 | 1,258,209,006 | untested |
| 35 | 279,821,600 | 1,169,326,322 | untested |
| 36 | 230,177,940 | 918,072,880 | untested |
| 37 | 140,243,788 | 538,183,280 | untested |
| 38 | 45,214,832 | 167,910,802 | untested |
| 39 | 1,098,720 | 3,915,258 | untested |
| [40](results/compact/full16.40.graph) | 94 | 232 | 17 |
| [41](results/compact/full16.41.graph) | 22 | 68 | 6 |
| [42](results/compact/full16.42.graph) | 8 | 28 | 5 |
| 43 | 0 | 0 | 0 |

An [independent final check](search/compact/check_finish.py) starts at the supplied level-40 graph. For each edge word $w$ and pair of legal endpoint residuals $S,T$, it keeps an edge whenever $S H(w) T^{-1}$ factors as a product of capped digit matrices, including the identity. Every valid lift satisfies this necessary condition. To strip the first digit from a nonempty product with rows $(a,b),(c,d)$, take the smaller of $a/c$ and $b/d$, ignoring a zero denominator, then take its integer part. For a nonempty suffix the rows $(c,d),(e,f)$ satisfy $e\le c,f\le d$, with at least one strict by the nonzero determinant and $c,d>0$. The two ratios are the first digit plus $e/c,f/d$. The empty suffix gives $c=1,d=0$ and $a$ is already the digit. This recovers the exact first digit even at an integer endpoint. The checker then uses direct transpose adjacency, ordinary SCCs and no path suppression. Its [log](results/compact/finish16.csv) gives branching counts $17,6,5,0$. Six simple cycles at the last level are discarded. This check is conditional on the saved level-40 graph. The full upper calculation remains outside Lean.

### Reproduction

Use C++17 and Python 3.10 or later. The following commands use Unix executable names. On Windows the runs used MSVC with `/O2 /EHsc /std:c++17` and corresponding .exe names.

~~~sh
mkdir -p .work/compact
c++ -std=c++17 -O3 search/compact/mirror.cpp -o .work/compact/mirror
c++ -std=c++17 -O3 search/compact/packed.cpp -o .work/compact/packed
.work/compact/mirror 1 11 5000000 150 --audit
.work/compact/packed 1 11 1000000 150 --audit --scc 200000
.work/compact/packed 15 15 155000000 150 --loops .work/compact/loops \
  --spill .work/compact/p15 95000000 --log .work/compact/packed15.csv
.work/compact/packed 15 15 155000000 150 --resume 32 \
  --spill .work/compact/p15 95000000 --scc 500000 \
  --dump .work/compact/scc 5000 --log .work/compact/restart15.csv
python3 -B search/compact/recover.py .work/compact/scc15.42.graph \
  --file .work/compact/final15.json --lean .work/compact/Packed15.lean
python3 -B search/loops.py --file .work/compact/final15.json
lake env lean -j1 .work/compact/Packed15.lean
~~~

The two cap-16 commands below reproduce the restart. The first intentionally exits after writing level 34 when its next estimate exceeds the memory limit. The mapped run uses the same checkpoint prefix. For a fresh uninterrupted run on a machine with sufficient memory, use the mapped program and the larger limit from the start without `--resume`.

~~~sh
c++ -std=c++17 -O3 -DCOMPACT_MAPPED search/compact/packed.cpp -o .work/compact/mapped
.work/compact/packed 16 16 1800000000 150 --memory 15360 \
  --spill .work/compact/p16 150000000 --scc 500000 --loops .work/compact/loops \
  --dump .work/compact/full 5000 --log .work/compact/packed16.csv
.work/compact/mapped 16 16 1800000000 150 --resume 34 --memory 17000 \
  --spill .work/compact/p16 150000000 --scc 500000 --loops .work/compact/loops \
  --dump .work/compact/full 5000 --log .work/compact/resume16-34.csv
python3 -B search/compact/check_finish.py .work/compact/full16.40.graph --through 43
python3 -B search/compact/recover.py .work/compact/full16.42.graph \
  --file .work/compact/verified16.json --lean .work/compact/Packed16.lean
lake env lean -j1 .work/compact/Packed16.lean
~~~

The positional arguments are the lowest cap, highest cap, edge budget of the preceding graph and last permitted level. The two optional flag arguments for `--spill` are the output prefix and threshold in preceding edges. Use `--resume` with the same prefix, cap and type of initial graph. The optional `--memory` limit is in MiB. It checks the array sizes plus an allowance for queues and other overhead. It is a soft estimate, so an operating-system allocation failure remains possible. Start the disk handoff early enough to retain a restart point.

With `--audit` the packed search reconstructs the graph, checks endpoint transport and exact reversed edge multisets with multiplicity, and verifies the active product degrees. Use this on small cases. With `--dump PREFIX N` the packed search writes a text graph for each nonempty layer from level 2 onward with at most $N$ edges before the next lift. The witness script accepts such a graph or the final closed-walk file from `--loops`. It also accepts the existing [JSON certificates](results/loops.json). The digit 16 is written as g in text and takes five bits per digit in the generated Lean file.

### A separate initial constraint

The optional `--center` mode starts from a different graph. It tests the additional condition

$$2a_i+[a_{i-1}=1]+[a_{i+1}=1]\le C.$$

The state at a cut records two bits indicating whether the digit on each side equals 1. For each $a\ge1$ and bits $\ell,r$, add the edge $(\ell,[a=1])\to([a=1],r)$ labelled $a$ precisely when $2a+\ell+r\le C$. Reversal exchanges the two bits. This restriction requires its own hypothesis. It is absent from every ordinary window calculation above.

## 6. Additional assumptions for the global search

The following experiments use the three transverse rows from [DIRECTION-SEARCH §§1–5](DIRECTION-SEARCH.md). The hypothesis is an aperiodic, uniformly recurrent two-sided central word with three such rows, allowed at every depth. The central digits are at most $A=\lfloor C/2\rfloor$. At a cut define

$$\theta=a+\delta,\qquad \eta=-\rho,\qquad
  x=1/\theta,\qquad y=\rho,\qquad
  I=(1/(A+1),(A+1)/(A+2)).$$

Both $x,y$ lie in $I$. Advancing by $a$ sends $x$ to $\delta$ and $y$ to $1/(a+y)$. Write $Q=2^h$. A row is represented by its **kernel column line** modulo $Q$. It changes by $H(a)^{-1}$. For any primitive column $v$ take the largest $q\mid Q$ for which its reduction lies on one of the three lines. Exactly one of the three is eligible at depth one. The [floor tests in §11](DIRECTION-SEARCH.md#11-a-smaller-column-search-and-a-sharper-comparison) include

$$ qa+\lfloor q\rho\rfloor+\lfloor q\delta\rfloor\le C \qquad(v=e_1),$$

and, for $v=(s,t)^T$ with $s,t>0$, $u=at-s>0$, $\gcd(s,t)=1$ and $sc\equiv-1\bmod t$,

$$
\left\lfloor\frac qt\left(\frac1{s+t\rho}+c\right)\right\rfloor
+\left\lfloor\frac qt\left(\frac1{u+t\delta}-c\right)\right\rfloor\le C.
$$

The second test can fail only if $su(C+1)<aq$. Since $su\ge at-1$, there are only finitely many choices. Under reversal the new triple at the *opposite* end of a digit is obtained by $J(v_1,v_2)=(-v_2,v_1)$. In particular $JH(a)^{-1}(s,t)^T=(u,t)^T$. Exchanging $s$ and $u$ and replacing $c$ by $-c$ preserves the sum. Also $JH(a)^{-1}e_1$ spans the line of $e_1$. This proves symmetry of the tests. The triple at the reversed cut is $JT$ if it was $T$, since $H(a)^{-1}JH(a)^{-1}=-J$. For $h\ge2$ no transverse triple is fixed by $J$, as the line $(1,z)$ with $z$ odd would have $z^2=-1\bmod4$.

### Short forbidden blocks

The [local program](search/compact/local.cpp) uses only the $e_1$ inequality. On a finite block it computes lower bounds on both tails by extending the interval $I$ through the known digits by $f_a(z)=1/(a+z)$. An unavoidable failure at depth $j$ removes all lines modulo $Q$ lifting the specified line modulo $2^j$. The prefix product before the digit transports this excluded line back to the start of the block. If every lift of one of the three parity classes is excluded, the block is forbidden.

For $C=16$, $h=3$ the counts of minimal exclusions in this test at lengths 1 through 5 are $0,2,41,169,1098$. Through length 3 they are the adjacent pairs $18,81$, the triples $\ell\,2\,r$ with $\ell,r\ge4$, and the triples $\ell\,6\,r$ with $\ell,r\ge5$, in the latter two cases excluding triples already containing a forbidden pair. At radius one the program checks a disjoint rectangle presentation by enumerating every adjacent pair and triple. For cap 16 the nine rectangles are the squares on $\{1,2,3\}$, $\{4\}$ and $\{5,6,7,8\}$, together with

$$
\{1,2,3\}\times\{4,5,6,7\},\quad
\{2,3\}\times\{8\},\quad
\{4\}\times\{5,6,7,8\}
$$

and their transposes. A vertex covers the indicated pairs straddling a cut. The adjacent vertices must agree on the shared digit. The code checks that once that digit and both rectangles are known, all triples represented by that edge receive one common decision.

For radius $r$ the `balanced` mode initially uses the $r$ nearest digits on each side. It records all centered minimal exclusions at the cut and at a new digit, then merges side memories with identical decisions against every other side. The classes are refined until prepending any one digit and truncating determines the next class. This gives a reversible presentation of the finite set of restrictions. The `dfa` mode compares a minimized forbidden-pattern automaton together with a separate reversed copy.

### Carrying the triple

The [neighbor program](search/compact/directions.cpp) instead keeps all three lines through depth $h$ and transports them at every step. At a digit $\ell,a,r$ it uses lower bounds for the two sums above. For the first the left tail satisfies $\rho>1/(\ell+1)$. For the second, $\rho<(A+1)/(\ell(A+1)+1)$. Use $r$ in place of $\ell$ on the right. For each triple of lines partition the possible adjacent digit pairs into rectangles, then take transposes for the reversed triple. The program checks that the rectangles cover each allowed pair exactly once and that each possible edge and digit determine an unambiguous decision on the neighboring digits.

The [Farey program](search/compact/farey.cpp) implements the two sums exactly through depth $h$. Divide $I$ at all reduced fractions of denominator at most $Q$. The proof in DIRECTION-SEARCH §11 shows that each floor is constant in the interior of each interval. Each $f_a$ sends an open interval into one such interval, since the inverse image of any interior division point under $f_a$ has smaller denominator. The program verifies containment using rational endpoints. For a fixed left interval, line triple and digit, the admissible right intervals form one consecutive range. The axis test imposes an upper bound on the right tail and all crossings impose lower bounds. Binary search locates the two ends. The audit compares with direct enumeration on partitions of at most 80 intervals.

At triple $T$, group left intervals by their ranges for every digit. Refine until each allowed digit determines the new left class at $H(a)^{-1}T$. Use the left classes at $JT$ for the right coordinate. An edge for $a$ uses a left class $L$ before the digit and a right class $R$ after it. Its endpoints have classes $(L,f_a(R))$ and $(f_a(L),R)$. The ranges and their reversals make every test independent of the representatives. Every accepted two-sided word gives such a path. Conversely the left coordinate of a path lies in the indicated class, since repeated digit prepending eventually maps all of $I$ into a single Farey interval about its irrational past. The same holds for the future in reverse. This construction is intended for small $h$, as the number of triples alone grows as $(Q/2)^3$.

### Continuing one direction

The two programs carrying a triple select one of the three lines by the kernel of the first residual modulo 2. If $v$ is a primitive representative of that line and $P_j=M_j\cdots M_1$, the next residual has to kill $P_jv/2^j$ modulo 2. This quotient is integral by construction. Applying $\operatorname{adj}P_j$ gives $\pm v$, so it is primitive at 2 and outside the image of $P_j$ modulo 2 for $j\ge1$. The product stays primitive modulo 2. Its determinant is $\pm2^j$, hence its kernel modulo $2^j$ is the specified line. The columns of $\operatorname{adj}P_j$ give a basis of the corresponding lattice by inclusion and equal index.

In the reduced chart the transformations of $x$ under $D,A,F,S,W$ are respectively

$$
x/2,\qquad x/(2+x),\qquad 2x,\qquad 2x-1,\qquad (1-x)/(1+x).
$$

The transformation of $y$ is that for the dual state. With kernel $e_1$, choose $D$ for $y<1/2$ and $A$ for $y>1/2$. With kernel $e_2$, choose $F$ for $x<1/2$ and $S$ for $x>1/2$. The remaining kernel gives $W$. This keeps both coordinates in $(0,1)$. The residual identities in §1 give the digit changes between the resulting reduced cuts. The determinant calculation above makes the reduced endpoints precisely those of a basis at that depth. The assumed bound therefore puts both coordinates in $(1/(C+1),(C+1)/(C+2))$ at every step. The optional `--range` check propagates rational interval enclosures of these coordinates, clipping to that interval and discarding empty boxes. The Farey program always applies this check. No compression is used during the first $h$ steps. Afterward use the ordinary product and path suppression of §§1–3.

### Small comparisons

These [audit runs](results/compact/center-small.csv) give peak edge counts across all stored layers and first empty levels. They use pair deletion with path suppression. In the last six rows the two shorter arms have length $h$ and the last column for each cap reports the length of the continuing arm. All results in this section concern the additional global hypothesis.

| Initial restriction | Cap 11 peak | Stop | Cap 12 peak | Stop |
|---|---:|---:|---:|---:|
| Central digit and neighbors | 20,996 | 24 | 95,312 | 29 |
| Minimal blocks through length 3, $h=2$ | 19,962 | 24 | 83,702 | 29 |
| Minimal blocks through length 5, $h=3$ | 22,926 | 23 | 87,426 | 29 |
| Neighbor bounds, $h=2$ | 17,508 | 21 | 75,924 | 27 |
| Neighbor bounds, $h=3$ | 12,042 | 19 | 62,954 | 22 |
| Neighbor bounds, $h=4$ | 9,348 | 17 | 45,626 | 20 |
| Exact intervals, $h=2$ | 16,354 | 21 | 66,898 | 27 |
| Exact intervals, $h=3$ | 10,586 | 19 | 44,948 | 22 |
| Exact intervals, $h=4$ | 8,154 | 17 | 33,842 | 20 |

The log also includes the neighbor bounds at $h=5,6$ and the exact intervals at $h=5$. Those reached emptiness earlier with larger peak graphs. For instance the cap-12 exact $h=5$ run reached level 19 and used at most 51,548 edges.

~~~sh
c++ -std=c++17 -O3 search/compact/local.cpp -o .work/compact/local
c++ -std=c++17 -O3 search/compact/directions.cpp -o .work/compact/directions
c++ -std=c++17 -O3 search/compact/farey.cpp -o .work/compact/farey
.work/compact/local 12 1 2 40 200000 rect --audit
.work/compact/local 12 2 3 40 200000 balanced --audit
.work/compact/directions 12 4 40 300000 --range --audit
.work/compact/farey 12 4 40 300000 --audit
~~~

## 7. Three arms of equal depth

The [equal-arm program](search/compact/equi.cpp) implements the test of [DIRECTION-SEARCH §§11, 16–17](DIRECTION-SEARCH.md) with the same hypotheses as §6 here. It advances all three directions together. The unrestricted finite-window bound in §5 does not use this hypothesis. The algorithm uses rational thresholds as in [the Python solver](search/direction_search/thresholds.py) and a permutation of the eight possible lifts as in [the Rust solver](search/direction_search/triple.rs).

### Paired triples and two invariant classes

At modulus $Q=2^h$ represent a triple of kernel lines by

$$
v_0=(1,x)^T,\qquad v_1=(1,y)^T,\qquad v_2=(z,1)^T,
\qquad x,z\text{ even},\quad y\text{ odd}.
$$

Each digit acts by $H(a)^{-1}$ followed by normalization and reordering. Put $d=y^{-1}-a$, $e=z-a$, $f=x/(1-ax)$. The new triple is $(d,e,f)$ for $a$ odd and $(e,d,f)$ for $a$ even. All inversions here are of odd residues. Reversing a cut gives

$$ T^*=(-z,-y^{-1},-x)\pmod Q.$$

Store the two partners at consecutive indices. At $Q\ge4$ they are distinct. The outgoing edges of the partner give the incoming edges at the original vertex. Both the preliminary deletion pass and the transpose pass of Kosaraju use this identity.

For $h\ge3$ put

$$
\Delta=\det(v_0,v_1)\det(v_1,v_2)\det(v_2,v_0)
       =(y-x)(1-yz)(xz-1)\pmod8.
$$

This is odd. Changing representatives multiplies it by an odd square. Reordering changes it by at most a sign. A common change by $H(a)^{-1}$ or $J$ multiplies it by the cube of a determinant equal to $\pm1$. Thus $\Delta$ modulo sign is invariant under both digit transport and reversal, and under further lifts. The runs with `--part 0` and `--part 1` keep respectively $\Delta=\pm1$ and $\Delta=\pm3$ at depth three. Every path lies entirely in one class. The first two levels are common to both runs. In the logs `part=2` means both classes were processed together.

### What a lift stores

Retain triples, digit edges and outer bounds on past coordinates. A triple and digit determine the destination uniquely. For each pair retain one triple explicitly. For either orientation a digit edge has a 28-bit target index and a 4-bit digit. Start at $Q=4$ with all eight triples and test both levels one and two.

On doubling $Q$, the eight lifts are indexed by the three added high bits in the even orientation. At the opposite orientation the bits are exchanged in positions 0 and 2, then translated by a fixed bit vector. Indeed adding $Q$ to an odd argument changes its inverse by $Q$ modulo $2Q$. The digit formula also acts by a permutation of the three bit positions and a translation. Thus a two-byte record per old edge suffices for the mask of acceptable initial choices and the map to final choices. Each of the six individual line lifts controls four choices, so a line test can clear four bits at once. The audit compares all eight choices with direct arithmetic.

At every level reconsider the tests in §6 at all depths so far. For modulus $q$ the crossing columns are restricted to

$$
su(C+1)<aq,\qquad H_*(C+1)<2q,\qquad
2H_*^2(C+1)<q(C+2),\qquad H_*=\max(t,\min(s,u)).
$$

These are the necessary conditions for a first failure from DIRECTION-SEARCH §11. The last one uses the level-one consequence $\theta+\rho<(C+2)/2$ at every cut. At the first level the axis test itself supplies this bound. Index the tests by the digit and the lifted line containing their column. A test failing everywhere on $I\times I$ forbids that line and digit. A test passing everywhere can be omitted. The others are stored as two signed integer floor expressions. The maximum of a monotone floor at an excluded rational endpoint is obtained by subtracting one from the numerator before integer floor division.

Before expanding lifted edges, delete any choice for which a floor-sum minimum on the inherited intervals exceeds the cap. Recursively remove dead ends in the implicit eightfold graph as in §2. Only the remaining choices are assigned new indices.

### Local intervals and the exact graph

Bound the past at each vertex $v$ by $L_v^0=I$. On the surviving graph repeat

$$
L_v^{j+1}=\operatorname{hull}\bigcup_{u\xrightarrow{a}v} f_a(L_u^j).
$$

The intervals are nested because $f_a(I)\subseteq I$. They contain every possible past. For any number of iterations the final intervals satisfy $f_a(L_u)\subseteq L_v$ on every edge. The right interval at $v$ is $L_{v^*}$. Four iterations are used by default after the initial level.

Consider an edge $u\xrightarrow{a}v$ and a test $F(\rho)+G(\delta)\le b$ with $\rho\in L_u$ and $\delta\in L_{v^*}$. Write $[F_0,F_1]$ and $[G_0,G_1]$ for the integer ranges. A left discontinuity between $j-1$ and $j$ can affect the test only if

$$
\max(F_0+1,b+1-G_1)\le j\le\min(F_1,b+1-G_0).
$$

Insert each such threshold at $u$. The reverse edge supplies the right thresholds at $v$ as left thresholds at $v^*$. Propagate each left threshold $r$ at $v$ back along an incoming digit $a$ if $1/r-a$ lies inside $L_u$. Only $a=\lfloor1/r\rfloor$ is possible. There is at most one predecessor with this digit, by invertibility of the row transport. Propagation terminates since the denominator decreases.

The left subintervals and their partners give vertices $(v,L,R)$. For each original edge choose a left subinterval at its start and a right subinterval at its end. Use the mediants as samples. Propagation ensures the images under $f_a$ each lie in a single subinterval, which the code checks by the two endpoints. Use the same edge rule as for the Farey program. All decisions are constant on the chosen open rectangle, since crossing an omitted jump cannot change a test for any value of the opposite coordinate. Conversely a bi-infinite path has its actual tails in the prescribed intervals by continued-fraction contraction and irrationality.

### Projection and pruning

At the end of a level keep only digit edges internal to the requested SCCs, projecting each retained endpoint to its underlying triple. The next level rebuilds the real tests from scratch. This projection may permit additional combinations of digits, but every required trajectory projects into the retained graph. A recurrent joint word and triple can be chosen by minimality of a joint subsystem. At any finite depth its aperiodic trajectory lies in a branching SCC. In `--cycles` mode all cyclic SCCs are kept, which also covers periodic witnesses at a finite depth. A cycle in the exact graph gives a genuine periodic trajectory. A periodic trajectory gives a cycle because the finite row transport is invertible and the tails are prescribed.

One may use the weaker pair deletion of §2 instead of SCCs on large layers with `--peel N`. The columns for cycle and branching counts are then $-1$ above $N$ refined vertices. A later exact SCC test still applies to all surviving trajectories. Zero edges after either type of pruning, or zero branching SCCs after a full SCC pass, suffices for the corresponding exclusion.

For each projected vertex the program rounds the hull of the retained past intervals outward to multiples of $2^{-16}$. These bounds are only used for the initial rejection of lifts. The `--tight j` option intersects each rounded hull with the rounded hull of the images from the preceding vertices, repeated $j$ times. If the intersection is empty the old bound is kept. No required past is lost. The new exact interval construction starts again from $I$.

### Checks and reproduction

The [comparison script](search/compact/check_equi.py) tests equality of the actual projected row and digit sets with the Python threshold solver, as well as cyclic and branching component counts. The [small log](results/compact/check-equi.csv) covers 58 levels from caps 4 through 11 in the two retention modes, with 40,788 projected row and digit pairs. The [cap-15 run](results/compact/equi15.csv) reached its first graph without a branching SCC at depth 13. It used at most 14,554,872 refined vertices and 16,439,726 refined edges. The graph tests in this section are computational, outside Lean.

The same comparison also checks that the disjoint union of the two determinant classes with `--tight 2` reproduces all projected labels from depth three onward. The separate [rounding test](search/compact/equi_rounding_test.cpp) checks outward enclosures, the two-step contraction on a small graph and signed floor endpoints against direct numerators. Its [cap-16 log](results/compact/equi16-rounding.log) records 413,619 outward interval checks and 13,445,944 floor endpoint checks, including negative numerators and equality at open upper endpoints. Compile the test file alone with C++17. It includes the search source with the entry point disabled. The Windows run used MSVC with `/O2 /EHsc /std:c++17`.

~~~sh
c++ -std=c++17 -O3 search/compact/equi.cpp -o .work/compact/equi
c++ -std=c++17 -O3 search/compact/equi_rounding_test.cpp -o .work/compact/equi_rounding_test
.work/compact/equi_rounding_test
python3 -B search/compact/check_equi.py .work/compact/equi
.work/compact/equi 15 14 25000000
~~~

The three arguments give the cap, maximum depth and budget on graph counts, including the upper estimate for the edges of the interval graph. Use `--cycles` to keep simple cycles. The default is branching SCCs only. The optional `--memory` bound is an estimate in MiB. On Windows `--reserve` checks the estimated footprint against the available commit before major allocations, also in MiB. These estimates cover the principal arrays and do not guarantee a bound on allocator overhead. A resource stop is inconclusive. With `--save PREFIX K` every nonempty projected layer from depth $K$ onward is saved to a separate local file. Use `--resume H` with the same prefix, cap, part and retention mode to reload depth $H$. The file carries a checksum, and the program validates its counts and indices. These checkpoints use native binary layout.

### Equal-arm cap 16

At cap 16 the first equal depth without a branching component is **13**, and the first depth without any cycle is **16**. The two residue classes were processed separately. At the largest layers the programs retained all vertices surviving pair deletion. A final [SCC replay](results/compact/equi16-1-scc.csv) from depth 12 checks the component counts at depths 13 through 16 in the larger class.

| Class | Peak refined vertices | Peak refined edges | Cycles at 13 | Cycles at 14 | Cycles at 15 | Cycles at 16 |
|---|---:|---:|---:|---:|---:|---:|
| [$\Delta=\pm1$](results/compact/equi16-0.csv) | 104,702,746 | 115,074,352 | 2 | 0 | 0 | 0 |
| [$\Delta=\pm3$](results/compact/equi16-1.csv) | 121,325,560 | 135,071,348 | 22 | 2 | 2 | 0 |

The [explicit lower witnesses](results/compact/star16.json) use one or two words starting from a specified triple of kernel coordinates. The [integer checker](search/compact/check_star.py) is independent of the search graphs. It verifies closure of the triple on each word and both floor tests at every digit. For the second test the checker directly enumerates primitive columns with the weaker bound $M\le C+2$ of DIRECTION-SEARCH §11. For the surrounding tails it takes $m$ digits on each side with $F_{m+1}>2^h$. Their cylinders contain no interior discontinuity of the relevant floors. Substituting the rational sample obtained by appending $1/2$ is therefore exact.

At depth 12 the two pairs have lengths $(165,181)$ and $(149,168)$. The checker considers every possible past and future of the required length formed by concatenating the two words. All joins pass. In each pair $U,V$ the words $UV$ and $VU$ are different and have equal length. Arbitrary concatenations of these two blocks give uncountably many distinct aligned digit sequences. A finite graph with all cyclic components simple can have only eventually periodic one-sided paths, so a branching component is necessary. If uniform recurrence is desired, one may use the two equal-length blocks to encode a uniformly recurrent aperiodic binary word. These lower witnesses also work at every smaller depth by reduction.

The remaining entries give all the terminal cycles from the two runs. For each cycle the checker tests all eight lifts by following the word for at most eight repetitions, since its action on lifts of the initial triple is a permutation. The [check log](results/compact/star16.log) gives the first failing digit offsets, starting at zero. `None` denotes a returning lift passing all tests. Exactly two initial choices survive at depth 13 into depth 14, two from 14 into 15, and none from 15 into 16. The existence of the depth-15 cycles and the empty depth-16 graph establish the cycle cutoff.

~~~sh
.work/compact/equi 16 18 420000000 --cycles --part 0 --tight 2 --peel 3000000 \
  --memory 6500 --save .work/compact/equi16-0 9 --log .work/compact/equi16-0.csv
.work/compact/equi 16 18 420000000 --cycles --part 1 --tight 2 --peel 3000000 \
  --memory 7200 --save .work/compact/equi16-1 9 --log .work/compact/equi16-1.csv
.work/compact/equi 16 18 420000000 --cycles --part 1 --tight 2 \
  --memory 6200 --save .work/compact/equi16-1 18 --resume 12
python3 -B search/compact/check_star.py results/compact/star16.json
~~~

The original Windows commands also included `--reserve 8000`. The [candidate extractor](search/compact/star_loops.py) can recover the two pairs from the projected checkpoints by intersecting forward and backward breadth-first trees rooted at vertex 0. For example, the command below recovers the first pair. Without `--root` the script reads a layer consisting entirely of disjoint cycles.

~~~sh
python3 -B search/compact/star_loops.py .work/compact/equi16-0.12.dat \
  --root 0 --limit 120000 --file .work/compact/branch16-0.json
~~~

## 8. An interval enclosure on large equal-arm layers

The [implicit program](search/compact/thin.cpp) is an additional upper-bound method. It starts with the exact interval algorithm through a chosen depth. At a large subsequent layer it omits the subdivision at floor discontinuities. This can retain extra paths. In particular a nonempty intermediate graph alone certifies no lower witness.

At each cut keep a single open interval enclosing its past and use the partner's interval for the future. Lift and delete dead ends as in §7. A new vertex inherits its parent's interval. A propagation step recomputes an enclosure of each past using incoming edges.

Consider an incoming edge $u\xrightarrow{a}v$ with intervals $L_u$ and $L_{v^*}$ and a test $F(\rho)+G(\delta)\le b$. Put $b'=b-\min_{L_{v^*}}G$. Every possible past at $u$ must satisfy $F(\rho)\le b'$. If the minimum of $F$ exceeds $b'$, this edge contributes nothing. If its maximum exceeds $b'$ and its minimum does not, clip the interval at the jump between $b'$ and $b'+1$. For the axis floor retain the part below the jump, and for a sign crossing retain the part above. Equality with the rational jump is impossible for an actual irrational tail. Intersect these necessary conditions for every test on that edge. They can use different choices of the other coordinate.

Transport each resulting interval by $f_a$ and take the hull of the union over incoming edges. Round outward to multiples of $2^{-16}$, intersect with the previous enclosure, and keep the previous one if the intersection is empty. Applying a tighter bound immediately within the same sweep is sound by induction on the individual updates. After a sweep, freeze the intervals. Delete each edge for which the minimum sum of some test now exceeds the cap. Reversal exchanges the two summands, so both orientations of an edge are deleted together. Pair deletion removes the remaining dead ends.

Every step preserves each actual trajectory. The implicit program resumes exact interval subdivision and SCC testing on sufficiently small layers. All floor tests at all depths up to the current one are reconsidered there, which also excludes any false cycle that earlier interval enclosures admitted.

For $C\le17$ there are at most eight central digits. A projected vertex has at most one outgoing edge per digit. Its eight lifted outdegrees therefore fit in eight four-bit counters. The projected graph can be accessed from a read-only checkpoint. Each large lift is then represented by one gate per old edge, eight counters per old vertex, rank data for each pair, and one rounded interval per remaining lifted vertex. At the output pass the program can write row offsets, edges, kernel coordinates and intervals sequentially. This avoids allocating the full next graph alongside the previous one.

Use `--map` for file-backed arrays, or `--map-bounds` to include the previous past bounds in the mapping. The latter mode requires that no in-memory tightening of the old arrays was requested. With `--stream` take one lift from `--resume` to `--levels`. The large output layer is written before any optional post-lift tightening. The `--pre-tight` flag can apply the omitted tightening on restart. Omitting it remains sound. Large streamed targets have 29 low bits and, when needed, two further bits per edge in a separate array. A small regression with the low part reduced to 14 bits forced these extra bits on a cap-13 graph with 63,652 vertices. Its mapped replay gave byte-identical subsequent checkpoints to the ordinary graph. The two output methods with the same tightening options also produced identical checkpoints on the smaller layers.

~~~sh
c++ -std=c++17 -O3 search/compact/thin.cpp -o .work/compact/thin
c++ -std=c++17 -O3 search/compact/check_thin.cpp -o .work/compact/check_thin
.work/compact/check_thin
.work/compact/thin 13 2 --exact 4 --small 2000 --audit
~~~

The first two arguments give the cap and determinant class. Use class 2 for both. The program keeps cycles, including simple ones. In a layer without SCC classification the component columns are $-1$. `--small` controls when exact subdivision resumes on the reduced graph and `--passes` is the number of enclosure and deletion passes per lift.

The [containment test](search/compact/check_thin.cpp) switches to interval enclosures at depth three. It compares every exact projected edge, including its two triples and its digit, with the enclosing graph. The [audit](results/compact/check-thin.csv) matched all 766,735 required edges over 143 levels at caps 4 through 13, counting each class separately and both together. The graphs can differ substantially. At cap 13 with both classes and depth 9, the exact projection had 60,814 edges and the enclosure had 240,830.

### Deletion using eight-bit masks

With `--masks` a single byte per old pair records which lifts remain. For an old edge $e:v\to w$ let $A_e$ be its allowed initial lift bits and $P_e$ its permutation of the eight choices. Write $X_i$ for the current set of lifts at pair $i$ and $[v]$ for the pair of $v$. The outgoing support at $v$ is

$$S_v=\bigcup_{e:v\to w} A_e\cap P_e^{-1}(X_{[w]}).$$

Each pair must have $X_{[v]}\subseteq S_v\cap S_{v^*}$. Start from all choices in the first deletion pass and from the previously surviving choices in later passes. Visit the pairs in order, removing every unsupported bit. When pair $i$ loses a set $D$ of bits, the two outgoing rows give the reverse edges of all potentially lost continuations. For an edge $e:v\to w$ from this pair, recheck support at $w^*$ only for the bits in $X_{[w]}\cap P_e(D\cap A_e)$. When $w^*$ has just one outgoing edge all these bits can be removed directly. Defer an unvisited pair until its turn.

Every deletion is forced relative to the current masks. After draining the work stack for each pair, all visited pairs are supported relative to all current masks. Indeed a loss of support from an earlier deletion either triggered a recheck or occurred before that pair's first visit. At termination the result is the greatest supported subset, identical to deleting dead ends one at a time with the counters. This removes four bytes per old vertex at the cost of rescanning some outgoing rows. All 143 test levels compare the two implementations for the raw counts, projected rows, edges, triples and interval endpoints. A streamed test from the cap-17 first class at depth 9 produced byte-identical depth-10 files with 12,459,318 vertices and 23,268,926 edges. The estimates were 108,869,034 bytes with counters and 100,391,378 bytes with masks. The runs took about 7.7 and 8.4 seconds respectively.

### Precomputing the floor comparisons

The optional [threshold table](search/compact/cuts.hpp) selected by `--cuts` uses the same enclosure method. For a test $F+G\le b$ use the integer ranges $[l_0,l_1]$ and $[r_0,r_1]$ on $(0,1)$. Failure is equivalent to membership in one of the rectangles

$$
 F\ge j,\quad G\ge b+1-j,\qquad
 \max(l_0,b+1-r_1)\le j\le\min(l_1,b+1-r_0).
$$

The retained predicates satisfy $l_0+r_0\le b$. Indeed the earlier table already removed edges failing on all of $I\times I$. To see the equivalence, if failure occurs take $j=\max(l_0,b+1-G)$.

The lower endpoint of a range gives an unconditional inequality. For any other threshold, solve for its rational jump as in §7. For increasing floors a whole open interval lies in the forbidden half-line with jump $s$ exactly when its lower endpoint is at least $s$. For decreasing floors use the upper endpoint and the comparison $\le s$. Thus bounds rounded to multiples of $2^{-16}$ require only integer comparisons with precomputed ceilings of $2^{16}s$ or $2^{16}(1-s)$. If the right comparison is unavoidable, trim the left interval at the exact rational jump. This implements the same clipping as the direct test.

The [direct numerator test](search/compact/check_cuts.cpp) evaluates narrow and wide dyadic intervals on both sides of every precomputed comparison. Its [log](results/compact/check-cuts.csv) covers 72,909,162 cases at cap 17 and depths 2 through 18. It checks both the viability decisions and the exact clipped intervals. The graph comparison with `--cuts` repeated the 143 tests above, and the cap-17 depth-10 test produced the same byte sequence with both optimizations.

~~~sh
c++ -std=c++17 -O3 search/compact/check_cuts.cpp -o .work/compact/check_cuts
.work/compact/check_cuts 18
.work/compact/check_thin --cuts
~~~

## 9. Cap 17 with the three-direction assumption

The [first class through depth 11](results/compact/equi17-0.csv) uses the exact subdivision in §7. The [following layers](results/compact/thin17-0.csv) use the interval enclosures in §8. The logs combine runs restarted from individual checkpoints, so elapsed times reset on restart. A negative component count means the graph was too large for that classification.

For the first class the depth-14 lift retained 911,220,712 vertices and 979,743,166 edges in the initial pass. Two sweeps reduced them to 101,161,692 vertices and 103,617,420 edges. The [terminal program](search/compact/finish_equi.cpp) applies full rational subdivision and ordinary SCC classification to that checkpoint at the same depth. It recomputes the local bounds from the retained digit graph and rechecks all tested depths. This is valid on any enclosing checkpoint. A recurrent trajectory retained in projection is still a path in that graph, its actual coordinates are inside the recomputed bounds, and its exact interval path stays in a cyclic component.

The [depth-14 rational subdivision](results/compact/term17-0.csv) in class $\Delta=\pm1$ has 102,675,366 vertices and 102,666,712 edges. It gives 25 cyclic components, of which one is branching. Projecting these components gives 2,151,470 vertices and 2,157,046 edges. The [next lift](results/compact/final17-0.csv) has no surviving vertices. A [replay with both optimizations and the audit](results/compact/audit17-0.csv) agrees.

For $\Delta=\pm3$ the [first eleven depths](results/compact/equi17-1.csv) left 60,966,654 projected vertices. The [next three lifts](results/compact/thin17-1.csv) used the packed masks and rational jump comparisons in §8. The largest graph before the sweeps had 1,024,074,274 vertices at depth 14. Its 152,844,970 surviving vertices gave [155,544,530 vertices after subdivision](results/compact/term17-1.csv). Of 41 cyclic components, one was branching. The [depth-15 replay](results/compact/audit17-1.csv) agrees with [the final continuation](results/compact/final17-1.csv) on ten cycles totaling 304 vertices, with no branching. Eight cycles survive depth 16 and none reach 17.

Thus both classes disappear at or before depth 17, **even with periodic trajectories allowed**. [The deduction for irrational slopes](DIRECTION-SEARCH.md#32-excluding-cap-17-at-every-exponent) gives digit limsup at least 18 for infinitely many doublings. The result concerns the full orbit. Its proof changes the central word and the number 17 here measures the common length of three arms.

### Recovering lower witnesses

The [path search](search/compact/star_paths.cpp) grows a forward and a backward breadth-first tree, carrying interval bounds for the past and future along each path. When visiting a digit it removes that digit from the known future interval and clips both coordinates as in §8. It keeps at most one path to each vertex in each direction. This heuristic can miss returns. For $\Delta=\pm1$ it found words of lengths 160 and 165 at depth 13 and words of lengths 3,910 and 4,447 at depth 14.

The [shorter search](search/compact/short_star.cpp) compresses the chains of vertices of indegree and outdegree one and uses the number of original digits as edge lengths. From every split, Dijkstra's algorithm on the transpose gives the minimum cost of returning after each choice of first edge. This covers all noncommuting pairs for the purpose of a lower bound on total length in the projected graph. If two returns have the same initial digit, they start with the same edge since each digit determines its destination. Rotating both returns by this edge preserves their lengths and the common base vertex condition. Eventually their initial digits differ, since distinct infinite periodic repetitions of two noncommuting words disagree at some position.

The first class at depth 14 compressed to 11,110 vertices and 16,686 edges. The minimum total length in the projection was 2,992. The pair of lengths 2,022 and 970 realizes this bound and passes the [graph-free integer verification](search/compact/check_star.py). The [certificates](results/compact/star17.json) and [log](results/compact/star17.log) include the join tests. This establishes the sharp cutoff of 15 for the first class.

The second class has a simple certificate at depth 16. Starting with kernel coordinates $(55172,6165,33596)$ repeat the word $211432111123211$ twice. The thirty steps close and meet all the floor tests. Of the eight possible lifts to depth 17, four fail immediately and four after five steps. The same [log](results/compact/star17.log) records these offsets. Across the two classes the first impossible depths are exactly 15 for non-eventually-periodic right tails and 17 for arbitrary trajectories.

### Checking the last lift separately

The [standalone checker](search/compact/last_lift.cpp) reads the projected depth-14 graph and ignores the recorded real bounds. It reconstructs the second orientation and creates all eight lifts of each vertex explicitly. For the edge $v\xrightarrow{a}w$, let $\ell$ be the least digit entering $v$ and $r$ the least digit leaving $w$. Put $b=\lfloor C/2\rfloor+1$, $d=\ell b+1$ and $e=rb+1$. Then $\rho<b/d$ and $\delta<b/e$. For a primitive crossing $(s,t)$ on one of the three lifted lines, with $u=at-s>0$, the sum before taking floors exceeds

$$
\frac qt\left(\frac{1}{s+tb/d}+\frac{1}{u+tb/e}\right)
=\frac{q(ade+b(d+e))}{(sd+tb)(ue+tb)}.
$$

When the right side is at least $C+2$, the two floors sum to more than $C$. This gives a single integer comparison. The checker uses only the new modulus $q=2^{15}$, tests $1\le t\le200$, and also forbids the axis when $qa>C$. Any subset of these valid prohibitions suffices if the resulting graph is acyclic. Ordinary deletion of sources [removed all 17,211,760 vertices](results/compact/last17-0.csv) in the first class, with 15,734,340 edges before deletion. This provides a separate last-step check conditional on the depth-14 projection.

The [portable first-class projection](results/compact/terminal17-0.xz) is 735,808 bytes. It contains an XZ-compressed text graph in breadth-first order. After the header, each new traversal starts with `@` followed by its three initial coordinates. For each visited vertex, letters a through h represent nonfinal outgoing digits 1 through 8, and a digit 1 through 8 ends its list. One can recover every destination by the action of $H(a)^{-1}$ on the source triple. The [reader](search/compact/terminal.py) invokes the standalone checker, which verifies the coordinate classes, digit uniqueness, edge transports and vertex and edge counts before taking the last lift. An optional `--native` argument checks that a regenerated full checkpoint gives identical decompressed text and identical results. As controls, the same test at cap 16 in class $\Delta=\pm3$ left 64 vertices at depth 14 and none at depth 16.

For the [second-class projection at depth 16](results/compact/terminal17-1.xz) the same checker at $q=2^{17}$ [retained 1,792 edges](results/compact/last17-1.csv) and then removed all 1,920 vertices. The compressed text has 172 bytes. This check starts from the supplied 240 vertices, so it does not certify completeness of the earlier large stages.

### Reproduction

To check the recorded lower certificates and the last lift only, use these commands from the project root.

~~~sh
mkdir -p .work/compact
c++ -std=c++17 -O3 search/compact/last_lift.cpp -o .work/compact/last_lift
python3 -B search/compact/check_star.py results/compact/star17.json
python3 -B search/compact/terminal.py .work/compact/last_lift results/compact/terminal17-0.xz
python3 -B search/compact/terminal.py .work/compact/last_lift results/compact/terminal17-1.xz
~~~

The full reproduction also uses the programs from §§7–8.

~~~sh
c++ -std=c++17 -O3 search/compact/star_paths.cpp -o .work/compact/star_paths
c++ -std=c++17 -O3 search/compact/finish_equi.cpp -o .work/compact/finish_equi
c++ -std=c++17 -O3 search/compact/short_star.cpp -o .work/compact/short_star
c++ -std=c++17 -O3 search/compact/last_lift.cpp -o .work/compact/last_lift
.work/compact/equi 17 11 400000000 --cycles --part 0 --tight 2 --peel 3000000 \
  --memory 7000 --save .work/compact/equi17-0 9
.work/compact/thin 17 0 --exact 11 --levels 12 --passes 2 --memory 8500 \
  --resume 11 --save .work/compact/equi17-0 12
.work/compact/thin 17 0 --exact 11 --levels 13 --passes 2 --memory 10400 \
  --map --stream --resume 12 --save .work/compact/equi17-0 13
.work/compact/thin 17 0 --exact 11 --levels 14 --passes 2 --memory 10700 \
  --map-bounds --masks --stream --resume 13 --save .work/compact/equi17-0 14
.work/compact/finish_equi 17 0 14 .work/compact/equi17-0 .work/compact/terms17-0 \
  --memory 10000
.work/compact/equi 17 18 420000000 --cycles --part 0 --tight 2 --memory 5000 \
  --save .work/compact/terms17-0 15 --resume 14
.work/compact/thin 17 0 --exact 11 --levels 15 --map-bounds --masks --cuts \
  --audit --memory 900 --resume 14 --save .work/compact/terms17-0 16
python3 -B search/compact/terminal.py .work/compact/last_lift results/compact/terminal17-0.xz \
  --native .work/compact/terms17-0.14.dat
.work/compact/star_paths 17 0 13 150000 .work/compact/equi17-0 \
  .work/compact/branch17-0-13.json 0
.work/compact/star_paths 17 0 14 100000 .work/compact/terms17-0 \
  .work/compact/branch17-0-14.json 0
.work/compact/short_star 17 0 14 .work/compact/terms17-0 .work/compact/short17-0-14.json
.work/compact/equi 17 11 420000000 --cycles --part 1 --tight 2 --peel 3000000 \
  --memory 7300 --save .work/compact/equi17-1 9
.work/compact/thin 17 1 --exact 11 --levels 12 --passes 2 --memory 9000 \
  --map-bounds --masks --cuts --resume 11 --save .work/compact/equi17-1 12
.work/compact/thin 17 1 --exact 11 --levels 13 --passes 2 --memory 9800 \
  --map-bounds --masks --cuts --stream --resume 12 --save .work/compact/equi17-1 13
.work/compact/thin 17 1 --exact 11 --levels 14 --passes 2 --memory 11400 \
  --map-bounds --masks --cuts --stream --resume 13 --save .work/compact/equi17-1 14
.work/compact/finish_equi 17 1 14 .work/compact/equi17-1 .work/compact/terms17-1 \
  --memory 13000
.work/compact/equi 17 18 420000000 --cycles --part 1 --tight 2 --memory 8400 \
  --save .work/compact/terms17-1 15 --resume 14
.work/compact/thin 17 1 --exact 11 --levels 15 --map-bounds --masks --cuts \
  --audit --memory 2500 --resume 14 --save .work/compact/terms17-1 18
python3 -B search/compact/terminal.py .work/compact/last_lift results/compact/terminal17-1.xz \
  --native .work/compact/terms17-1.16.dat
python3 -B search/compact/check_star.py results/compact/star17.json
~~~

Each nonterminal depth limit produces exit code 2. To verify that a checkpoint was written, check the final row for the requested level. An exhausted resource budget is also inconclusive and does not produce a row at the interrupted level. The original first-class calculation stopped at depth 10 and resumed for depth 11. The combined command above gives the same graph. The Windows runs also used a free commit reserve of roughly 8 GiB.

# What follows the longest run of low tails?

For a nonquadratic irrational $x$ write $B_j=\limsup_i a_i(2^jx)$ for the limsup of the regular continued-fraction digits. A low run at cap $C$ means consecutive $B_j\le C$. The [window calculation](WINDOWS.md) gives a maximum of 41 such positions at caps 12–14 and 43 at caps 15–16.

**Computer-assisted result.** These are the individual minima of $B_{n+L-1+k}$ among nonquadratic irrationals with a low run at $n,\ldots,n+L-1$. Thus $k=1$ is the very next exponent. The table applies to every $n\ge0$.

| Offset $k$ | $C=12,13,14$, $L=41$ | $C=15$, $L=43$ | $C=16$, $L=43$ |
|---:|---:|---:|---:|
| 1 | 23 | 32 | 19 |
| 2 | 46 | 64 | 35 |
| 3 | 30 | 111 | 64 |
| 4 | 23 | 94 | 36 |
| 5 | 46 | 132 | 64 |
| 6 | 86 | 225 | 61 |
| 7 | 91 | 204 | 61 |
| 8 | 60 | 139 | 66 |
| 9 | 68 | 147 | 82 |
| 10 | 95 | 141 | 93 |
| 11 | 86 | 136 | 88 |
| 12 | 79 | 177 | 99 |
| 13 | 82 | 164 | 110 |
| 14 | 86 | 208 | 115 |
| 15 | 87 | 213 | 113 |
| 16 | 85 | 208 | 111 |

The inequalities within each column hold **simultaneously**. Each entry is attained by a separate construction, with no assertion that one number attains all the minima. For cap 12 alone we also have 89 and 88 at offsets 17 and 18. The same statements apply on the left when the specified positions exist. This follows by replacing $x$ by $1/(2^m x)$ where $m$ is the last exponent of the run, and using invariance of continued-fraction tails under reciprocation.

For instance, 43 low tails at cap 15 force at least 16 successive hits on the right. The sixth among those has digits at least **225** infinitely often. The run hypothesis is essential here.

## The threshold search

Start with the [terminal graph at cap 14](results/bursts/start14.40.graph), [cap 15](results/compact/scc15.42.graph) or [cap 16](results/compact/full16.42.graph). The graph level is $L-1$ since the starting value is level zero. Use the [five-state transducer](COMPACT.md#1-reversal) to continue one exponent at a time, with the same image and kernel test as in the initial construction. Impose **no digit bound** on intermediate levels. At every lift delete edges between SCCs and all components lacking an internal branch, using [the finite graph argument](WINDOWS.md#2-pruning-strongly-connected-components). These operations preserve a suffix of every required trajectory.

At offset $k$ put a weight on each edge equal to the largest digit in its output block, zero for an empty block. For a proposed final cap $H$ delete all edges of weight above $H$. If $B_{n+L-1+k}\le H$, only finitely many such edges are used. A nonquadratic input must retain a branching SCC, counting **internal edges with multiplicities**. Thus the least $H$ allowing a branching SCC is a lower bound for $B_{n+L-1+k}$. The [C++ implementation](search/bursts.cpp) uses binary search, checking both $H$ and $H-1$ at the end. It always continues from the unrestricted graph.

The [cap-12 log](results/bursts/T12.csv), [cap-14 log](results/bursts/T14.csv), [cap-15](results/bursts/T15.csv) and [cap-16](results/bursts/T16.csv) logs record both unrestricted and threshold sizes. The independent [Python implementation](search/bursts.py) uses a different SCC algorithm. The first twelve offsets for all four logs agree in the full and threshold graph sizes and in the absence of a branching component one below the threshold. These checks and the infinite deductions here are outside Lean.

## Matching constructions

The [cap-12 certificates](results/bursts/witness12.json), [cap-14 certificates](results/bursts/witness14.json), [cap-15 certificates](results/bursts/witness15.json) and [cap-16 certificates](results/bursts/witness16.json) are checked by [burst_check.py](search/burst_check.py). Each gives two noncommuting positive digit words at the last position of the run. The strings named `low` and `far` describe two lists of determinant-$\pm2$ matrices starting at this common pair. In one direction there are $L-1$ steps at cap $C$. In the other direction there are $k$ steps with only the last output capped at the claimed minimum.

At each step the verifier checks the closed-word conjugations
$$
 M P(U)=P(U')M,\qquad M P(V)=P(V')M.
$$
The first chain is traversed backwards, using twice each inverse in reverse order. It is followed by the second chain in its original order. The verifier checks that every prefix product of the resulting chain is primitive modulo 2 and has determinant of the required absolute value. The [entrance-prefix construction](WINDOWS.md#3-why-the-uncompressed-doubling-graph-is-exact-at-finite-depth) applies equally to these integral inverse steps. It gives a slope realizing all the prescribed bounds for any infinite concatenation of the two initial blocks. Distinct concatenations of the two equal-length blocks $UV$ and $VU$ give uncountably many choices, so one can discard all quadratics. For an arbitrary starting exponent divide by $2^n$.

Agreement of caps 12 and 14 through offset 16 proves the same minima at cap 13 by inclusion of the allowed families.

## Reproduction

The small graphs and witnesses are provided. The second command additionally replays the first twelve upper-bound levels in Python.

~~~sh
python3 -B search/burst_check.py
python3 -B search/burst_check.py --python 12
~~~

To repeat the threshold search and regenerate the witnesses in a scratch directory use

~~~sh
mkdir -p .work/bursts
c++ -std=c++17 -O3 search/bursts.cpp -o .work/bursts/run
cp results/bursts/start*.graph .work/bursts/
.work/bursts/run .work/bursts/start12.40.graph 18 1400 .work/bursts/T12- > .work/bursts/T12.csv
.work/bursts/run .work/bursts/start14.40.graph 16 1400 .work/bursts/T14- > .work/bursts/T14.csv
.work/bursts/run results/compact/scc15.42.graph 16 1400 .work/bursts/T15- > .work/bursts/T15.csv
.work/bursts/run results/compact/full16.42.graph 16 1700 .work/bursts/T16- > .work/bursts/T16.csv
python3 -B search/burst_check.py --folder .work/bursts --collect .work/bursts
~~~

To regenerate the starting graphs use the [cap-15 and cap-16 instructions](COMPACT.md#5-runs-and-checks) and the following command for caps 12–14.

~~~sh
c++ -std=c++17 -O3 search/compact/packed.cpp -o .work/bursts/packed
.work/bursts/packed 12 14 65000000 150 --scc 180000 --dump .work/bursts/start 160000
~~~

The continuation uses variable-length unsigned output digits and fails if its live-label budget is exhausted. A failed run supplies no result for the absent offsets.

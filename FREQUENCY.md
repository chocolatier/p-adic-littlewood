# How frequently must the tails have a large digit?

Write $B(x)$ for the limsup of the regular continued-fraction digits of an irrational number. Call $j$ a hit at cap $C$ if $B(2^jx)>C$. This requires infinitely many large digits **at that one exponent**. We count hits in intervals of exponents. The statements here concern nonquadratic irrationals unless indicated otherwise.

**Computer-assisted result.** In every interval of 43 successive exponents at least two have $B(2^jx)\ge15$. The length 43 is optimal for this conclusion. Here are the shortest uniform lengths for two hits, together with the [one-hit lengths](WINDOWS.md). The last two columns describe how to defeat a window one shorter than the two-hit length.

| $C$ | One hit | Two hits | Low positions to the left | Low positions to the right |
|---:|---:|---:|---:|---:|
| 1 | 1 | 2 | 0 | 0 |
| 2 | 2 | 3 | 1 | 0 |
| 3 | 4 | 6 | 2 | 2 |
| 4 | 6 | 7 | 5 | 0 |
| 5 | 6 | 8 | 3 | 3 |
| 6 | 9 | 12 | 7 | 3 |
| 7 | 16 | 17 | 13 | 2 |
| 8 | 22 | 23 | 21 | 0 |
| 9 | 30 | 31 | 26 | 3 |
| 10 | 31 | 32 | 26 | 4 |
| 11 | 32 | 35 | 29 | 4 |
| 12–14 | **42** | **43** | 41 | 0 |

For cap 1 a continued fraction with an eventual tail of 1s would be quadratic. The other rows use the doubling transducer with SCC pruning or [two successive contractions](WINDOWS.md#5-compressing-twice-without-a-length-cutoff). These calculations are separate from the Lean proofs of individual circuit identities.

## Proof of the upper bounds

An interval with at most one hit consists of $L$ positions at cap $C$, one unrestricted position, and $R$ further positions at cap $C$. If it has no hits, choose any one position as the unrestricted one. Shifting the starting exponent just replaces $x$ by a nonzero rational multiple. We can suppose $L\ge R$. Indeed, on a window $0,\ldots,n$ replace $x$ by $1/(2^n x)$. The new value at position $j$ is the reciprocal of the old value at $n-j$. A reciprocal preserves continued-fraction tails up to a finite prefix by Serret's theorem, and both transformations preserve nonquadratic irrationality.

Let $s$ be the chosen starting value of $L$ in a calculation. All patterns with $L<s$ have $L+R\le2(s-1)$. The [one-hit calculation](WINDOWS.md) also bounds $L$ from above. For each remaining $L$, form the graph for $L$ consecutive low positions, temporarily lift it once with output cap $2C+2$, then resume lifting at cap $C$ until the graph empties or $R=L$.

The temporarily raised cap is rigorous. Each entry in the [six-state table](TAIL-BOUND.md#1-a-one-step-transducer) emits only digits $\le2a+2$ when reading $a$. A row with a tail at cap $C$ therefore has a double with a tail at cap $2C+2$. The next lift reads that larger alphabet, while rejecting outputs exceeding $C$. The [SCC proof](WINDOWS.md#2-pruning-strongly-connected-components) works with any prescribed cap at each of finitely many levels. A nonquadratic example forces a nonempty graph at every step, including the unrestricted position.

Write $b$ for the maximum surviving $L+R$, taking into account $2(s-1)$ and the longest single run of low positions. Every window of $b+2$ positions has at least two hits. The [Rust log](results/profiles.csv) uses $R=-1$ for the initial $L$ low positions alone and $R=0$ after the unrestricted position. The [C++ log](results/profile-audit.csv) has the same convention. The two implementations use different states, edge labels and graph compression, so vertex and edge counts need not agree. The [auditor](search/profile_check.py) checks the coverage of all possible positions independently for both logs and verifies the lower examples. Reproducing the graph construction requires rerunning the searches.

The shortest windows agree at every cap through 14. Of 2,027 common emptiness tests, 2,026 agree. At $(C,L,R)=(14,38,3)$ the five-state C++ calculation already rules out branching, while the folded Rust calculation retains two vertices and two edges. Rust rules this split out at the next lift $(38,4)$, the only extra row. The contracted graph need not have minimum indegree and outdegree one. Without that hypothesis, equality of the global counts alone cannot justify discarding the graph. Treating it as potentially surviving gives the same upper bound, since $(41,0)$ also survives.

## Proof of sharpness

For each row in the table there is a nonquadratic $x$ with $L$ low positions, one unrestricted position, and $R$ low positions. If $R=0$ simply append a free position to the longest low run in the [one-hit example](WINDOWS.md#1-an-explicit-obstruction-through-exponent-40). For $R>0$ the [certificates](results/profile-witnesses.json) give two noncommuting digit words and successive integral matrix conjugations. The verifier allows the larger digit cap only at the designated index `free`. The same unimodular entrance-prefix and arbitrary-concatenation proof as for one hit gives uncountably many nonquadratic slopes. Thus a window of $L+1+R=b+1$ fails. In particular, a one-hit bound of 42 by itself would only guarantee two hits in 84 positions. The asymmetry of the extremal patterns permits a much shorter window.

## Density consequence

If the table gives length $T$ for two hits then every interval of $m$ exponents contains at least $2\lfloor m/T\rfloor$ hits, by partition into disjoint blocks. The lower Banach density of the hitting exponents is therefore at least $2/T$. This density inequality holds also for quadratic irrationals. The [decay theorem for recurrent tails](https://arxiv.org/pdf/1405.5545#page=7) gives $c(2^j x)\to0$ in their case, so all sufficiently large exponents are hits. Sharpness of the finite-window lengths alone does not establish optimality of the density estimates.

## Requiring a hit in the retained component

Requiring an actual hit in the middle gives the stronger density bounds below. The [exact minima after a maximal run](BURSTS.md) give additional conditional statements.

| Cap $C$ | First left gap tested | Maximum sum bound $b$ for two positive gaps | Lows before a hit forcing two more | Lower Banach density |
|---:|---:|---:|---:|---:|
| [12](results/bursts/M12.csv) | 15 | 32 | [31](results/bursts/start12.30.graph) | $1/17$ |
| [13](results/bursts/M13.csv) | 15 | 40 | [39](results/bursts/start13.38.graph) | $1/21$ |
| [14](results/bursts/M14.csv) | 19 | 40 | [39](results/bursts/start14.38.graph) | $1/21$ |

For a pattern of $L$ lows, a required hit, and $R$ lows, mark each edge at the hit level whose output contains a digit greater than $C$. Carry its mark through every subsequent lift and take the logical OR when concatenating words. If a compressed word is split on a new forced path, placing the mark only on the first fragment suffices, since repeated use of a later fragment forces repeated use of that first one. A true hit gives infinitely many marked edges. After moving to the final SCC there must still be an internal mark. Discard branching components without one. This rule is in [branch.cpp](search/branch.cpp) with `-DMARK_HITS`.

Let $g_i$ count the low positions between successive hits. We may use bi-infinite indices since multiplying by $2^j$ is defined also for negative $j$ and preserves nonquadratic irrationality. At each of these three caps, $0\le g_i\le41$. For neighboring positive gaps the marked log gives
$$
 g_i+g_{i+1}\le b .
$$
Orient the longer gap first by reciprocal reversal. The omitted pairs have sum at most twice the starting length minus two. For each tested longer gap the first empty graph excludes every larger second gap as well.

After the stated number of lows followed by a hit, the next two positions must both be hits. Starting from the linked low-run graph, [marked_check.py](search/marked_check.py) uses one bit for each required hit and rules out both a hit followed by a low and two hits followed by a low. A longer run contains the required suffix. Reciprocal reversal gives the corresponding statement on the left.

In the sum of pair weights $g_i+g_{i+1}$, any excess over $b$ comes from a single gap larger than $b$ flanked by zeros. The two adjoining pairs contribute at most $2(41-b)$ in excess. The next pair of gaps after this large gap is $(0,0)$, saving $b\ge2(41-b)$. These saving pairs are distinct for different large gaps. At the ends of a finite interval there is only a bounded error. Hence any $k$ consecutive gaps have total at most $bk/2+O(1)$. The hit spacings are $g_i+1$, giving lower Banach density at least $2/(b+2)$. Quadratic irrationals again have density one.

For the marked calculation use the starting graphs generated in [BURSTS](BURSTS.md#reproduction) and these additional commands.

~~~sh
c++ -O3 -std=c++17 -DMARK_HITS search/branch.cpp -o .work/marked
.work/marked 12 15 56000000 > .work/bursts/M12.csv
.work/marked 13 15 56000000 > .work/bursts/M13.csv
.work/marked 14 19 56000000 > .work/bursts/M14.csv
python3 -B search/marked_check.py --root .work/bursts 12 13 14
~~~

## Reproduction

~~~sh
mkdir -p .work
python3 -B search/profile_check.py
rustc --edition=2021 -O -C overflow-checks=yes search/cascade.rs -o .work/cascade
c++ -std=c++17 -O3 -DTWO_HITS search/branch.cpp -o .work/twice
for c in $(seq 2 13); do
    s=1
    if [ "$c" -ge 12 ]; then s=21; fi
    .work/cascade --gaps "$c" "$s" 310000000 .work/proof > ".work/gap$c.csv" || exit 1
    .work/twice "$c" "$s" 55000000 > ".work/double$c.csv" || exit 1
done
.work/cascade --fold-gaps 14 21 175000000 > .work/gap14.csv
.work/twice 14 21 55000000 > .work/double14.csv
mkdir -p .work/independent
python3 -B search/profile_check.py --collect 14 --collect-audit 14 --results .work/independent
~~~

The Rust implementation [profiles.rs](search/profiles.rs) uses the six-state table. The C++ implementation [branch.cpp](search/branch.cpp) emits the extra 1 immediately on entering $V$, uses five states, and stores up to four five-bit digits on a compressed edge for this search. Resource limits abort the run without giving a bound. The first Python command only needs the compact logs and certificates.

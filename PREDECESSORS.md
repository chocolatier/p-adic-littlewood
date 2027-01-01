# Using past iterates of a minimizing orbit

The [basic interval cover](RESULTS.md#proof-of-the-certificate-rule) uses the forward orbit of $y=\liminf_{k\to\infty}\|p^k x\|$. One signed residue gives constraints from **every earlier iterate up to a chosen depth**, simultaneously for all rational approximations. The [general lemma](PadicLittlewood/Previous.lean) and the [binary checker theorem](PadicLittlewood/ForkProof.lean) have been verified in Lean. Computing a complete cover at any proposed new threshold is a separate task.

## 1. One common residue

Let $p$ be prime and $y>0$. For every positive integer $h$ there is a unit $r\bmod p^h$ such that for all $0\le j\le h$, $d\ge1$ and integers $c$ with $c\equiv dr\bmod p^j$,
$$
 L_p(x)\le\frac d{p^j}|dy-c|. \tag{1}
$$
The Lean theorem `predecessor_signed` allows arbitrary integer $c$. At $d=1$ it also gives the stronger orbit constraint $p^j y\le|y-c|$ for the same residue. The nonnegative specialization `predecessor_residue` suffices for the four-class verifier.

Take a subsequence $k_i\to\infty$ with $k_i\ge h$, $z_i=\|p^{k_i}x\|\to y$. Choose a sign $\sigma_i\in\{\pm1\}$ such that
$$
 z_i=\sigma_i p^{k_i}x+r_i,\qquad r_i\in\mathbb Z.
$$
For example use the negative of the rounded integer if the rounding error is nonnegative. If $p\mid r_i$, then $p\|p^{k_i-1}x\|\le z_i$. This is impossible infinitely often since $py>y$. Pass to a further subsequence on which $r_i\bmod p^h$ is one fixed unit $r$.

The congruence makes $(dr_i-c)/p^j$ integral. Thus
$$
 \|d p^{k_i-j}x\|\le p^{-j}|dz_i-c|.
$$
Use the cofinal denominators $d p^{k_i-j}$, whose weights $q|q|_p=d|d|_p\le d$, then take the limit. This proves (1). The subsequence was chosen before $j,d,c$.

At $p=2,h=1$ this gives the [doubled radius](RESULTS.md#a-useful-refinement-for-2) at an odd numerator and denominator. For odd primes one must handle all possible units. One cannot choose the most favorable class separately for each approximation to $y$.

## 2. Four simultaneous checks at depth three

Suppose $L_2(x)\ge 1/E>0$. The [forward constraints](GRID.md#mathematical-certificate) force $y$ irrational and positive. Fix $h=3$. For $r\in\{1,3,5,7\}$ put
$$
 w_r(c,d)=\gcd(8,c-dr).
$$
At least one of the four residue classes satisfies $E d|dy-c|\ge w_r(c,d)$ for **every** $c,d$. With $d$ odd, $c$ odd, the classes $r\equiv cd,cd+4\bmod8$ have weights $8,4$ respectively. The other two have weight 2.

At a rational upper frontier $a/b$ we may propose a separate $d_r$ for each of the four possible classes. Choose $c_r$ by rounding $d_r a/b$ to a nearest integer. If
$$
 I_r=\left[\frac{E c_r d_r-w_r}{E d_r^2},\frac{E c_r d_r+w_r}{E d_r^2}\right]
$$
contains $a/b$ for every $r$, then **the intersection** is excluded. Indeed the actual class rules out the interior of its own interval and $y$ is irrational. Under $y<a/b$ this gives
$$
 y<\max_r\frac{\max(0,E c_r d_r-w_r)}{E d_r^2}.
$$
Taking the maximum left endpoint is essential. The rule remains true if the algorithm guesses poor denominators, provided all four intervals meet the same frontier.

For example take $E=27$ and $a/b=15/73$. Use $d_1,d_3,d_5,d_7=5,73,5,73$ and $c_1,c_3,c_5,c_7=1,15,1,15$. The weights are $4,4,8,8$. The new frontier is $29561/143883$, down from $29565/143883$. [Verify.lean](Verify.lean) checks this by kernel computation, including the byte decoder, and rejects a longer proposed jump, a zero class denominator, a truncated integer and the same proposal at $E=30$.

## 3. Search and proof

[pregrid.rs](search/pregrid.rs) looks for a joint improvement on the ordinary candidate. It considers odd continued-fraction denominators at exponent zero and retains the farthest interval per class. For each proposed improvement it checks the two dyadic endpoints against the same centers before emitting a record. The algorithm need not find all possible intervals. An inconclusive search cannot certify a missing range.

* The [ordinary encoding](GRID.md#search-checking-and-proof) is unchanged for exponent bytes below 255. Byte 255 introduces a single unsigned LEB128 integer. Its low six bits specify a width $b$ and its next four fields of $b$ bits hold $d_1,d_3,d_5,d_7$ in that order, low bits first.
* [Fork.lean](PadicLittlewood/Fork.lean) recomputes the frontier exactly using unbounded integers. `Fork.packed_sound` turns acceptance of a byte stream into existence of a checked list. [ForkProof.lean](PadicLittlewood/ForkProof.lean) establishes the real inequalities, the validity of a step and the conclusion `Fork.bound` for a complete family of verified intervals. [The axiom report](results/core-axioms.log) covers these theorems.
* [fork_grid.py](search/fork_grid.py) starts each batch at an exact dyadic endpoint, generates the proposed bytes, and proves the batch in Lean before writing its journal row. Each such proof trusts `native_decide`. The final union test uses `decide +kernel`. An endpoint audit without the batch proofs is insufficient.
* [check_fork.py](search/check_fork.py) provides a separate Python integer verifier. It computes the weights by gcd and checks the absolute residual at the rational frontier. It can replay a single row or every row, in which case it also requires the union to cover the entire half interval.

## 4. Reproducing the test

Use a fresh directory for the small example. In this test the complete $E=18$ cover took 347,876 steps including 10,277 simultaneous four-class steps. The whole cover passed both Lean and Python. Exact batching may depend on worker scheduling. The commands assume Rust, Python 3.10 or later, and the [pinned Lean project](README.md). Use `grid3.exe` on Windows.

~~~sh
mkdir -p .work/demo3
rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs -o .work/grid3
lake build PadicLittlewood.Fork:dynlib PadicLittlewood.ForkProof
lake env python3 -B search/fork_grid.py 18 .work/demo3/grid18.jsonl \
  --work .work/demo3/proofs --bits 6 --jobs 2 --batch 120000
lake env python3 -B search/fork_grid.py 18 .work/demo3/grid18.jsonl \
  --work .work/demo3/proofs --join
python3 -B search/check_fork.py .work/demo3/grid18.jsonl
~~~

The [complete $E=27$ proof](BOUND27.md) joins 3,901 four-class batches, including bridges, with 2,405 variable-depth batches. The [original search checkpoint](results/grid27.jsonl) has only one part of the computation. The [combined journal](results/grid27-all.jsonl) is the input for the final proof. After the [generator and Lean builds](BOUND27.md#reproduction), the following commands check the endpoints and then rebuild the theorem. A full replay can take hours.

~~~sh
python3 -B search/finish27.py --audit
lake env python3 -B search/finish27.py --jobs 4 --replay
~~~

For a new computation give the script a fresh journal and `--bits 10 --jobs 4 --batch 6000000`. Running the same search again on its own journal starts with the uncovered ranges. Never run two writers against the same journal.

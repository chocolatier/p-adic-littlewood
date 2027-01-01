# Substitution limits and the projective obstruction

**Two further one-row tests.** [NONSINGULAR](NONSINGULAR.md) treats a primitive substitution on any finite alphabet at 5 when its incidence matrix has nonzero determinant and is nilpotent modulo 6. This allows a determinant divisible by 5. [SPLIT-RUNS](SPLIT-RUNS.md) gives all-prime tests including $a\mapsto ab$, $b\mapsto b^{2k+1}a$ for every $k\ge1$. Both concern nonperiodic continued-fraction codings. They do not require three tracking directions.

These are research drafts. The result concerns **continued-fraction digits**. A morphism generating the ordinary base-5 expansion of a real number supplies no such continued-fraction hypothesis by itself. No claim of priority or full formal verification is intended.

For nonempty positive digit blocks use their ordinary continued-fraction matrices in reading order. Denote prefix products by $P_j$, including $P_0=I$. The principal question for a prescribed infinite digit word is whether
$$
 \inf_{j\ge0,\ z\in\mathbb Z^2\setminus\{0\}}\|z\|_\infty^2 |uP_j z|_p=0
\tag{1}
$$
for **every** primitive $p$-adic row $u$. A single word in a shift limit can arrive with an irrational row. This is stronger than treating a recurrent expansion as the actual continued fraction starting from a rational denominator row. For a uniformly recurrent word the conclusion propagates to its orbit closure. By [the projective comparison](../../PROJECTIVE.md), a bounded-digit irrational $x$ sharing arbitrarily long continued-fraction factors with such a word must have
$$
 d(K)=0,\qquad C_p(x)=\inf_{k\ge0}\liminf_{q\to\infty}q\|q p^kx\|=0 .
$$
In particular the ordinary homogeneous $p$-adic Littlewood liminf vanishes. Unbounded continued-fraction digits already give $C_p(x)=0$.

## Results

| Draft | Sufficient hypotheses and conclusions |
|---|---|
| [LIMITS](LIMITS.md) | All primes, every directive $a\mapsto(ab)^{r_n}, b\mapsto(ba)^{r_n}$ with arbitrary positive integers $r_n$, and every pair of noncommuting digit blocks. Includes a length-six example separated from block codings of Thue–Morse. |
| [RUNS](RUNS.md) | $a\mapsto a^{u_n}b^{v_n}, b\mapsto b^{v_n}a^{u_n}$ precludes three admissible lines at every prime, with arbitrary positive exponents. For constant unequal runs and $p\nmid u+v$ a [trace test](run_check.py) excludes even one line except on a [curve](RUN-CURVE.md). At most $O(N^{s-2}(1+\log N)^4)$ noncommuting codings with $s$ digits through $N$ can survive. |
| [JACOBIAN](JACOBIAN.md) | A derivative test and a second family built from elementary substitutions and powers. Includes $a\mapsto a^m b,b\mapsto a^r$ with every prime divisor of $r$ dividing $m$, provided the output is nonperiodic. |
| [CYCLIC](CYCLIC.md) | $a\mapsto W,b\mapsto\bar W$ when the complement is a cyclic rotation. In particular every length $2\bmod4$ at every prime, all lengths at 2, and every length divisible by 6 at 5. |
| [REVERSE](REVERSE.md) | The complement can instead be a rotation of the reversal. At 5 every $W=U\operatorname{rev}(\bar U)$ works for two distinct single digits and more generally for noncommuting palindromic coding blocks. |
| [TRACE](TRACE.md) | A common polynomial trace test goes beyond both symmetries. It handles $W=a(ab)^n baabbab$ at all primes and all noncommuting codings for every $n\ge1$ except $n=4$, which remains inconclusive. |
| [DENSITY](DENSITY.md) | For either complement family at every fixed prime, fixed substitution and fixed coding lengths, at most $O(N^{s-\kappa})$ potentially exceptional ordered tuples among $N^s$ choices of $s$ digits. Also a finite test at singular trace cycles. |
| [PALINDROMES](PALINDROMES.md) | Reversal up to simultaneous conjugacy excludes a nontrivial unipotent limit over the tracking line. At 5 this proves (1) for primitive binary substitutions in class P of incidence rank one with $6\mid\lambda$, $5\nmid\lambda$, and nonperiodic output. Includes applications to two return words. |
| [POWERS](POWERS.md) | At 5 any actual occurrence of $W$ repeated $5(5^k+\lceil\lfloor k/2\rfloor/2\rceil)$ times gives a finite homogeneous witness with value $\le2\cdot5^{-\lceil k/2\rceil}$. The all-prime proof uses small projective orders. Arbitrarily high powers even of changing words suffice for the ordinary liminf. A separate limiting version supplies the uniform power bound in [the complexity-gap argument](../../COMPLEXITY-GAP.md). |

## Proof dependencies and limitations

[ZOOM](ZOOM.md) proves a uniform bound on the number of residue classes in each small ball of possible rows. The [real-interval argument, §§1–4](../DUAL-ENTROPY.md) proves the required $p$-adic projection bound directly, with an [independent audit](DUAL-AUDIT.md). A second elementary route uses [ELEMENTARY-DIMENSION §§1–4](../../ELEMENTARY-DIMENSION.md) on balanced lattices. Its §5 covers a wider sector of tests. The published route uses [Badziahin–Bugeaud–Einsiedler–Kleinbock, Theorem 4.2](https://arxiv.org/pdf/1405.5545#page=9).

For the quadratic exception one may use the [elementary endpoint test](../../QUADRATIC-ROWS.md#the-endpoint-test) or [Bugeaud–de Mathan, Theorem 1.1](https://arxiv.org/pdf/2507.16503#page=3). [RETURNS](RETURNS.md) then forces the precision of stationary return matrices on a finite orbit of lines to grow superlinearly. The main mechanism is to concatenate independent legal prefixes at the first differing digits of that precision. A bounded rate of growth on arbitrarily long intervals contradicts the uniform residue bound. [Peronvuo's Thue–Morse preprint](https://hexagonmath.org/pdf/2612.10101v1) motivated the return and trace approach. Parallel arguments are in the top-level [return](../../RETURNS.md) and [local rescaling](../../TRACK3.md) notes.

No general theorem for all primitive substitutions follows. A singular trace cycle sometimes survives the finite tests, and in the one-row setting approach to identity may leave a semisimple direction whose eigenline the argument does not exclude. The [three tracking rows of the Lai–Sprang problem](../DIRECTIONS5.md) give additional leverage there. None of these hypotheses has been shown to hold for arbitrarily long factors of that particular continued fraction.

## Reproducible checks

Use standard Python with assertions enabled in this directory. The files [checks.txt](checks.txt), [cycles.txt](cycles.txt) and [reverse.txt](reverse.txt) record the arithmetic checks.

~~~text
python -B check.py
python -B cycles.py --halves 13
python -B cycles.py --halves 13 --reverse
python -B trace_check.py --family a baabbab
python -B coding_check.py aaabbbba --prime 5 --u 1 --v 3
python -B power_witness.py --prefix 1,3 --word 2,1 --prime 5 --k 2
~~~

The last example uses the projective order $e=3$ of the particular repeated product modulo 5. It assumes 75 copies actually occur after the specified digits. The default output reports bit lengths. Add the flag --full for the exact denominator and corresponding numerator for the fractional part. The checks include both common-factor cases for the short column, direct product verification of the trace polynomials, first derivatives tested by modular perturbations, the palindromic midpoint, and the transpose-pair argument. The coding-specific checker uses the half-length of the actual primitive root for the dyadic shortcut and the full length for the order-three test. It handles the order-12 case only. See [the modular guardrails](DENSITY.md#4-a-practical-cone-test) for the additional requirements on any proposed order-60 extension. These computations check the algebra and finite sufficient criteria. They do not independently prove the analytic or symbolic-dynamics arguments.

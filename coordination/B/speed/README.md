# Reusing the pulse elimination

[The independent implementation](pulse_fast.py) reads the witness from [the original search](../../../lifting/pulses5.py). It leaves that search unchanged. Run from the workspace root with assertions enabled.

~~~powershell
python -B coordination/B/speed/pulse_fast.py --check --numpy --active3
python -B coordination/B/speed/check_fast.py
~~~

Omit both optional flags after **--check** for standard-library Python alone. The fast path uses NumPy and [the three-active solver](../../A/speed/active3.py). The second command requires both.

## What was measured

One comparison on Windows, Python with NumPy 2.3.5, timed both searches for outputs supported on at most three positions. The times include elimination, enumeration modulo 5 through 625, duplicate checks and checking each survivor's syndrome again. They exclude imports, obtaining the common input, comparing final lists and the later unrelated certificates in the original script. The original diagnostic prints were redirected in memory.

| Implementation | Elapsed seconds |
|---|---:|
| Original pair of searches | 7.8822 |
| Plain Python with the separate three-active solver | 2.3197 |
| NumPy with the same solver | 0.1146 |

All eight sorted output lists matched exactly, including the amplitudes. The raw counts were 537, 43, 5, 1 and the carry counts were 537, 0, 0, 0. The measured speedup with NumPy was about 69× for this part of the computation only. Five subsequent warm runs of the accelerated branch had a median of 0.1088 s. Timings depend on shared machine load.

## Why one elimination suffices

Work modulo $m=5^k$. Write $H_i$ for the columns of the original Hankel matrix and $M=[H_1,\ldots,H_L]$. Use the sign convention of the script, since changing sign leaves the image unchanged. Let $V$ be the carry checks, so $VM=0$ and $V$ has full row rank modulo 5. Compute one row $r$ with
$$
rM=(5,5^2,\ldots,5^L),\qquad r\equiv0\pmod5.
$$
For example take this combination of rows of any left inverse of $M$. The NumPy path reduces $[M\mid I]$ to upper echelon form and eliminates the first block of $[5,5^2,\ldots,5^L\mid0]$ against the same pivot rows. The remaining block is $-r$. No reduction above the pivots is required.

Then the raw checks are
$$
V_U=V+(VH_0)\frac r{1-rH_0}.
$$
Indeed $1-rH_0$ is a unit and $V_UH_i=5^iV_UH_0$ for $i\ge1$. These checks kill every raw column $H_i-5H_{i-1}$. Also $V_U\equiv V\pmod5$, and the raw column matrix reduces to $M$ modulo 5. Thus both matrices retain full rank. To see sufficiency, the column image has $m^L$ elements by a unit minor and the kernel of the checks has that same size by a unit minor of the checks. Inclusion is equality. This works at every precision with the same pivot hypothesis.

The ordinary outputs satisfy $C_j=5C_{j-1}-U_j$. Consequently the first-plane carry solutions are exactly the negatives of the raw solutions. Only later planes require separate lifts.

## Packed digit arithmetic

Use a base-16 lane per check coordinate. To subtract $x-y$ over $\mathbb F_5$, first compute $t=x+5-y$ in every lane. Each result lies between 1 and 9. The high bit of $t+3$ indicates $t\ge5$. Subtract 5 exactly there. No operation carries or borrows across lanes. The vectorized branch uses unsigned 64-bit words for at most 16 lanes and falls back to Python integers beyond that. Products in the elimination use signed 64-bit arithmetic with a conservative modulus bound of $2^{31}$. The reference Python path uses arbitrary-precision integers.

For the first plane, query a sorted index of packed single terms for each residual after two terms. Batches contain at most 64 first choices and their possible successors. The index only tests membership. Every matching bucket is traversed in full, retaining duplicate column values at different positions, and increasing indices enforce distinct support. Later lifts reuse the same packed columns and delegate completely occupied supports to the optional three-variable solver.

[The auxiliary checks](check_fast.py) compare packed arithmetic and enumeration on inputs with repeated and zero columns, including both sides of the 16-lane cutoff. They separately check the two matrix annihilation identities and full check rank through modulus 3125. Those extra matrix checks do not extend the exhaustive survivor enumeration beyond 625.

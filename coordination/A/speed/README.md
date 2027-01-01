# Exact three-position lifts

[active3.py](active3.py) replaces the three-active branch of
[pulses5.update](../../../lifting/pulses5.py). The original solver remains
responsible for supports of size zero through two. No external packages
are needed. Call `update3(columns, syndrome, prev, m)` when `prev` has
exactly three active positions in increasing order.

## Why elimination preserves every lift

Let the previous coefficients be $u,v,w$ at columns $a,b,c$, each
nonzero modulo $m=5^k$. None can become zero at the next precision. If
the support is limited to three, no additional position can appear.
The unique base-five digit changes are $mx,my,mz$ with $x,y,z$ in
$\{0,1,2,3,4\}$. Reducing the next congruence gives

$$ax+by+cz=(s-au-bv-cw)/m\pmod 5.$$

An exact integer division check precedes reduction. The default solver
uses row operations over the field of five elements, retaining every
free variable when rank is below three. An inconsistent row rejects the
support. Sorting the solutions in the singular case preserves the
reference enumeration order. The independent meet-in-the-middle routine
groups the five possible $cz$ by value, retaining collisions, then probes
the 25 possible residuals for $(x,y)$.

## Local comparison

Run `python -B coordination/A/speed/bench_active3.py` from the project
root. The audit compares every ordered survivor list with the reference
through modulus 625, checks the modular equations directly, and compares
both solvers against exhaustive enumeration on 500 small systems. It
uses the existing witness and parity-check matrices.

| Branch | Three-position parents | Reference | Meet in the middle | Elimination |
|---|---:|---:|---:|---:|
| Raw | 581 | 717.5 ms | 51.1 ms | 4.66 ms |
| Carry | 534 | 873.9 ms | 54.7 ms | 4.57 ms |

Times are wall time for one batch of three-active parents, averaged over
one, three and ten runs respectively on this machine. They exclude
matrix preparation and smaller supports. The roughly 172-fold aggregate
speedup is specific to this branch. The raw survivor counts are
537, 43, 5, 1 and the carry counts are 537, 0, 0, 0. Of these only
five raw survivors and no carry survivors come from fully active
parents. Supports with fewer positions still need separate lifting.

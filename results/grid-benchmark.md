# E=26 grid search and native replay

**Keep the current journal selector.** Searching farther saved 2.02% of the steps on a fixed interval and used 4.5× the rebuilt default’s search time. For a fresh native build, group small rows in both the generator and Lean. The largest rows account for almost all the arithmetic.

## What the frontier does

I used the first 1,107 rows of [grid26.jsonl](grid26.jsonl) to reconstruct 15 gaps, then ran 100,000 production steps from the high end of each gap. The high ends range from 0.038680 to 0.052900. Each run sampled steps 0, 257, 514, … so the sample cycled through the 32-step cache refresh. On these 5,850 frontiers, 121 had a longer immediate jump, 113 (1.93%) at least five times longer. For two consecutive jumps, 164 improved, 134 (2.29%) by at least five times. These samples describe the start of each gap. The distance covered in 100,000 steps varied from 2.58 × 10⁻¹⁰ to 5.35 × 10⁻⁷.

For the longer benchmark I used the next frontier near 0.04842547 in the 1,123-row snapshot. This is one **slice** of a gap. The production run fixed the left target. All three strategies stopped at that same integer, including the last jump, and passed the existing Lean `gridCheck`.

| Selector | Steps | Witness bytes | Rust seconds |
|---|---:|---:|---:|
| Existing executable | 5,000,000 | 19,261,506 | 18.615 |
| Rebuilt default | 5,000,000 | 19,261,506 | 22.038 |
| Recheck cached predecessor | 4,908,126 | 18,895,522 | 21.352 |
| Farthest | 4,898,946 | 18,856,628 | 98.622 |

The original, rebuilt default and profiled streams shared SHA-256 `b47de2e78bf849ec781a4170152283e4c12c1f08feb95f8ff036ad28d263c626`. The predecessor stream had SHA-256 `3cbea0aa04375fe310530dead2cde37851d545ccff5193ed26e1390fd4d22af2`. The farthest stream had SHA-256 `d2d694bffb9f04c21955461bdef393f0dd1ebd8a8d7e6f212e2827a0dd6310e1`. Timings exclude verification. Search and replay jobs were active on the same machine.

The default walk moved **1.01376158 × 10⁻⁶**. Only 142 jumps covered 91.38% of that distance. The 38,885 jumps at depth below 48 covered 99.984% of the distance. The other 4,961,115 jumps accounted for just 0.016%. Depth here is the number of leading zero bits in the 128-bit step distance plus one.

| Sampled quantity | p10 | Median | p90 | p99 |
|---|---:|---:|---:|---:|
| Exponent n | 6 | 35 | 65 | 80 |
| Positive d | 19 | 176,017 | 3,331,138,257 | 766,354,843,951 |
| Depth | 59 | 72 | 85 | 95 |

Only 478,308 of 5M steps were descents. For approximation steps, the full interval has width at most `2w/(E·2^n·d²)`, with w=1 except for the doubled n=0 case. At a given frontier, increasing n or d shrinks that bound, though a different centre can give more usable room. [grid.rs](../search/grid.rs) already ranks tested candidates by leftward distance. The denominator ceiling in the Python bridge applies to a different path.

[The reference selector](../search/grid_profile.rs) scans all potentially competitive exponents, checks later descents and uses exact Euclidean remainders without cached seeds or early exit at the first valid denominator. An eligible reduced fraction must be a continued fraction convergent since its approximation error is at most `2/(E·d²) < 1/(2d²)`. Even factors of d can move into the exponent, expanding the interval. The reference uses the Rust verifier's strict grid margins. For two steps it suffices to take the farthest jump twice. Any second interval from a shorter first jump that gets past the farthest first endpoint also contains that endpoint.

Of 19,456 sampled benchmark positions, 405 improved. In 146 the winner had higher n, in 189 larger d, and in 70 neither. The existing uncached `search` recovered **all 405** sampled misses. There were 391 improvements of at least 5× in one step and 391 in two steps. Those local ratios count tiny distances too. The end-to-end saving was 101,054 steps.

The cache restores consecutive denominators (g,d), then starts testing at d. Rechecking the skipped g recovered 91,874 of the 101,054 steps on this benchmark. All [15 short walks](grid-profile.csv) also ended exactly at their production targets with this option, in 1,472,364 steps versus 1,500,000 (1.84% fewer). No reliable time saving stands out at this scale. An independent trial adding only a residue bound to reject stale cache entries took 4,991,293 steps on the long slice. That trial was discarded.

I also compiled the three saved streams via the same Lean source template and `native_decide` with the project dynlibs. All three theorems passed. With witness data already prepared, the Lean process took 24.23 s for default, 25.31 s for the predecessor and 23.27 s for farthest. One run per stream under concurrent load cannot resolve a small difference.

## Native replay

In the 1,123-row snapshot, 87 rows had fewer than 100 steps and no pair of those rows had exactly matching endpoints. Concatenating witness strings would also carry the preceding exact rational state across a boundary that originally restarted at a dyadic endpoint. Instead, [native_grid.py](../search/native_grid.py) now optionally compiles several **independent** statements per module. It retains a separate input, endpoint pair, digest check and `native_decide` proof for each. [join_native.py](../search/join_native.py) reconstructs the module layout before sorting endpoints and checks the dependencies of the joined theorem.

At `--pack-steps 1000000`, the 112 sub-million rows (9,210,155 steps) fit into 13 modules. All 1,123 rows then need 1,024 modules, saving 99 launches (8.8%) on a cold build. The small rows represent just 0.186% of 4,946,826,493 steps. The 953 full 5M rows are unchanged. A large speedup on tiny rows translates to limited savings on the full journal.

Fresh builds with one worker, a local work directory and the existing Lean dynlibs gave the following elapsed seconds. Rust and Lean columns time the respective subprocess calls including startup. Total includes encoding, files and artifact checks. Startup times varied under concurrent load. Use these numbers for the measured subsets only.

| Rows | Mode | Lean launches | Rust s | Lean s | Total s |
|---|---|---:|---:|---:|---:|
| 46 one/two-step | Separate | 46 | 42.86 | 49.53 | 92.75 |
| Same | Lean packed, two runs | 1 | 68.59–88.58 | 1.28–1.30 | 69.95–89.89 |
| Same | Both packed | 1 | 1.11 | 1.53 | 2.67 |
| 112 under 1M | Separate | 112 | 97.39 | 132.73 | 232.84 |
| Same | Lean packed | 13 | 120.79 | 48.24 | 170.81 |
| Same | Both packed | 13 | 57.42 | 67.94 | 127.22 |

Packing both stages gave a 34.7× speedup for the 46 tiny rows and a 1.83× speedup for the 112-row subset. Lean alone spent less time in the second mixed run than the third, despite identical grouping. This illustrates the timing variability. Avoid invalidating completed work to repack small rows in an active build.

The complete E=18 test cover (14 rows, 459,119 steps) passed the native build and kernel endpoint join both as one module and as five mixed modules. The five-module rerun and the legacy 14-module cache each needed zero Lean launches for the batch stage. The E=26 journal was incomplete at measurement time.

## Reproduction

Use a separate executable to leave the active sweep alone. Run from the project root with Rust, Python, Lean and the existing project build available.

```powershell
rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs -o .work/grid-bench.exe
$lo = '16477988207406838113854645024398601696'
$hi = '16478333172595694188193781940448877947'
$den = '340282366920938463463374607431768211456'
.work/grid-bench.exe --profile 26 5000000 128 $lo $hi .work/default.bin
.work/grid-bench.exe --predecessor 26 5000000 128 $lo $hi .work/predecessor.bin
.work/grid-bench.exe --farthest 26 5000000 128 $lo $hi .work/farthest.bin
.lake/build/bin/gridCheck.exe 26 $lo $hi $den .work/default.bin
.lake/build/bin/gridCheck.exe 26 $lo $hi $den .work/predecessor.bin
.lake/build/bin/gridCheck.exe 26 $lo $hi $den .work/farthest.bin
```

For each gap from `grid.gaps(rows[:1107])`, run the profile command with the corresponding low and high integers, maximum 100000 and no output file. Exit 1 means the step cap was reached. Use the reported bottom as the low target for the corresponding predecessor run. For the native subsets, filter the first 1,123 rows in file order by `steps <= 2` or `steps < 1000000`. Compare fresh runs with `--jobs 1` and no packing flags, only `--pack-steps`, then both flags.

```powershell
python search/native_grid.py 26 results/grid26.jsonl --work .work/packed26 --pack-steps 1000000 --replay-grid .work/grid-bench.exe
# Once the journal covers [0, 1/2]
lake env python search/join_native.py 26 results/grid26.jsonl --work .work/packed26 --pack-steps 1000000
```

Packing is opt-in. Use the same journal order and packing limit for the build and join. The limit applies to small rows in journal order with a 64-row cap. Larger rows keep their individual cache keys. An appended row can change the last partial group. The optional `--replay-grid` path must point to a rebuilt executable. It starts a fresh cache per grid row. Bridges still use Python. Both experimental selectors are benchmark-only. Journal replay uses the original selector.

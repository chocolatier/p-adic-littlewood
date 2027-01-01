//! Independent, slower selector for benchmarking. No cache or approximate residues.
use super::{odd_center, search, verify, Cache, Jump};

pub(super) fn farthest(a: u128, e: u64) -> Jump {
    let mut best = Jump::default();
    for n in 0..128 {
        // Both kinds of intervals have width at most 2^-n on this domain.
        if n > best.dist.leading_zeros() {
            break;
        }
        let x = (a << n) as i128;
        let mut r = x.unsigned_abs();
        if n > 0 && r <= a {
            let room = if x < 0 { a - r } else { a + r };
            let dist = room / ((1u128 << n) + 1);
            if dist > best.dist {
                best = Jump { n, d: 0, dist };
            }
        }
        // A valid reduced c/d is within 2/(E*d^2) of 2^n*y, so it is a
        // convergent (Legendre). Multiples give contained intervals. An
        // even factor in d can be moved into 2^n, increasing the radius.
        // Use the distance to the nearest integer to start Euclid.
        let (mut g, mut d) = (0u64, 1u64);
        let mut l = 0u128; // initial 2^128, handled separately
        let width = (u128::MAX / e as u128 + 1) * if n == 0 { 4 } else { 2 };
        let width = width >> n;
        while width > best.dist && d as u128 * d as u128 <= width / (best.dist + 1) {
            if d & 1 == 1 {
                let signed = (x as u128).wrapping_mul(d as u128) as i128;
                let factor = if n == 0 && odd_center(a, d, signed) {
                    e / 2
                } else {
                    e
                };
                let radius = u128::MAX / (factor as u128 * d as u128);
                if r <= radius {
                    let room = if signed < 0 { radius - r } else { radius + r };
                    let dist = ((room >> n) / d as u128).min(a);
                    if dist > best.dist {
                        best = Jump { n, d, dist };
                    }
                }
            }
            if r <= 1 {
                break;
            }
            let (q, rem) = if g == 0 {
                let q = u128::MAX / r;
                let rem = u128::MAX % r + 1;
                if rem == r {
                    (q + 1, 0)
                } else {
                    (q, rem)
                }
            } else {
                (l / r, l % r)
            };
            if q > u64::MAX as u128 {
                break;
            }
            let next = q * d as u128 + g as u128;
            if next > u64::MAX as u128 {
                break;
            }
            (g, d) = (d, next as u64);
            (l, r) = (r, rem);
        }
    }
    best
}

#[derive(Default)]
pub(super) struct Stats {
    bins: [(u64, u128); 9],
    samples: u64,
    better: u64,
    five: u64,
    higher_n: u64,
    larger_d: u64,
    uncached_match: u64,
    smaller_both: u64,
    two_better: u64,
    two_five: u64,
    exponents: Vec<u32>,
    denominators: Vec<u64>,
    depths: Vec<u32>,
}

impl Stats {
    pub(super) fn record(&mut self, i: u64, a: u128, e: u64, j: Jump, cache: &Cache) {
        let depth = j.dist.leading_zeros() + 1;
        let bin = &mut self.bins[(depth / 16) as usize];
        bin.0 += 1;
        bin.1 += j.dist;
        // Coprime to the 32-step refresh. Compare both paths from the same
        // point, preserving the production cache state for the second jump.
        if i % 257 != 0 {
            return;
        }
        self.samples += 1;
        self.exponents.push(j.n);
        if j.d != 0 {
            self.denominators.push(j.d);
        }
        self.depths.push(depth);
        let b = farthest(a, e);
        assert!(b.dist >= j.dist);
        verify(a - b.dist, a, e, b.n, b.d);
        if b.dist > j.dist {
            self.better += 1;
            self.five += (b.dist / j.dist >= 5) as u64;
            self.higher_n += (b.n > j.n) as u64;
            self.larger_d += (b.d > j.d) as u64;
            self.uncached_match += (search(a, e).dist == b.dist) as u64;
            self.smaller_both += (b.n <= j.n && b.d <= j.d) as u64;
        }
        if a == j.dist {
            return;
        }
        let next = if (i + 1) % 32 == 0 {
            search(a - j.dist, e)
        } else {
            cache.clone().fast::<false>(a - j.dist, e)
        };
        // A shorter first jump cannot win in two moves. If its second
        // interval reaches past the farthest first endpoint, it covers that
        // endpoint too, so the farthest second jump does at least as well.
        let base = j.dist + next.dist;
        let other = b.dist + farthest(a - b.dist, e).dist;
        assert!(other >= base);
        self.two_better += (other > base) as u64;
        self.two_five += (other / base >= 5) as u64;
    }

    pub(super) fn report(&mut self, count: u64) {
        fn quantiles<T: Ord + Copy>(values: &mut [T]) -> Vec<T> {
            values.sort_unstable();
            [10, 50, 90, 99]
                .iter()
                .filter_map(|p| values.get(values.len() * p / 100).copied())
                .collect()
        }
        eprintln!(
            "samples={} better={} five={} higher_n={} larger_d={} two_better={} two_five={}",
            self.samples,
            self.better,
            self.five,
            self.higher_n,
            self.larger_d,
            self.two_better,
            self.two_five
        );
        eprintln!(
            "misses_recovered_by_search={} neither_larger={}",
            self.uncached_match, self.smaller_both
        );
        eprintln!(
            "p10/50/90/99 n={:?} positive_d={:?} depth={:?}",
            quantiles(&mut self.exponents),
            quantiles(&mut self.denominators),
            quantiles(&mut self.depths)
        );
        for (i, &(steps, distance)) in self.bins.iter().enumerate() {
            if steps != 0 {
                eprintln!(
                    "depth={}..{} steps={steps}/{count} progress={:.10e}",
                    i * 16,
                    i * 16 + 15,
                    distance as f64 / 2f64.powi(128)
                );
            }
        }
    }
}

#[test]
fn compare_with_small_grid_enumeration() {
    // For y = k/256, n >= 8 only shrinks both intervals about y.
    // A nonzero error is >= 1/256, so d > 256 cannot qualify unless
    // the centre is exact and a smaller reduced denominator suffices.
    for e in [6, 8, 26, 100] {
        for k in 1..=128u128 {
            let a = k << 120;
            let mut brute = Jump::default();
            for n in 0..=8 {
                for d in 1..=256 {
                    super::approx(a, e, n, d, &mut brute);
                }
                let x = (a << n) as i128;
                if n > 0 && x.unsigned_abs() <= a {
                    let room = a.wrapping_add_signed(x);
                    brute.dist = brute.dist.max(room / ((1u128 << n) + 1));
                }
            }
            let j = farthest(a, e);
            assert_eq!(j.dist, brute.dist, "E={e} k={k}");
            verify(a - j.dist, a, e, j.n, j.d);
        }
    }
}

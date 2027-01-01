//! Binary interval search on rational frontiers A / 2^128.
//! A grid rounds a certified jump down. The entire real interval traversed
//! must be covered. Every unresolved subinterval is reported explicitly.
//! rustc --edition=2021 -O -C overflow-checks=yes search/grid.rs
use std::{
    env,
    fs::File,
    io::{BufWriter, Write},
    time::Instant,
};
mod grid_profile;
mod pregrid;
#[cfg(tree_search)]
mod antecedent;

#[derive(Clone, Copy, Default, Debug)]
struct Jump {
    n: u32,
    d: u64, // zero denotes descent
    dist: u128,
}

// The parity of the closest integer to a*d/2^128, with d positive.
// Here r is the signed residue of the product modulo 2^128.
fn odd_center(a: u128, d: u64, r: i128) -> bool {
    let w = (a >> 64) * d as u128 + ((a as u64 as u128 * d as u128) >> 64);
    ((w >> 64) as u64 + (r < 0) as u64) & 1 == 1
}

// Search layer. No missed or suboptimal candidate can invalidate a jump.
#[inline]
fn approx(a: u128, e: u64, n: u32, d: u64, best: &mut Jump) {
    if d == 0 || d > u64::MAX / e {
        return;
    }
    let r = (a << n).wrapping_mul(d as u128) as i128;
    let b = if n == 0 && d & 1 == 1 && odd_center(a, d, r) {
        e / 2
    } else {
        e
    };
    // For an odd E the doubled radius must not be rounded up to
    // 1/(floor(E/2)*d). Keep the even-E replay byte-for-byte.
    let max = if b * 2 < e {
        2 * (u128::MAX / (e * d) as u128)
    } else {
        u128::MAX / (b * d) as u128
    };
    if r.unsigned_abs() > max {
        return;
    }
    let room = if r < 0 {
        max - r.unsigned_abs()
    } else {
        max + r as u128
    };
    let dist = ((room >> n) / d as u128).min(a);
    if dist > best.dist {
        *best = Jump { n, d, dist };
    }
}

fn descent(a: u128) -> Jump {
    let mut high = (a >> 64) as u64;
    let mut low = a as u64;
    let b = high;
    for n in 1..128 {
        high = (high << 1) | (low >> 63);
        low <<= 1;
        if high <= b || !high <= b {
            let r = (a << n) as i128;
            if r.unsigned_abs() <= a {
                let room = if r < 0 {
                    a - r.unsigned_abs()
                } else {
                    a + r as u128
                };
                let dist = room / ((1u128 << n) + 1);
                if dist > 0 {
                    return Jump { n, d: 0, dist };
                }
            }
        }
    }
    Jump::default()
}

// Rare long continued fractions. Begin at two consecutive denominators.
#[inline(never)]
fn large(a: u128, e: u64, n: u32, mut g: u64, mut d: u64, stop: u64, best: &mut Jump) {
    let x = a << n;
    let mut l = (x.wrapping_mul(g as u128) as i128).unsigned_abs();
    let mut r = (x.wrapping_mul(d as u128) as i128).unsigned_abs();
    while d < stop && r <= l && d <= u64::MAX / e {
        if d & 1 == 1
            && r.checked_mul(d as u128)
                .is_some_and(|v| v <= u128::MAX / ((if n == 0 { e / 2 } else { e }) as u128))
        {
            let old = best.dist;
            approx(a, e, n, d, best);
            if best.dist > old {
                return;
            }
        }
        if r == 0 {
            return;
        }
        let q = l / r;
        if q >= (stop / d + 1) as u128 {
            return;
        }
        let z = q * d as u128 + g as u128;
        if z >= stop as u128 {
            return;
        }
        (g, d) = (d, z as u64);
        (l, r) = (r, l - q * r);
    }
}

fn search(a: u128, e: u64) -> Jump {
    let mut best = descent(a);
    if best.dist == 0 || a >> 121 < 128 / e as u128 + 1 {
        approx(a, e, 0, 1, &mut best);
    }
    let unit = 1u64 << 63;
    let tol = unit / e;
    let mut k = best.dist.leading_zeros();
    let mut n = 0;
    while n + 4 < k {
        let x = (a << n) as i128;
        let mut r = (x.unsigned_abs() >> 65) as u64;
        let mut l = unit;
        let mut g = 0u64;
        let mut d = 1u64;
        let stop = 1u64 << ((k - n - 1) / 2);
        let bound = (if n == 0 { 2 * tol } else { tol }) + (1u64 << 55);
        while d < stop {
            if d >= 1 << 27 {
                large(a, e, n, g, d, stop, &mut best);
                break;
            }
            if d * r <= bound && d & 1 == 1 {
                let old = best.dist;
                approx(a, e, n, d, &mut best);
                if best.dist > old {
                    break;
                }
            }
            if r == 0 {
                break;
            }
            let q = l / r;
            (l, r) = (r, l - q * r);
            (g, d) = (d, g + q * d);
        }
        k = best.dist.leading_zeros();
        n += 1;
    }
    best
}

#[derive(Clone, Copy, Default)]
struct Seed {
    g: u64,
    d: u64,
}
#[derive(Clone)]
struct Cache {
    // A candidate pair of consecutive convergent denominators at each scale.
    rows: [[Seed; 16]; 128],
    prev: u128,
}
impl Cache {
    fn new() -> Self {
        Self {
            rows: [[Seed::default(); 16]; 128],
            prev: u128::MAX,
        }
    }
    fn fast<const RETRY_G: bool>(&mut self, a: u128, e: u64) -> Jump {
        let mut best = descent(a);
        if a >> 121 < 128 / e as u128 + 1 {
            approx(a, e, 0, 1, &mut best);
        }
        let shared = (a ^ self.prev).leading_zeros().saturating_sub(6);
        self.prev = a;
        let mut k = best.dist.leading_zeros();
        let mut n = 0;
        let tol = u64::MAX / e;
        while n + 5 < k {
            let x = a << n;
            let row = &mut self.rows[n as usize];
            let mut j = ((shared.min(k) - n.min(shared.min(k))) / 8) as usize;
            let mut g = 0;
            let mut d = 1;
            let mut l = 1u64 << 63;
            let mut r = ((x as i128).unsigned_abs() >> 65) as u64;
            while j > 0 {
                let pair = row[j];
                if pair.g != 0 && pair.d != 0 {
                    let rg = x.wrapping_mul(pair.g as u128) as i128;
                    let rd = x.wrapping_mul(pair.d as u128) as i128;
                    if (rg ^ rd) < 0 && rd.unsigned_abs() < rg.unsigned_abs() {
                        // Starting at d skips g even when this step just entered
                        // its interval. Keep legacy replay bit-for-bit by default.
                        if RETRY_G
                            && pair.g & 1 == 1
                            && rg
                                .unsigned_abs()
                                .checked_mul(pair.g as u128)
                                .is_some_and(|v| {
                                    v <= u128::MAX / (if n == 0 { e / 2 } else { e }) as u128
                                })
                        {
                            approx(a, e, n, pair.g, &mut best);
                        }
                        let shift = 64 - rg.unsigned_abs().leading_zeros().min(63);
                        l = (rg.unsigned_abs() >> shift) as u64;
                        r = (rd.unsigned_abs() >> shift) as u64;
                        (g, d) = (pair.g, pair.d);
                        break;
                    }
                }
                j -= 1;
            }
            let limit = 1u64 << ((k - n - 1) / 2);
            j += 1;
            let mut next = 1u64.checked_shl(4 * j as u32).unwrap_or(u64::MAX);
            let scale_shift = if g == 0 {
                65
            } else {
                64 - (x.wrapping_mul(g as u128) as i128)
                    .unsigned_abs()
                    .leading_zeros()
                    .min(63)
            };
            let bound = (if n == 0 { 2 * tol as u128 } else { tol as u128 }) << (65 - scale_shift);
            while d < limit {
                if d >= next && j < 16 {
                    row[j] = Seed { g, d };
                    j += 1;
                    next = next.checked_mul(16).unwrap_or(u64::MAX);
                }
                if d >= 1u64.checked_shl(((126 - scale_shift) / 2).min(57)).unwrap() {
                    large(a, e, n, g, d, limit, &mut best);
                    break;
                }
                if d & 1 == 1 && (d as u128 * r as u128) * 2 <= bound + (bound >> 4) {
                    let old = best.dist;
                    approx(a, e, n, d, &mut best);
                    if best.dist > old {
                        break;
                    }
                }
                if r == 0 {
                    break;
                }
                let q = l / r;
                (l, r) = (r, l - q * r);
                let z = q as u128 * d as u128 + g as u128;
                if z >= limit as u128 {
                    break;
                }
                (g, d) = (d, z as u64);
            }
            k = best.dist.leading_zeros();
            n += 1;
        }
        if k >= 112 {
            return search(a, e);
        }
        best
    }
}

// Independent verifier for arbitrary dyadic endpoints 0 <= left < right <= 1/2.
// Only low 128 bits of endpoint products are used, with an exact check that
// the two signed residues refer to the same integer centre.
fn verify(l: u128, h: u128, e: u64, n: u32, d: u64) {
    assert!(l < h && h <= 1u128 << 127 && n < 128 && e >= 6);
    let q = (1u128 << n).checked_mul(d.max(1) as u128).unwrap();
    let low = l.wrapping_mul(q) as i128;
    let high = h.wrapping_mul(q) as i128;
    assert!(low <= high);
    assert_eq!(high.abs_diff(low), (h - l).checked_mul(q).unwrap());
    if d == 0 {
        assert!(n > 0);
        assert!(low.unsigned_abs() <= l && high.unsigned_abs() <= h);
    } else {
        // Compute floor(h*d/2^128) mod 2 by splitting h into two limbs.
        let dl = (h & u64::MAX as u128) * d as u128;
        let dh = (h >> 64) * d as u128;
        let carry = (dh as u64).overflowing_add((dl >> 64) as u64).1;
        let odd = ((dh >> 64) & 1 == 1) ^ carry ^ (high < 0);
        let factor = if n == 0 && d % 2 == 1 && odd {
            e / 2
        } else {
            e
        };
        let scale = factor as u128 * d as u128;
        assert!(low.unsigned_abs().checked_mul(scale).is_some());
        assert!(high.unsigned_abs().checked_mul(scale).is_some());
        if factor * 2 < e {
            let maximum = 2 * (u128::MAX / (e as u128 * d as u128));
            assert!(low.unsigned_abs() <= maximum && high.unsigned_abs() <= maximum);
        }
    }
}

fn main() {
    let mut args: Vec<_> = env::args().collect();
    #[cfg(tree_search)]
    if args.get(1).is_some_and(|s| s == "--tree") {
        return antecedent::run();
    }
    let mode = match args.get(1).map(String::as_str) {
        Some("--profile" | "--farthest" | "--predecessor" | "--replay" | "--residues") => {
            args.remove(1)
        }
        _ => String::new(),
    };
    assert!(
        args.len() >= 2,
        "grid [--profile|--farthest|--predecessor|--residues] E [max_steps [grid_bits start end [file.bin]]]"
    );
    let e: u64 = args[1].parse().unwrap();
    assert!(
        e >= 6
            && e <= 100
            && (if mode == "--residues" {
                e >= 17
            } else {
                e % 2 == 0
            })
    );
    if mode == "--replay" {
        // Reset the frontier and cache for each row, exactly like independent
        // grid.py calls. stdout is framed by the journal byte counts, stderr
        // has one ordinary summary per row, including the actual bottom.
        assert!(
            args.len() >= 4 && args.len() % 2 == 0,
            "grid --replay E steps hi [steps hi ...]"
        );
        for pair in args[2..].chunks_exact(2) {
            let steps = pair[0].parse().unwrap();
            let hi = pair[1].parse().unwrap();
            run(e, steps, 128, 0, hi, Some("-"), "");
        }
        return;
    }
    let max: u64 = args.get(2).map_or(u64::MAX, |s| s.parse().unwrap());
    let bits: u32 = args.get(3).map_or(1, |s| s.parse().unwrap());
    let start: u128 = args.get(4).map_or(0, |s| s.parse().unwrap());
    let end: u128 = args.get(5).map_or(1, |s| s.parse().unwrap());
    let code = run(
        e,
        max,
        bits,
        start,
        end,
        args.get(6).map(String::as_str),
        &mode,
    );
    std::process::exit(code);
}

fn run(
    e: u64,
    max: u64,
    bits: u32,
    start: u128,
    end: u128,
    output: Option<&str>,
    mode: &str,
) -> i32 {
    assert!((1..=128).contains(&bits));
    assert!(start < end && end <= 1u128 << (bits - 1));
    let mut out = output.map(|p| {
        let target: Box<dyn Write> = if p == "-" {
            Box::new(std::io::stdout())
        } else {
            Box::new(File::create(p).unwrap())
        };
        BufWriter::with_capacity(262144, target)
    });
    let lo = start << (128 - bits);
    let mut a = end << (128 - bits);
    let now = Instant::now();
    let mut cache = Cache::new();
    let mut stats = grid_profile::Stats::default();
    let residues = mode == "--residues";
    let (mut count, mut desc, mut depth, mut maxd) = (0u64, 0u64, 0u32, 0u64);
    let mut gap = false;
    while a > lo && count < max {
        let j = if mode == "--farthest" {
            grid_profile::farthest(a, e)
        } else if count % 32 == 0 {
            search(a, e)
        } else if mode == "--predecessor" || residues {
            cache.fast::<true>(a, e)
        } else {
            cache.fast::<false>(a, e)
        };
        if residues {
            if let Some(branch) = pregrid::seek(a, e, j.dist) {
                branch.verify(a, e);
                if let Some(f) = &mut out {
                    branch.write(f);
                }
                a -= branch.dist;
                count += 1;
                depth = depth.max(branch.dist.leading_zeros() + 1);
                continue;
            }
        }
        if j.dist == 0 {
            gap = true;
            break;
        }
        let bottom = a - j.dist;
        verify(bottom, a, e, j.n, j.d);
        if mode == "--profile" {
            stats.record(count, a, e, j, &cache);
        }
        if let Some(f) = &mut out {
            f.write_all(&[j.n as u8]).unwrap();
            let mut d = j.d;
            while d >= 128 {
                f.write_all(&[128 | d as u8]).unwrap();
                d >>= 7;
            }
            f.write_all(&[d as u8]).unwrap();
        }
        a = bottom;
        count += 1;
        desc += (j.d == 0) as u64;
        depth = depth.max(j.dist.leading_zeros() + 1);
        maxd = maxd.max(j.d);
    }
    if let Some(f) = &mut out {
        f.flush().unwrap();
    }
    let time = now.elapsed().as_secs_f64();
    if mode == "--profile" {
        stats.report(count);
    }
    eprintln!("E={e} bits={bits} start={start} end={end} steps={count} descent={desc} maxdepth={depth} maxd={maxd} bottom={a} time={time:.3}");
    if gap {
        2
    } else if a > lo {
        1
    } else {
        0
    }
}

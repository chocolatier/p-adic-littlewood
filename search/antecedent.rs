//! Pilot for a variable-depth cover of the unknown previous residues.
//! The two children of (s,k) are (s,k+1) and (s+2^k,k+1).
//! Positive odd records test a denominator on the whole dyadic interval.
//! A 2 tests backward descent. A 4 reuses that subtree's last bound.
use super::{search, verify, Cache, Jump};
use std::{
    env,
    fs::File,
    io::{BufWriter, Write},
    time::Instant,
};

#[derive(Default, Clone, Copy)]
struct Pick {
    d: u64,
    dist: u128,
}

#[inline]
fn candidate(x: u128, e: u64, d: u64, k: u32, rem: u128) -> Pick {
    // x is the lower endpoint of an enclosure of width 2^-128.
    let r = x.wrapping_mul(d as u128) as i128;
    let tol = u128::MAX / (e as u128 * d as u128);
    let t = tol as i128;
    if r < -t || r > t - d as i128 {
        return Pick::default();
    }
    let scaled = (t + r) as u128;
    let step = scaled / d as u128;
    let mut dist = if step > u128::MAX >> k {
        u128::MAX
    } else {
        step << k
    };
    if cfg!(tree_exact) {
        // x = floor((a+s*2^128)/2^k). Keep the low k bits of a
        // and postpone the floor until returning to the original mesh.
        // First split 2^128 = tol * (E*d) + tail. Then divide by d.
        // The remaining shifts fit since E<=100, d<2^61 and k<=40.
        let den = e as u128 * d as u128;
        let tail = u128::MAX % den + 1;
        let extra = ((scaled % d as u128) << k) + ((tail << k) / den);
        dist = dist.saturating_add(rem + extra / d as u128);
    }
    Pick { d, dist }
}

#[inline]
fn leaf(a: u128, e: u64, s: u64, k: u32, min: u128) -> Pick {
    let x = (a >> k) + ((s as u128) << (128 - k));
    let max_w = (1u64
        << ((min.leading_zeros() + k)
            .saturating_sub(1)
            .div_ceil(2)
            .min(61)))
    .max(2);
    let mut r = (x as i128).unsigned_abs();
    let (mut g, mut d) = (0u64, 1u64);
    let mut l = 0u128;
    let threshold = if e == 27 { u128::MAX / 27 } else { u128::MAX / (e as u128) };
    if cfg!(tree_quotients) {
        // Keep a common scale for the first few Euclidean divisions.
        // In these units the initial truncation error is <1, hence
        // after each quotient the errors are bounded by g and d.
        // Accept q only when the true remainder stays in [0,r).
        let mut left = 1u64 << 63;
        let mut right = (r >> 65) as u64;
        let gate = (if e == 27 { left / 27 } else { left / e }) + (1 << 53);
        while d < max_w && d < 1 << 26 {
            // d*right <= 2^63 by the continuant identity. The guard
            // has slack > d^2, then the full residue test is exact.
            if d & 1 == 1 && d * right <= gate {
                let exact = (x.wrapping_mul(d as u128) as i128).unsigned_abs();
                if exact.checked_mul(d as u128).is_some_and(|v| v <= threshold) {
                    let v = candidate(x, e, d, k, a & ((1u128 << k) - 1));
                    if v.dist > min {
                        return v;
                    }
                }
            }
            if right == 0 {
                break;
            }
            let q = left / right;
            let u = left - q * right;
            let nd = g + q * d;
            if u < nd || right - u <= nd + d {
                break;
            }
            if nd >= max_w {
                return Pick::default();
            }
            (left, right) = (right, u);
            (g, d) = (d, nd);
        }
        if g != 0 {
            l = (x.wrapping_mul(g as u128) as i128).unsigned_abs();
            r = (x.wrapping_mul(d as u128) as i128).unsigned_abs();
        }
    }
    while d < max_w {
        if d & 1 == 1 && r.checked_mul(d as u128).is_some_and(|v| v <= threshold) {
            let w = candidate(x, e, d, k, a & ((1u128 << k) - 1));
            if w.dist > min {
                return w;
            }
        }
        if r <= 1 {
            break;
        }
        let q;
        if g == 0 {
            let base = u128::MAX / r;
            let t = u128::MAX % r + 1;
            q = base + (t == r) as u128;
            (l, r) = (r, if t == r { 0 } else { t });
        } else {
            q = l / r;
            (l, r) = (r, l - q * r);
        }
        if q > max_w as u128 {
            break;
        }
        let nd = q * d as u128 + g as u128;
        if nd >= max_w as u128 {
            break;
        }
        (g, d) = (d, nd as u64);
    }
    Pick::default()
}

#[derive(Default, Clone, Copy)]
struct Stored {
    key: u64,
    lower: u128,
}
fn slot(key: u64) -> usize {
    (key.wrapping_mul(11400714819323198485) >> 51) as usize
}

// y <= min(s / (t-1), (t-s) / (t+1)) for the residue -s mod t.
fn prior(s: u64, k: u32, frontier: u128) -> u128 {
    let t = 1 << k;
    let (n, d) = if s * 2 < t {
        (s, t - 1)
    } else {
        (t - s, t + 1)
    };
    let (n, d) = (n as u128, d as u128);
    // Compare n/d against an upper enclosure of frontier / 2^128.
    // This test only skips bounds that could not improve the frontier.
    if (n << 64) >= ((frontier >> 64) + 1) * d {
        return frontier;
    }
    (u128::MAX / d) * n + ((u128::MAX % d + 1) * n).div_ceil(d)
}

struct Probe {
    e: u64,
    height: u32,
    budget: usize,
    work: usize,
    path: Vec<u64>,
    inspections: u64,
    hints: Vec<Stored>,
    hint_ds: Vec<u64>,
    old: Vec<Stored>,
    seen: Vec<Stored>,
    uses: u64,
    tries: u64,
}
impl Probe {
    fn cover(&mut self, a: u128, min: u128, s: u64, k: u32) -> u128 {
        self.work += 1;
        if self.work > self.budget {
            return 0;
        }
        self.inspections += 1;
        let key = (1u64 << k) + s;
        let slot = slot(key);
        let cached = self.old[slot];
        if key == cached.key && cached.lower < a - min {
            self.path.push(4);
            return a - cached.lower;
        }
        let before = self.hints[slot];
        let dist = if key == before.key && before.lower < a - min {
            self.path.push(self.den(slot));
            a - before.lower
        } else {
            self.probe(a, min, s, k, slot, key)
        };
        if dist > min {
            self.seen.push(Stored {
                key,
                lower: a - dist,
            });
        }
        dist
    }
    fn den(&self, slot: usize) -> u64 {
        self.hint_ds[slot]
    }
    fn probe(&mut self, a: u128, min: u128, s: u64, k: u32, i: usize, key: u64) -> u128 {
        self.tries += 1;
        let last = prior(s, k, a - min);
        if last < a - min {
            self.path.push(2);
            self.hints[i] = Stored { key, lower: last };
            self.hint_ds[i] = 2;
            return a - last;
        }
        let r = leaf(a, self.e, s, k, min);
        self.path.push(r.d);
        if r.d > 0 {
            let dist = r.dist.min(a);
            self.hints[i] = Stored {
                key,
                lower: a - dist,
            };
            self.hint_ds[i] = r.d;
            return dist;
        }
        if k >= self.height {
            return 0;
        }
        let b = self.cover(a, min, s, k + 1);
        if b <= min {
            return 0;
        }
        let c = self.cover(a, min, s + (1 << k), k + 1);
        b.min(c)
    }
    fn get(&mut self, a: u128, min: u128) -> u128 {
        self.path.clear();
        self.seen.clear();
        if self.height < 2 || min.leading_zeros() < 22 || a <= min {
            return 0;
        }
        self.path.push(0);
        self.work = 0;
        let l = self.cover(a, min, 1, 2);
        if l <= min {
            return 0;
        }
        let r = self.cover(a, min, 3, 2);
        if r > min {
            for &rec in &self.seen {
                self.old[slot(rec.key)] = rec;
            }
            self.uses += self.path.iter().filter(|&&d| d == 4).count() as u64;
        }
        l.min(r)
    }
}

fn write(mut k: u64, w: &mut impl Write) {
    while k >= 128 {
        w.write_all(&[(k as u8) | 128]).unwrap();
        k >>= 7;
    }
    w.write_all(&[k as u8]).unwrap();
}

pub(super) fn run() {
    // --tree E maxsteps lo hi depth budget [file [gain]]
    let args: Vec<_> = env::args().collect();
    assert!((8..=10).contains(&args.len()));
    let e: u64 = args[2].parse().unwrap();
    let max: u64 = args[3].parse().unwrap();
    let lo: u128 = args[4].parse().unwrap();
    let mut a: u128 = args[5].parse().unwrap();
    let height: u32 = args[6].parse().unwrap();
    let budget: usize = args[7].parse().unwrap();
    let gain: u32 = args.get(9).map_or(0, |x| x.parse().unwrap());
    assert!(gain <= 16);
    assert!((6..=100).contains(&e) && lo < a && a <= 1 << 127 && height <= 40 && budget <= 4096);
    let mut out = args.get(8).map(|p| {
        let f: Box<dyn Write> = if p == "-" {
            Box::new(std::io::stdout())
        } else {
            Box::new(File::create(p).unwrap())
        };
        BufWriter::with_capacity(262144, f)
    });
    let mut p = Probe {
        e,
        height,
        budget,
        work: 0,
        path: Vec::new(),
        inspections: 0,
        hints: vec![Stored::default(); 8192],
        hint_ds: vec![0; 8192],
        old: vec![Stored::default(); 8192],
        seen: Vec::new(),
        uses: 0,
        tries: 0,
    };
    let (mut steps, mut splits, mut leaves, mut biggest) = (0, 0, 0, 0);
    let mut cache = Cache::new();
    let start = Instant::now();
    while steps < max && a > lo {
        let j: Jump = if steps % 32 == 0 {
            search(a, e)
        } else {
            cache.fast::<true>(a, e)
        };
        // A successful tree has a larger proof than one ordinary
        // step. Optionally request a factor of 2^gain in return.
        let longer = p.get(a, j.dist.saturating_mul(1u128 << gain));
        if longer > j.dist {
            splits += 1;
            leaves += p.path.len().div_ceil(2);
            biggest = biggest.max(p.path.len());
            if let Some(f) = &mut out {
                f.write_all(&[255]).unwrap();
                for &v in &p.path {
                    write(v, f)
                }
            }
            a -= longer;
        } else if j.dist > 0 {
            verify(a - j.dist, a, e, j.n, j.d);
            if let Some(f) = &mut out {
                f.write_all(&[j.n as u8]).unwrap();
                write(j.d, f);
            }
            a -= j.dist;
        } else {
            break;
        }
        steps += 1;
    }
    if let Some(f) = &mut out {
        f.flush().unwrap();
    }
    eprintln!("E={e} maxdepth={height} budget={budget} gain={gain} bottom={a} steps={steps} splits={splits} leaves={leaves} maxnodes={biggest} inspections={} reuse={} tries={} time={:.4}",p.inspections,p.uses,p.tries,start.elapsed().as_secs_f64());
    std::process::exit(if a <= lo {
        0
    } else if steps == max {
        1
    } else {
        2
    });
}

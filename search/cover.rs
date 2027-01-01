//! Generate a chain of Badziahin intervals. Rust 2021, no dependencies.
//! Usage: cover p E [output.bin] [max_steps] [--predecessor]. Replay with check.py.
//! The verifier never has to trust the choice or the enumeration of candidates.
use std::{
    env,
    fs::File,
    io::{BufWriter, Write},
    time::Instant,
};

// A record (n,d) uses d=0 for descent, d>0 for approximation.
// The centre numerator is uniquely recovered by rounding at the right frontier.
#[derive(Clone, Copy, Debug, Default)]
struct Step {
    n: u8,
    d: u128,
    a: u128,
    b: u128,
}

fn record(out: &mut impl Write, w: Step) {
    out.write_all(&[w.n]).unwrap();
    let mut d = w.d;
    while d >= 128 {
        out.write_all(&[128 | d as u8]).unwrap();
        d >>= 7;
    }
    out.write_all(&[d as u8]).unwrap();
}

// Search for a witness covering a/b, using only exact integers. This macro
// specializes the Euclidean iterations to word size on small inputs.
macro_rules! generate {
    ($name:ident,$w:ty,$bits:literal) => {
        fn $name(a: $w, b: $w, p: $w, e: $w, predecessor: bool) -> Option<Step> {
            let limit: $w = (1 << $bits) - 1;
            let mut best = None;
            let mut s = limit;
            let (mut t, mut j, mut rem) = (1 as $w, 0 as $w, a);
            let mut n = 0u8;
            let be = b / e;
            while t <= s {
                if n > 0 && (rem <= a || b - rem < a) {
                    let c = j + (rem > a) as $w;
                    best = Some(Step {
                        n,
                        d: 0,
                        a: c as u128,
                        b: (t + 1) as u128,
                    });
                    s = t;
                }
                if t <= s / e {
                    // j + rem/b = p^n * (a/b). Compute convergents of rem/b.
                    let (mut l, mut r) = (b, rem);
                    let (mut g, mut d) = (0 as $w, 1 as $w);
                    let (mut f, mut h) = (1 as $w, 0 as $w);
                    let mut below = true;
                    let scale = t * e;
                    loop {
                        // d*r is at most b by the Euclidean invariant.
                        let dr = d * r;
                        let rad = if predecessor && n == 0 && d % 2 == 1 && h % 2 == 1 {
                            2
                        } else {
                            1
                        };
                        if dr <= rad * be + rad - 1
                            && (dr * e < rad * b || (below && dr * e == rad * b))
                        {
                            let c = j * d + h;
                            let v = scale * d * d;
                            best = Some(Step {
                                n,
                                d: d as u128,
                                a: (e * c * d).saturating_sub(rad) as u128,
                                b: v as u128,
                            });
                            s = v;
                            break;
                        }
                        let q = l / r;
                        (l, r) = (r, l - q * r);
                        (g, d) = (d, g + q * d);
                        if d >= (1 << ($bits / 2 + 1)) || scale > (s / (d * d)) {
                            break;
                        }
                        (f, h) = (h, f + q * h);
                        below = !below;
                    }
                }
                t *= p;
                n += 1;
                if t > s {
                    break;
                }
                let z = rem * p;
                j = j * p + z / b;
                rem = z % b;
            }
            best
        }
    };
}
generate!(word, u64, 56);
generate!(wide, u128, 120);

fn main() {
    let mut args: Vec<_> = env::args().collect();
    let predecessor = args.last().is_some_and(|a| a == "--predecessor");
    if predecessor {
        args.pop();
    }
    assert!(
        (3..=5).contains(&args.len()),
        "cover p E [output.bin] [max_steps] [--predecessor]"
    );
    let p: u128 = args[1].parse().unwrap();
    let e: u128 = args[2].parse().unwrap();
    assert!((2..=127).contains(&p) && (2..=127).contains(&e));
    assert!(!predecessor || (p == 2 && e >= 5));
    let mut out = args
        .get(3)
        .filter(|x| *x != "-")
        .map(|x| BufWriter::new(File::create(x).unwrap()));
    let cap = args.get(4).map_or(u64::MAX, |v| v.parse().unwrap());
    let (mut a, mut b) = (1u128, 2u128);
    let (mut i, mut count, mut max_bits, mut max_n, mut max_d) = (0u64, 0u64, 1, 0, 0);
    let clock = Instant::now();
    while a > 0 && i < cap {
        let mut best = None;
        if b < 1 << 56 {
            best = word(a as u64, b as u64, p as u64, e as u64, predecessor);
        }
        let w = best
            .or_else(|| wide(a, b, p, e, predecessor))
            .unwrap_or_else(|| panic!("No witness within 120 bits at step {i}, x={a}/{b}"));
        if let Some(o) = &mut out {
            record(o, w);
        }
        (a, b) = (w.a, w.b);
        i += 1;
        count += (w.d == 0) as u64;
        max_bits = max_bits.max(b.ilog2() + 1);
        max_d = max_d.max(w.d);
        max_n = max_n.max(w.n);
        if i % 10_000_000 == 0 {
            eprintln!(
                "{p} {e} {i} x={:.10} bits={max_bits} t={:.3}s",
                a as f64 / b as f64,
                clock.elapsed().as_secs_f64()
            );
        }
    }
    if let Some(o) = &mut out {
        o.flush().unwrap();
    }
    println!("p={p} E={e} complete={} steps={i} descent={count} approx={} bits={max_bits} max_n={max_n} max_d={max_d} x={a}/{b} time={:.3}s",a==0,i-count,clock.elapsed().as_secs_f64());
    if a != 0 {
        std::process::exit(1);
    }
}

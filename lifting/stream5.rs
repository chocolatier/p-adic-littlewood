// Shift between rational tails by streaming their continued fractions.
// See STREAM5.md. All stored quotients are positive, leading zero omitted.
// rustc --edition 2021 -O -C overflow-checks=yes lifting/stream5.rs -o .work/stream5
use std::env;
use std::fs;
use std::io::{self, Write};
use std::time::Instant;
type Word = u64;
fn digit(n: usize) -> Word {
    assert!(n > 0);
    match (n >> n.trailing_zeros()) & 7 {
        1 => 2,
        5 => 3,
        _ => 0,
    }
}
fn block(start: usize, len: usize) -> Word {
    (start + 1..=start + len).fold(0, |s, i| s * 5 + digit(i))
}
fn quot(a: u128, c: u128) -> u128 {
    if (a | c) >> 64 == 0 {
        ((a as Word) / (c as Word)) as u128
    } else {
        a / c
    }
}
fn shift(input: &[Word], out: &mut Vec<Word>, m: Word, w: Word) {
    assert!(w < m);
    let (mut a, mut b, mut c, mut d) = (m as u128, 0u128, w as u128, 1u128);
    out.clear();
    for &s in input {
        let t = s as u128;
        // On absorbing s, the two endpoint columns become s times
        // the old first plus the old second, then the old first.
        (a, b, c, d) = (a * t + b, a, c * t + d, c);
        while c != 0 && d != 0 {
            let h = quot(a, c);
            if h == 0 {
                break;
            }
            // Compare floor(b/d) with h without a second division.
            let Some(v) = h.checked_mul(d) else { break };
            if b < v || b - v >= d {
                break;
            }
            out.push(h.try_into().unwrap());
            (a, b, c, d) = (c, d, a - h * c, b - v);
        }
    }
    // The exact input ends at the first column, possibly infinity.
    while c != 0 {
        let h = quot(a, c);
        assert!(h > 0);
        out.push(h.try_into().unwrap());
        (a, c) = (c, a - h * c);
    }
    assert!(!out.is_empty() && *out.last().unwrap() > 1);
}
fn scan(input: &[Word], n: usize, t: usize, h: usize, threshold: Word) -> u64 {
    let modulus = 5u64.pow(h as u32);
    let mut prev = 1 % modulus;
    let mut cur = block(2 * n - t - h, h);
    let mut hits = 0;
    for (j, &q) in input.iter().enumerate() {
        if cur % 5 == 0 || q >= threshold.saturating_sub(2) {
            let mut gain = 1;
            let mut k = 0;
            while k < h && cur % (gain * 5) == 0 {
                gain *= 5;
                k += 1;
            }
            let upper = (q as u128 + 2) * (gain as u128);
            if upper >= threshold as u128 {
                println!("hit {n} {t} {j} {q} {k} {upper}");
                hits += 1;
            }
        }
        let next = if q <= Word::MAX / modulus - 1 {
            (prev + q * cur) % modulus
        } else {
            ((prev as u128 + q as u128 * cur as u128) % modulus as u128) as u64
        };
        prev = cur;
        cur = next;
    }
    hits
}

fn main() {
    let args: Vec<_> = env::args().collect();
    let get = |i: usize| args[i].parse::<usize>().unwrap();
    let n = get(1);
    let step = get(2);
    let threshold = get(3) as Word;
    let first = get(4);
    let last = get(5);
    let dump = args.get(7).is_some_and(|s| s == "dump");
    assert!(1 <= step && step <= 22 && first <= last && last <= n && n.is_power_of_two());
    let mut current: Vec<Word> = fs::read_to_string(&args[6])
        .unwrap()
        .split_whitespace()
        .map(|u| u.parse().unwrap())
        .collect();
    assert!(current.iter().all(|&q| q != 0) && *current.last().unwrap() > 1);
    let mut output = Vec::with_capacity(current.len() * 2);
    let mut count = 0u64;
    let mut hits = 0;
    let start = Instant::now();
    let mut t = first;
    loop {
        if dump {
            print!("cf {n} {t}");
            for u in &current {
                print!(" {u}");
            }
            println!();
        }
        count += current.len() as u64;
        if threshold > 0 {
            hits += scan(&current, n, t, (last - t).min(step - 1), threshold);
        }
        if (t - first) % (128 * step) == 0 || t + step > last {
            println!(
                "progress {n} {t} {count} {hits} {:.3}",
                start.elapsed().as_secs_f64()
            );
            io::stdout().flush().unwrap();
        }
        if t + step > last {
            break;
        }
        let w = block(2 * n - t - step, step);
        shift(&current, &mut output, 5u64.pow(step as u32), w);
        std::mem::swap(&mut current, &mut output);
        t += step;
    }
    println!("done {n} {first} {last} {count} {hits}");
}

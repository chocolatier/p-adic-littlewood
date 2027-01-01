// Projective lower bounds for the paired residue equation, by min-plus DP.
// See ProjectiveMasks.md for why the extra cap is needed in characteristic zero.
// rustc --edition 2021 -O -C overflow-checks=yes lifting/projective_masks5.rs -o projective_masks5
// ./projective_masks5 11 48
use std::env;

fn main() {
    let mut args = env::args().skip(1);
    let p: usize = args.next().unwrap_or("11".into()).parse().unwrap();
    let depth: usize = args.next().unwrap_or("48".into()).parse().unwrap();
    assert!([3, 5, 7, 11].contains(&p) && (3..=60).contains(&depth));
    let p2 = p * p;
    let n = p2 * p2;
    let half = (p + 1) / 2;
    let a = 5 * half % p;
    let unpack = |i: usize| (i % p, i / p % p, i / p2 % p, i / (p * p2));
    let pack = |x, y, z, t| x % p + (y % p) * p + (z % p) * p2 + (t % p) * (p * p2);
    // delta=(x0,y0,x2,y2) determines (x1,y1,x3,y3).
    let mut right = Vec::new();
    let mut ray = Vec::new();
    for delta in 0..n {
        let (x, u, z, w) = unpack(delta);
        let y = (u + a * z) % p;
        let t = (w + p2 - a * x) % p;
        let odd = pack(y, z + p2 - a * t, t, p - x + a * y);
        let (_, s, _, v) = unpack(odd);
        let xx = [x, y, z, t, p - x, p - y];
        for (j, b) in [u, s, w, v].into_iter().enumerate() {
            assert_eq!((2 * b + 5 * xx[j + 2]) % p, 2 * xx[j + 1] % p);
        }
        right.push(odd);
        // One representative per nonzero projective difference.
        if [x, u, z, w].into_iter().find(|&c| c != 0) == Some(1) {
            ray.push(delta);
        }
    }
    assert_eq!(ray.len() * (p - 1), n - 1);
    // Each child groups its four positions by parity for the next step.
    let mut two = vec![0; p2 * p2];
    for j in 0..p2 {
        let (x, u) = (j % p, j / p);
        for i in 0..p2 {
            let (b, c) = (i % p, i / p);
            two[j * p2 + i] = pack((b + x) * half, c + u, (b + p - x) * half, c + p - u);
        }
    }
    // On passing to a child, divide pair sums and differences by two
    // for the first coordinate. The new second-coordinate scale doubles.
    let mut scale = vec![0; n * p];
    for i in 0..n {
        let (x, y, z, t) = unpack(i);
        for k in 1..p {
            scale[i * p + k] = pack(x * k, y * k, z * k, t * k);
        }
    }
    let rows = ray.len();
    let count = 1 + rows * (n + 1);
    let mut norm = vec![(0usize, 0usize); n];
    for (u, &v) in ray.iter().enumerate() {
        for k in 1..p {
            norm[scale[v * p + k]] = (u + 1, (1..p).find(|s| s * k % p == 1).unwrap());
        }
    }
    let code = |i: usize, j: usize| -> usize {
        if i == 0 {
            return norm[j].0;
        }
        let (a, b) = norm[i];
        (a - 1) * n + 1 + rows + scale[j * p + b]
    };
    let child = |idx: usize, delta: usize| -> usize {
        let s = two[(delta % p2) * p2 + idx % p2];
        let t = two[(delta / p2) * p2 + idx / p2];
        code(s, t)
    };
    let wt = |j: usize| -> u64 { (j % p2 != 0) as u64 + (j / p2 != 0) as u64 };
    let mut w = vec![0u64; count];
    let mut nxt = w.clone();
    for &i in &ray {
        w[code(0, i)] = wt(i);
        for j in 0..n {
            w[code(i, j)] = wt(i) + wt(j);
        }
    }
    println!(
        "prime {p}, {} nonzero projective states",
        (n * n - 1) / (p - 1)
    );
    println!("depth   min_weight   first_activation   ratio_lower   ratio_upper   visited");
    for h in 3..=depth {
        let cap = ray
            .iter()
            .map(|&d| w[child(0, d)] + w[child(0, right[d])])
            .min()
            .unwrap();
        let mut visited = 0usize;
        // Zero differences are already invariant under common scaling.
        let zero: Vec<u64> = (0..n).map(|i| w[child(i, 0)]).collect();
        for &i in &ray {
            nxt[code(0, i)] = zero[i].min(cap);
            let base = code(i, 0);
            let row = &mut nxt[base..base + n];
            for (v, &x) in row.iter_mut().zip(&zero) {
                *v = cap.min(x + zero[i]);
            }
        }
        // A nonzero difference may be scaled to a ray if BOTH parent
        // components are scaled too. Sweep all of them and store the
        // minimum in the projective slot for the combined parent.
        let mut rv = Vec::<(u64, usize)>::with_capacity(n);
        for &d in &ray {
            rv.clear();
            for j in 0..n {
                rv.push((w[child(j, right[d])], j));
            }
            rv.sort_unstable_by_key(|e| e.0);
            for i in 0..n {
                let t = w[child(i, d)];
                if t + rv[0].0 >= cap {
                    continue;
                }
                for &(u, j) in &rv {
                    if u + t >= cap {
                        break;
                    }
                    let idx = code(i, j);
                    nxt[idx] = nxt[idx].min(t + u);
                    visited += 1;
                }
            }
        }
        let mut lo = (u64::MAX, 1u64);
        let mut hi = (0u64, 1u64);
        let mut minw = cap;
        for (&prev, &best) in w[1..].iter().zip(&nxt[1..]) {
            if (best as u128) * (lo.1 as u128) < (prev as u128) * (lo.0 as u128) {
                lo = (best, prev);
            }
            if (best as u128) * (hi.1 as u128) > (prev as u128) * (hi.0 as u128) {
                hi = (best, prev);
            }
            minw = minw.min(best);
        }
        assert!(minw > 0 && nxt[0] == 0 && cap <= (1u64 << h));
        if p == 11 {
            let expected = [
                0, 0, 0, 6, 10, 15, 23, 38, 61, 99, 160, 259, 418, 675, 1088, 1758, 2839,
            ];
            if h < expected.len() {
                assert_eq!(cap, expected[h]);
            }
            if h == 48 {
                assert!(lo.0 as u128 * 100000 >= lo.1 as u128 * 161503);
                assert_eq!(minw, 4965454517);
            }
        }
        println!(
            "{h:3} {minw:14} {cap:16} {:13.9} {:13.9} {visited:13}",
            lo.0 as f64 / lo.1 as f64,
            hi.0 as f64 / hi.1 as f64
        );
        if h == depth {
            println!("minimum ratio {}/{}", lo.0, lo.1);
        }
        std::mem::swap(&mut nxt, &mut w);
    }
}

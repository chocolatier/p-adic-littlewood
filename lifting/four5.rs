//! All solutions with at most four nonzeros for the 13 checks at shift 24395.
//! Build with rustc -O lifting/four5.rs -o four5. Input from four5.py.
use std::{collections::HashMap, env, fs};

const D: usize = 13;
const ONE: u64 = ((1u64 << (4 * D)) - 1) / 15;
type Col = [i64; D];
type Sparse = Vec<(usize, i64)>;

fn pack(v: &Col) -> u64 {
    v.iter()
        .enumerate()
        .map(|(j, x)| (x.rem_euclid(5) as u64) << (4 * j))
        .sum()
}
fn reduce(t: u64) -> u64 {
    t - 5 * (((t + 3 * ONE) & (8 * ONE)) >> 3)
}
fn sub(x: u64, y: u64) -> u64 {
    reduce(x + 5 * ONE - y)
}
fn add(x: u64, y: u64) -> u64 {
    reduce(x + y)
}
fn decode(i: usize) -> (usize, i64) {
    (i / 4, (i % 4 + 1) as i64)
}

fn counts(set: &[Sparse]) -> [usize; 5] {
    let mut a = [0; 5];
    for v in set {
        a[v.len()] += 1;
    }
    a
}

struct Search {
    sig: Vec<u64>,
    single: HashMap<u64, Vec<usize>>,
}
impl Search {
    fn new(cols: &[Col]) -> Self {
        let mut sig = Vec::new();
        let mut single = HashMap::<u64, Vec<usize>>::new();
        for w in cols {
            let a = pack(w);
            let mut t = 0;
            for _ in 1..5 {
                t = add(t, a);
                single.entry(t).or_default().push(sig.len());
                sig.push(t);
            }
            assert_eq!(0, add(t, a));
        }
        assert!(sig.len() < 65536);
        Self { sig, single }
    }
    fn initial(&self, goal: u64) -> Vec<Sparse> {
        assert_ne!(goal, 0);
        assert!(!self.single.contains_key(&goal));
        let n = self.sig.len() / 4;
        let mut out = Vec::new();
        // Maintain exactly the pairs of nonzero terms strictly before k.
        // Each stored pair contains two 16-bit single indices.
        let mut heads = vec![u32::MAX; 1 << 22];
        let mut nodes = Vec::<(u32, u32)>::with_capacity(8 * n * (n - 1));
        let bucket = |key: u64| (key.wrapping_mul(0x9e3779b97f4a7c15) >> 42) as usize;
        for k in 0..n {
            for t in 4 * k..4 * k + 4 {
                let rem = sub(goal, self.sig[t]);
                if let Some(xs) = self.single.get(&rem) {
                    for &u in xs {
                        if u / 4 > k {
                            out.push(vec![decode(t), decode(u)]);
                        }
                    }
                }
                // No fourth term, or a fourth term at any position l>k.
                for u in 4 * k + 3..self.sig.len() {
                    let trip = u == 4 * k + 3;
                    let rest = if trip { rem } else { sub(rem, self.sig[u]) };
                    let mut v = heads[bucket(rest)];
                    while v != u32::MAX {
                        let (next, pair) = nodes[v as usize];
                        let a = (pair >> 16) as usize;
                        let b = (pair & 65535) as usize;
                        if add(self.sig[a], self.sig[b]) == rest {
                            let mut z = vec![decode(a), decode(b), decode(t)];
                            if !trip {
                                z.push(decode(u));
                            }
                            out.push(z);
                        }
                        v = next;
                    }
                }
            }
            for a in 0..4 * k {
                for b in 4 * k..4 * k + 4 {
                    let h = bucket(add(self.sig[a], self.sig[b]));
                    nodes.push((heads[h], ((a as u32) << 16) | (b as u32)));
                    heads[h] = (nodes.len() - 1) as u32;
                }
            }
        }
        assert_eq!(nodes.len(), 8 * n * (n - 1));
        out
    }

    fn lift(&self, cols: &[Col], target: &Col, m: i64, src: &[Sparse]) -> Vec<Sparse> {
        let mut out = Vec::new();
        for prev in src {
            let mut rem = *target;
            for &(i, c) in prev {
                for j in 0..D {
                    rem[j] -= cols[i][j] * c;
                }
            }
            for x in &mut rem {
                assert_eq!(*x % m, 0);
                *x = (*x / m).rem_euclid(5);
            }
            if prev.len() == 4 {
                full(cols, prev, rem, m, &mut out);
                continue;
            }
            assert!(prev.len() >= 2);
            let mut z = prev.clone();
            let act = |i: usize| prev.iter().any(|&(j, _)| i / 4 == j);
            for mut t in 0..5usize.pow(prev.len() as u32) {
                let mut s = pack(&rem);
                for (j, &(i, c)) in prev.iter().enumerate() {
                    let a = t % 5;
                    t /= 5;
                    if a > 0 {
                        s = sub(s, self.sig[4 * i + a - 1]);
                    }
                    z[j].1 = c + m * a as i64;
                }
                if s == 0 {
                    out.push(z.clone());
                }
                if let Some(xs) = self.single.get(&s) {
                    for &u in xs {
                        if !act(u) {
                            let (j, b) = decode(u);
                            let mut v = z.clone();
                            v.push((j, m * b));
                            v.sort_unstable();
                            out.push(v);
                        }
                    }
                }
                if prev.len() == 2 {
                    for i in 0..self.sig.len() {
                        if act(i) {
                            continue;
                        }
                        if let Some(xs) = self.single.get(&sub(s, self.sig[i])) {
                            for &j in xs {
                                if j / 4 > i / 4 && !act(j) {
                                    let mut v = z.clone();
                                    for p in [i, j] {
                                        let (k, b) = decode(p);
                                        v.push((k, m * b));
                                    }
                                    v.sort_unstable();
                                    out.push(v);
                                }
                            }
                        }
                    }
                }
            }
        }
        out
    }
}

// With all four positions occupied, solve the remaining digit plane
// by elimination over F_5 and enumerate every free variable.
fn full(cols: &[Col], prev: &Sparse, rem: Col, m: i64, out: &mut Vec<Sparse>) {
    let mut a = [[0i64; 5]; D];
    for j in 0..D {
        for k in 0..4 {
            a[j][k] = cols[prev[k].0][j].rem_euclid(5);
        }
        a[j][4] = rem[j];
    }
    let mut row = 0;
    let mut piv = [D; 4];
    for k in 0..4 {
        if let Some(i) = (row..D).find(|&i| a[i][k] != 0) {
            a.swap(row, i);
            let inv = [0, 1, 3, 2, 4][a[row][k] as usize];
            for b in k..5 {
                a[row][b] = a[row][b] * inv % 5;
            }
            for h in 0..D {
                let f = a[h][k];
                if h != row && f != 0 {
                    for b in k..5 {
                        a[h][b] = (a[h][b] - f * a[row][b]).rem_euclid(5);
                    }
                }
            }
            piv[k] = row;
            row += 1;
        }
    }
    if (row..D).any(|i| a[i][4] != 0) {
        return;
    }
    for mut t in 0..5usize.pow((4 - row) as u32) {
        let mut x = [0; 4];
        for k in 0..4 {
            if piv[k] == D {
                x[k] = (t % 5) as i64;
                t /= 5;
            }
        }
        for k in 0..4 {
            if piv[k] != D {
                let r = a[piv[k]];
                x[k] = (r[4] - (0..4).map(|b| r[b] * x[b]).sum::<i64>()).rem_euclid(5);
            }
        }
        out.push((0..4).map(|k| (prev[k].0, prev[k].1 + m * x[k])).collect());
    }
}

fn check(cols: &[Col], target: &Col, m: i64, set: &mut [Sparse]) {
    set.sort_unstable();
    assert!(set.windows(2).all(|v| v[0] != v[1]));
    for v in set.iter() {
        assert!(v.len() <= 4 && v.windows(2).all(|z| z[0].0 < z[1].0));
        assert!(v.iter().all(|&(_, a)| a > 0 && a < m));
        for j in 0..D {
            assert_eq!(
                (target[j] - v.iter().map(|&(i, a)| cols[i][j] * a).sum::<i64>()) % m,
                0
            );
        }
    }
}

fn main() {
    let file = fs::read_to_string(env::args().nth(1).expect("input from four5.py")).unwrap();
    let mut src = file.split_whitespace().map(|s| s.parse::<i64>().unwrap());
    let n = src.next().unwrap() as usize;
    let max = src.next().unwrap();
    assert_eq!(n, 969);
    assert!((125..=9765625).contains(&max));
    let mut save = Vec::<Sparse>::new();
    for kind in ["raw", "carry"] {
        let mut col = || std::array::from_fn::<i64, D, _>(|_| src.next().unwrap());
        let target = col();
        let cols: Vec<_> = (0..n).map(|_| col()).collect();
        assert!(target
            .iter()
            .chain(cols.iter().flatten())
            .all(|&x| x >= 0 && x < max));
        let search = Search::new(&cols);
        let mut set = if kind == "raw" {
            let v = search.initial(pack(&target));
            save = v.clone();
            v
        } else {
            for v in &mut save {
                for (_, a) in v {
                    *a = 5 - *a;
                }
            }
            std::mem::take(&mut save)
        };
        let mut m = 5;
        loop {
            check(&cols, &target, m, &mut set);
            println!("{kind} mod {m}: {:?} (weights 0 to 4)", counts(&set));
            if set.len() <= 12 {
                for v in &set {
                    println!(
                        "  {:?}",
                        v.iter().map(|&(i, a)| (i + 1, a)).collect::<Sparse>()
                    );
                }
            }
            if m == max || set.is_empty() {
                break;
            }
            set = search.lift(&cols, &target, m, &set);
            m *= 5;
        }
    }
    assert!(src.next().is_none());
}

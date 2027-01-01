//! A synchronized three-arm test. The first arm emits regular CF digits.
//! The other two only recognize the common input. Their deterministic
//! automata may be minimized, but the emitting arm's edges are never merged.
use super::{id, mul, Graph, Machine, STATES};
use std::collections::HashMap;

const DEAD: u32 = u32::MAX;

struct Guard {
    k: Vec<usize>,
    next: Vec<Vec<u32>>,
}

fn kernel(code: [i64; 4], depth: usize) -> usize {
    // Choose a primitive row, normalizing an odd coordinate to one.
    let [a, b, c, d] = code;
    let (u, v) = if (a | b) & 1 != 0 { (a, b) } else { (c, d) };
    let n = 1i64 << depth;
    let w = if v & 1 == 1 { v } else { u };
    assert!(w & 1 == 1);
    let inv = (1..n)
        .step_by(2)
        .find(|x| (w * x).rem_euclid(n) == 1)
        .unwrap();
    let rest = if v & 1 == 1 { u } else { v };
    let t = (rest * inv).rem_euclid(n) as usize;
    let k = if u & 1 == 0 {
        0
    } else if v & 1 == 0 {
        1
    } else {
        2
    };
    k * (n as usize / 2) + t / 2
}

// For each residue of depth h construct a recognizer of the words that
// can be read by the h uncompressed transducers from this residue. States
// are subsets of tuples. An optional weaker start groups only by parity.
fn determinize(c: u8, m: &Machine, depth: usize, parity: bool) -> Guard {
    let width = 1usize << (depth - 1);
    let mut g = Graph::initial(c / 2, 6);
    let mut products = vec![STATES[6]];
    for _ in 0..depth {
        let mut p = Vec::new();
        for (&s, &r) in g.states.iter().zip(products.iter()) {
            for j in 0..6 {
                if m.legal(s as usize, j) {
                    p.push(mul(STATES[j], r));
                }
            }
        }
        g = g.lift(m);
        assert_eq!(g.states.len(), p.len());
        products = p;
    }
    for (t, w) in g.states.iter_mut().zip(&products) {
        *t = kernel(*w, if parity { 1 } else { depth })
            .try_into()
            .unwrap();
    }
    g = g.trim();
    let breadth = if parity { 1 } else { width };
    let mut starts = vec![Vec::new(); 3 * breadth];
    for (i, &r) in g.states.iter().enumerate() {
        starts[r as usize].push(id(i));
    }
    let mut sets = Vec::new();
    let mut known = HashMap::new();
    for v in starts {
        if !v.is_empty() {
            known.insert(v.clone(), id(sets.len()));
            sets.push(v);
        }
    }
    let mut guard = Guard {
        k: Vec::new(),
        next: Vec::new(),
    };
    let mut i = 0;
    while i < sets.len() {
        assert!(sets.len() <= 250000, "guard budget exceeded, inconclusive");
        let mut by_digit = vec![Vec::new(); (c / 2 + 1) as usize];
        let r = g.states[sets[i][0] as usize];
        for &x in &sets[i] {
            assert_eq!(g.states[x as usize], r);
            for e in g.row(x as usize) {
                by_digit[e.input() as usize].push(e.to);
            }
        }
        guard.k.push(r as usize / breadth);
        let mut next = vec![DEAD; by_digit.len()];
        for (a, mut vs) in by_digit.into_iter().enumerate() {
            if vs.is_empty() {
                continue;
            }
            vs.sort_unstable();
            vs.dedup();
            let j = known.entry(vs.clone()).or_insert_with(|| {
                let j = id(sets.len());
                sets.push(vs);
                j
            });
            next[a] = *j;
        }
        guard.next.push(next);
        i += 1;
    }
    guard
}

impl Guard {
    fn minimize(self) -> Guard {
        // Initial partition by first kernel. Missing successors lead to
        // a separate rejecting state, which is not emitted as a vertex.
        let mut cls: Vec<_> = self.k.iter().map(|&k| id(k)).collect();
        loop {
            let mut map = HashMap::new();
            let mut nxt = Vec::new();
            let mut g = Guard {
                k: Vec::new(),
                next: Vec::new(),
            };
            for i in 0..cls.len() {
                let vals: Vec<_> = self.next[i]
                    .iter()
                    .map(|&j| if j == DEAD { j } else { cls[j as usize] })
                    .collect();
                let v = map.entry((self.k[i], vals.clone())).or_insert_with(|| {
                    let j = id(g.k.len());
                    g.k.push(self.k[i]);
                    g.next.push(vals);
                    j
                });
                nxt.push(*v);
            }
            if nxt == cls {
                return g;
            }
            cls = nxt;
        }
    }

    fn product(&self, c: u8, m: &Machine, budget: usize) -> Graph {
        let primary = Graph::initial(c / 2, 6).lift(m).trim();
        let mut by_kernel: [Vec<usize>; 3] = Default::default();
        let mut rank = Vec::new();
        for (i, &k) in self.k.iter().enumerate() {
            rank.push(by_kernel[k].len());
            by_kernel[k].push(i);
        }
        let width = |k: usize| by_kernel[k % 3].len();
        let mut n = 0;
        let mut base = Vec::new();
        for &s in &primary.states {
            let k = s as usize / 2;
            base.push(n);
            n += width(k + 1) * width(k + 2);
        }
        assert!(
            n < budget && n < 50_000_000,
            "synchronized start too large, inconclusive"
        );
        let mut out = Graph {
            words: primary.words.clone(),
            states: Vec::with_capacity(n),
            starts: Vec::with_capacity(n + 1),
            edges: Vec::new(),
        };
        for (v, &s) in primary.states.iter().enumerate() {
            let k = s as usize / 2;
            assert_eq!(out.states.len(), base[v]);
            for &b in &by_kernel[(k + 1) % 3] {
                for &d in &by_kernel[(k + 2) % 3] {
                    out.starts.push(id(out.edges.len()));
                    out.states.push(s);
                    for e in primary.row(v) {
                        let a = e.input() as usize;
                        let (b1, d1) = (self.next[b][a], self.next[d][a]);
                        if b1 == DEAD || d1 == DEAD {
                            continue;
                        }
                        let y = e.to as usize;
                        let t = primary.states[y] as usize / 2;
                        let (mut i, mut j) = (b1 as usize, d1 as usize);
                        if self.k[i] != (t + 1) % 3 {
                            std::mem::swap(&mut i, &mut j);
                        }
                        assert_eq!((self.k[i], self.k[j]), ((t + 1) % 3, (t + 2) % 3));
                        let to = base[y] + rank[i] * width(t + 2) + rank[j];
                        out.edges.push(e.updated(id(to), id(e.label())));
                    }
                }
            }
        }
        out.starts.push(id(out.edges.len()));
        out.trim()
    }
}

pub(super) fn start(c: u8, m: &Machine, depth: usize, parity: bool, budget: usize) -> Graph {
    assert!((1..=7).contains(&depth) && (4..=60).contains(&c));
    let raw = determinize(c, m, depth, parity);
    let n = raw.k.len();
    let d = raw.minimize();
    let g = d.product(c, m, budget);
    eprintln!(
        "guard depth={depth} C={c} initial_states={n} reduced={} V={} E={}",
        d.k.len(),
        g.states.len(),
        g.edges.len()
    );
    g
}

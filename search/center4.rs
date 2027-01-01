//! Necessary language for three simultaneous directions through depth two.
//! The 8 choices of a central triple of lines mod 4 are transported exactly.
//! A selected continued-fraction doubling arm starts in one of those lines.
use super::{h, id, mul, Edge, Graph, Machine, STATES};

// Each consecutive pair lifts one of the three lines mod 2.
const LINES: [(i64, i64); 6] = [(1, 0), (1, 2), (1, 1), (1, 3), (0, 1), (2, 1)];

fn indices(triple: usize) -> impl Iterator<Item = usize> {
    (0..3).map(move |j| 2 * j + ((triple >> j) & 1))
}
fn shift(triple: usize, a: u8) -> usize {
    // At the next cut, v -> H(a)^(-1) v. Enumerate images by testing
    // proportionality after multiplying the candidate by H(a).
    let [aa, bb, cc, dd] = h(a);
    let mut next = 0;
    let mut seen = 0;
    for i in indices(triple) {
        let (x, y) = LINES[i];
        let mut found = None;
        for (j, &(u, v)) in LINES.iter().enumerate() {
            if ((aa * u + bb * v) * y - (cc * u + dd * v) * x) % 4 == 0 {
                assert!(found.replace(j).is_none());
            }
        }
        let j = found.unwrap();
        next |= (j & 1) << (j / 2);
        seen |= 1 << (j / 2);
    }
    assert_eq!(seen, 7);
    next
}
fn position(triple: usize, prior: u8, permitted: u8) -> u32 {
    id(9 * triple + (3 * prior + permitted) as usize)
}

// A neighboring digit a contributes at least floor(4/(a+1)).
// This is 2 precisely for a=1, 1 for a=2,3, and 0 for a>=4.
fn language(c: u8) -> Graph {
    assert!((4..=60).contains(&c));
    let mut g = Graph {
        states: Vec::new(),
        starts: Vec::new(),
        edges: Vec::new(),
        words: (1..=c / 2).map(|a| vec![a]).collect(),
    };
    for k in 0..8 {
        for prior in 0..=2 {
            for bound in 0..=2 {
                assert_eq!(position(k, prior, bound), id(g.states.len()));
                g.starts.push(id(g.edges.len()));
                g.states.push(6);
                for a in 1..=c / 2 {
                    let q = 4 / (a + 1);
                    let cost = 2 * a + (prior == 2) as u8;
                    if q > bound || cost > c {
                        continue;
                    }
                    let mut permitted = if cost == c { 1 } else { 2 };
                    if k & 1 == 0 {
                        // This triple contains the kernel line (1,0) mod 4.
                        if 4 * a + prior > c {
                            continue;
                        }
                        permitted = permitted.min(c - 4 * a - prior);
                    }
                    g.edges.push(Edge {
                        to: position(shift(k, a), q, permitted),
                        word: (a - 1) as u32,
                    });
                }
            }
        }
    }
    g.starts.push(id(g.edges.len()));
    g
}

pub(super) fn start(c: u8, m: &Machine) -> Graph {
    assert_eq!(m.mats, STATES[..6]);
    let base = language(c);
    let first = base.lift(m);
    let second = first.lift(m);
    let mut out = Graph {
        states: second.states.clone(),
        words: second.words.clone(),
        starts: Vec::new(),
        edges: Vec::new(),
    };
    let mut v = 0;
    for (z, &tag) in first.states.iter().enumerate() {
        let triple = z / 6 / 9;
        for a in 0..6 {
            if !m.legal(tag as usize, a) {
                continue;
            }
            assert_eq!(second.states[v], a as u16);
            out.starts.push(id(out.edges.len()));
            let [i, j, k, l] = mul(STATES[a], STATES[tag as usize]);
            // The product has determinant +/-4 and rank one mod 2.
            // Its kernel mod 4 is exactly the line of the selected arm.
            if indices(triple).any(|t| {
                let (x, y) = LINES[t];
                (i * x + j * y) % 4 == 0 && (k * x + l * y) % 4 == 0
            }) {
                out.edges.extend_from_slice(second.row(v));
            }
            v += 1;
        }
    }
    assert_eq!(v, out.states.len());
    out.starts.push(id(out.edges.len()));
    out.trim()
}

//! Successive multiplication by a prime on regular continued fractions.
//! Default: the explicit six-state table for 2. Use --table for transducer.py.
//! A graph vertex remembers the final transducer state. Each edge represents
//! one original input digit and carries the word at the latest doubling level.
//! No projection merges vertices. No external crates. Build with overflow checks.
use std::{collections::HashMap, env, time::Instant};
mod center4;
mod components;
mod fold;
mod profiles;
mod star;

type Mat = [i64; 4];
const STATES: [Mat; 7] = [
    [2, 0, 0, 1],
    [2, 1, 0, 1],
    [1, 0, 0, 2],
    [1, 0, -1, 2],
    [2, 0, 1, 1],
    [1, 1, 1, -1],
    [1, 0, 0, 1],
];
fn mul([a, b, c, d]: Mat, [e, f, g, h]: Mat) -> Mat {
    [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h]
}
fn h(a: u8) -> Mat {
    [a.into(), 1, 1, 0]
}

// All choices before imposing the cap. A final choice on a word may be
// resolved by the first symbol in a later, nonempty output word.
fn one(i: usize, a: u8) -> Vec<(usize, Vec<u8>)> {
    assert!(a >= 1);
    let r = match i {
        0 | 1 => vec![(2, vec![2 * a + i as u8]), (3, vec![2 * a + i as u8 + 1])],
        2 if a >= 2 => vec![(4 * (a % 2) as usize, vec![a / 2])],
        2 => vec![],
        3 if a == 1 => vec![(5, vec![])],
        3 => vec![],
        4 | 5 => {
            let mut w = if i == 4 { vec![1] } else { vec![] };
            let j = match a {
                1 => 1,
                2 => {
                    w.push(2);
                    5
                }
                _ => {
                    w.extend([1, (a - 1) / 2]);
                    4 * ((a - 1) % 2) as usize
                }
            };
            vec![(j, w)]
        }
        _ => unreachable!(),
    };
    for (j, w) in &r {
        let prod = w.iter().rev().fold(STATES[*j], |m, &b| mul(h(b), m));
        assert_eq!(mul(STATES[i], h(a)), prod);
        assert!(w.iter().all(|&b| b >= 1));
    }
    r
}

struct Machine {
    prime: i64,
    cap: u8,
    mats: Vec<Mat>,
    moves: Vec<Vec<Vec<(usize, Vec<u8>)>>>,
}
impl Machine {
    fn doubling(cap: u8) -> Self {
        Self::binary_caps(cap, cap)
    }
    fn binary_caps(input: u8, cap: u8) -> Self {
        assert!(input <= 120 && cap > 0);
        let moves = (0..6)
            .map(|i| {
                (0..=input)
                    .map(|d| {
                        if d == 0 {
                            return Vec::new();
                        }
                        one(i, d)
                            .into_iter()
                            .filter(|(_, w)| w.iter().all(|&b| b <= cap))
                            .collect()
                    })
                    .collect()
            })
            .collect();
        Self {
            prime: 2,
            cap,
            mats: STATES[..6].to_vec(),
            moves,
        }
    }
    fn read(path: &str) -> Self {
        let source = std::fs::read_to_string(path).unwrap();
        let mut tokens = source.split_whitespace().map(|t| t.parse::<i64>().unwrap());
        let mut read = || tokens.next().unwrap();
        let prime = read();
        let cap = u8::try_from(read()).unwrap();
        let n = usize::try_from(read()).unwrap();
        let r = usize::try_from(read()).unwrap();
        assert!(prime >= 2 && (2..prime).all(|d| prime % d != 0));
        assert!(n > 0 && n < 65535);
        let mats: Vec<Mat> = (0..n).map(|_| [read(), read(), read(), read()]).collect();
        assert_eq!(mats[0], [prime, 0, 0, 1]);
        for &[a, b, c, d] in &mats {
            assert_eq!((a * d - b * c).abs(), prime);
        }
        let mut moves = vec![vec![Vec::new(); cap as usize + 1]; n];
        for _ in 0..r {
            let i = usize::try_from(read()).unwrap();
            let digit = u8::try_from(read()).unwrap();
            assert!(digit > 0 && digit <= cap);
            let j = usize::try_from(read()).unwrap();
            let len = usize::try_from(read()).unwrap();
            let word: Vec<u8> = (0..len).map(|_| u8::try_from(read()).unwrap()).collect();
            assert!(word.iter().all(|&v| v > 0 && v <= cap));
            assert_eq!(
                mul(mats[i], h(digit)),
                word.iter().rev().fold(mats[j], |m, &b| mul(h(b), m))
            );
            moves[i][digit as usize].push((j, word));
        }
        assert!(tokens.next().is_none());
        Self {
            prime,
            cap,
            mats,
            moves,
        }
    }
    fn legal(&self, i: usize, j: usize) -> bool {
        i == self.mats.len()
            || mul(self.mats[j], self.mats[i])
                .iter()
                .any(|u| u % self.prime != 0)
    }
}

#[derive(Copy, Clone)]
struct Edge {
    to: u32,
    word: u32,
}
// Keep the original input digit in the high byte throughout every lift.
// The low three bytes index the current output dictionary.
impl Edge {
    fn label(self) -> usize {
        (self.word & 0x00ff_ffff) as usize
    }
    fn input(self) -> u8 {
        (self.word >> 24) as u8
    }
    fn updated(self, to: u32, label: u32) -> Self {
        assert!(label < (1 << 24));
        Self {
            to,
            word: (self.word & 0xff00_0000) | label,
        }
    }
}
struct Graph {
    states: Vec<u16>,
    starts: Vec<u32>,
    edges: Vec<Edge>,
    words: Vec<Vec<u8>>,
}
fn id(i: usize) -> u32 {
    i.try_into().expect("32-bit index limit reached")
}
fn intern(v: &mut Vec<Vec<u8>>, map: &mut HashMap<Vec<u8>, u32>, w: Vec<u8>) -> u32 {
    *map.entry(w.clone()).or_insert_with(|| {
        v.push(w);
        id(v.len() - 1)
    })
}
impl Graph {
    fn initial(c: u8, sentinel: u16) -> Self {
        Self {
            states: vec![sentinel],
            starts: vec![0, c.into()],
            edges: (0..c)
                .map(|w| Edge {
                    to: 0,
                    word: u32::from(w) | ((u32::from(w) + 1) << 24),
                })
                .collect(),
            words: (1..=c).map(|a| vec![a]).collect(),
        }
    }
    fn row(&self, i: usize) -> &[Edge] {
        &self.edges[self.starts[i] as usize..self.starts[i + 1] as usize]
    }
    fn lift(&self, machine: &Machine) -> Self {
        let n = machine.mats.len();
        let mut words = Vec::new();
        let mut map = HashMap::new();
        // Compute all possible readings of every distinct word, including
        // empty ones. The cap applies to every newly emitted digit.
        let table: Vec<Vec<Vec<(usize, u32)>>> = self
            .words
            .iter()
            .map(|w| {
                (0..n)
                    .map(|i| {
                        let mut active = vec![(i, Vec::new())];
                        for &a in w {
                            let mut new = Vec::new();
                            for (j, pre) in active {
                                for (k, tail) in &machine.moves[j][a as usize] {
                                    let mut out = pre.clone();
                                    out.extend_from_slice(tail);
                                    new.push((*k, out));
                                }
                            }
                            active = new;
                        }
                        active
                            .into_iter()
                            .map(|(j, o)| (j, intern(&mut words, &mut map, o)))
                            .collect()
                    })
                    .collect()
            })
            .collect();
        let mut pos = vec![vec![usize::MAX; n]; n + 1];
        let mut choices = vec![Vec::new(); n + 1];
        for i in 0..=n {
            for j in 0..n {
                if machine.legal(i, j) {
                    pos[i][j] = choices[i].len();
                    choices[i].push(j);
                }
            }
        }
        let mut size = 0;
        let base: Vec<_> = self
            .states
            .iter()
            .map(|&s| {
                let idx = id(size);
                size += choices[s as usize].len();
                idx
            })
            .collect();
        id(size);
        let mut states = Vec::with_capacity(size);
        let mut starts = Vec::with_capacity(size + 1);
        let mut edges = Vec::with_capacity(4 * self.edges.len());
        for (u, &last) in self.states.iter().enumerate() {
            for &i in &choices[last as usize] {
                starts.push(id(edges.len()));
                states.push(i as u16);
                for e in self.row(u) {
                    let v = e.to as usize;
                    for &(j, w) in &table[e.label()][i] {
                        let k = pos[self.states[v] as usize][j];
                        if k != usize::MAX {
                            edges.push(e.updated(base[v] + id(k), w));
                        }
                    }
                }
            }
        }
        starts.push(id(edges.len()));
        assert_eq!(states.len(), size);
        Self {
            states,
            starts,
            edges,
            words,
        }
    }
    // First delete sources. Then delete sinks, which cannot create a new
    // source in the remainder. Rebuild a densely numbered graph.
    fn trim(self) -> Self {
        let n = self.states.len();
        let mut degree = vec![0u32; n];
        for e in &self.edges {
            degree[e.to as usize] += 1;
        }
        let mut stack: Vec<u32> = (0..n).filter(|&i| degree[i] == 0).map(id).collect();
        while let Some(v) = stack.pop() {
            for e in self.row(v as usize) {
                let d = &mut degree[e.to as usize];
                *d -= 1;
                if *d == 0 {
                    stack.push(e.to);
                }
            }
        }
        let mut offsets = Vec::with_capacity(n + 1);
        let mut total = 0u32;
        for &k in &degree {
            total += k;
            offsets.push(total);
        }
        offsets.push(total);
        let mut pred = vec![0u32; total as usize];
        for (i, d) in degree.iter_mut().enumerate() {
            if *d == 0 {
                continue;
            }
            let row = self.row(i);
            *d = id(row.len());
            if *d == 0 {
                stack.push(id(i));
            }
            for e in row {
                let end = &mut offsets[e.to as usize];
                *end -= 1;
                pred[*end as usize] = id(i);
            }
        }
        while let Some(v) = stack.pop() {
            let v = v as usize;
            for &i in &pred[offsets[v] as usize..offsets[v + 1] as usize] {
                let d = &mut degree[i as usize];
                *d -= 1;
                if *d == 0 {
                    stack.push(i);
                }
            }
        }
        drop(pred);
        drop(offsets);
        drop(stack);
        let mut states = Vec::new();
        let mut starts = Vec::new();
        let mut total = 0;
        for (i, d) in degree.iter_mut().enumerate() {
            if *d > 0 {
                starts.push(total);
                total += *d;
                *d = id(states.len());
                states.push(self.states[i]);
            } else {
                *d = u32::MAX;
            }
        }
        starts.push(total);
        let mut edges = Vec::with_capacity(total as usize);
        let mut words = vec![];
        let mut remap = vec![u32::MAX; self.words.len()];
        for (i, &u) in degree.iter().enumerate() {
            if u == u32::MAX {
                continue;
            }
            assert_eq!(id(edges.len()), starts[u as usize]);
            for e in self.row(i) {
                let to = degree[e.to as usize];
                if to == u32::MAX {
                    continue;
                }
                let label = &mut remap[e.label()];
                if *label == u32::MAX {
                    *label = id(words.len());
                    words.push(self.words[e.label()].clone());
                }
                edges.push(e.updated(to, *label));
            }
            assert!(id(edges.len()) > starts[u as usize]);
        }
        assert_eq!(id(edges.len()), total);
        Self {
            states,
            starts,
            edges,
            words,
        }
    }
}
fn run(machine: Machine, cap: usize, budget: usize, scc: bool, witness: Option<&str>) {
    let c = machine.cap;
    assert!((1..=100).contains(&c));
    let now = Instant::now();
    let mut g = Graph::initial(c, machine.mats.len() as u16);
    for level in 1..=cap {
        if g.states.len() + g.edges.len() > budget {
            panic!("graph exceeds work limit, inconclusive");
        }
        let raw = g.lift(&machine);
        let previous = witness.zip(Some(g));
        let (rv, re) = (raw.states.len(), raw.edges.len());
        g = raw.trim();
        if scc {
            let (tv, te) = (g.states.len(), g.edges.len());
            let (new, [branch, cycles, cv, transient, cross]) = g.cyclic_core();
            g = new;
            println!(
                "{c},{level},{tv},{te},{branch},{cycles},{cv},{transient},{cross},{},{},{}",
                g.states.len(),
                g.edges.len(),
                g.words.len()
            );
        } else {
            println!(
                "{c},{level},{rv},{re},{},{},{}",
                g.states.len(),
                g.edges.len(),
                g.words.len()
            );
        }
        let (v, e) = (g.states.len(), g.edges.len());
        if v == e {
            assert!(!scc || v == 0);
            if let Some((path, base)) = previous {
                base.returns(c, level - 1, path);
            }
            assert!((0..v).all(|i| g.row(i).len() == 1));
            let mut incoming = vec![false; v];
            for edge in &g.edges {
                incoming[edge.to as usize] = true;
            }
            assert!(incoming.into_iter().all(|b| b));
            eprintln!(
                "p={} C={c} level={level} cycles only, {v} vertices ({:.2}s)",
                machine.prime,
                now.elapsed().as_secs_f64()
            );
            return;
        }
    }
    panic!("level limit reached, inconclusive")
}
fn main() {
    let mut args: Vec<_> = env::args().collect();
    if matches!(
        args[1].as_str(),
        "--fold" | "--center" | "--half" | "--center4" | "--star" | "--star-union"
    ) {
        fold::run(&args[2..], &args[1]);
        return;
    }
    if args[1] == "--fold-gaps" {
        fold::gaps(&args[2..]);
        return;
    }
    if args[1] == "--gaps" {
        profiles::run(&args[2..]);
        return;
    }
    let scc = args[1] == "--scc";
    if scc {
        args.remove(1);
        println!("C,level,trim_v,trim_e,branching_scc,cycles,cycle_v,transient_v,cross_e,vertices,edges,words");
    } else {
        println!("C,level,candidates,candidate_edges,vertices,edges,words");
    }
    if args[1] == "--table" {
        let m = Machine::read(&args[2]);
        let limit = args.get(3).map_or(80_000_000, |v| v.parse().unwrap());
        let budget = limit / m.mats.len();
        let path = args.get(4).map(|s| s.as_str());
        assert!(scc || path.is_none());
        run(m, 150, budget, scc, path);
        return;
    }
    let c: u8 = args[1].parse().unwrap();
    let end = args.get(2).map_or(c, |a| a.parse().unwrap());
    assert!(end >= c);
    let budget = args.get(3).map_or(50_000_000, |v| v.parse().unwrap());
    for i in c..=end {
        run(Machine::doubling(i), 150, budget, scc, None)
    }
}

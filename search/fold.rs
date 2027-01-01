//! An independent compression method for the doubling problem.
//! Peel the implicit six-state product. Project to vertices with at least
//! two successors, then to vertices with at least two predecessors.
//! The labels are entire words with no length cutoff or intermediate split.
//! Keep parallel edges and their multiplicities throughout.
//! Compile with overflow checks. All index/degree failures are inconclusive.
use super::{id, Edge, Graph, Machine};
use std::{ops::Range, time::Instant};
const NONE: u32 = u32::MAX;
const SINGLE: u32 = NONE - 1;
const OPEN: u32 = NONE - 2;

// Offsets always count digits. At caps through 16 a digit can be stored
// as a-1 in four bits. No sentinel is needed, even for empty words.
struct Tape {
    raw: Vec<u8>,
    digits: usize,
    packed: bool,
}
impl Tape {
    fn new(n: usize, packed: bool) -> Self {
        Self {
            raw: Vec::with_capacity(if packed { n.div_ceil(2) } else { n }),
            digits: 0,
            packed,
        }
    }
    #[inline]
    fn len(&self) -> usize {
        self.digits
    }
    #[inline]
    fn at(&self, i: usize) -> u8 {
        if self.packed {
            1 + ((self.raw[i / 2] >> (4 * (i & 1))) & 15)
        } else {
            self.raw[i]
        }
    }
    #[inline]
    fn push(&mut self, a: u8) {
        if self.packed {
            assert!((1..=16).contains(&a));
            if self.digits & 1 == 0 {
                self.raw.push(a - 1);
            } else {
                let t = self.raw.last_mut().unwrap();
                *t = (*t & 15) | ((a - 1) << 4);
            }
        } else {
            self.raw.push(a);
        }
        self.digits += 1;
    }
    #[inline]
    fn extend_from_slice(&mut self, w: &[u8]) {
        if !self.packed {
            self.raw.extend_from_slice(w);
            self.digits += w.len();
        } else {
            for &a in w {
                self.push(a);
            }
        }
    }
    fn truncate(&mut self, n: usize) {
        assert!(n <= self.digits);
        self.digits = n;
        self.raw
            .truncate(if self.packed { n.div_ceil(2) } else { n });
    }
}
#[derive(Clone, Copy)]
struct Label<'a> {
    tape: &'a Tape,
    begin: usize,
    end: usize,
}
impl<'a> Label<'a> {
    #[inline]
    fn len(self) -> usize {
        self.end - self.begin
    }
    #[inline]
    fn iter(self) -> impl Iterator<Item = u8> + 'a {
        (self.begin..self.end).map(move |i| self.tape.at(i))
    }
    #[inline]
    fn append(self, dest: &mut Tape) {
        if !self.tape.packed {
            dest.extend_from_slice(&self.tape.raw[self.begin..self.end]);
        } else {
            for a in self.iter() {
                dest.push(a);
            }
        }
    }
}

struct Layer {
    tag: Vec<u8>,
    start: Vec<u32>,
    arcs: Vec<Edge>, // word field is a digit offset
    data: Tape,
}
impl Layer {
    fn new(n: usize, m: usize, digits: usize, packed: bool) -> Self {
        id(n);
        id(m);
        Self {
            tag: Vec::with_capacity(n),
            start: Vec::with_capacity(n + 1),
            arcs: Vec::with_capacity(m),
            data: Tape::new(digits, packed),
        }
    }
    fn initial(c: u8) -> Self {
        let mut g = Self::new(1, c.into(), c.into(), false);
        g.vertex(6);
        for a in 1..=c {
            g.arcs.push(Edge {
                to: 0,
                word: id(g.data.len()),
            });
            g.data.push(a);
        }
        g.close();
        g
    }
    // If all three first directions obey cap c at the central geodesic,
    // then 2*a + [previous=1] + [next=1] <= c at every cut.
    fn central(c: u8) -> Self {
        assert!(c >= 4);
        let mut g = Self::new(3, 3 * c as usize, 3 * c as usize, c <= 16);
        for s in 0..3 {
            g.vertex(6);
            for a in 1..=c / 2 {
                let cost = 2 * a + (s == 1) as u8;
                if (s == 2 && a == 1) || cost > c {
                    continue;
                }
                let to = if a == 1 {
                    1
                } else if cost == c {
                    2
                } else {
                    0
                };
                g.arcs.push(Edge {
                    to,
                    word: id(g.data.len()),
                });
                g.data.push(a);
            }
        }
        g.close();
        g
    }
    fn first(&self, m: &Machine) -> Self {
        // Only here are all six choices possible. No contraction is needed.
        let initial = Graph {
            states: vec![6; self.tag.len()],
            starts: self.start.clone(),
            edges: self.arcs.clone(),
            words: (0..self.data.len())
                .map(|j| vec![self.data.at(j)])
                .collect(),
        };
        Self::from_graph(initial.lift(m).trim(), self.data.packed)
    }
    fn from_graph(g: Graph, packed: bool) -> Self {
        let mut h = Self::new(g.states.len(), g.edges.len(), 4 * g.edges.len(), packed);
        if g.states.len() != g.edges.len() {
            for (v, &s) in g.states.iter().enumerate() {
                h.vertex(s as u8);
                for e in g.row(v) {
                    h.arcs.push(Edge {
                        to: e.to,
                        word: id(h.data.len()),
                    });
                    h.data.extend_from_slice(&g.words[e.label()]);
                }
            }
        }
        h.close();
        h
    }
    fn vertex(&mut self, s: u8) {
        self.tag.push(s);
        self.start.push(id(self.arcs.len()));
    }
    fn close(&mut self) {
        self.start.push(id(self.arcs.len()));
        id(self.data.len());
        assert_eq!(self.start.len(), self.tag.len() + 1);
    }
    #[inline]
    fn row(&self, v: usize) -> Range<usize> {
        self.start[v] as usize..self.start[v + 1] as usize
    }
    #[inline]
    fn label(&self, j: usize) -> Label<'_> {
        let end = self
            .arcs
            .get(j + 1)
            .map_or(self.data.len(), |e| e.word as usize);
        Label {
            tape: &self.data,
            begin: self.arcs[j].word as usize,
            end,
        }
    }
    #[inline]
    fn empty(&self) -> bool {
        self.arcs.is_empty()
    }
}

#[derive(Clone, Copy)]
struct Move {
    to: u8,
    len: u8,
    out: [u8; 3],
}
const BAD: Move = Move {
    to: 6,
    len: 0,
    out: [0; 3],
};

// Once the next input is known, there is at most one move. Use a bit
// to distinguish 1 from >=2. When the next input is unknown, take both.
// Four admissible present states travel in parallel as four 3-bit lanes.
struct Machine4 {
    state: [[u8; 4]; 6],
    code: [usize; 6],
    moves: Vec<[Move; 8]>,
    update: Vec<Vec<usize>>,
    mask: Vec<Vec<u16>>,
}
impl Machine4 {
    fn new(m: &Machine) -> Self {
        assert!(m.prime == 2 && m.mats.len() == 6);
        let mut state = [[6; 4]; 6];
        let mut code = [0; 6];
        let mut mask = vec![vec![0u16; 4096]; 6];
        for i in 0..6 {
            let a: Vec<_> = (0..6).filter(|&j| m.legal(i, j)).map(|j| j as u8).collect();
            state[i].copy_from_slice(&a);
            for j in 0..4 {
                code[i] |= (state[i][j] as usize) << (3 * j);
            }
            for z in 0..4096 {
                for j in 0..4 {
                    let v = ((z >> (3 * j)) & 7) as u8;
                    if let Some(k) = a.iter().position(|&s| s == v) {
                        mask[i][z] |= 1 << (4 * j + k);
                    }
                }
            }
        }
        let n = 2 * m.moves[0].len();
        let mut moves = vec![[BAD; 8]; n];
        let mut update = vec![vec![0usize; 4096]; n];
        for a in 1..m.moves[0].len() {
            for b in 0..=1 {
                let i = 2 * a + b;
                for s in 0..6 {
                    for (to, w) in &m.moves[s][a] {
                        if (*to == 2 && b == 1) || (*to == 3 && b == 0) {
                            continue;
                        }
                        assert!(moves[i][s].to == 6 && w.len() <= 3);
                        let mut out = [0; 3];
                        out[..w.len()].copy_from_slice(w);
                        moves[i][s] = Move {
                            to: *to as u8,
                            len: w.len() as u8,
                            out,
                        };
                    }
                }
                for z in 0..4096 {
                    for j in 0..4 {
                        let k = (z >> (3 * j)) & 7;
                        update[i][z] |= (moves[i][k].to as usize) << (3 * j);
                    }
                }
            }
        }
        Self {
            state,
            code,
            moves,
            update,
            mask,
        }
    }
    #[inline]
    fn read(&self, start: u8, end: u8, w: Label<'_>) -> u16 {
        let mut z = self.code[start as usize];
        let dest = &self.mask[end as usize];
        let mut it = w.iter();
        if let Some(mut last) = it.next() {
            for a in it {
                z = self.update[2 * (last as usize) + (a == 1) as usize][z];
                last = a;
            }
            let k = 2 * (last as usize);
            dest[self.update[k][z]] | dest[self.update[k + 1][z]]
        } else {
            dest[z]
        }
    }
    #[inline]
    fn current(&self, g: &Layer, x: u32) -> u8 {
        self.state[g.tag[(x / 4) as usize] as usize][(x % 4) as usize]
    }
    #[inline]
    fn emit(&self, g: &Layer, x: u32, j: usize, y: u32, buf: &mut Tape) {
        let mut s = self.current(g, x);
        let last = self.current(g, y);
        let mut it = g.label(j).iter().peekable();
        while let Some(a) = it.next() {
            let b = it.peek().map_or(last == 3, |&d| d == 1);
            let p = self.moves[2 * (a as usize) + b as usize][s as usize];
            assert!(p.to < 6);
            buf.extend_from_slice(&p.out[..p.len as usize]);
            s = p.to;
        }
        assert_eq!(s, last);
    }
}

#[derive(Clone, Copy, Default)]
#[repr(C, align(4))]
struct Degree {
    incoming: u16,
    outgoing: u16,
}
impl Degree {
    fn alive(self) -> bool {
        self.incoming > 0 && self.outgoing > 0
    }
}

#[inline]
fn edges(g: &Layer, masks: &[u16], x: u32, mut f: impl FnMut(usize, u32)) {
    for j in g.row((x / 4) as usize) {
        let mut b = (masks[j] >> (4 * (x % 4))) & 15;
        while b != 0 {
            let y = 4 * g.arcs[j].to + b.trailing_zeros();
            b &= b - 1;
            f(j, y);
        }
    }
}
fn peel(g: &Layer, t: &Machine4) -> (Vec<Degree>, Vec<u16>) {
    let n = g.tag.len() * 4;
    assert!(id(n) < OPEN);
    let mut deg = vec![Degree::default(); n];
    let mut starts = vec![0u32; g.tag.len() + 1];
    for &e in &g.arcs {
        starts[e.to as usize] += 1;
    }
    let mut total = 0;
    for s in &mut starts {
        total += *s;
        *s = total;
    }
    assert_eq!(total as usize, g.arcs.len());
    let mut back = vec![(0u32, 0u16); g.arcs.len()];
    let mut masks = Vec::with_capacity(g.arcs.len());
    for u in 0..g.tag.len() {
        for j in g.row(u) {
            let v = g.arcs[j].to as usize;
            let p = &mut starts[v];
            *p -= 1;
            let mut b = t.read(g.tag[u], g.tag[v], g.label(j));
            back[*p as usize] = (id(u), b);
            masks.push(b);
            while b != 0 {
                let i = b.trailing_zeros() as usize;
                b &= b - 1;
                deg[4 * u + i / 4].outgoing += 1;
                deg[4 * v + i % 4].incoming += 1;
            }
        }
    }
    let mut stack = Vec::new();
    let mut seen = vec![false; n];
    for src in 0..n {
        if deg[src].alive() || seen[src] {
            continue;
        }
        stack.push(id(src));
        while let Some(z) = stack.pop() {
            if seen[z as usize] {
                continue;
            }
            seen[z as usize] = true;
            let d = deg[z as usize];
            let v = (z / 4) as usize;
            if d.outgoing > 0 {
                edges(g, &masks, z, |_, y| {
                    let p = &mut deg[y as usize];
                    if p.alive() {
                        p.incoming -= 1;
                        if p.incoming == 0 {
                            stack.push(y);
                        }
                    }
                });
            }
            if d.incoming > 0 {
                for &(u, mask) in &back[starts[v] as usize..starts[v + 1] as usize] {
                    let mut b = (mask >> (z % 4)) & 0x1111;
                    while b != 0 {
                        let x = 4 * u + b.trailing_zeros() / 4;
                        b &= b - 1;
                        let p = &mut deg[x as usize];
                        if p.alive() {
                            p.outgoing -= 1;
                            if p.outgoing == 0 {
                                stack.push(x);
                            }
                        }
                    }
                }
            }
        }
    }
    (deg, masks)
}

fn forward(g: &Layer, t: &Machine4, deg: Vec<Degree>, masks: &[u16]) -> Layer {
    let (mut n, mut m) = (0, 0usize);
    let mut ids: Vec<_> = deg
        .into_iter()
        .map(|d| {
            if !d.alive() {
                NONE
            } else if d.outgoing == 1 {
                SINGLE
            } else {
                m += d.outgoing as usize;
                n += 1;
                id(n - 1)
            }
        })
        .collect();
    assert!(id(n) < OPEN);
    let mut h = Layer::new(n, m, g.data.len() + g.data.len() / 2, g.data.packed);
    let mut path = Vec::new();
    for i in 0..ids.len() {
        if ids[i] >= OPEN {
            continue;
        }
        assert_eq!(ids[i] as usize, h.tag.len());
        h.vertex(t.current(g, id(i)));
        edges(g, masks, id(i), |j, mut x| {
            let mut target = ids[x as usize];
            if target == NONE {
                return;
            }
            let offset = id(h.data.len());
            t.emit(g, id(i), j, x, &mut h.data);
            path.clear();
            while target == SINGLE {
                // Encountering OPEN again detects a forced cycle.
                path.push(x);
                ids[x as usize] = OPEN;
                let mut next = NONE;
                edges(g, masks, x, |k, y| {
                    if ids[y as usize] != NONE {
                        assert_eq!(next, NONE);
                        t.emit(g, x, k, y, &mut h.data);
                        next = y;
                    }
                });
                assert_ne!(next, NONE);
                x = next;
                target = ids[x as usize];
            }
            for &v in &path {
                ids[v as usize] = SINGLE;
            }
            if target == OPEN {
                h.data.truncate(offset as usize);
            } else {
                assert!(target < OPEN);
                h.arcs.push(Edge {
                    to: target,
                    word: offset,
                });
            }
        });
    }
    h.close();
    assert!(h.tag.len() == n && h.arcs.len() <= m);
    h
}

fn backward(g: Layer) -> Layer {
    let mut ids = vec![0u32; g.tag.len()];
    for &e in &g.arcs {
        ids[e.to as usize] += 1;
    }
    let mut n = 0;
    let mut m = g.arcs.len();
    for d in &mut ids {
        if *d < 2 {
            if *d == 1 {
                m -= 1;
            }
            *d = NONE;
        } else {
            *d = id(n);
            n += 1;
        }
    }
    let mut h = Layer::new(n, m, g.data.len() + g.data.len() / 4, g.data.packed);
    // A vertex with only one incoming edge can occur only once in
    // the forest between successive retained vertices.
    let mut stack = Vec::new();
    let mut buf = Vec::new();
    let mut visited = 0;
    for v in 0..g.tag.len() {
        if ids[v] == NONE {
            continue;
        }
        assert_eq!(ids[v] as usize, h.tag.len());
        h.vertex(g.tag[v]);
        for e in g.row(v) {
            stack.push((e, 0));
            while let Some((j, p)) = stack.pop() {
                visited += 1;
                assert!(visited <= g.arcs.len());
                buf.truncate(p);
                let u = g.arcs[j].to as usize;
                let to = ids[u];
                if to == NONE {
                    buf.extend(g.label(j).iter());
                    for k in g.row(u).rev() {
                        stack.push((k, buf.len()));
                    }
                } else {
                    h.arcs.push(Edge {
                        to,
                        word: id(h.data.len()),
                    });
                    h.data.extend_from_slice(&buf);
                    g.label(j).append(&mut h.data);
                }
            }
        }
    }
    assert!(h.arcs.len() <= m);
    h.close();
    h
}

struct Lift {
    m: Machine,
    t: Machine4,
}
impl Lift {
    fn new(input: u8, output: u8) -> Self {
        let m = Machine::binary_caps(input, output);
        let t = Machine4::new(&m);
        Self { m, t }
    }
    fn compress(&self, g: &Layer, limit: usize) -> Layer {
        assert!(
            !g.empty() && g.tag[0] != 6 && g.tag.len() + g.arcs.len() <= limit,
            "invalid graph or budget, inconclusive"
        );
        let (d, masks) = peel(g, &self.t);
        forward(g, &self.t, d, &masks)
    }
    fn apply(&self, g: &Layer, limit: usize) -> Layer {
        assert!(!g.empty() && g.tag.len() + g.arcs.len() <= limit);
        if g.tag[0] == 6 {
            return g.first(&self.m);
        }
        backward(self.compress(g, limit))
    }
    // In a single cascade we can release the previous graph before the
    // incoming-edge pass. In a gap search the left arm must be reusable.
    fn advance(&self, g: Layer, limit: usize) -> Layer {
        if g.tag[0] == 6 {
            return self.apply(&g, limit);
        }
        let h = self.compress(&g, limit);
        drop(g);
        backward(h)
    }
}
pub(super) fn run(args: &[String], mode: &str) {
    let lo: u8 = args[0].parse().unwrap();
    let hi: u8 = args[1].parse().unwrap();
    let budget = args.get(2).map_or(50000000, |x| x.parse().unwrap());
    assert!(1 <= lo && lo <= hi && hi <= 60);
    println!("C,level,vertices,edges,digits,longest");
    for c in lo..=hi {
        let start = Instant::now();
        let m = Lift::new(c, c);
        let mut g = match mode {
            "--star" | "--star-union" => {
                let depth = args[3].parse().unwrap();
                Layer::from_graph(
                    super::star::start(c, &m.m, depth, mode == "--star-union", budget),
                    c <= 16,
                )
            }
            "--center4" => Layer::from_graph(super::center4::start(c, &m.m), c <= 16),
            "--center" => Layer::central(c),
            "--half" => {
                assert!(c >= 2);
                let mut g = Layer::initial(c / 2);
                if c <= 16 {
                    let mut tape = Tape::new(g.data.len(), true);
                    tape.extend_from_slice(&g.data.raw);
                    g.data = tape;
                }
                g
            }
            "--fold" => Layer::initial(c),
            _ => unreachable!(),
        };
        let start_level = if mode == "--center4" { 2 } else { 1 };
        for level in start_level..=150 {
            if level > start_level || !matches!(mode, "--center4" | "--star" | "--star-union") {
                g = m.advance(g, budget);
            }
            let n = g.tag.len();
            let k = g.arcs.len();
            let digits = g.data.len();
            let longest = (0..k).map(|j| g.label(j).len()).max().unwrap_or(0);
            println!("{c},{level},{n},{k},{digits},{longest}");
            if g.empty() {
                eprintln!(
                    "C{c} stopped at {level} ({:.2}s)",
                    start.elapsed().as_secs_f64()
                );
                break;
            }
            assert!(level < 150, "level limit, inconclusive");
        }
    }
}

pub(super) fn gaps(args: &[String]) {
    let c: u8 = args[0].parse().unwrap();
    let start: usize = args[1].parse().unwrap();
    let budget = args.get(2).map_or(50000000, |x| x.parse().unwrap());
    assert!(2 <= c && c <= 59 && start >= 1);
    let low = Lift::new(c, c);
    let skip = Lift::new(c, 2 * c + 2);
    let resume = Lift::new(2 * c + 2, c);
    let mut g = Layer::initial(c);
    let mut best = 2 * (start - 1);
    println!("cap,left,right,vertices,edges");
    for left in 1..=150 {
        println!("{c},{left},-1,{},{}", g.tag.len(), g.arcs.len());
        if g.empty() {
            eprintln!("cap {c} two hits in {}", best + 2);
            return;
        }
        if left >= start {
            let mut h = skip.apply(&g, budget);
            for right in 0..=left {
                println!("{c},{left},{right},{},{}", h.tag.len(), h.arcs.len());
                if h.empty() {
                    break;
                }
                best = best.max(left + right);
                if right < left {
                    h = if right == 0 {
                        resume.advance(h, budget)
                    } else {
                        low.advance(h, budget)
                    };
                }
            }
        }
        g = low.advance(g, budget);
    }
    panic!("level limit reached, inconclusive")
}

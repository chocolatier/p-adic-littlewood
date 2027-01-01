//! Three transverse 2-adic arms, using the intervals of DIRECTION-SEARCH §17.
//! rustc --edition=2021 -O -C overflow-checks=yes triple.rs
//! triple 11 10
//! Supply "branch" as the third argument to keep only branching components.

use std::cmp::Ordering;
use std::collections::HashMap;
use std::env;
use std::mem::size_of;

const NONE: u32 = u32::MAX;
const LIMIT: usize = 685 * 1024 * 1024;

fn id(i: usize) -> u32 {
    u32::try_from(i).unwrap()
}
fn check(bytes: usize) {
    assert!(
        bytes <= LIMIT,
        "workspace bound reached ({bytes} bytes estimated), no conclusion"
    );
}
fn bytes<T>(v: &Vec<T>) -> usize {
    v.capacity() * size_of::<T>()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct Rat(u32, u32);
impl Rat {
    fn cmp(self, y: Self) -> Ordering {
        (u64::from(self.0) * u64::from(y.1)).cmp(&(u64::from(y.0) * u64::from(self.1)))
    }
    fn next(self, a: u8) -> Self {
        Rat(self.1, self.0 + u32::from(a) * self.1)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Hash)]
struct Span(Rat, Rat);
impl Span {
    fn contains(self, x: Rat) -> bool {
        self.0.cmp(x) == Ordering::Less && x.cmp(self.1) == Ordering::Less
    }
    fn sample(self) -> Rat {
        Rat(self.0 .0 + self.1 .0, self.0 .1 + self.1 .1)
    }
}

/// (1,x[0]), (1,x[1]), (x[2],1), with x[0],x[2] even and x[1] odd.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Rows([u32; 3]);

fn odd_inv(x: u32) -> u32 {
    assert!(x & 1 == 1);
    let mut v = x;
    for _ in 0..4 {
        v = v.wrapping_mul(2u32.wrapping_sub(x.wrapping_mul(v)));
    }
    v
}

impl Rows {
    fn lift(self, c: u8, q: u32) -> Self {
        let mut r = self.0;
        for (k, x) in r.iter_mut().enumerate() {
            *x |= u32::from((c >> k) & 1) * (q / 2);
        }
        Rows(r)
    }
    fn advance(self, a: u8, q: u32) -> Self {
        let [x, y, z] = self.0;
        let d = u32::from(a);
        let (even, odd) = if a & 1 == 0 {
            (d + x, d + y)
        } else {
            (d + y, d + x)
        };
        Rows([
            z.wrapping_mul(odd_inv(1 + d * z)) & (q - 1),
            odd_inv(odd) & (q - 1),
            even & (q - 1),
        ])
    }
    fn high(self, q: u32) -> u8 {
        let [x, y, z] = self.0;
        ((x / (q / 2)) + 2 * (y / (q / 2)) + 4 * (z / (q / 2))) as u8
    }
}

#[derive(Clone, Copy, Debug)]
struct Vertex([u32; 3], #[cfg(adjacent)] u8);
impl Vertex {
    // Keep 17 row bits per class at n<=18. Parity is fixed by the class.
    // Use 22 spare bits on each side to index the tail intervals.
    fn new(rows: Rows, l: u32, r: u32) -> Self {
        assert!(l < 1 << 22 && r < 1 << 22);
        let [x, y, z] = rows.0;
        let v = Vertex([
            (x >> 1) | ((l & 0x7fff) << 17),
            (y >> 1) | ((r & 0x7fff) << 17),
            (z >> 1) | ((l >> 15) << 17) | ((r >> 15) << 24),
        ], #[cfg(adjacent)] 0);
        assert!(v.rows() == rows && v.l() == l && v.r() == r);
        v
    }
    fn rows(self) -> Rows {
        let [x, y, z] = self.0;
        Rows([
            (x & 0x1ffff) << 1,
            ((y & 0x1ffff) << 1) | 1,
            (z & 0x1ffff) << 1,
        ])
    }
    fn l(self) -> u32 {
        (self.0[0] >> 17) | (((self.0[2] >> 17) & 127) << 15)
    }
    fn r(self) -> u32 {
        (self.0[1] >> 17) | ((self.0[2] >> 24) << 15)
    }
}
#[derive(Clone, Copy, Debug)]
struct Arc {
    i: u32,
    target: u32,
}
impl Arc {
    fn new(i: u32, j: u32, a: u8) -> Self {
        assert!(j < 1 << 28 && (1..=16).contains(&a));
        Arc {
            i,
            target: j | (u32::from(a - 1) << 28),
        }
    }
    fn a(self) -> u8 {
        (self.target >> 28) as u8 + 1
    }
    fn j(self) -> u32 {
        self.target & 0x0fff_ffff
    }
}
struct Graph {
    nodes: Vec<Vertex>,
    edges: Vec<Arc>,
    intervals: Vec<Span>,
}
impl Graph {
    fn bytes(&self) -> usize {
        bytes(&self.nodes) + bytes(&self.edges) + bytes(&self.intervals)
    }
    fn left(&self, i: u32) -> Span {
        self.intervals[self.nodes[i as usize].l() as usize]
    }
    fn right(&self, i: u32) -> Span {
        self.intervals[self.nodes[i as usize].r() as usize]
    }
}

/// A gate acts on the eight lifts by a permutation of the three bits
/// followed by a translation. Its mask deletes infeasible source bits.
#[derive(Clone, Copy)]
struct Gate {
    mask: u8,
    bias: u8,
}
impl Gate {
    fn to(self, c: u8, a: u8) -> u8 {
        let out = if a & 1 == 0 {
            (c >> 2) | (c & 2) | ((c & 1) << 2)
        } else {
            (c >> 2) | ((c & 3) << 1)
        };
        self.bias ^ out
    }
    fn from(self, c: u8, a: u8) -> u8 {
        let out = c ^ self.bias;
        if a & 1 == 0 {
            (out >> 2) | (out & 2) | ((out & 1) << 2)
        } else {
            (out >> 1) | ((out & 1) << 2)
        }
    }
    fn bits(self) -> Bits {
        Bits(self.mask)
    }
    fn image(self, a: u8) -> u8 {
        self.bits().fold(0, |x, c| x | (1 << self.to(c, a)))
    }
    fn pull(self, y: u8, a: u8) -> u8 {
        Bits(y).fold(0, |x, c| x | (1 << self.from(c, a)))
    }
}
struct Bits(u8);
impl Iterator for Bits {
    type Item = u8;
    fn next(&mut self) -> Option<u8> {
        if self.0 == 0 {
            return None;
        }
        let c = self.0.trailing_zeros() as u8;
        self.0 &= self.0 - 1;
        Some(c)
    }
}

/// Floor of q*x (t=0) or q/t*(1/(s+t*x)-c).
#[derive(Clone, Copy)]
struct Side {
    s: i32,
    t: i32,
    c: i32,
}
impl Side {
    fn value(self, q: u32, x: Rat, upper: bool) -> i64 {
        let (d, n, q) = (i64::from(x.1), i64::from(x.0), i64::from(q));
        let (t, s, c) = (i64::from(self.t), i64::from(self.s), i64::from(self.c));
        let (u, v) = if t == 0 {
            (q * n, d)
        } else {
            let z = s * d + t * n;
            (q * (d - c * z), t * z)
        };
        (u - i64::from(upper)).div_euclid(v)
    }
    fn limits(self, q: u32, x: Span) -> (i64, i64) {
        let (lo, hi) = if self.t == 0 { (x.0, x.1) } else { (x.1, x.0) };
        (self.value(q, lo, false), self.value(q, hi, true))
    }
    fn jump(self, q: u32, j: i64) -> Rat {
        if self.t == 0 {
            return Rat(u32::try_from(j).unwrap(), q);
        }
        let d = j * i64::from(self.t) + i64::from(q) * i64::from(self.c);
        let n = i64::from(q) - i64::from(self.s) * d;
        assert!(d > 0 && n > 0 && n % i64::from(self.t) == 0);
        Rat(
            u32::try_from(n / i64::from(self.t)).unwrap(),
            u32::try_from(d).unwrap(),
        )
    }
}
#[derive(Clone, Copy)]
struct Test {
    l: Side,
    r: Side,
    b: i64,
}
#[derive(Default)]
struct Profile {
    dead: bool,
    tests: Vec<Test>,
}
impl Profile {
    fn insert(&mut self, q: u32, test: Test, full: Span) {
        let (l, h) = test.l.limits(q, full);
        let (u, v) = test.r.limits(q, full);
        if l + u > test.b {
            self.dead = true;
        } else if h + v > test.b {
            self.tests.push(test);
        }
    }
    fn possible(&self, q: u32, l: Span, r: Span) -> bool {
        !self.dead
            && self
                .tests
                .iter()
                .all(|t| t.l.limits(q, l).0 + t.r.limits(q, r).0 <= t.b)
    }
}

struct Table {
    q: u32,
    data: Vec<Profile>,
    #[cfg(adjacent)]
    cross: u32,
    #[cfg(adjacent)]
    marked: Vec<Profile>,
}
fn full_span(cap: u32) -> Span {
    let a = cap / 2;
    Span(Rat(1, a + 1), Rat(a + 1, a + 2))
}
fn index(q: u32, a: u8, cls: usize, x: u32) -> usize {
    let i = if cls == 2 { q + x / 2 } else { x };
    ((u32::from(a) - 1) * (q + q / 2) + i) as usize
}
fn bezout(s: i32, t: i32) -> Option<i32> {
    let (mut a, mut b, mut u, mut v) = (s, t, 1, 0);
    while b != 0 {
        let d = a / b;
        (a, b, u, v) = (b, a - d * b, v, u - d * v);
    }
    (a == 1).then(|| u.rem_euclid(t))
}
impl Table {
    fn new(q: u32, cap: u32, held: usize) -> Self {
        let full = full_span(cap);
        let count = ((q + q / 2) * (cap / 2)) as usize;
        check(held + count * 192);
        let mut data: Vec<Profile> = (0..count).map(|_| Profile::default()).collect();
        let b = i64::from(cap);
        let d = i64::from(q);
        for a in 1..=(cap / 2) as u8 {
            let axis = Side { s: 0, t: 0, c: 0 };
            data[index(q, a, 2, 0)].insert(
                q,
                Test {
                    l: axis,
                    r: axis,
                    b: b - d * i64::from(a),
                },
                full,
            );
            let mut t = 1i64;
            while t * t * (b + 1) < d * (b + 2) && t * (b + 1) < 2 * d {
                let at = i64::from(a) * t;
                for s in 1..at {
                    let u = at - s;
                    let h = t.max(s.min(u));
                    if h * h * (b + 1) >= d * (b + 2)
                        || h * (b + 1) >= 2 * d
                        || s * u * (b + 1) >= i64::from(a) * d
                    {
                        continue;
                    }
                    let Some(c) = bezout(s as i32, t as i32) else {
                        continue;
                    };
                    let (cls, x) = if t & 1 == 1 {
                        (
                            0,
                            (s as u32).wrapping_neg().wrapping_mul(odd_inv(t as u32)) & (q - 1),
                        )
                    } else {
                        (
                            2,
                            (t as u32).wrapping_neg().wrapping_mul(odd_inv(s as u32)) & (q - 1),
                        )
                    };
                    let l = Side {
                        s: s as i32,
                        t: t as i32,
                        c,
                    };
                    let r = Side {
                        s: u as i32,
                        t: t as i32,
                        c: -c,
                    };
                    data[index(q, a, cls, x)].insert(q, Test { l, r, b }, full);
                }
                t += 1;
            }
        }
        Self {
            q, data,
            #[cfg(adjacent)]
            cross: 1,
            #[cfg(adjacent)]
            marked: special_axes(q, cap),
        }
    }
    fn bytes(&self) -> usize {
        bytes(&self.data) + self.data.iter().map(|p| bytes(&p.tests)).sum::<usize>()
    }
    fn at(&self, a: u8, k: usize, x: u32) -> &Profile {
        &self.data[index(self.q, a, k, x)]
    }
    #[cfg(not(adjacent))]
    fn gate(&self, e: Arc, g: &Graph) -> Gate {
        let u = g.nodes[e.i as usize];
        let l = g.left(e.i);
        let r = g.right(e.j());
        let q = self.q;
        let mut mask = if q == 2 { 1 } else { 255 };
        for k in 0..3 {
            let x = u.rows().0[k];
            let high = [0xaa, 0xcc, 0xf0][k];
            if !self.at(e.a(), k, x).possible(q, l, r) {
                mask &= high;
            }
            if q > 2 && !self.at(e.a(), k, x + q / 2).possible(q, l, r) {
                mask &= !high;
            }
        }
        let bias = if q == 2 {
            0
        } else {
            u.rows().advance(e.a(), q).high(q)
        };
        Gate { mask, bias }
    }
}

struct Adj {
    first: Vec<u32>,
    next: Vec<u32>,
}
impl Adj {
    fn new(g: &Graph, reverse: bool) -> Self {
        let mut first = vec![NONE; g.nodes.len()];
        let mut next = Vec::with_capacity(g.edges.len());
        for (k, e) in g.edges.iter().enumerate() {
            let i = if reverse { e.j() } else { e.i } as usize;
            next.push(first[i]);
            first[i] = id(k);
        }
        Adj { first, next }
    }
    fn bytes(&self) -> usize {
        bytes(&self.first) + bytes(&self.next)
    }
}

/// Kosaraju directly on the gated lift. No adjacency list of eight copies.
fn groups(g: &Graph, step: u32, gates: &[Gate], out: &Adj, back: &Adj) -> Vec<u32> {
    let n = g.nodes.len() * step as usize;
    let mut seen = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    let mut frames: Vec<(u32, u32)> = Vec::with_capacity(n);
    for start in 0..id(n) {
        if seen[start as usize] != 0 {
            continue;
        }
        frames.push((start, out.first[(start / step) as usize]));
        seen[start as usize] = 1;
        while let Some((i, k)) = frames.last_mut() {
            if *k == NONE {
                order.push(*i);
                frames.pop();
                continue;
            }
            let t = *k as usize;
            *k = out.next[t];
            let c = (*i % step) as u8;
            let gate = gates[t];
            if gate.mask & (1 << c) == 0 {
                continue;
            }
            let e = g.edges[t];
            let w = e.j() * step + u32::from(gate.to(c, e.a()));
            if seen[w as usize] == 0 {
                seen[w as usize] = 1;
                frames.push((w, out.first[e.j() as usize]));
            }
        }
    }
    drop(frames);
    drop(seen);
    let mut group = vec![NONE; n];
    let mut stack = Vec::with_capacity(n);
    for &start in order.iter().rev() {
        if group[start as usize] != NONE {
            continue;
        }
        group[start as usize] = start;
        stack.push(start);
        while let Some(v) = stack.pop() {
            let c = (v % step) as u8;
            let mut k = back.first[(v / step) as usize];
            while k != NONE {
                let e = g.edges[k as usize];
                let gate = gates[k as usize];
                let d = gate.from(c, e.a());
                if gate.mask & (1 << d) != 0 {
                    let w = e.i * step + u32::from(d);
                    if group[w as usize] == NONE {
                        group[w as usize] = start;
                        stack.push(w);
                    }
                }
                k = back.next[k as usize];
            }
        }
    }
    group
}

/// For large preliminary lifts iteratively delete all sources and sinks.
/// The final refined graph still gets the exact strong component test.
fn prune(g: &Graph, gates: &mut [Gate], out: &Adj, back: &Adj) -> Vec<u8> {
    let n = g.nodes.len();
    let mut live = vec![255u8; n];
    let mut pending = vec![1u8; n];
    let mut stack: Vec<u32> = (0..id(n)).collect();
    while let Some(vertex) = stack.pop() {
        let v = vertex as usize;
        pending[v] = 0;
        let mut exits = 0u8;
        let mut k = out.first[v];
        while k != NONE {
            exits |= gates[k as usize].mask;
            k = out.next[k as usize];
        }
        let mut entrances = 0u8;
        k = back.first[v];
        while k != NONE {
            entrances |= gates[k as usize].image(g.edges[k as usize].a());
            k = back.next[k as usize];
        }
        let keep = exits & entrances;
        if keep == live[v] {
            continue;
        }
        live[v] = keep;
        k = out.first[v];
        while k != NONE {
            let j = g.edges[k as usize].j() as usize;
            let gate = &mut gates[k as usize];
            if gate.mask & !keep != 0 {
                gate.mask &= keep;
                if pending[j] == 0 {
                    pending[j] = 1;
                    stack.push(id(j));
                }
            }
            k = out.next[k as usize];
        }
        k = back.first[v];
        while k != NONE {
            let e = g.edges[k as usize];
            let i = e.i as usize;
            let gate = &mut gates[k as usize];
            let mask = gate.pull(keep, e.a());
            if gate.mask & !mask != 0 {
                gate.mask &= mask;
                if pending[i] == 0 {
                    pending[i] = 1;
                    stack.push(id(i));
                }
            }
            k = back.next[k as usize];
        }
    }
    live
}

/// Compress the indices left after the preliminary component test.
struct Lift<'a> {
    old: &'a Graph,
    out: Adj,
    back: Adj,
    gates: Vec<Gate>,
    base: Vec<u32>,
    valid: Vec<u8>,
    table: &'a Table,
}
impl<'a> Lift<'a> {
    fn new(g: &'a Graph, table: &'a Table, held: usize) -> Self {
        let step = if table.q == 2 { 1 } else { 8 };
        let n = g.nodes.len();
        let m = g.edges.len();
        let large = held + n * (8 + 13 * step as usize) + m * 10 > LIMIT;
        check(held + n * 15 + m * 10);
        let out = Adj::new(g, false);
        let back = Adj::new(g, true);
        let mut gates: Vec<_> = g.edges.iter().map(|&e| table.gate(e, g)).collect();
        let valid = if large {
            prune(g, &mut gates, &out, &back)
        } else {
            let group = groups(g, step, &gates, &out, &back);
            let mut valid = vec![0u8; n];
            for (&e, gate) in g.edges.iter().zip(&mut gates) {
                for c in gate.bits() {
                    let i = e.i * step + u32::from(c);
                    let j = e.j() * step + u32::from(gate.to(c, e.a()));
                    if group[i as usize] != group[j as usize] {
                        gate.mask &= !(1 << c);
                    }
                }
                valid[e.i as usize] |= gate.mask;
            }
            valid
        };
        let mut base = Vec::with_capacity(n + 1);
        base.push(0u32);
        for &bits in &valid {
            base.push(*base.last().unwrap() + bits.count_ones());
        }
        Lift {
            old: g,
            out,
            back,
            gates,
            base,
            valid,
            table,
        }
    }
    fn bytes(&self) -> usize {
        self.out.bytes()
            + self.back.bytes()
            + bytes(&self.gates)
            + bytes(&self.base)
            + bytes(&self.valid)
    }
    fn count(&self) -> usize {
        *self.base.last().unwrap() as usize
    }
    fn ix(&self, i: u32, c: u8) -> usize {
        let bits = self.valid[i as usize];
        assert_ne!(bits & (1 << c), 0);
        (self.base[i as usize] + (bits & ((1 << c) - 1)).count_ones()) as usize
    }
    #[cfg(not(adjacent))]
    fn tests(&self, e: Arc, c: u8) -> impl Iterator<Item = &Test> {
        let rows = self.old.nodes[e.i as usize].rows().lift(c, self.table.q);
        rows.0
            .into_iter()
            .enumerate()
            .flat_map(move |(k, x)| self.table.at(e.a(), k, x).tests.iter())
    }
    fn each(&self, mut visit: impl FnMut(Arc, u8, u8, usize, usize)) {
        for (&e, &gate) in self.old.edges.iter().zip(&self.gates) {
            for c in gate.bits() {
                let d = gate.to(c, e.a());
                visit(e, c, d, self.ix(e.i, c), self.ix(e.j(), d));
            }
        }
    }
}

struct Link {
    x: Rat,
    next: u32,
}
struct Cuts {
    first: Vec<u32>,
    links: Vec<Link>,
    maximum: usize,
}
impl Cuts {
    fn new(n: usize, allowance: usize) -> Self {
        Cuts {
            first: vec![NONE; n],
            links: Vec::new(),
            maximum: allowance / size_of::<Link>(),
        }
    }
    fn bytes(&self) -> usize {
        bytes(&self.first) + bytes(&self.links)
    }
    fn add(&mut self, lift: &Lift, i: u32, c: u8, x: Rat, right: bool) {
        let base = if right {
            lift.old.right(i)
        } else {
            lift.old.left(i)
        };
        if !base.contains(x) {
            return;
        }
        let ix = lift.ix(i, c);
        let mut prev = NONE;
        let mut next = self.first[ix];
        while next != NONE {
            let cur = &self.links[next as usize];
            match cur.x.cmp(x) {
                Ordering::Less => {
                    prev = next;
                    next = cur.next;
                }
                Ordering::Equal => return,
                Ordering::Greater => break,
            }
        }
        if self.links.len() == self.links.capacity() {
            assert!(
                4.max(self.links.len() * 2) <= self.maximum,
                "threshold memory bound reached, no conclusion"
            );
        }
        let here = id(self.links.len());
        self.links.push(Link { x, next });
        if prev == NONE {
            self.first[ix] = here;
        } else {
            self.links[prev as usize].next = here;
        }

        let a = x.1 / x.0;
        let rem = x.1 % x.0;
        if rem == 0 {
            return;
        }
        let y = Rat(rem, x.0);
        let adj = if right { &lift.out } else { &lift.back };
        let mut k = adj.first[i as usize];
        while k != NONE {
            let e = lift.old.edges[k as usize];
            let gate = lift.gates[k as usize];
            if a == u32::from(e.a()) {
                if right {
                    if gate.mask & (1 << c) != 0 {
                        self.add(lift, e.j(), gate.to(c, e.a()), y, right);
                    }
                } else {
                    let d = gate.from(c, e.a());
                    if gate.mask & (1 << d) != 0 {
                        self.add(lift, e.i, d, y, right);
                    }
                }
            }
            k = adj.next[k as usize];
        }
    }
    fn collect(&mut self, lift: &Lift, right: bool) {
        let q = lift.table.q;
        lift.each(|e, c, d, _, _| {
            let l = lift.old.left(e.i);
            let r = lift.old.right(e.j());
            for t in lift.tests(e, c) {
                let (l0, l1) = t.l.limits(q, l);
                let (r0, r1) = t.r.limits(q, r);
                assert!(l0 + r0 <= t.b);
                if l1 + r1 <= t.b {
                    continue;
                }
                if right {
                    for j in (r0 + 1).max(t.b + 1 - l1)..=r1.min(t.b + 1 - l0) {
                        let x = t.r.jump(q, j);
                        assert!(r.contains(x));
                        self.add(lift, e.j(), d, x, true);
                    }
                } else {
                    for j in (l0 + 1).max(t.b + 1 - r1)..=l1.min(t.b + 1 - r0) {
                        let x = t.l.jump(q, j);
                        assert!(l.contains(x));
                        self.add(lift, e.i, c, x, false);
                    }
                }
            }
        });
    }
    fn len(&self, ix: usize) -> u32 {
        let mut k = self.first[ix];
        let mut n = 1u32;
        while k != NONE {
            n += 1;
            k = self.links[k as usize].next;
        }
        n
    }
    fn find(&self, ix: usize, x: Rat) -> u32 {
        let mut k = self.first[ix];
        let mut n = 0u32;
        while k != NONE {
            let cur = &self.links[k as usize];
            match x.cmp(cur.x) {
                Ordering::Less => break,
                Ordering::Equal => panic!("propagation omitted a jump"),
                Ordering::Greater => {
                    n += 1;
                    k = cur.next;
                }
            }
        }
        n
    }
    fn spans(&self, ix: usize, span: Span) -> impl Iterator<Item = Span> + '_ {
        let mut k = self.first[ix];
        let mut left = span.0;
        let mut done = false;
        std::iter::from_fn(move || {
            if done {
                return None;
            }
            let right = if k == NONE {
                done = true;
                span.1
            } else {
                let cur = &self.links[k as usize];
                k = cur.next;
                cur.x
            };
            let result = Span(left, right);
            left = right;
            Some(result)
        })
    }
}

fn refine(lift: &mut Lift, held: usize) -> Graph {
    let n = lift.count();
    check(held + 8 * n);
    let share = (LIMIT - held - 8 * n) / 2;
    let mut left = Cuts::new(n, share);
    let mut right = Cuts::new(n, share);
    left.collect(lift, false);
    right.collect(lift, true);
    let q = lift.table.q;
    let held = held - lift.out.bytes() - lift.back.bytes() + left.bytes() + right.bytes() + n * 4;
    lift.out = Adj {
        first: Vec::new(),
        next: Vec::new(),
    };
    lift.back = Adj {
        first: Vec::new(),
        next: Vec::new(),
    };
    check(held);
    let mut offsets = Vec::with_capacity(n);
    let mut n_nodes = 0u32;
    let mut n_edges = 0usize;
    for i in 0..n {
        let stride = right.len(i);
        offsets.push(n_nodes);
        n_nodes += left.len(i) * stride;
    }
    lift.each(|_, _, _, i, j| {
        n_edges += (left.len(i) * right.len(j)) as usize;
    });
    let estimate = held + size_of::<Vertex>() * n_nodes as usize + size_of::<Arc>() * n_edges;
    if estimate > 450_000_000 {
        eprintln!(
            "preliminary vertices {n} raw vertices {n_nodes} edge bound {n_edges} peak {estimate}"
        );
    }
    check(estimate);
    let mut nodes = Vec::with_capacity(n_nodes as usize);
    let mut edges = Vec::with_capacity(n_edges);
    let mut intervals = lift.old.intervals.clone();
    let mut names: HashMap<Span, u32> = intervals
        .iter()
        .enumerate()
        .map(|(i, &s)| (s, id(i)))
        .collect();
    let mut intern = |s: Span| -> u32 {
        *names.entry(s).or_insert_with(|| {
            check(estimate + 128 * (intervals.len() + 1));
            let k = id(intervals.len());
            intervals.push(s);
            k
        })
    };
    for (i, &u) in lift.old.nodes.iter().enumerate() {
        for c in Bits(lift.valid[i]) {
            let ix = lift.ix(id(i), c);
            let rows = u.rows().lift(c, q);
            assert_eq!(nodes.len(), offsets[ix] as usize);
            for x in left.spans(ix, lift.old.left(id(i))) {
                let l = if left.first[ix] == NONE {
                    u.l()
                } else {
                    intern(x)
                };
                for y in right.spans(ix, lift.old.right(id(i))) {
                    let r = if right.first[ix] == NONE {
                        u.r()
                    } else {
                        intern(y)
                    };
                    let v = Vertex::new(rows, l, r);
                    #[cfg(adjacent)]
                    let v = Vertex(v.0, u.1);
                    nodes.push(v);
                }
            }
        }
    }
    lift.each(|e, c, _, i, j| {
        let (start, si) = (offsets[i], right.len(i));
        let (end, sj) = (offsets[j], right.len(j));
        for (l, x) in left.spans(i, lift.old.left(e.i)).enumerate() {
            let xs = x.sample();
            let y_left = xs.next(e.a());
            assert!(lift.old.left(e.j()).contains(y_left));
            let dl = left.find(j, y_left);
            for (r, y) in right.spans(j, lift.old.right(e.j())).enumerate() {
                let ys = y.sample();
                let x_right = ys.next(e.a());
                assert!(lift.old.right(e.i).contains(x_right));
                if !lift
                    .tests(e, c)
                    .all(|t| t.l.value(q, xs, false) + t.r.value(q, ys, false) <= t.b)
                {
                    continue;
                }
                let sr = right.find(i, x_right);
                let src = start + id(l) * si + sr;
                let dst = end + dl * sj + id(r);
                assert_eq!(
                    nodes[src as usize].rows().advance(e.a(), q),
                    nodes[dst as usize].rows()
                );
                #[cfg(adjacent)]
                lift.table.check_transition(nodes[src as usize], nodes[dst as usize], e.a());
                edges.push(Arc::new(src, dst, e.a()));
            }
        }
    });
    Graph {
        nodes,
        edges,
        intervals,
    }
}

#[derive(Default, Debug)]
struct Summary {
    nodes: usize,
    edges: usize,
    cycles: usize,
    branches: usize,
    kept: usize,
}
impl Graph {
    fn trim(mut self, branch: bool, held: usize) -> (Graph, Summary) {
        let n = self.nodes.len();
        let m = self.edges.len();
        check(held + self.bytes() + n * 21 + m * 10);
        let mut group = {
            let gates = vec![Gate { mask: 1, bias: 0 }; m];
            groups(
                &self,
                1,
                &gates,
                &Adj::new(&self, false),
                &Adj::new(&self, true),
            )
        };
        let mut state = vec![0u8; n];
        let mut seen = vec![0u8; n];
        for &e in &self.edges {
            let g = group[e.i as usize];
            if g == group[e.j() as usize] {
                let z = &mut state[g as usize];
                *z = (*z).max(seen[e.i as usize] + 1);
                seen[e.i as usize] = 1;
            }
        }
        let cycles = state.iter().filter(|&&s| s > 0).count();
        let branches = state.iter().filter(|&&s| s == 2).count();
        let threshold = if branch { 2 } else { 1 };
        self.edges.retain(|e| {
            let g = group[e.i as usize];
            g == group[e.j() as usize] && state[g as usize] >= threshold
        });
        let mut used = 0;
        for i in 0..n {
            if state[group[i] as usize] >= threshold {
                self.nodes[used] = self.nodes[i];
                group[i] = id(used);
                used += 1;
            } else {
                group[i] = NONE;
            }
        }
        for e in &mut self.edges {
            e.i = group[e.i as usize];
            *e = Arc::new(e.i, group[e.j() as usize], e.a());
            assert!(e.i != NONE && e.j() != NONE);
        }
        let kept = self.edges.len();
        self.nodes.truncate(used);
        self.nodes.shrink_to_fit();
        self.edges.shrink_to_fit();
        (
            self,
            Summary {
                nodes: n,
                edges: m,
                cycles,
                branches,
                kept,
            },
        )
    }
    #[cfg(not(adjacent))]
    fn initial(cap: u32) -> Graph {
        let l = full_span(cap);
        let nodes = vec![Vertex::new(Rows([0, 1, 0]), 0, 0)];
        let edges = (1..=(cap / 2) as u8).map(|a| Arc::new(0, 0, a)).collect();
        Graph {
            nodes,
            edges,
            intervals: vec![l],
        }
    }
    #[cfg(not(adjacent))]
    fn next(self, cap: u32, q: u32, branch: bool, held: usize) -> (Graph, Summary) {
        let g = {
            let held = held + self.bytes();
            let table = Table::new(q, cap, held);
            let held = held + table.bytes();
            let mut lift = Lift::new(&self, &table, held);
            let cost = held + lift.bytes();
            refine(&mut lift, cost)
        };
        drop(self);
        g.trim(branch, held)
    }
    fn split(self) -> Vec<Graph> {
        let gates = vec![Gate { mask: 1, bias: 0 }; self.edges.len()];
        let group = groups(
            &self,
            1,
            &gates,
            &Adj::new(&self, false),
            &Adj::new(&self, true),
        );
        let mut ids = vec![NONE; self.nodes.len()];
        let mut parts: Vec<Graph> = Vec::new();
        let mut pos = Vec::with_capacity(self.nodes.len());
        for (i, &v) in self.nodes.iter().enumerate() {
            let g = group[i] as usize;
            if ids[g] == NONE {
                ids[g] = id(parts.len());
                parts.push(Graph {
                    nodes: Vec::new(),
                    edges: Vec::new(),
                    intervals: self.intervals.clone(),
                });
            }
            let part = &mut parts[ids[g] as usize];
            pos.push(id(part.nodes.len()));
            part.nodes.push(v);
        }
        for e in self.edges {
            let g = group[e.i as usize];
            assert_eq!(g, group[e.j() as usize]);
            parts[ids[g as usize] as usize].edges.push(Arc::new(
                pos[e.i as usize],
                pos[e.j() as usize],
                e.a(),
            ));
        }
        parts
    }
}

#[cfg(adjacent)]
include!("adjacent.rs");

#[cfg(not(adjacent))]
fn main() {
    let args: Vec<_> = env::args().collect();
    assert!(
        (3..=5).contains(&args.len()),
        "usage: triple CAP MAX_DEPTH [branch] [split]"
    );
    let cap: u32 = args[1].parse().unwrap();
    let depth: u32 = args[2].parse().unwrap();
    assert!((1..=32).contains(&cap) && (1..=18).contains(&depth));
    assert!(args[3..].iter().all(|s| s == "branch" || s == "split"));
    let branch = args[3..].iter().any(|s| s == "branch");
    let split = args[3..].iter().any(|s| s == "split");
    let mut g = Graph::initial(cap);
    println!("n raw_vertices raw_edges cyclic_components branching_components retained_edges");
    for n in 1..=depth {
        let (h, s) = g.next(cap, 1u32 << n, branch, 0);
        println!(
            "{} {} {} {} {} {}",
            n, s.nodes, s.edges, s.cycles, s.branches, s.kept
        );
        g = h;
        if s.kept == 0 {
            break;
        }
        if split && n == 3 {
            let mut parts = g.split();
            let mut summaries: Vec<Summary> = (0..=depth).map(|_| Summary::default()).collect();
            while let Some(mut part) = parts.pop() {
                let held: usize = parts.iter().map(Graph::bytes).sum();
                for m in 4..=depth {
                    let (next, report) = part.next(cap, 1u32 << m, branch, held);
                    eprintln!(
                        "part {} level {} retained {} vertices {}",
                        parts.len(),
                        m,
                        report.kept,
                        next.nodes.len()
                    );
                    let s = &mut summaries[m as usize];
                    s.edges += report.edges;
                    s.nodes += report.nodes;
                    s.cycles += report.cycles;
                    s.branches += report.branches;
                    s.kept += report.kept;
                    part = next;
                    if report.kept == 0 {
                        break;
                    }
                }
            }
            for m in 4..=depth {
                let s = &summaries[m as usize];
                println!(
                    "{} {} {} {} {} {}",
                    m, s.nodes, s.edges, s.cycles, s.branches, s.kept
                );
                if s.kept == 0 {
                    break;
                }
            }
            break;
        }
    }
}

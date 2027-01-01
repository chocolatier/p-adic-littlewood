// Second implementation for QUADRATIC.md. Enumerate cyclic six-state paths
// by necklace recursion. Follow the digit equations BACKWARD from fixed
// inputs. Positive certificates are also checked independently by audit.py.
use std::{collections::BTreeSet, env};

const N: usize = 28;
const D: usize = 0;
const A: usize = 1;
const F: usize = 2;
const S: usize = 3;
const V: usize = 4;
const W: usize = 5;

#[derive(Clone, Copy)]
struct Step {
    src: usize,
    dst: usize,
    read: i64, // 0 is a variable, 1 and 2 are literal inputs
    out: &'static [usize], // 0 is the variable output
    // The variable input is (a * variable_output + b) / d.
    a: i64,
    b: i64,
    d: i64,
}
const fn step(src: usize, dst: usize, read: i64, out: &'static [usize],
              a: i64, b: i64, d: i64) -> Step {
    Step { src, dst, read, out, a, b, d }
}
const TABLE: [Step; 15] = [
    step(D, F, 0, &[0], 1, 0, 2),
    step(D, S, 0, &[0], 1,-1, 2),
    step(A, F, 0, &[0], 1,-1, 2),
    step(A, S, 0, &[0], 1,-2, 2),
    step(F, D, 0, &[0], 2, 0, 1),
    step(F, V, 0, &[0], 2, 1, 1),
    step(S, W, 1, &[],  0, 0, 1),
    step(V, A, 1, &[1], 0, 0, 1),
    step(V, W, 2, &[1,2], 0, 0, 1),
    step(V, D, 0, &[1,1,0], 2, 1, 1),
    step(V, V, 0, &[1,1,0], 2, 2, 1),
    step(W, A, 1, &[], 0, 0, 1),
    step(W, W, 2, &[2], 0, 0, 1),
    step(W, D, 0, &[1,0], 2, 1, 1),
    step(W, V, 0, &[1,0], 2, 2, 1),
];
const START: [usize;7] = [0,2,4,6,7,11,15];
const MOD2: [[i64;4];6] = [
    [0,0,0,1], [0,1,0,1], [1,0,0,0],
    [1,0,1,0], [0,0,1,1], [1,1,1,1],
];

struct Scan {
    n: usize,
    cap: i64, // exclusive
    steps: [usize; N],
    out: [usize; N*2],  // doubled to get all cyclic shifts without remainder
    fixed: [usize; N],
    nf: usize,
    shapes: u64,
    words: BTreeSet<Vec<i64>>,
}
impl Scan {
    fn digit(&self, x: i64) -> bool {
        x > 0 && x < self.cap
    }
    fn record(&mut self, v:&[i64;N], shift:usize) {
        // out index (i + shift) mod n matches input i
        let rot = (self.n - shift) % self.n;
        let (mut a,mut b,mut c,mut d) = (1,0,0,1);
        for x in &v[..rot] {
            (a,b,c,d) = ((a*x+b)&1,a,(c*x+d)&1,c);
        }
        let [e,f,g,h] = MOD2[TABLE[self.steps[0]].src];
        if (a*e+b*g+c*f+d*h) & 1 == 0 { return; }
        let w = &v[..self.n];
        let mut key = w.to_vec();
        for j in 1..self.n {
            let mut u = w.to_vec();
            u.rotate_left(j);
            if u == w { return; }
            if u < key { key = u; }
        }
        self.words.insert(key);
    }
    fn solve(&mut self, shift:usize) {
        let mut v = [0i64;N];
        // A literal input is a terminal vertex of a forward dependency
        // path. Trace the path backwards to a literal output.
        for &start in &self.fixed[..self.nf] {
            let mut i = start;
            let mut x = TABLE[self.steps[i]].read;
            loop {
                v[i] = x;
                let source = self.out[shift+i];
                if source >= N {
                    if (source-N) as i64 != x { return; }
                    break;
                }
                let rule = TABLE[self.steps[source]];
                let num = rule.a*x+rule.b;
                if num % rule.d != 0 { return; }
                x = num / rule.d;
                if !self.digit(x) { return; }
                i = source;
            }
        }
        for start in 0..self.n {
            if v[start] != 0 { continue; }
            let mut i = start;
            let (mut a,mut b,mut d) = (1i64,0i64,1i64);
            loop {
                i = self.out[shift+i];
                let rule = TABLE[self.steps[i]];
                (a,b,d) = (rule.a*a, rule.a*b+rule.b*d, rule.d*d);
                if i == start { break; }
            }
            // A free cycle cannot pass the trace test by the digit bound.
            if a == d || b % (d-a) != 0 { return; }
            let mut x = b/(d-a);
            loop {
                if !self.digit(x) { return; }
                v[i] = x;
                i = self.out[shift+i];
                let rule = TABLE[self.steps[i]];
                let num = rule.a*x+rule.b;
                if num % rule.d != 0 { return; }
                x = num/rule.d;
                if i == start { break; }
            }
            assert_eq!(v[start], x);
        }
        self.record(&v, shift);
    }
    fn visit(&mut self) {
        self.shapes += 1;
        self.nf = 0;
        let mut k = 0;
        for i in 0..self.n {
            let rule = TABLE[self.steps[i]];
            if rule.read != 0 {
                self.fixed[self.nf] = i;
                self.nf += 1;
            }
            for &digit in rule.out {
                self.out[k] = if digit == 0 { i } else { N+digit };
                self.out[k+self.n] = self.out[k];
                k += 1;
            }
        }
        assert_eq!(k,self.n);
        for shift in 0..self.n {
            self.solve(shift);
        }
    }
    // Prefix period p. Extending the prefix by its repeated letter keeps
    // p, extending by any larger letter resets p to the new length.
    fn grow(&mut self, i:usize, p:usize, state:usize, out:usize) {
        if out > self.n || out + 3*(self.n-i) < self.n { return; }
        if i == self.n {
            if self.n % p == 0 && out == self.n && state == TABLE[self.steps[0]].src {
                self.visit();
            }
            return;
        }
        let low = self.steps[i-p];
        for j in low.max(START[state])..START[state+1] {
            self.steps[i] = j;
            self.grow(i+1, if j == low {p} else {i+1}, TABLE[j].dst, out+TABLE[j].out.len());
        }
    }
    fn run(n:usize) {
        let mut scan = Scan {
            n, cap: 1i64 << ((n+1)/2+1), steps:[0;N], out:[0;2*N],
            fixed:[0;N], nf:0, shapes:0, words:BTreeSet::new()
        };
        for (j, rule) in TABLE.iter().enumerate() {
            scan.steps[0] = j;
            scan.grow(1,1,rule.dst,rule.out.len());
        }
        eprintln!("{n},{},{}",scan.shapes,scan.words.len());
        for w in scan.words {
            let digits: Vec<_> = w.iter().map(ToString::to_string).collect();
            println!("{n},{}",digits.join(" "));
        }
    }
}
fn main() {
    let n = env::args().nth(1).unwrap_or("24".into()).parse().unwrap();
    assert!((1..=N).contains(&n));
    eprintln!("length,shapes,classes");
    println!("length,word");
    for i in 1..=n { Scan::run(i); }
}

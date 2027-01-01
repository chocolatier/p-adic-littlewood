// Included by triple.rs with --cfg adjacent.
// Two branchpoints joined by one edge at p=2.
// The ordered rows a,b,d are pairwise transverse. At modulus q the fourth
// row e is determined by the cross ratio lambda = 3 mod 4. It follows d
// for one step and then forks, so the other center is the first d vertex.

const ORD: [[usize; 3]; 6] = [
    [0,1,2], [1,0,2], [1,2,0], [2,1,0], [2,0,1], [0,2,1],
];

fn shifted(rank: u8, a: u8) -> u8 {
    let perm = if a & 1 == 0 { [2,1,0] } else { [1,2,0] };
    let next = ORD[rank as usize].map(|k| perm[k]);
    ORD.iter().position(|&x| x == next).unwrap() as u8
}

fn special_axes(q: u32, cap: u32) -> Vec<Profile> {
    let mut marked = Vec::new();
    if q == 2 {
        // All three directions occur at the second center. Its digits
        // are therefore <= floor(cap/2) by the one-step axis test.
        let axis = Side {s: 0, t: 0, c: 0};
        for a in 1..=cap/2 {
            let mut p = Profile::default();
            p.insert(2, Test {
                l: axis, r: axis,
                b: i64::from(cap/2) - 2*i64::from(a),
            }, full_span(cap));
            marked.push(p);
        }
    }
    marked
}

fn line(rows: Rows, k: usize) -> [u32;2] {
    if k == 2 { [rows.0[k],1] } else { [1,rows.0[k]] }
}
fn wedge(a: [u32;2], b: [u32;2]) -> u32 {
    a[0].wrapping_mul(b[1]).wrapping_sub(a[1].wrapping_mul(b[0]))
}
fn fourth(rows: Rows, rank: u8, q: u32, cross: u32) -> u32 {
    let [i,j,k] = ORD[rank as usize];
    let (a,b,d) = (line(rows,i),line(rows,j),line(rows,k));
    // Write d = alpha*a + beta*b, then e = alpha*a + lambda*beta*b.
    let t = (cross-1).wrapping_mul(wedge(a,d)).wrapping_mul(odd_inv(wedge(a,b)));
    let u = d[0].wrapping_add(t.wrapping_mul(b[0]));
    let v = d[1].wrapping_add(t.wrapping_mul(b[1]));
    let w = if k == 2 { u.wrapping_mul(odd_inv(v)) } else { v.wrapping_mul(odd_inv(u)) };
    let x = w & (q-1);
    debug_assert!(q == 2 || ((x ^ rows.0[k]) & 3) == 2);
    x
}
impl Table {
    fn one(&self, a: u8, k: usize, x: u32, special: usize) -> &Profile {
        if self.q == 2 && k == 2 && k == special {
            &self.marked[a as usize-1]
        } else {
            self.at(a,k,x)
        }
    }
    fn gate(&self, e: Arc, g: &Graph) -> Gate {
        let u = g.nodes[e.i as usize];
        let rows = u.rows();
        let d = ORD[u.1 as usize][2];
        let l = g.left(e.i);
        let r = g.right(e.j());
        let q = self.q;
        let mut mask = if q == 2 {1} else {255};
        for k in 0..3 {
            let x = rows.0[k];
            let high = [0xaa,0xcc,0xf0][k];
            if !self.one(e.a(),k,x,d).possible(q,l,r) {
                mask &= high;
            }
            if q > 2 && !self.one(e.a(),k,x+q/2,d).possible(q,l,r) {
                mask &= !high;
            }
        }
        if q > 2 {
            let x = fourth(rows,u.1,q,self.cross);
            let high = [0xaa,0xcc,0xf0][d];
            // Since lambda-1 is even, changing any of a,b,d by q/2 only
            // changes the top bit of e when the bit of d is changed.
            if !self.at(e.a(),d,x).possible(q,l,r) {
                mask &= high;
            }
            if !self.at(e.a(),d,x^(q/2)).possible(q,l,r) {
                mask &= !high;
            }
        }
        let bias = if q == 2 {0} else {rows.advance(e.a(),q).high(q)};
        Gate {mask,bias}
    }
    fn check_transition(&self, s: Vertex, t: Vertex, digit: u8) {
        assert_eq!(t.1,shifted(s.1,digit));
        let mut r = s.rows();
        let d = ORD[s.1 as usize][2];
        let k = ORD[t.1 as usize][2];
        let e = fourth(r,s.1,self.q,self.cross);
        r.0[d] = e;
        assert_eq!(r.advance(digit,self.q).0[k],fourth(t.rows(),t.1,self.q,self.cross));
    }
}
impl Lift<'_> {
    fn tests(&self, e: Arc, c: u8) -> impl Iterator<Item=&Test> {
        let u = self.old.nodes[e.i as usize];
        let rows = u.rows().lift(c,self.table.q);
        let d = ORD[u.1 as usize][2];
        let alt = (self.table.q>2).then(|| {
            self.table.at(e.a(),d,fourth(rows,u.1,self.table.q,self.table.cross))
        });
        let ps = [0,1,2].map(|k| self.table.one(e.a(),k,rows.0[k],d));
        ps.into_iter().chain(alt).flat_map(|p| p.tests.iter())
    }
}
impl Graph {
    fn initial(cap: u32) -> Self {
        let mut nodes = Vec::new();
        let mut edges = Vec::new();
        for rank in 0..6 {
            nodes.push(Vertex(Vertex::new(Rows([0,1,0]),0,0).0,rank));
            for a in 1..=(cap/2) as u8 {
                edges.push(Arc::new(u32::from(rank),u32::from(shifted(rank,a)),a));
            }
        }
        Self {nodes,edges,intervals:vec![full_span(cap)]}
    }
    fn next_cross(&self, cap: u32, q: u32, branch: bool, held: usize, cross: u32)
    -> (Graph,Summary) {
        let held = held + self.bytes() + 16384;
        let g = {
            let mut table = Table::new(q,cap,held);
            table.cross = cross;
            let held = held + table.bytes();
            let mut lift = Lift::new(self,&table,held);
            let cost = held + lift.bytes();
            refine(&mut lift,cost)
        };
        g.trim(branch,held)
    }
}
#[derive(Default)]
struct Aggregate {
    count: u64, active: u64, peak: usize,
    vertices: u64, edges: u64, cycles: u64, branches: u64, kept: u64,
}
struct Run {
    cap: u32, depth: u32, branch: bool, split: bool, fixed: Option<u32>,
    levels: Vec<Aggregate>,
}
impl Run {
    fn descend(&mut self,g:&Graph,n:u32,cross:u32,held:usize) {
        let q = 1u32<<n;
        let inv = odd_inv(cross) & (q-1);
        let mut factor = 1;
        if let Some(fixed) = self.fixed {
            if fixed & (q-1) != cross {return;}
        } else {
            // Interchanging a,b sends lambda to its inverse. The order
            // by reversed bit strings respects every shorter prefix.
            if inv.reverse_bits() < cross.reverse_bits() {return;}
            if inv != cross {factor = 2;}
        }
        let (h,s) = g.next_cross(self.cap,q,self.branch,held,cross);
        let total = &mut self.levels[n as usize];
        total.count += factor;
        total.active += factor * u64::from(s.kept>0);
        total.peak = total.peak.max(s.nodes);
        total.vertices += factor * s.nodes as u64;
        total.edges += factor * s.edges as u64;
        total.cycles += factor * s.cycles as u64;
        total.branches += factor * s.branches as u64;
        total.kept += factor * s.kept as u64;
        if self.fixed.is_some() || s.nodes>2_000_000 || (n == self.depth && s.kept>0) {
            eprintln!("n={n} cross={cross} vertices={} components={} branching={} kept={}",
                s.nodes,s.cycles,s.branches,s.kept);
        }
        if n == self.depth || s.kept == 0 {return;}
        let here = held + g.bytes();
        if self.split && n==3 {
            let mut parts = h.split();
            while let Some(part) = parts.pop() {
                let cost = here + parts.iter().map(Graph::bytes).sum::<usize>();
                self.descend(&part,n+1,cross,cost);
                self.descend(&part,n+1,cross+q,cost);
            }
        } else {
            if n>=2 {self.descend(&h,n+1,cross,here);}
            self.descend(&h,n+1,cross+q,here);
        }
    }
}

fn main() {
    let args:Vec<_> = env::args().collect();
    assert!(args.len()>=3,"usage: adjacent CAP MAX_DEPTH [branch] [split] [fixed=3]");
    let cap:u32=args[1].parse().unwrap();
    let depth:u32=args[2].parse().unwrap();
    assert!((8..=32).contains(&cap) && (1..=18).contains(&depth));
    assert!(args[3..].iter().all(|x| x=="branch" || x=="split" || x.starts_with("fixed=")));
    let branch=args[3..].iter().any(|s|s=="branch");
    let split=args[3..].iter().any(|s|s=="split");
    let fixed=args[3..].iter().find_map(|x|x.strip_prefix("fixed=")).map(|x|x.parse::<u32>().unwrap());
    if let Some(k)=fixed {assert_eq!(k&3,3);}
    let mut run=Run {cap,depth,branch,split,fixed,levels:(0..=depth).map(|_|Aggregate::default()).collect()};
    run.descend(&Graph::initial(cap),1,1,0);
    println!("level runs nonempty peak_vertices vertices edges cycles branches kept");
    for (n,s) in run.levels.iter().enumerate().skip(1) {
        println!("{n} {} {} {} {} {} {} {} {}",s.count,s.active,s.peak,s.vertices,s.edges,s.cycles,s.branches,s.kept);
        if s.kept==0 {break;}
    }
}

//! Windows with at most one unconstrained exponent. Start with the longer
//! side; reversing a finite exponent pattern is justified by x -> 1/(2^n x).
use super::{Graph, Machine};

fn lift(g: &Graph, m: &Machine, budget: usize) -> Graph {
    if g.states.len() + g.edges.len() > budget {
        panic!("profile graph exceeds work limit, inconclusive");
    }
    g.lift(m).trim().cyclic_core().0
}

pub(super) fn run(args: &[String]) {
    let cap: u8 = args[0].parse().unwrap();
    let start: usize = args[1].parse().unwrap();
    let max: usize = args.get(2).map_or(80_000_000, |s| s.parse().unwrap());
    let prefix = args.get(3);
    assert!((2..=15).contains(&cap) && start >= 1);
    let low = Machine::doubling(cap);
    let skip = Machine::binary_caps(cap, 2 * cap + 2);
    let resume = Machine::binary_caps(2 * cap + 2, cap);
    let mut g = Graph::initial(cap, 6);
    let mut record = 2 * (start - 1);
    println!("cap,left,right,vertices,edges");
    for before in 1..=150 {
        println!("{cap},{before},-1,{},{}", g.states.len(), g.edges.len());
        if g.states.is_empty() {
            eprintln!(
                "cap {cap}: at least two large tails in every {} successive exponents",
                record + 2
            );
            return;
        }
        if before >= start {
            let mut tail = lift(&g, &skip, max);
            println!(
                "{cap},{before},0,{},{}",
                tail.states.len(),
                tail.edges.len()
            );
            for after in 0..=before {
                if tail.states.is_empty() {
                    break;
                }
                if after + before > record {
                    record = after + before;
                    if let Some(path) = prefix {
                        tail.returns(cap, record, &format!("{path}{cap}-{before}-{after}.txt"));
                    }
                }
                if after == before {
                    break;
                }
                tail = lift(&tail, if after == 0 { &resume } else { &low }, max);
                println!(
                    "{cap},{before},{},{},{}",
                    after + 1,
                    tail.states.len(),
                    tail.edges.len()
                );
            }
        }
        g = lift(&g, &low, max);
    }
    panic!("profile level limit reached, inconclusive");
}

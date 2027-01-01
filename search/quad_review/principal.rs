// Independent discriminant enumeration. No doubling table, matrix or Pell search.
// rustc --edition=2021 -C opt-level=3 -C codegen-units=1 principal.rs
use std::env;

fn main() {
    let top: i64 = env::args().nth(1).unwrap_or("24".into()).parse().unwrap();
    assert!((1..=28).contains(&top));
    let limit = 1i64 << ((top + 1) / 2 + 1);
    let mut visited = 0;
    let mut hits = 0;
    println!("length,delta,max_digit");
    for d in 4..limit {
        let m = d - (1 - d % 2);
        let mut disc = d * d + 1;
        disc += (9 - disc % 8) % 8;
        while disc < (d + 1) * (d + 1) {
            visited += 1;
            let (mut a, mut b, mut found) = (1, m, false);
            for len in 1..=top {
                let digit = (d + b) / (2 * a);
                b = 2 * a * digit - b;
                a = (disc - b * b) / (4 * a);
                found |= a == 2;
                if a == 1 {
                    assert_eq!(b, m);
                    if found {
                        hits += 1;
                        println!("{len},{disc},{m}");
                    }
                    break;
                }
            }
            disc += 8;
        }
    }
    eprintln!("{} nonsquare discriminants below {} squared, {} principal classes", visited, limit, hits);
}

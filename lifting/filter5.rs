// Check the boundary equations for the original 0,2,3 word at every shift.
// rustc -O lifting/filter5.rs -o filter5
// ./filter5 4096
// If P has degree l, (T^4-1)P must annihilate l+3 rows. Combining
// neighboring triples of rows gives an (l+1)-square Hankel matrix. A
// unit determinant at every order certifies exclusion over Q. A zero
// or nonunit is inconclusive. All modular divisions are checked.

const P: u64 = (1u64 << 61) - 1;
fn reduce(x: u64) -> u64 { if x >= P { x-P } else { x } }
fn mul(x: u64, y: u64) -> u64 {
    let t = x as u128 * y as u128;
    reduce((t as u64 & P) + (t >> 61) as u64)
}
fn inv(x: u64) -> u64 {
    let mut v = 1;
    for j in (0..61).rev() {
        v = mul(v,v);
        if (P-2) >> j & 1 != 0 { v = mul(v,x); }
    }
    assert_eq!(mul(x,v),1);
    v
}
fn letter(n: usize) -> i64 {
    assert!(n != 0);
    match (n >> n.trailing_zeros()) & 7 { 1 => 2, 5 => 3, _ => 0 }
}
fn combine(w: &[i64]) -> Vec<u64> {
    // Fixed generic combination, taken over the integers before reduction.
    let g: Vec<_> = w.iter().zip(&w[4..]).map(|(a,b)| a-b).collect();
    g.windows(3).map(|t| {
        (t[0] + 10398781207223*t[1]+1852709019568819*t[2])
            .rem_euclid(P as i64) as u64
    }).collect()
}
fn check(w: &[i64], limit: usize) -> usize {
    let mut last = combine(w);
    let mut prev = vec![1;last.len()];
    let mut cumulative = vec![1;last.len()+1];
    let mut count = 0;
    for n in 1..=limit-3 {
        let len = last.len();
        for i in 0..len {
            cumulative[i+1] = mul(cumulative[i],last[i]);
        }
        if cumulative[len] == 0 {
            let i = last.iter().position(|&v| v==0).unwrap();
            panic!("inconclusive at degree {}, local shift {}",n+3,i);
        }
        count += len;
        // A unit product proves that every entry is a unit. Replace H_n
        // by its inverse while computing H_(n+1) uses a separate buffer.
        let mut inverse = inv(cumulative[len]);
        if n == limit-3 { break; }
        // prev is still 1/H_(n-1). Overwrite it from left to right.
        for i in 0..len-2 {
            let num = reduce(mul(last[i],last[i+2])+P-mul(last[i+1],last[i+1]));
            prev[i] = mul(num,prev[i+2]);
        }
        for i in (0..len).rev() {
            let v = last[i];
            last[i] = mul(inverse,cumulative[i]);
            inverse = mul(inverse,v);
        }
        assert_eq!(inverse,1);
        prev.truncate(len-2);
        std::mem::swap(&mut last,&mut prev);
    }
    count
}
fn main() {
    let limit: usize = std::env::args().nth(1).unwrap_or_else(|| "512".to_string())
        .parse().unwrap();
    assert!((4..=1_000_000).contains(&limit));
    let b = (2*limit-1).next_power_of_two();
    let mut total = 0;
    // A window of length 2*limit-1 contains at most one multiple of b.
    // Letters away from multiples of b have period 4b. Look at the next
    // multiple even if it lies beyond the end of the window.
    for j in 1..=4 {
        let choices: &[i64] = match j {
            1 => &[2,3], 3 => &[0], _ => &[0,2,3],
        };
        let mut w: Vec<_> = ((j-1)*b+1..(j+1)*b).map(letter).collect();
        for &v in choices {
            w[b-1] = v;
            let count = check(&w,limit);
            total += count;
            println!("hole {} mod 4, value {}, {} unit minors",j%4,v,count);
        }
    }
    println!("All shifts, degrees 4 through {}. {} unit minors checked.",limit,total);
}

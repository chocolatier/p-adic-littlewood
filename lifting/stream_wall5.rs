// Produce a short Hankel certificate over F5 for an ordinary Lai-Sprang
// digit window. Verify the resulting two polynomials independently by
// convolution in stream_wall5.py. This is an optional certificate finder.
// rustc --edition=2021 -O lifting/stream_wall5.rs -o .work/stream_wall5.exe
use std::{env,fs};
fn digit(n: usize) -> u8 {
    match (n >> n.trailing_zeros()) & 7 { 1=>2, 5=>3, _=>0 }
}
fn trim(p: &mut Vec<u8>) {
    while p.last()==Some(&0) {p.pop();}
}
fn update(a: &mut Vec<u8>, b: &[u8], j: usize, x: u8) {
    if b.is_empty() { return; }
    if a.len()<b.len()+j {a.resize(b.len()+j,0);}
    let s=&mut a[j..j+b.len()];
    for (u,&v) in s.iter_mut().zip(b) { *u=(*u+x*v)%5; }
    trim(a);
}
fn main() {
    let args:Vec<_>=env::args().collect();
    let get=|i:usize| args[i].parse::<usize>().unwrap();
    let s=get(1);
    let l=get(2);
    let m=get(3);
    let k=2*m;
    let mut a=vec![0;k+1]; a[k]=1;
    let mut b:Vec<_>=(1..=k).rev().map(|i|digit(s+i)).collect();
    trim(&mut b);
    let mut f=vec![];
    let mut g=vec![1];
    let inv=[0,1,3,2,4];
    while !b.is_empty() {
        let n=k+1-b.len();
        if n>=m {break;}
        let inv0=inv[*b.last().unwrap() as usize];
        while a.len()>=b.len() {
            let x=5-(*a.last().unwrap()*inv0)%5;
            let j=a.len()-b.len();
            update(&mut a,&b,j,x);
            update(&mut f,&g,j,x);
        }
        if n>l {
            assert!(g.len()<=n && f.len()==n+1);
            let uf=inv[f[n] as usize];
            for x in &mut g {*x=(*x*inv0)%5;}
            for x in &mut f {*x=(*x*uf)%5;}
            g.resize(n,0);
            g.extend(f);
            fs::write(&args[4],&g).unwrap();
            println!("order {n}, shift {s}, degree {l}, window {m}");
            return;
        }
        std::mem::swap(&mut a,&mut b);
        std::mem::swap(&mut f,&mut g);
    }
    panic!("no normal order in range");
}

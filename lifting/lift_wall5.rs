// Lift and verify two leading Hankel equations, one base-5 digit at a time.
// Run after stream_wall5.rs. A failed convolution, inverse or correction is
// detected when checking the full residual in the next iteration.
// rustc --edition=2021 -O lifting/lift_wall5.rs -o .work/lift_wall5.exe
use std::{env, fs};
const P:u64=998244353;
fn power(mut x:u64,mut t:u64)->u64 {
    let mut y=1;
    while t>0 {
        if t&1==1 {y=y*x%P;}
        x=x*x%P;
        t>>=1;
    }
    y
}
fn digit(n:usize)->u32 {
    match (n>>n.trailing_zeros())&7 {1=>2,5=>3,_=>0}
}
fn ntt(v:&mut[u32],inv:bool) {
    let n=v.len();
    assert!(n.is_power_of_two() && n<=1<<23);
    let mut j=0;
    for i in 1..n {
        let mut b=n>>1;
        while j&b!=0 {j^=b;b>>=1;}
        j^=b;
        if i<j {v.swap(i,j);}
    }
    let mut d=1;
    let mut roots=vec![1u32;n/2];
    while d<n {
        let e=(P-1)/(2*d) as u64;
        let root=power(3,if inv {P-1-e} else {e});
        assert_eq!(power(root,d as u64),P-1);
        for i in 1..d { roots[i]=(roots[i-1] as u64*root%P) as u32; }
        for block in v.chunks_exact_mut(2*d) {
            let (left,right)=block.split_at_mut(d);
            for ((u,w),&t) in left.iter_mut().zip(right).zip(&roots) {
                let a=*u as u64;
                let b=(*w as u64*t as u64)%P;
                *u=(if a+b>=P {a+b-P} else {a+b}) as u32;
                *w=(if a>=b {a-b} else {a+P-b}) as u32;
            }
        }
        d*=2;
    }
    if inv {
        let unit=power(n as u64,P-2);
        assert_eq!(unit*n as u64%P,1);
        for x in v {*x=(*x as u64*unit%P) as u32;}
    }
}
fn transform(a:&[u32],size:usize)->Vec<u32> {
    assert!(a.len()<=size);
    let mut v=vec![0;size];
    v[..a.len()].copy_from_slice(a);
    ntt(&mut v,false);
    v
}
fn prod(a:&[u32],b:&[u32])->Vec<u32>{
    assert_eq!(a.len(),b.len());
    let mut v:Vec<_>=a.iter().zip(b).map(|(&u,&w)|(u as u64*w as u64%P)as u32).collect();
    ntt(&mut v,true);
    v
}
fn residual(s:&[u32],q:&[u32],carry:&mut[i64]) {
    let n=carry.len();
    let a:Vec<u32>=q.iter().copied().rev().collect();
    let v=prod(s,&transform(&a,s.len()));
    // The middle n coefficients of the linear product agree with the
    // cyclic product since the period is at least 2*n.
    for i in 0..n {
        let c=v[i+q.len()-1] as i64;
        assert!(c<=12*q.len() as i64);
        let t=carry[i]+c;
        assert_eq!(t%5,0);
        carry[i]=t/5;
    }
}
fn correct(f:&[u32],g:&[u32],carry:&[i64])->Vec<u32> {
    let size=f.len();
    let n=carry.len();
    let u:Vec<u32>=carry.iter().copied().rev().map(|v|(-v).rem_euclid(5) as u32).collect();
    let ut=transform(&u,size);
    let upper=|p:&[u32]|{
        let v=prod(&ut,p);
        let a:Vec<_>=v[n..2*n].iter().map(|&v|v%5).collect();
        transform(&a,size)
    };
    let a=upper(f);
    let b=upper(g);
    let mut x:Vec<u32>=(0..size).map(|i|{
        let y=a[i] as u64*g[i] as u64%P;
        let z=b[i] as u64*f[i] as u64%P;
        ((P+y-z)%P) as u32
    }).collect();
    ntt(&mut x,true);
    let digits:Vec<u32>=x.iter().map(|&v|{
        let t=if v as u64>P/2 {v as i64-P as i64} else {v as i64};
        assert!(t.abs()<=16*(n+1) as i64);
        t.rem_euclid(5) as u32
    }).collect();
    assert!(digits[n..].iter().all(|&v|v==0));
    digits[..n].to_vec()
}
fn main(){
    let args:Vec<_>=env::args().collect();
    let s:usize=args[1].parse().unwrap();
    let k:u32=args[2].parse().unwrap();
    assert!((1..=13).contains(&k));
    let data:Vec<u32>=fs::read(&args[3]).unwrap().into_iter().map(u32::from).collect();
    let n=data.len()/2;
    assert_eq!(data.len(),2*n+1);
    assert!(data.iter().all(|&v|v<5)&&data[2*n]==1&&n>0);
    let size=(2*n).next_power_of_two();
    assert!(size<=1<<23 && 32*(n+1)<P as usize);
    let w=transform(&(1..=2*n).map(|i|digit(s+i)).collect::<Vec<_>>(),size);
    let (g,f)=data.split_at(n);
    let (gf,ff)=(transform(g,size),transform(f,size));
    let (mut u,mut v)=(g.to_vec(),f.to_vec());
    let (mut cg,mut cf)=(vec![0i64;n],vec![0i64;n]);
    cg[n-1]=-1;
    let mut out=data.clone();
    for i in 1..=k {
        residual(&w,&u,&mut cg);
        residual(&w,&v,&mut cf);
        let m=5u32.pow(i);
        println!("verified order {n}, shift {s}, modulus {m}");
        if i==k {break;}
        u=correct(&ff,&gf,&cg);
        v=correct(&ff,&gf,&cf);
        v.push(0);
        for (b,&x) in out.iter_mut().zip(u.iter().chain(&v)) {*b+=m*x;}
    }
    assert!(out.iter().all(|&x|x<5u32.pow(k)));
    let bytes:Vec<_>=out.into_iter().flat_map(u32::to_le_bytes).collect();
    fs::write(&args[4],bytes).unwrap();
}

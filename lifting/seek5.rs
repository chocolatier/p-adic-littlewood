// Search the congruence in (4) by continued fractions of periodic blocks.
// Candidates only. Verify individual results with lattice5.py.
// rustc -O lifting/seek5.rs -o seek5
// ./seek5 6 12 21696637
use std::env;
type Nat = Vec<u64>;
const H: usize = 10;
const MOD: u64 = 9765625; // 5^10
fn a(i: usize) -> u64 {
    assert_ne!(i,0);
    match (i>>i.trailing_zeros()) & 7 { 1=>2,5=>3,_=>0 }
}
fn trim(x: &mut Nat) {
    while x.last()==Some(&0) { x.pop(); }
}
fn bits(x: &[u64])->usize {
    if x.is_empty() {0} else {64*x.len()-x.last().unwrap().leading_zeros() as usize}
}
fn small(x:&mut Nat, factor:u64, add:u64) {
    let mut c=add as u128;
    for e in x.iter_mut() {
        c+=*e as u128 * factor as u128;
        *e=c as u64;
        c>>=64;
    }
    if c>0 { x.push(c as u64); }
}
fn addmul(x:&mut Nat, y:&[u64], k:u64) {
    if k==0 {return;}
    assert!(x.len()<=y.len());
    x.resize(y.len(),0);
    let mut c=0u128;
    for (u,v) in x.iter_mut().zip(y) {
        c+=*u as u128 + *v as u128*k as u128;
        *u=c as u64;
        c>>=64;
    }
    if c>0 { x.push(c as u64); }
}
fn column(s:usize,n:usize,period:bool)->Nat {
    let mut r=vec![];let mut k=1;let mut u=0;
    for i in s+1..=s+n {
        k*=5;u=u*5+if period {4} else {a(i)};
        if k>u64::MAX/5 {small(&mut r,k,u);u=0;k=1;}
    }
    small(&mut r,k,u);
    r
}
fn head(n:&[u64],skip:usize)->u64{
    let i=skip>>6;let shift=skip&63;
    (n.get(i).copied().unwrap_or(0)>>shift) |
        (if shift!=0 {n.get(i+1).copied().unwrap_or(0)<<(64-shift)}else{0})
}
fn transform(x:&mut Nat,y:&mut Nat,b:[i64;4]){
    y.resize(x.len(),0);
    let mut l=0i128;let mut r=0i128;
    for (u,v) in x.iter_mut().zip(y.iter_mut()) {
        let i=*u as i128;let j=*v as i128;
        l+=b[0] as i128*i+b[1] as i128*j;
        r+=b[2] as i128*i+b[3] as i128*j;
        *u=l as u64;*v=r as u64;
        l>>=64;r>>=64;
    }
    assert_eq!((l,r),(0,0));
    trim(x);trim(y);
}
fn scan(n:usize,t:usize,mut r:Nat,mut s:Nat,threshold:u64,stop:usize)->usize{
    // Row (1,P) times the current and previous numerator/denominator.
    // P is the H-digit block immediately preceding this cut.
    let u=2*n-t;
    let mut prev=1u64;
    let mut cur=(u+1-H..=u).fold(0,|v,i|5*v+a(i));
    let mut j=0;
    while bits(&r)>stop && !s.is_empty() {
        let skip=bits(&r).saturating_sub(62);
        let (mut x,mut y)=(head(&r,skip) as i64,head(&s,skip) as i64);
        let mut b=[1i64,0,0,1];
        let before=j;
        while y>0 {
            let h=x/y;
            if h>1i64<<38 {break;}
            // The coefficient norm bounds the uncertainty left by truncation.
            let v=x-h*y;
            let c=b[0]-h*b[2];let d=b[1]-h*b[3];
            if skip>0 {
                let err=c.abs()+d.abs();
                if v<=err || y-v<=err+b[2].abs()+b[3].abs() {break;}
            }
            let q=h as u64;
            let mut gain=1u64;
            let mut depth=0usize;
            if cur%5==0 {
                while depth<t.saturating_add(H).min(n)-t && cur%(gain*5)==0 {
                    gain*=5;depth+=1;
                }
            }
            if (q+2)*gain>=threshold {
                println!("hit {} {} {} {} {} {}",n,t,j,q,depth,(q+2)*gain);
            }
            let next=(prev+q*cur)%MOD;
            prev=cur;cur=next;j+=1;
            b=[b[2],b[3],c,d];x=y;y=v;
        }
        if before==j {
            println!("exception {} {} {} {}",n,t,j,bits(&r));
            break;
        }
        transform(&mut r,&mut s,b);
    }
    j
}
fn main(){
    let args:Vec<_>=env::args().collect();
    let lo:u32=args[1].parse().unwrap();
    let hi:u32=args[2].parse().unwrap();
    let threshold:u64=args[3].parse().unwrap();
    assert!(lo>=4 && hi<=20);
    for k in lo..=hi {
        let n=1usize<<k;
        let mut den=column(0,4*n,true);
        let mut num=column(2*n,4*n,false);
        let mut count=0;
        for t in 0..=n {
            if t%(H+1)==0 {
                count+=scan(n,t,den.clone(),num.clone(),threshold,n);
            }
            addmul(&mut num,&den,a(2*n-t));
            small(&mut den,5,0);
        }
        println!("done {} {}",n,count);
    }
}

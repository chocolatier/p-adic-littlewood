"""Exact generator, transducer tests and candidate checks for stream5.rs.

Run from the project root. No Python packages needed.
"""
import argparse
from math import gcd
from pathlib import Path
from subprocess import check_output
from half5 import digits_cf
from lattice5 import depth, ndigits, prefix, TESTS


def fraction(n,t):
    assert n>=4 and n & (n-1)==0 and 0<=t<=n
    D=5**(4*n)-1
    w=prefix(2*n-t,t) if t else 0
    return prefix(2*n,4*n)+D*w, 5**t * D


def euclid(a,b):
    while b:
        q,r=divmod(a,b)
        yield q
        a,b=b,r


def quotients(a,b):
    """Exact Euclidean algorithm, batching steps certified by leading bits."""
    if a.bit_length()>200000:
        yield from digits_cf(a,b)
        return
    while b:
        shift=a.bit_length()-120
        if shift<=0:
            yield from euclid(a,b)
            return
        x,y=a>>shift,b>>shift
        h,j,k,l=1,0,0,1
        while y:
            q,r=divmod(x,y)
            u,v=h-q*k,j-q*l
            error=abs(u)+abs(v)
            if r<=error or y-r<=error+abs(k)+abs(l):
                break
            yield q
            h,j,k,l=k,l,u,v
            x,y=y,r
        if j==0:
            q,r=divmod(a,b)
            yield q
            a,b=b,r
        else:
            a,b=h*a+j*b,k*a+l*b
            assert a>b>0


def cf(n,t):
    num,den=fraction(n,t)
    return list(quotients(den,num))


def seed(n,t,path):
    c=cf(n,t)
    path.write_text(' '.join(map(str,c))+'\n',encoding='ascii')
    print('seed',n,t,len(c),'maximum quotient',max(c),flush=True)


def controls(exe, path):
    count=total=tests=0
    for n in (4,8,16,32,64,128,256):
        samples=[]
        for t in range(n+1):
            a,b=fraction(n,t)
            v=list(euclid(b,a))
            assert v==list(quotients(b,a))
            assert v==list(digits_cf(b,a))
            samples.append(v)
        for step in (1,2,3,7,11,14,19):
            start=step%n if step not in (1,11,14) else 0
            seeddata=samples[start]
            path.write_text(' '.join(map(str,seeddata))+'\n',encoding='ascii')
            args=[exe,str(n),str(step),'31',str(start),str(n),str(path),'dump']
            lines=check_output(args,encoding='ascii').splitlines()
            assert lines[-1].startswith('done ')
            ts=[]
            actual=[]
            for line in lines:
                parts=line.split()
                if parts[0]=='cf':
                    u,t=map(int,parts[1:3])
                    assert u==n and list(map(int,parts[3:]))==samples[t]
                    ts.append(t)
                    count+=1
                    total+=len(samples[t])
                if parts[0]=='hit':
                    actual.append(tuple(map(int,parts[1:])))
            assert ts==list(range(start,n+1,step))
            expected=[]
            for t in ts:
                h=min(n-t,step-1)
                w=prefix(2*n-t-h,h) if h else 0
                c,d,cp,dp=0,1,1,0
                for i,v in enumerate(samples[t]):
                    k=depth(c+w*d,h)
                    score=(v+2)*5**k
                    if score>=31:
                        expected.append((n,t,i,v,k,score))
                    c,d,cp,dp=v*c+cp,v*d+dp,c,d
            assert actual==expected
            tests+=len(actual)
    print('exact quotients checked',total,'at',count,'cuts')
    print('hit tuples checked',tests)


def matrix(c, start, stop):
    if stop-start<=48:
        a,b,u,v=1,0,0,1
        for q in c[start:stop]:
            a,b,u,v=a*q+b,a,u*q+v,u
        return a,b,u,v
    mid=(start+stop)//2
    a,b,u,v=matrix(c,start,mid)
    r,s,t,h=matrix(c,mid,stop)
    return a*r+b*t,a*s+b*h,u*r+v*t,u*s+v*h


def replay(n,cut,index,next_q=None,extra=None,verbose=True):
    num,den=fraction(n,cut)
    cfs=[]
    for q in quotients(den,num):
        cfs.append(q)
        if len(cfs)>index:
            break
    assert len(cfs)==index+1
    if next_q is not None:
        assert cfs[index]==next_q
    d,b,c,v=matrix(cfs,0,index)
    assert d>0 and d*v-b*c==(-1)**index
    r=num*d-den*c
    assert r!=0 and abs(num*b-den*v)//abs(r)==cfs[index]
    h=depth(r+2*d,n)
    assert h>=cut
    if extra is not None:
        assert h>=cut+extra
    s=2*n-h
    wc=prefix(s,h-cut) if h>cut else 0
    center,rem=divmod(c+wc*d,5**(h-cut))
    assert rem==0
    # Move all factors of 5 in this convergent to the shift. The
    # signed error at the indicated center is unchanged. Keep the
    # original d for the omitted-layer term in the second check.
    original_d=d
    shift_gain=0
    if d%5==0:
        assert h==cut and c%5
        shift_gain=depth(d,ndigits(d))
        d//=5**shift_gain
        center-=d*prefix(s,shift_gain)
        s+=shift_gain
    assert d%5
    # Independent of any rational-tail estimate. The finite prefix and
    # a full unit interval enclose every digit continuation.
    L=ndigits(d)
    width=2*L+52
    M=5**width
    delta=d*prefix(s,width)-center*M
    lo,hi=max(0,abs(delta)-d),abs(delta)+d
    if lo==0:
        raise ArithmeticError('Increase the interval precision')
    # When this center is far from the true value, only reject the
    # proposed vector at this center. Do not make a claim of optimality.
    cert=M//(d*hi)
    assert cert*d*hi<M
    assert (cert+1)*d*lo>M
    period=8*(1<<(s+width).bit_length())
    if cert>2:
        assert gcd(center,d)==1
        period=8*max(j&-j for j in range(s+1,s+width+1))
        assert (period&(period-1))==0
        # The first omitted layer gives a second interval when safe.
        Z=5**n
        D=Z**4-1
        rhs=5**h*D*Z**3
        upper=cert*d*(abs(r)*Z**3+2*original_d)
        lower=(cert+1)*d*(abs(r)*Z**3-2*original_d)
        rational=upper<rhs<lower
    else:
        rational=False
    if verbose:
        print(n,cut,index,cfs[index],h-cut,shift_gain,s,L,width,period,cert,
              'double' if rational else 'prefix',flush=True)
    return s,cert,d,center


def audit(path, threshold=None):
    print('N cut index next back forward shift digits width period inverse_floor checks')
    seen={}
    total=0
    best=0
    finished=False
    passed=0
    for line in path.read_text().splitlines():
        if line.startswith('done '):
            assert total==int(line.split()[-1])
            finished=True
        if line.startswith('hit '):
            n,t,j,q,k,est=map(int,line.split()[1:])
            assert est==(q+2)*5**k
            assert threshold is None or est>=threshold
            total+=1
            s,cert,d,c=replay(n,t,j,q,k)
            if threshold is not None and cert>=threshold:
                passed+=1
            key=(s,d,c)
            if key in seen:
                assert seen[key][1]==cert
                print('same normalized vector as hit',seen[key][0],flush=True)
            else:
                seen[key]=(total,cert)
            best=max(best,cert)
    assert finished
    floors=[v for j,v in seen.values()]
    print('hits',total,'distinct vectors',len(seen),'positive floors',
          sum(v>0 for v in floors),'best inverse floor',best)
    if threshold is not None:
        print('inverse above',threshold,'hits',passed,
              'distinct vectors',sum(v>=threshold for v in floors))


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--seed',type=int,nargs=2,metavar=('N','T'))
    cli.add_argument('--check',type=Path,metavar='EXE')
    cli.add_argument('--path',type=Path,default=Path('.work/stream5.in'))
    cli.add_argument('--replay',nargs=3,type=int,metavar=('N','T','INDEX'))
    cli.add_argument('--audit',type=Path)
    cli.add_argument('--threshold',type=int,
                     help='original integer screen threshold for the audit')
    cli.add_argument('--old',action='store_true')
    a=cli.parse_args()
    if a.seed:
        seed(*a.seed,a.path)
    if a.check:
        controls(str(a.check.resolve()),a.path)
    if a.replay:
        replay(*a.replay)
    if a.audit:
        audit(a.audit,a.threshold)
    if a.old:
        for n,t,j,s,cert in TESTS:
            assert replay(n,t,j)[:2]==(s,cert)


if __name__=='__main__':
    main()

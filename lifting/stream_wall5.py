"""Verify the structured Hankel computation for large Lai-Sprang windows.

The two short polynomials can be provided as raw F5 bytes or built by
stream_wall5.rs. Their source is immaterial to the verification.
"""
import argparse
from collections import Counter, defaultdict
from pathlib import Path
from witness5 import word


def product(a,b,mod):
    """Exact convolution of two nonnegative coefficient lists, then reduce."""
    assert min(a)>=0 and min(b)>=0
    slot = max(1, (min(sum(a)*max(b),sum(b)*max(a)).bit_length()+7)//8)
    def pack(x):
        return int.from_bytes(b''.join(v.to_bytes(slot,'little') for v in x),'little')
    raw = (pack(a)*pack(b)).to_bytes(slot*(len(a)+len(b)-1),'little')
    return [int.from_bytes(raw[j:j+slot],'little')%mod for j in range(0,len(raw),slot)]


def hankel(w,q,n,mod):
    m=len(q)
    assert len(w)>=m+n-1
    return product(w[:m+n-1],q[::-1],mod)[m-1:m+n-1]


def validate(w,g,f,mod):
    n=len(g)
    assert len(f)==n+1 and f[-1]==1
    assert hankel(w,g,n,mod)==[0]*(n-1)+[1]
    assert hankel(w,f,n,mod)==[0]*n


def checks(w,L,M,g,f,mod):
    n=len(g)
    assert L<n<M
    validate(w,g,f,mod)
    def shift(a):
        # The shift preserves every required zero but the last.
        r=sum(x*y for x,y in zip(a,w[n:]))%mod
        return [((a[i-1] if i else 0)-r*g[i])%mod for i in range(n)]+a[n-1:]
    rows=[]
    a=g
    for i in range(n-1-L):
        rows.append(a+[0]*(M-len(a)))
        b=shift(a)
        a=[(x-b[-1]*y)%mod for x,y in zip(b[:-1],f)]
    a=f
    for i in range(M-n):
        rows.append(a+[0]*(M-len(a)))
        if i+1<M-n:
            a=shift(a)
    return rows


def classes(rows,mod):
    bins=defaultdict(list)
    bad=[]
    for j,v in enumerate(zip(*rows),1):
        u=next((a for a in v if a%5),0)
        if not u:
            bad.append(j)
            continue
        t=pow(u,-1,mod)
        y=0
        for digit in v:
            y=mod*y+(t*digit)%mod
        bins[y].append(j)
    pairs=[p for p in bins.values() if len(p)>1]
    print('mod',mod,'checks',len(rows),'zero mod 5',len(bad),'projective classes',len(bins),
          'nonsingletons',len(pairs))
    return bad,pairs


def run(s,L,M,path):
    data=list(path.read_bytes())
    n=len(data)//2
    assert len(data)==2*n+1 and max(data)<5
    g,f=data[:n],data[n:]
    w=word(s,2*M)
    rows=checks(w,L,M,g,f,5)
    print(f's={s} L={L} M={M} full rank of order {n} confirmed')
    bad,pairs=classes(rows,5)
    # H^{-1} e_0 = (g(0)f-f(0)g)/T.
    dual=[(g[0]*x-f[0]*y)%5 for x,y in zip(f[1:],g[1:]+[0])]
    points=[j for j in bad if j<=n and dual[j-1]]
    print('unit singleton positions',len(points),points[:20])
    return rows

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('s',type=int)
    cli.add_argument('L',type=int)
    cli.add_argument('M',type=int)
    cli.add_argument('path',type=Path)
    args=cli.parse_args()
    run(args.s,args.L,args.M,args.path)

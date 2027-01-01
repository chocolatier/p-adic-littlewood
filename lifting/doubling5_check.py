"""Independent small-block, precision, and log cross-checks for DOUBLING5."""
from pathlib import Path
from math import gcd
from inverse5 import direct
from doubling5 import cf_pair
from continuant5 import full
from visits5 import directions
from reverse5 import boundaries


def literal():
    for b in range(9,13):
        B=1<<b
        c,L,d,r,K=cf_pair(b,True)
        if b<=11:
            # Invert the original, larger A_{2B}/g modulo EF/g.
            _,old,I=direct(b+1)
            Y=5**B
            E=Y**4+1
            g=6*B
            F=Y**4-1
            V=-5*Y**3-37*Y**2-11*Y-23
            u,z=divmod(146*I-V*g,E)
            assert not z and old*g==E*F and c==(u+50*g)*pow(5,-B//2,L)%L
        for k in (1,18,64,65,300):
            div,mat=full(b,k)
            assert div==d and mat==tuple(x%(5**k) for x in K)
        # An independent literal forward check, including the chart at infinity.
        low,high=boundaries(r,B,B//2,d)
        back=list(directions(r[::-1],6))
        q,v,p,w=1,0,0,1
        m,t,omega,_=K
        om,mm=omega%5,m%5
        for j,a in enumerate(r):
            if low<=j<high:
                slope=back[len(r)-1-j]
                if slope<5**6:
                    assert (om*q-mm*p)%5!=0
                    assert ((t-m*slope)%5**6==0)==(q%5**6==0)
                    assert gcd(q,5**6)==gcd(t-m*slope,5**6)
                else:
                    assert q%5 and (omega*q-m*p)%5==0
            q,v,p,w=q*a+v,q,p*a+w,p
        assert (q,v,p,w)==K
        print('b',b,'literal block and suffix checks, all four matrix entries at k=1,18,64,65,300')


def logs():
    folder=Path(__file__).parent
    def rows(name):
        return [x.split() for x in (folder/name).read_text(encoding='utf-8-sig').splitlines()[1:]]
    W=rows('doubling5-windows.txt')
    S=rows('visits5.txt')
    assert len(W)==len(S)==15
    for b,(u,v) in enumerate(zip(W,S),5):
        e,div,n,l,h,k,j,t,z=map(int,u[:9])
        a,r,s,c,width,f,last,blocks,seen,size=map(int,v)
        hist=list(map(int,u[-1].split(',')))
        assert b==a==e and (r,s)==(l,h) and h<n-1 and l<=j<=h
        assert sum(hist)==h-l+1 and len(hist)==k+1 and hist[-1]
        assert l<=f<=last<=h and last-f+1==width>=6*5**(c-1)
        assert c<=t<=k and seen<size==6*5**c and z<5**(t+1)
        assert blocks*width<=h-l+1
        if c==t:
            assert z<=seen<=z+5**c
        if b>=9:
            d,K=full(b,1)
            assert d==div and u[9]==''.join(map(str,K))
    print('15 aligned logs, all counts, cutoffs and endpoint residues passed')


if __name__=='__main__':
    literal()
    logs()

"""Rebuild high-gain witnesses directly on the smaller descent lattice."""
from half5 import digits_cf, inverse
from descent5 import smaller, inverse as slope, lift
from stream5 import matrix, prefix, ndigits, depth


def find(b,t,floor):
    J,M=slope(b,t,inverse)
    g=6*b
    y,F,E,a,K,P,V=smaller(b)
    print('B',b,'t',t,'digits of modulus',ndigits(M),flush=True)
    cf=[]
    for idx,nxt in enumerate(digits_cf(M,J)):
        if nxt>=floor-1:
            q,u,p,v=matrix(cf,0,len(cf))
            assert q*v-p*u==(-1)**idx
            r=g*q
            z=J*q-M*p
            d=lift(b,t,r,z)
            if d<0:
                r,z,d=-r,-z,-d
            print('index next',idx,nxt,'digits of r,z,d',*(ndigits(abs(j)) for j in [r,z,d]),flush=True)
            if d and d%5 and t<2*b and depth(r+2*d,2*b)==t:
                l=ndigits(d)
                s=4*b-t
                assert depth(z+(2-11*(y//25))*r,2*b-2)==t-2
                assert 146*d*r==25*E*r*z+V*r*r
                width=2*l+52
                big=5**width
                c,err=divmod(d*prefix(s,width),big)
                if 2*err>big:
                    c+=1
                    err-=big
                assert d*floor*(abs(err)+d)<big<d*(floor+1)*(abs(err)-d)
                # A fresh check directly from the original rational block.
                A=prefix(4*b,8*b)
                assert (c*5**t-d*prefix(s,t))*F*E==A*d-r
                assert 5**t*F*E//abs(d*r)==floor
                print('gains',depth(z+2*r,2*b-2),t-2,'reduced inverse floor',
                      g*M//abs(r*z),'actual inverse floor',floor)
                return idx,nxt,d
        cf.append(nxt)
    raise AssertionError('expected large convergent not found')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    for case in [(32,7,21696637),(8192,3800,491695192),(131072,69059,1244398355342)]:
        find(*case)

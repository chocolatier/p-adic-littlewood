"""Check the two flanks of the large quotient in the real and reduced CFs.

Uses only integer operations. See PARENT5.md. The main parent selection
uses only the scale and the earlier cut.
"""
from half5 import digits_cf
from parent5 import example, ndigits, five


def first_difference(label, pairs):
    """The last one or two expansions must agree through the mismatch."""
    expansions=[digits_cf(den,num) for num,den in pairs]
    start=[]
    for i,group in enumerate(zip(*expansions)):
        assert group[1]==group[-1]
        if group[0]!=group[1]:
            print(label,'common',i,'first different',group[0],group[1],
                  'start',start,flush=True)
            return i
        if i<10:
            start.append(group[0])
    raise ValueError('end of a rational before the first mismatch')


def flanks(hit):
    a=hit.owner
    q,v=hit.q,hit.vt
    d,r,z=abs(hit.d),hit.r,abs(hit.z)
    sign=1 if hit.d>0 else -1
    assert hit.z*hit.d>0
    N=5**hit.t*a.D
    u,rest=divmod(N//a.g-d*v,q)
    assert rest==0
    middle,nu=divmod(u,d)
    assert middle==hit.next and 0<nu<d
    # This also checks the orientation of the previous real neighbor.
    assert (nu*hit.center+sign)%d==0
    right,rem=divmod(hit.M-v*z,q)
    assert rem==0
    right-=middle*z
    assert 0<right<z
    # epsilon = -Y^(-6) + O(Y^(-8)) with absolute error < 4Y^(-8).
    # For the real right flank use a small interval. Its two rational
    # endpoints must agree through the first distinct partial quotient.
    y2=a.Y*a.Y
    y8=a.D+1
    width=max(50,2*ndigits(r)-2*a.B-hit.t+50)
    scale=5**width
    def offset(e):
        den=r*(r*y8-e*hit.d)
        assert den>0
        return (scale*N*e)//den
    low,high=offset(y2-4),offset(y2+4)+1
    if sign<0:
        low,high=-high,-low
    low+=scale*v//q
    high+=scale*v//q+1
    assert 0<low<high<scale
    # Recover every earlier real next digit from the final neighbor.
    # The earlier numerator is 5^j times the final one modulo d.
    m=hit.scale
    carry=(-nu*pow(d,-1,m))%m
    real_path=[]
    for j in range(hit.h,-1,-1):
        b=5**j
        real_path.append((middle-(carry%b))//b)
    # Separate reduced side, using the preceding denominator modulo q.
    turn=(-v*pow(q,-1,m))%m
    aux_path=[(hit.next-(turn%5**j))//5**j for j in range(hit.h,-1,-1)]
    assert aux_path==hit.stairs
    # H = a*q*d+v*d+nu*q is divisible by 5^j through j=t.
    # Thus the two residues give exactly the same next digit.
    assert N//a.g==middle*q*d+v*d+nu*q
    count=min(hit.t,hit.h)
    for j in range(1,count+1):
        b=5**j
        assert real_path[hit.h-j]==aux_path[hit.h-j]
        assert b*real_path[hit.h-j]+turn%b+carry%b==middle
    print('two residue words',five(turn%5**count,count),five(carry%5**count,count),
          'from digit',real_path[hit.h-count],flush=True)
    print('real quotient path',real_path)
    print('unequal path positions',[j for j in range(hit.h+1) if real_path[j]!=aux_path[j]])
    print('common central digit',middle,'real right flank interval width in scaled units',
          high-low,flush=True)
    left=first_difference('reduced left / real right',[(v,q),(low,scale),(high,scale)])
    other=first_difference('reduced right / real left',[(right,z),(nu,d)])
    return left,other


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    for B,u in [(32,-3),(8192,3788),(131072,69043)]:
        flanks(example(B,u,strict=B!=8192))

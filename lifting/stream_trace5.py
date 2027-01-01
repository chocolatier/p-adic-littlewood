"""Integer traces and backward gains for the large streamed hits.

Run from the project root with python -B lifting/stream_trace5.py.
--csv writes the full traces to a specified path. No dependencies.
"""
import argparse
import csv
from contextlib import nullcontext
from pathlib import Path

from balance5 import balance, polynomial_value, report, template
from stream5 import depth, matrix, ndigits, prefix, quotients, replay
from witness5 import digits, word


BEST = (262144,69056,1235648)


def split_digits(d, length):
    """Low digits first, allowing internal zeros."""
    if length <= 128:
        v = digits(d) if d else []
        assert len(v) <= length
        return v+[0]*(length-len(v))
    k = length//2
    x, y = divmod(d, 5**k)
    return split_digits(y, k)+split_digits(x, length-k)


def trace(which, file=None):
    s, floor, d, c = replay(*which)
    assert floor > 10
    L = ndigits(d)-1
    width = 2*L+54
    b = 5**width
    delta = d*prefix(s, width)-c*b
    low = abs(delta)-d
    high = abs(delta)+d
    assert low > 0 and floor*d*high < b < (floor+1)*d*low
    M = width-ndigits(high)
    assert M >= L and 5**M*high < b < 5**(M+1)*low
    # Follow the same d forward to the first product in (1/10,1/2).
    r = 0
    while 10*5**r*d*high < b:
        r += 1
    assert 2*5**r*d*high < b < 10*5**r*d*low
    y = c*5**r-d*prefix(s, r)
    a = list(quotients(d, y))
    u, v, w, z = matrix(a, 0, len(a))
    assert (u, w) == (d, y)
    sign = 1 if delta > 0 else -1
    assert abs(d*z-y*v) == 1
    if d*z-y*v != sign:
        v = d-v
        z = y-z
    assert d*z-y*v == sign and 0 < v < d
    # The next partial quotient of the true real cut. The two possible
    # finite continued fractions of y/d have opposite previous neighbors.
    nxt = (b-v*high*5**r)//(d*high*5**r)
    assert nxt == (b-v*low*5**r)//(d*low*5**r)
    assert 1 <= nxt <= 9
    print(f'L={L} M={M} sign={sign:+d} s+r={s+r} r={r} real next={nxt}')
    assert depth(y+d*prefix(s, r),r+1) >= r
    print(f'left residue after r steps={c%5}, preceding digit={word(s-1,1)[0]}, '
          f'next test={(c+d*word(s-1,1)[0])%5}')
    q = split_digits(d, L+1)
    w = word(s, L+M)
    with (file.open('w', encoding='ascii', newline='') if file else nullcontext()) as f:
        tab = csv.writer(f, lineterminator='\n') if f else None
        if f:
            tab.writerow(['representation','modulus','i','q_i','U_i','C_i','C_i_mod'])
        U, C = report(w,d,c,q,'ordinary',1,tab)
        print('  q sum',sum(q),'raw range',min(U),max(U))
        q1 = balance(q,[0]*(L+1),1)
        U, C = report(w,d,c,q1,'signed',0,tab)
        print('  signed raw range',min(U),max(U))
        B = 1 << (L.bit_length()-3)
        if M > L+B:
            print('template length not covered')
            return
        P = [1]
        t = 4*B-s
        if 1 <= t <= B and 6*B <= L and t+4*B <= M < t+7*B:
            P = [6,2,9]
        D = template(L,B,P)
        delta = []
        for j in range(M):
            u = sum(a*(w[(i+4)*B+j]-w[i*B+j]) for i,a in enumerate(P))
            if u:
                delta.append((j+1,u))
        if len(P)==3:
            assert delta==[(t,25),(t+3*B,5),(t+4*B,-37)]
        else:
            assert len(delta) <= 6
        print('  B',B,'P',P,'unscaled raw pulses',delta)
        for k in (1,2,3,7):
            m = 5**k
            scalar = d*pow(polynomial_value(D,m),-1,m)%m
            q1 = balance(q,[x*scalar%m for x in D],m)
            U, C = report(w,d,c,q1,'template',k,tab)
            assert [(i,t%m) for i,t in enumerate(U,1) if t%m] == [
                (i,a*scalar%m) for i,a in delta if a*scalar%m]
            c0=(c-sum(D[i]*prefix(s,i) for i in range(B,L+1,B) if D[i])*scalar)%m
            assert c0==C[0]%m
            # Check every reduced carry separately, using only the
            # boundary value and the list of raw impulses.
            event=dict(delta)
            for j in range(1,M+1):
                c0=(5*c0-scalar*event.get(j,0))%m
                assert c0==C[j]%m


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--triple',type=int,nargs=3,default=BEST,metavar=('N','T','INDEX'))
    cli.add_argument('--csv',type=Path)
    args = cli.parse_args()
    trace(args.triple,args.csv)

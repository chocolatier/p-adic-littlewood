"""Independent integer certificates for two compact 0,2,3 witnesses.

The method of discovery is irrelevant to the checks. Only the shift, the
length of the prefix and the advertised target are used to find the fraction.
Run python lifting/compact5.py --data to regenerate the second carry table.
"""
import argparse
import csv
import itertools
import json
from math import gcd

from five import get_candidate
from witness5 import BASE, a, block, carries, digits, hankel, value, word


def recurrence(seq):
    """One recurrence in increasing index order over F_5. Verify on use."""
    c, old, l, shift, inv = [1], [1], 0, 1, 1
    for t in range(len(seq)):
        disc = sum(x*y for x, y in zip(c, seq[t-l:t+1][::-1])) % 5
        if disc:
            scale = disc*inv % 5
            grow = 2*l <= t
            if grow:
                before = c[:]
                c.extend([0]*(t+1-2*l))
            for i, x in enumerate(old):
                c[i+shift] = (c[i+shift]-scale*x) % 5
            if grow:
                old, inv, l, shift = before, pow(disc, -1, 5), t+1-l, 0
        shift += 1
    return c[::-1]


def support_test(w, m):
    """Any output supported on one column is perpendicular to these rows."""
    b = recurrence(w)
    assert any(b)
    assert all(sum(x*y for x, y in zip(b, w[t:t+len(b)])) % 5 == 0
               for t in range(len(w)-len(b)+1))
    covered = {t+j for t in range(m-len(b)+1)
               for j, v in enumerate(b) if v}
    assert len(covered) == m
    return b


def continued(v, b, d, c):
    """Check the indicated cut by Euclidean division of exact rationals."""
    r, t, u, q, i = b, v, 0, 1, 0
    while q < d:
        j, rem = divmod(r, t)
        u, q, r, t = q, u+q*j, t, rem
        i += 1
    assert q == d and abs(c*b-v*d) == t
    return i, r//t


def verify(s, width, target, h, save):
    w = word(s, width)
    v, b = value(w), 5**width
    d = get_candidate(v, b)
    c = (d*v+b//2)//b
    assert d % 5 and gcd(d, c) == 1
    err = c*b-d*v
    assert target*d*(err+d) < b < (target+1)*d*(err-d)
    # Every return at this period has exactly the same tested prefix.
    step = 8*max(i & -i for i in range(s+1, s+width+1))
    assert all(step % (8*(i & -i)) == 0 for i in range(s+1, s+width+1))
    assert (c+d*a(s)) % 5
    assert 2*5**h*d*(err+d) < b < 10*5**h*d*(err-d)
    print(f'shift={s} width={width} period={step} bound=1/{target}')
    # Endpoints have the same convergent, index and next digit. Also check
    # containment in the relevant continued fraction cylinder by the
    # continued-fraction interval property.
    for i in ([0, 3, 7, 9, h] if s == 121 else [0, 2, h]):
        center = 5**i*c-block(s, i)*d
        num, den = v % 5**(width-i), 5**(width-i)
        assert (center+d*block(s, i)) == 5**i*c
        idx, nxt = continued(num, den, d, center)
        assert continued(num+1, den, d, center) == (idx, nxt)
        print(f'  shift {s+i} convergent {idx} next {nxt} '
              f'inverse score {b/(5**i*d*err):.8f}')
    m = 0
    while 5**(m+1)*(err+d) < b:
        m += 1
    assert 5**(m+1)*(err-d) > b
    q = digits(d)
    l = len(q)-1
    assert m+l <= width
    raw, C = carries(w[:m+l], q, c)
    print(f'  {l+1} digits, {m} columns, carries {min(C)}..{max(C)}, '
          f'nonzero mod 5 {sum(x % 5 != 0 for x in raw)}')
    if s != 24395:
        return
    assert (l, m) == (956, 969)
    rec = support_test(w[:m+l], m)
    assert len(rec) == 964 and hankel(w[:m+l])[l+1] == 1
    print('  A length-963 recurrence and its five translates exclude '
          'any one-column representation.')
    if save:
        path = BASE/'strong5.csv'
        with path.open('w', encoding='utf-8', newline='') as f:
            out = csv.writer(f, lineterminator='\n')
            out.writerow(['j', 'a(24395+j)', 'q_j', 'U_j', 'C_j'])
            for j, row in enumerate(itertools.zip_longest(
                    ['']+w[:m+l], q, ['']+raw, C, fillvalue='')):
                out.writerow([j, *row])
        data = dict(shift=s, d=str(d), c=str(c), return_step=step, width=width,
                    left_relation=rec, leading_hankel=hankel(w[:m+l]))
        (BASE/'strong5.json').write_text(json.dumps(data)+'\n', encoding='utf-8')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--data', action='store_true')
    args = p.parse_args()
    verify(121, 600, 21696637, 10, args.data)
    verify(24395, 2048, 2933279097, 13, args.data)

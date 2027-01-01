"""Exact integer replay of variable-depth backward interval proofs.

Unlike check_fork.py, opcode 255 now introduces a preorder tree. An internal
node is 0. An odd number is a positive denominator. A 2 invokes the orbit
minimum, and a 4 reads a previously proved bound for precisely the same
residue and depth. Reuse does not require any continuity assertion.
"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from random import Random
import subprocess
import sys

from check_fork import MESH, ROOT, nearest, require


def integer(it):
    word = 0
    for i, byte in enumerate(it):
        require(i < 16, 'LEB integer too long')
        word |= (byte % 128) << (7*i)
        if byte < 128:
            require(not i or byte, 'non-minimal LEB integer')
            return word
    raise ValueError('truncated LEB integer')


def replay(e, lo, hi, data, *, depth=40, steps=None, mesh=MESH):
    require(e >= 6 and 0 <= lo < hi and 2*hi <= mesh, 'endpoints')
    require(0 <= depth <= 64, 'invalid depth')
    nums = Counter()
    memo = {}
    it = iter(data)
    a, b = hi, mesh

    def walk(k, s):
        require(k <= depth, 'oversize tree')
        t = 1 << k
        # s represents minus the common signed origin, reduced modulo t.
        d = integer(it)
        if d == 4:
            require((k,s) in memo, 'unproved reuse')
            nums['reuse'] += 1
            return memo[k,s]
        if not d:
            nums['fork'] += 1
            u, v = walk(k+1, s)
            f, g = walk(k+1, s+t)
            result = (u,v) if u*g >= f*v else (f,g)
        elif d == 2:
            # Both c=-s and c=t-s are available. Use the stronger of them.
            nums['prior'] += 1
            result = (s,t-1) if s*(t+1) <= (t-s)*(t-1) else (t-s,t+1)
        else:
            require(d % 2 == 1, 'unknown leaf code')
            # Test signed c. The right boundary must be at least a/b.
            c = t*nearest(d*(a+s*b), t*b) - d*s
            require((d*s+c) % t == 0, 'wrong residue')
            require(e*d*abs(d*a-c*b) <= t*b, 'leaf misses frontier')
            nums['leaf'] += 1
            nums['negative'] += int(c < 0)
            result = max(0,e*d*c-t), e*d*d
        memo[k,s] = result
        return result

    for n in it:
        nums['steps'] += 1
        old_a, old_b = a, b
        if n == 255:
            nums['tree'] += 1
            a,b = walk(1,1)
        else:
            d = integer(it)
            if d == 0:
                t = 1 << n
                c = nearest(t*a,b)
                require(n and abs(t*a-c*b) <= a, 'descent misses frontier')
                a,b = c,t+1
            else:
                q = d << n
                c = nearest(q*a,b)
                w = 2 if not n and c % 2 and d % 2 else 1
                require(e*d*abs(q*a-c*b) <= w*b, 'ordinary misses frontier')
                a,b = max(0, e*d*c-w), e*d*q
        require(a*old_b <= old_a*b, 'upward jump')
    require(steps is None or nums['steps'] == steps, 'step count')
    require(a*mesh <= b*lo, 'not covered')
    nums['records'] = len(memo)
    # The recursive local function points to its own closure. Release
    # the batch's potentially large memo before the next worker task.
    del walk
    return nums


def generate(e, hi, limit, depth, budget):
    name = ROOT / '.work' / ('tree.exe' if sys.platform=='win32' else 'tree')
    p = subprocess.run([str(name),'--tree',*map(str,(e,limit,0,hi,depth,budget)),'-'],
                       capture_output=True)
    require(p.returncode in (0,1,2),p.stderr.decode())
    res = dict(x.split('=') for x in p.stderr.decode().split())
    require(int(res['E'])==e and int(res['maxdepth'])==depth, 'grid parameters')
    lo = int(res['bottom'])
    nums = replay(e,lo,hi,p.stdout,steps=int(res['steps']),depth=depth)
    require(int(res['reuse']) == nums['reuse'], 'reuse count')
    require(int(res['splits']) == nums['tree'], 'tree count')
    return nums


def self_test(trials):
    # At 1/4 the common origin is odd, so at depth 1 the orbit bound
    # 1/3 gives no progress. Check a genuine descending step from 1/2.
    data = bytes((255,2))
    require(replay(27,2,3,data,mesh=6)['prior']==1,'predecessor')
    require(replay(27,2,3,data+bytes((255,4)),mesh=6)['reuse']==1,'reuse')
    for bad in [b'', bytes((255,)), bytes((255,4)), bytes((255,6)),
                bytes((255,0,4,2)),bytes((255,0,2)),bytes((255,1)),
                bytes((255,130,0)),data+bytes((255,0,4,4))]:
        try:
            replay(27,2,3,bad,mesh=6)
        except ValueError:
            continue
        raise AssertionError('invalid proof accepted')
    # Check an actual negative c. At s=1, t=32 the center -1 works
    # at E=26 and y=1/10. Other classes here are handled by descent
    # at the first level only in a separate positive test.
    require(32*nearest(11,320)-1 == -1 and 26*11 < 32*10,'negative')
    print('PASS descent, reuse and malformed records')
    if trials:
        rand = Random(12212026)
        total = Counter()
        for test in range(trials):
            e = rand.choice((17,18,21,22,24,25,26,27,28,29))
            h = rand.choice((3,5,12,16,23,29,40))
            hi = rand.randrange(MESH//e, MESH//2)
            nums = generate(e,hi,2500,h,rand.choice((60,160,256)))
            total.update(nums)
        print(f'PASS {trials} random ranges {dict(total)}')


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('file',nargs='*',type=Path)
    p.add_argument('--E',type=int)
    p.add_argument('--lo',type=int)
    p.add_argument('--hi',type=int)
    p.add_argument('--depth',type=int,default=40)
    p.add_argument('--trials',type=int,default=0)
    args = p.parse_args()
    self_test(args.trials)
    for file in args.file:
        nums = replay(args.E,args.lo,args.hi,file.read_bytes(),depth=args.depth)
        print('PASS',file,dict(nums))


if __name__ == '__main__':
    main()

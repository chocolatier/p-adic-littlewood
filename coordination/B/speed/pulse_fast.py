"""Exact fast pulse search for the base-5 windows. Only --numpy needs NumPy.
Run python -B coordination/B/speed/pulse_fast.py --check --numpy from project root.
"""
from itertools import product
from pathlib import Path
from time import perf_counter
from contextlib import redirect_stdout
import io
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[3] / "lifting"))
import pulses5 as base


def checks(w, m, numpy=False):
    """Get two check matrices over Z/mZ for m=5^k by a single elimination."""
    L, M = base.L, base.M
    if numpy:
        import numpy as np
        # Keep products and differences within signed 64-bit range.
        if m > 2**31:
            raise ValueError("Use the Python integer path for large moduli")
        Z = np.empty((M, L+M), dtype=np.int64)
        Z[:, :L] = np.lib.stride_tricks.sliding_window_view(
            np.array(w[1:], dtype=np.int64), L) % m
        Z[:, L:] = np.eye(M, dtype=np.int64)
        for i in range(L):
            j = i + int(np.flatnonzero(Z[i:, i] % 5)[0])
            if i != j:
                Z[[i,j]] = Z[[j,i]]
            Z[i,i:] = (Z[i,i:] * pow(int(Z[i,i]), -1, m)) % m
            bot = Z[i+1:,i:]
            bot -= bot[:,0:1] * Z[i,i:]
            bot %= m
        V = Z[L:, L:].tolist()
        row = [pow(5,j+1,m) for j in range(L)] + [0]*M
        # Kill the left block of [5,25,... | 0] to get -r on the right.
        row = np.array(row, dtype=np.int64)
        for i in range(L):
            if row[i]:
                row[i:] = (row[i:] - row[i]*Z[i,i:]) % m
        r = ((-row[L:]) % m).tolist()
    else:
        V, T = base.nulls(w, 'carry', m)
        weights = [pow(5,j+1,m) for j in range(L)]
        r = [sum(a*b for a,b in zip(weights,col)) % m for col in zip(*T)]
    h0 = w[:M]
    factor = pow(1-sum(a*b for a,b in zip(r,h0)), -1, m)
    raw = [[(a+gain*b*factor) % m for a,b in zip(row,r)]
           for row,gain in zip(V,base.matvec(V,h0,m))]
    assert all((a-b)%5 == 0 for x,y in zip(raw,V) for a,b in zip(x,y))
    return raw, V


def pack(values):
    return sum((x%5) << (4*j) for j,x in enumerate(values))


class DigitSearch:
    """One nibble per F_5 coordinate, independent of the number of checks."""
    def __init__(self, cols):
        self.one = ((1 << (4*len(cols[0]))) - 1) // 15
        self.scaled = [[pack(a*x for x in col) for a in range(5)] for col in cols]
        self.lookup = {}
        self.singles = []
        for i, multiples in enumerate(self.scaled):
            for a in range(1,5):
                code = multiples[a]
                self.lookup.setdefault(code, []).append((i,a))
                self.singles.append((code,i,a))

    def sub(self, x, y):
        t = x + 5*self.one - y
        return t - 5*(((t+3*self.one) & (8*self.one)) >> 3)

    def new(self, goal, allow):
        if not goal:
            yield ()
        if not allow:
            return
        lookup = self.lookup.get
        sub = self.sub
        for j in lookup(goal, ()):
            yield (j,)
        if allow < 2:
            return
        for x,i,a in self.singles:
            t = sub(goal,x)
            for j in lookup(t, ()):
                if i < j[0]:
                    yield (i,a), j
            if allow == 3:
                for y,l,b in self.singles[4*(i+1):]:
                    for j in lookup(sub(t,y), ()):
                        if l < j[0]:
                            yield (i,a), (l,b), j

    def initial(self, goal, numpy=False):
        if not numpy or self.one.bit_length()>61:
            yield from self.new(goal,3)
            return
        import numpy as np
        yield from self.new(goal,2)
        # Batch the first two single terms. Binary search checks presence
        # only, then the list-valued bucket restores every third term.
        codes = np.array([t[0] for t in self.singles],dtype=np.uint64)
        keys = np.array(sorted(self.lookup),dtype=np.uint64)
        stop = len(codes)
        step = 64
        for lo in range(0,stop,step):
            tail = lo+4
            if tail >= stop:
                break
            targets = np.array([self.sub(goal,int(x)) for x in codes[lo:lo+step]],
                               dtype=np.uint64)
            rem = targets[:,None] + np.uint64(5*self.one) - codes[None,tail:]
            rem -= 5*(((rem+np.uint64(3*self.one)) & np.uint64(8*self.one)) >> 3)
            idx = np.searchsorted(keys,rem)
            np.minimum(idx,len(keys)-1,out=idx)
            for u,v in zip(*np.nonzero(keys[idx] == rem)):
                _,i,a = self.singles[lo+u]
                _,j,b = self.singles[tail+v]
                if i < j:
                    for k in self.lookup[int(rem[u,v])]:
                        if j < k[0]:
                            yield (i,a), (j,b), k

    def lift(self, cols, syndrome, prev, m, full=None):
        if len(prev)==3 and full is not None:
            yield from full(cols,syndrome,prev,m)
            return
        residual = [a-sum(v*cols[j][i] for j,v in prev) for i,a in enumerate(syndrome)]
        assert all(v%m == 0 for v in residual)
        target = pack(v//m for v in residual)
        active = {j for j,_ in prev}
        if len(prev)==3:
            # The last active digit must match the remaining syndrome.
            (i,x),(j,y),(k,z) = prev
            for a,ca in enumerate(self.scaled[i]):
                rem = self.sub(target,ca)
                for b,cb in enumerate(self.scaled[j]):
                    final = self.sub(rem,cb)
                    for c,cc in enumerate(self.scaled[k]):
                        if cc == final:
                            yield ((i,x+m*a),(j,y+m*b),(k,z+m*c))
            return
        for offsets in product(range(5), repeat=len(prev)):
            goal = target
            entries = []
            for (i,x),a in zip(prev, offsets):
                goal = self.sub(goal,self.scaled[i][a])
                entries.append((i,x+m*a))
            for extra in self.new(goal,3-len(prev)):
                if all(i not in active for i,_ in extra):
                    yield tuple(sorted(entries+[(j,m*a) for j,a in extra]))


def fast(w,q,c,numpy=False,full=None):
    start = perf_counter()
    raw, carry = checks(w,625,numpy)
    check_time = perf_counter()-start
    U, C = base.carries(w,q,c)
    answer = []
    digit = DigitSearch(list(zip(*raw)))
    for V,y in [(raw,U),(carry,C[1:])]:
        cols = list(zip(*V))
        syndrome = base.matvec(V,y,625)
        out = {}
        if not answer:
            prev = list(digit.initial(pack(syndrome),numpy))
            first = prev
            raw_syndrome = syndrome
        else:
            assert all((a+b)%5==0 for a,b in zip(raw_syndrome,syndrome))
            prev = [tuple((j,5-a) for j,a in v) for v in first]
        for m in [1,5,25,125]:
            if m != 1:
                prev = [z for v in prev for z in digit.lift(cols,syndrome,v,m,full)]
            assert len(set(prev))==len(prev)
            for z in prev:
                assert all((sum(v*cols[j][i] for j,v in z)-a)%(5*m)==0
                           for i,a in enumerate(syndrome))
            out[m*5] = [base.show(z) for z in prev]
        answer.append(out)
    return answer, check_time, perf_counter()-start


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    d,c = base.witness()
    w = base.word(base.S,base.L+base.M)
    q = base.digits(d)
    use_np = "--numpy" in sys.argv
    full = None
    if "--active3" in sys.argv:
        sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "A" / "speed"))
        from active3 import update3
        full = update3
    if use_np:
        import numpy  # exclude one-time import from steady-state measurements
    if "--check" in sys.argv:
        start = perf_counter()
        with redirect_stdout(io.StringIO()):
            baseline = [base.all_three(w,q,c,kind)[0] for kind in ('raw','carry')]
        before = perf_counter()-start
        print("original seconds", round(before,4))
    for np_flag in ([False,True] if use_np else [False]):
        results,elim,total = fast(w,q,c,np_flag,full)
        print("NumPy" if np_flag else "Python", "elimination",round(elim,4),
              "total",round(total,4),"counts", [[len(r) for r in t.values()] for t in results])
        if "--check" in sys.argv:
            assert all(sorted(a[m])==sorted(b[m]) for a,b in zip(results,baseline)
                       for m in (5,25,125,625))
            print("all eight exact survivor lists match (up to order); speedup",
                  round(before/total,2), "x")


if __name__ == "__main__":
    main()

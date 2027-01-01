"""Boundary, scheduler and ledger checks specific to the E=27 join.

No proof search or Lean invocation. The final statement still has to be
checked by finish27.py with the actual public batch modules.
"""
from itertools import combinations
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory
import unittest

from audit27 import endpoints
from finish27 import HALF, combined_text, minimal, solo_slots, union_rows, ForkProofs
from native_grid import PARTS, digest, dump, identifier
from check_tree import replay


def entry(lo,hi):
    # Only used by endpoint tests. No bytes or proof are generated here.
    return dict(E=27,lo=lo,hi=hi,kind="grid",bytes=2,steps=1,sha256="0"*64)


class FinishChecks(unittest.TestCase):
    def test_single_unit_gap(self):
        mid=HALF//2
        pair=[entry(0,mid),entry(mid+1,HALF)]
        self.assertEqual(endpoints(pair),[(mid,mid+1)])
        with self.assertRaises(ValueError):
            minimal(pair)
        with self.assertRaises(ValueError):
            combined_text(pair)
        self.assertIn("missing : Antecedent.Verified",combined_text(pair,partial=True))
        self.assertFalse(endpoints(minimal(pair+[entry(mid,mid+1)])))

    def test_all_small_chains(self):
        pts=[0,1,HALF//2,HALF-1,HALF]
        allpairs=list(combinations(pts,2))
        cover={}
        for mask in range(1<<len(allpairs)):
            chain=[entry(*p) for i,p in enumerate(allpairs) if (mask>>i)&1]
            holes=endpoints(chain)
            # Independent Boolean sweep on the four elementary cells.
            full=all(any(r["lo"]<=x and y<=r["hi"] for r in chain)
                     for x,y in zip(pts,pts[1:]))
            self.assertEqual(not holes,full)
            if not full:
                with self.assertRaises(ValueError):
                    minimal(chain)
                continue
            opt=min([len(chain)]+[cover[mask^(1<<i)] for i in range(len(allpairs))
                                 if mask&(1<<i) and mask^(1<<i) in cover])
            cover[mask]=opt
            selected=minimal(chain[::-1])
            self.assertEqual(len(selected),opt)
            pos=HALF
            for r in selected:
                self.assertTrue(r["lo"]<pos<=r["hi"])
                pos=r["lo"]
            self.assertEqual(pos,0)

    def test_duplicate_rules(self):
        r=entry(1,2)
        self.assertEqual(union_rows([r],[r.copy()]),[r])
        with self.assertRaises(ValueError):
            union_rows([r,r])
        self.assertEqual(len(union_rows([r],[dict(r,steps=2)])),2)

    def test_interrupted_module(self):
        # Exercise cache detection without importing or compiling any Lean.
        r=entry(1,2)
        k=identifier(r)
        with TemporaryDirectory() as tmp:
            p=ForkProofs.__new__(ForkProofs)
            p.target=Path(tmp)
            p.key="test"
            marker=p.target/(k+".json")
            files={s:p.target/(k+s) for s in PARTS}
            for file in files.values():
                file.write_bytes(b"example")
            for bad in [b"",b"\x00"*12,b"{",b"[]",b'{"row":23}',b"\xff"]:
                marker.write_bytes(bad)
                self.assertFalse(p.present(r))
            marker.write_text(dump(dict(row=r,stamp=p.stamp(r),
                artifacts={s:digest(file) for s,file in files.items()})),encoding="utf-8")
            self.assertTrue(p.present(r))
            for file in files.values():
                file.write_bytes(b"")
                self.assertFalse(p.present(r))
                file.write_bytes(b"example")
            p.key="different"
            self.assertFalse(p.present(r))

    def test_reservations(self):
        rand=Random(27)
        block=1<<55
        for _ in range(1000):
            n=rand.randint(3,100)
            busy=[tuple(sorted(rand.sample(range(n+1),2))) for _ in range(rand.randrange(7))]
            blocked={j for lo,hi in busy for j in range(lo,hi)}
            slots=solo_slots([[(0,n*block)]],[(a*block,b*block) for a,b in busy],28)
            self.assertEqual(bool(slots),len(blocked)<n)
            prev=0
            for w,i,a,b in sorted(slots,key=lambda z:z[2]):
                self.assertTrue(prev<=a<b<=n*block and w==b-a and i==1)
                self.assertTrue(all(b<=l*block or a>=h*block for l,h in busy))
                prev=b

    def test_tree_exact_endpoint(self):
        # Root branches to d=73 and the orbit minimum. Reuse the result.
        data=bytes([255,0,73,2,255,4])
        self.assertEqual(replay(27,29561,29565,data,mesh=143883)["reuse"],1)
        for lo,stream in [(29560,data),(29561,data[:-1]),(29561,bytes([255,4])),
                          (29561,bytes([255,0,2]))]:
            with self.assertRaises(ValueError):
                replay(27,lo,29565,stream,mesh=143883)


if __name__=="__main__":
    unittest.main()

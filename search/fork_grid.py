"""Search, prove, regenerate and join binary interval batches with three
predecessor levels. Run via lake env from the project root. Every newly
journaled row has a kernel-importable Lean theorem using native_decide.
Unlike grid.py this script needs the --residues mode of the Rust program.
"""
from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from time import monotonic

from grid import DEN, HALF, EXE, ROOT, bridge, gaps, partition, require, summary
from native_grid import (LIB, EXT, PARTS, dump, identifier, digest, setup_env,
                         rows_from, compile_args)
from join_native import render

GRID = ROOT/'.work'/('grid3'+EXE)


def generate(e, hi, limit, lo=0, kind='grid'):
    if kind == 'grid':
        call = [str(GRID), '--residues', str(e), str(limit), '128', str(lo), str(hi), '-']
        p = subprocess.run(call, capture_output=True)
        require(p.returncode in (0, 1, 2), p.stderr.decode(errors='replace')[-1000:])
        fields = dict(pair.split('=') for pair in p.stderr.decode().split())
        require([int(fields[k]) for k in ('E','bits','start','end')]==[e,128,lo,hi],
                'inconsistent frontier')
        count = int(fields['steps'])
        bottom = int(fields['bottom'])
        data = p.stdout
        if count == 0:
            require(bottom==hi and p.returncode==2 and not data, 'unexpected halt')
            data,bottom,count = bridge(e,hi)
            kind = 'bridge'
        else:
            require(count <= limit, 'step count')
    else:
        require(kind == 'bridge','unknown generator')
        data,bottom,count = bridge(e,hi,limit)
    require(0<=bottom<hi<=HALF and count>0 and data, 'no progress')
    row = dict(E=e,hi=hi,lo=bottom,steps=count,kind=kind,
               bytes=len(data),sha256=sha256(data).hexdigest())
    return row,data


def regenerate(row):
    candidate,data = generate(row['E'],row['hi'],row['steps'],kind=row['kind'])
    require(candidate == row, f"replay mismatch {row} {candidate}")
    return data


def source(row):
    return f'''module
public import PadicLittlewood.Fork
meta import PadicLittlewood.Fork
open PadicLittlewood
private def bytes : String := include_str "data.txt"

set_option maxHeartbeats 4000000 in
public theorem checked_{identifier(row)} :
    ∃ steps, Fork.check {row['E']} {row['lo']} {DEN} {row['hi']} {DEN} steps = true :=
  Fork.packed_sound bytes (by native_decide)
#print axioms checked_{identifier(row)}
'''


class Proofs:
    def __init__(self, e, work):
        self.e = e
        self.work = work.resolve()
        self.package = f'CheckedGrid{e}'
        self.target = self.work/self.package
        self.target.mkdir(parents=True, exist_ok=True)
        self.env = setup_env(self.work)
        self.flags, key = compile_args(False)
        dll = list(LIB.glob('*padicLittlewood_PadicLittlewood_Fork'+EXT))
        require(len(dll)==1, 'Run lake build PadicLittlewood.Fork:dynlib')
        self.flags.append('--load-dynlib='+str(dll[0]))
        paths=dll+[LIB/'PadicLittlewood'/'Fork.olean',ROOT/'PadicLittlewood'/'Fork.lean']
        self.key=key+''.join(digest(p) for p in paths)

    def stamp(self, row):
        return sha256((self.key+source(row)).encode('utf-8')).hexdigest()

    def present(self, row):
        name = identifier(row)
        path = self.target/(name+'.json')
        # The marker and the three public files can survive an interrupted
        # write differently. A partial entry must be replayed from the row.
        try:
            record = json.loads(path.read_text(encoding='utf-8'))
            return (record['row']==row and record['stamp']==self.stamp(row) and
                    all(digest(self.target/(name+s))==record['artifacts'][s] for s in PARTS))
        except (FileNotFoundError, UnicodeDecodeError, json.JSONDecodeError, KeyError, TypeError):
            return False

    def prove(self, row, data):
        name = identifier(row)
        with TemporaryDirectory(prefix='part-',dir=self.work) as temp:
            p = Path(temp)/self.package
            p.mkdir()
            text = data.decode('latin1').replace('\0','\u0100').replace('\r','\u010d').replace('\n','\u010a')
            (p/'data.txt').write_bytes(text.encode('utf-8'))
            del text
            src = p/(name+'.lean')
            src.write_text(source(row),encoding='utf-8')
            args=['lean','-j1','-R',temp,*self.flags,str(src),'-o',str(p/(name+'.olean'))]
            run = subprocess.run(args,cwd=ROOT,env=self.env,capture_output=True)
            msg = (run.stdout+run.stderr).decode('utf-8',errors='replace').strip()
            require(not run.returncode and 'error:' not in msg and 'sorry' not in msg
                    and msg.count('native_decide.ax_')==1 and
                    f"'checked_{name}' depends on axioms" in msg,
                    f"Lean failed for {row}, exit {run.returncode}\n{msg[-1200:]}")
            artifacts = {}
            for suffix in PARTS:
                part = name+suffix
                artifacts[suffix] = digest(p/part)
                shutil.copyfile(p/part,self.target/part)
            record = dict(row=row,stamp=self.stamp(row),artifacts=artifacts,output=msg)
            (p/'result.json').write_text(dump(record)+'\n',encoding='utf-8')
            (p/'result.json').replace(self.target/(name+'.json'))
        return row

    def make(self, hi, target, limit):
        row,data = generate(self.e,hi,limit,target)
        return self.prove(row,data)

    def replay(self, row, fresh=False):
        if not fresh and self.present(row):
            return 'cached'
        self.prove(row,regenerate(row))
        return 'rebuilt'

    def join(self, rows):
        require(not list(gaps(rows)), 'incomplete union')
        imports={}
        for r in rows:
            label=identifier(r)
            require(self.present(r),f"Unverified proof file {label}. Run --replay.")
            paths=[str(self.target/(label+s)) for s in PARTS]
            imports[self.package+'.'+label]=[paths[:2],paths[2:]]
        ordered=sorted(rows,key=lambda r:(r['hi'],r['lo']),reverse=True)
        text=render(self.e,ordered,[identifier(r) for r in rows])
        text=(text.replace('PadicLittlewood.SegmentProof','PadicLittlewood.ForkProof')
              .replace('SegmentsVerified','Fork.Verified')
              .replace('checkSegment','Fork.check')
              .replace('bound_of_joined','Fork.bound'))
        name=f'Combine{self.e}'
        setup=self.work/(name+'.setup.json')
        src=self.work/(name+'.lean')
        src.write_text(text,encoding='utf-8')
        config=dict(name=name,package='padicLittlewood',plugins=[],dynlibs=[],
                    options=dict(autoImplicit=False),isModule=True,importArts=imports)
        setup.write_text(json.dumps(config),encoding='utf-8')
        args=['lean','-j2','-R',str(self.work),'--setup',str(setup),str(src),
              '-o',str(self.work/(name+'.olean'))]
        run=subprocess.run(args,cwd=ROOT,env=self.env,capture_output=True)
        msg=(run.stdout+run.stderr).decode('utf-8',errors='replace')
        log=self.work/(name+'.log')
        log.write_text(msg,encoding='utf-8')
        require(not run.returncode and 'error:' not in msg and 'sorry' not in msg
                and msg.count('native_decide.ax_')==len(rows)
                and all('checked_'+identifier(r) in msg for r in rows),
                f'Lean join failed ({run.returncode}). Inspect {log}\n{msg[:1000]}')
        print(f'PASS {len(rows)} native checks, endpoint proof by kernel reduction. {log}')
        print(msg[:460])


def search(args, proofs, rows):
    tasks=deque(piece for lo,hi in gaps(rows) for piece in partition(lo,hi,args.bits))
    seen={identifier(r) for r in rows}
    start=monotonic()
    total=submitted=added=0
    pending={}
    with args.journal.open('a',encoding='ascii') as log, ThreadPoolExecutor(args.jobs) as pool:
        while pending or tasks:
            while tasks and len(pending)<args.jobs and (not args.batches or submitted<args.batches):
                lo,hi=tasks.popleft()
                job=pool.submit(proofs.make,hi,lo,args.batch)
                submitted+=1
                pending[job]=lo
            if not pending:
                break
            ready,_=wait(pending,return_when=FIRST_COMPLETED)
            for job in ready:
                target=pending.pop(job)
                r=job.result()
                require(identifier(r) not in seen, 'duplicate row')
                seen.add(identifier(r))
                log.write(dump(r)+'\n')
                log.flush()
                rows.append(r)
                added+=1
                total+=r['steps']
                lo=r['lo']
                if lo>target:
                    if len(tasks)<args.jobs and lo-target>2:
                        cut=(lo+target)//2
                        tasks.extend([(target,cut),(cut,lo)])
                    else:
                        tasks.append((target,lo))
                if added<=4 or added%10==0 or r['kind']=='bridge':
                    print(f'batches={len(rows)} added={total:,} '
                          f'rate={total/max(.01,monotonic()-start):,.0f}/s '
                          f'open={len(tasks)+len(pending)}',flush=True)
    if tasks:
        print('Requested batch limit reached. The pending ranges remain unproved.')


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('E',type=int)
    parser.add_argument('journal',type=Path)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--batch',type=int,default=5_000_000)
    parser.add_argument('--batches',type=int,default=0,help='stop after this many new batches')
    parser.add_argument('--bits',type=int,default=10)
    parser.add_argument('--fresh',action='store_true',help='ignore existing proof cache on replay')
    mode=parser.add_mutually_exclusive_group()
    mode.add_argument('--audit',action='store_true',help='only audit logged endpoints')
    mode.add_argument('--sample',type=int,help='rebuild this zero-based row')
    mode.add_argument('--replay',action='store_true',help='rebuild missing batch proofs')
    mode.add_argument('--join',action='store_true',help='compile the final bound from the cached proofs')
    args=parser.parse_args()
    require(17<=args.E<=100 and 5<=args.bits<=18 and 1<=args.jobs<=20 and args.batch>=1 and
            args.batches>=0, 'invalid parameters')
    rows=rows_from(args.journal,args.E) if args.journal.exists() and args.journal.stat().st_size else []
    require(all(r.get('kind') in ('bridge','grid') for r in rows),'wrong journal')
    if args.audit:
        if not summary(rows):
            raise SystemExit('INCOMPLETE')
        return
    work=args.work or ROOT/'.work'/f'fork{args.E}'
    proofs=Proofs(args.E,work)
    if args.join:
        proofs.join(rows)
    elif args.sample is not None:
        print(proofs.replay(rows[args.sample],True))
    elif args.replay:
        count=0
        with ThreadPoolExecutor(args.jobs) as pool:
            for i,status in enumerate(pool.map(lambda r:proofs.replay(r,args.fresh),rows),1):
                count+=int(status=='rebuilt')
                if i%20==0:
                    print(f'{i}/{len(rows)} {count} rebuilt',flush=True)
        print(f'Checked {len(rows)} proofs, {count} rebuilt')
    else:
        search(args,proofs,rows)
        if not summary(rows) and not args.batches:
            raise SystemExit('INCOMPLETE')


if __name__=='__main__':
    main()

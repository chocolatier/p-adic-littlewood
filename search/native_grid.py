"""Turn a streamed grid journal into Lean native_decide theorems.

Run from the project root. Build PadicLittlewood.Stream:dynlib first.
Use --witness-dir for checked bytes saved by grid.py. Missing rows are
regenerated unless --require-witnesses is set. Each batch is exported as
an ordinary public theorem. --pack-steps lets small batches share a Lean process
while keeping separate native_decide checks and rational endpoints. We retain
only the module's public interface, server data and IR signature. The
large private data and input string live in a temporary build directory.
The check for an individual batch has no premise about a file or a hash.
"""
from argparse import ArgumentParser
from collections import deque
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import monotonic, sleep
from threading import Event

from grid import ROOT, DEN, HALF, bridge, generate, gaps, require, witness_path

LIB = ROOT / '.lake' / 'build' / 'lib' / 'lean'
EXT = '.dll' if os.name == 'nt' else ('.dylib' if sys.platform == 'darwin' else '.so')
PARTS = ('.olean', '.olean.server', '.ir.sig')


def dump(obj):
    return json.dumps(obj, separators=(',', ':'), sort_keys=True)


def identifier(row):
    return 'B' + sha256(dump(row).encode('ascii')).hexdigest()[:24]


def packing_option(parser):
    parser.add_argument('--pack-steps', type=int, default=0, metavar='N',
                        help='group up to 64 small rows per module, at most N steps '
                             '(default off, use the same value when joining)')


def modules(rows, limit):
    """Pack small rows in journal order. Full rows keep their original cache keys."""
    require(limit >= 0, 'negative packing limit')
    group = []
    size = 0
    for row in rows:
        if row['steps'] >= limit:
            yield [row]
            continue
        if len(group) == 64 or size + row['steps'] > limit:
            yield group
            group, size = [], 0
        group.append(row)
        size += row['steps']
    if group:
        yield group


def module_record(group):
    return group[0] if len(group) == 1 else group


def parse_row(line, e):
    row = json.loads(line)
    require(row['E'] == e and 0 <= row['lo'] < row['hi'] <= HALF and
            row['steps'] > 0 and row['kind'] in ('grid', 'bridge'), row)
    return row


def rows_from(path, e):
    result = [parse_row(line, e) for line in path.read_text(encoding='ascii').splitlines()]
    require(len({identifier(r) for r in result}) == len(result) > 0, "duplicate or empty journal")
    return result


def replay_rows(group, exe):
    """Split a multi-row grid run. The original per-row checks still apply."""
    rows = [r for r in group if r['kind'] == 'grid']
    if not rows:
        return
    args = [exe, '--replay', str(rows[0]['E'])]
    for r in rows:
        args.extend([str(r['steps']), str(r['hi'])])
    proc = subprocess.run(args, capture_output=True)
    lines = proc.stderr.decode(errors='replace').splitlines()
    require(proc.returncode == 0 and len(lines) == len(rows)
            and len(proc.stdout) == sum(r['bytes'] for r in rows),
            f"invalid --replay output, rebuild search/grid.rs: {lines[-2:]}")
    offset = 0
    for row, line in zip(rows, lines):
        fields = dict(pair.split('=') for pair in line.split())
        require(int(fields['E']) == row['E'] and int(fields['end']) == row['hi']
                and int(fields['start']) == 0 and int(fields['bits']) == 128, line)
        end = offset + row['bytes']
        yield proc.stdout[offset:end], int(fields['bottom']), int(fields['steps'])
        offset = end


def witness(row, replay=None, saved=None):
    if saved is not None:
        data = saved.read_bytes()
    else:
        if row['kind'] == 'bridge':
            data, lo, count = bridge(row['E'], row['hi'], row['steps'])
        elif replay is not None:
            data, lo, count = next(replay)
        else:
            mode, data, lo, count = generate(row['E'], row['hi'], row['steps'])
            require(mode == 'grid', row)
        require(count == row['steps'] and lo == row['lo'], f"regeneration mismatch {row}")
    require(len(data) == row['bytes'] and sha256(data).hexdigest() == row['sha256'],
            f"witness mismatch: {saved or row}")
    # Avoid NUL and line terminators while preserving the low eight bits.
    text = data.decode('latin1').replace('\0','\u0100').replace('\r','\u010d').replace('\n','\u010a')
    return text.encode('utf-8')


def write_inputs(p, group, replay_grid, witness_dir, require_witnesses):
    # Freeze the hit/miss plan before starting a multi-row Rust replay. A
    # concurrent producer may publish new files while the replay is running.
    saved = []
    for row in group:
        path = witness_path(witness_dir, row) if witness_dir is not None else None
        if path is not None and not path.is_file():
            path = None
        require(path is not None or not require_witnesses, f"missing witness for {identifier(row)}")
        saved.append(path)
    missing = [r for r, path in zip(group, saved) if path is None]
    replay = replay_rows(missing, replay_grid) if replay_grid and missing else None
    for i, (row, path) in enumerate(zip(group, saved)):
        (p/f'data{i or ""}.txt').write_bytes(witness(row, replay, path))
    return len(group) - len(missing)


def lean_source(group):
    src = '''module
public import PadicLittlewood.Stream
meta import PadicLittlewood.Stream
open PadicLittlewood
'''
    for i, row in enumerate(group):
        suffix = str(i) if i else ''
        src += f'''
private def bytes{suffix} : String := include_str "data{suffix}.txt"

set_option maxHeartbeats 4000000 in
public theorem checked_{identifier(row)} :
    ∃ steps, checkSegment {row['E']} {row['lo']} {DEN} {row['hi']} {DEN} steps = true :=
  Stream.packed_sound bytes{suffix} (by native_decide)

#print axioms checked_{identifier(row)}
'''
    return src


def setup_env(work):
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join([str(work), str(LIB),env.get('LEAN_PATH','')])
    env['PATH'] = str(LIB)+os.pathsep+env['PATH']
    return env


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def compile_args(no_dynlib):
    dll = []
    if not no_dynlib:
        for mod in ['Segment','Stream']:
            matches = list(LIB.glob(f'*padicLittlewood_PadicLittlewood_{mod}{EXT}'))
            require(len(matches)==1, "Run lake build PadicLittlewood.Stream:dynlib or use --no-dynlib")
            dll.append(matches[0])
    checkers = [LIB / 'PadicLittlewood' / (n + '.olean') for n in ('Segment','Stream')]
    sources = [ROOT / 'PadicLittlewood' / (n + '.lean') for n in ('Segment','Stream')]
    key = sha256(dump([digest(p) for p in checkers+sources+dll]).encode('ascii')).hexdigest()
    return ['--load-dynlib='+str(p) for p in dll], key


def batch(group, work, env, flags, key, fresh=False, replay_grid=None,
          witness_dir=None, require_witnesses=False):
    record_rows = module_record(group)
    label = identifier(record_rows)
    package = f"CheckedGrid{group[0]['E']}"
    target = work / package
    path = target / (label+'.json')
    src = lean_source(group)
    fingerprint = sha256((key+src).encode('utf-8')).hexdigest()
    if not fresh and path.exists():
        old = json.loads(path.read_text(encoding='utf-8'))
        if old.get('stamp') == fingerprint and old.get('row') == record_rows and all(
            (target/(label+s)).exists() and digest(target/(label+s))==old['artifacts'][s] for s in PARTS):
            return 'cache'
    with TemporaryDirectory(prefix='batch-',dir=work) as temp:
        p = Path(temp)/package
        p.mkdir()
        reused = write_inputs(p, group, replay_grid, witness_dir, require_witnesses)
        source = p/(label+'.lean')
        source.write_text(src, encoding='utf-8')
        result = subprocess.run(['lean','-j1','-R',temp,*flags,str(source),'-o',str(p/(label+'.olean'))],
                                env=env, cwd=ROOT, capture_output=True)
        message = (result.stdout + result.stderr).decode('utf8', errors='replace').strip()
        require(result.returncode == 0 and 'sorry' not in message and 'error:' not in message
                and message.count('native_decide.ax_') == len(group)
                and all(f"'checked_{identifier(r)}' depends on axioms" in message for r in group),
                f'Lean failed for {label} ({result.returncode})\n{message[-2000:]}')
        artifacts = {}
        for ext in PARTS:
            name=label+ext
            artifacts[ext]=digest(p/name)
            shutil.copyfile(p/name, target/name)
        record = {'row':record_rows, 'stamp':fingerprint,'artifacts':artifacts,'output':message,
                  'saved_inputs':reused}
        (p/'summary.json').write_text(dump(record)+'\n', encoding='utf-8')
        (p/'summary.json').replace(path)
    return 'built'


def appended(stream, e, seen):
    """Consume only flushed JSON lines. Retry a partial last line on the next poll."""
    while True:
        pos = stream.tell()
        line = stream.readline()
        if not line.endswith(b'\n'):
            stream.seek(pos)
            return
        row = parse_row(line, e)
        label = identifier(row)
        require(label not in seen, f"duplicate journal row {label}")
        seen.add(label)
        yield row


def follow(args, process):
    """Alternate between new witnesses and the backlog until coverage is complete."""
    seen, rows = set(), []
    saved, backlog = deque(), deque()
    pending = {}
    done = built = 0
    prefer_saved = True
    with args.journal.open('rb') as stream, ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while True:
            before = len(rows)
            for row in appended(stream, args.E, seen):
                rows.append(row)
                queue = saved if witness_path(args.witness_dir, row).is_file() else backlog
                queue.append((len(rows), row))
            if len(rows) != before:
                print(f"journal={len(rows)} saved_queue={len(saved)} backlog={len(backlog)}", flush=True)
            while len(pending) < args.jobs and (saved or backlog):
                queue = saved if saved and (prefer_saved or not backlog) else backlog
                prefer_saved = queue is backlog
                index, row = queue.popleft()
                pending[pool.submit(process, [row])] = index, row
            if not pending:
                if rows and not list(gaps(rows)):
                    print(f"PASS {done} batch theorems, {built} built, complete cover", flush=True)
                    return
                sleep(2)
                continue
            ready, _ = wait(pending, return_when=FIRST_COMPLETED)
            for job in ready:
                index, row = pending.pop(job)
                action = job.result()
                done += 1
                built += action == 'built'
                if action == 'built' or done % 100 == 0:
                    print(f"done={done} built={built} row={index} {identifier(row)} {action}", flush=True)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('E',type=int)
    parser.add_argument('journal',type=Path)
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--work',type=Path)
    parser.add_argument('--first',type=int)
    parser.add_argument('--fresh',action='store_true',help="ignore cached results")
    parser.add_argument('--no-dynlib',action='store_true')
    parser.add_argument('--replay-grid', type=Path, metavar='EXE',
                        help='rebuilt search/grid.rs executable for one --replay call per module')
    parser.add_argument('--witness-dir', type=Path, help='read verified bytes saved by grid.py')
    parser.add_argument('--require-witnesses', action='store_true',
                        help='never regenerate missing inputs for a new build')
    parser.add_argument('--follow', action='store_true',
                        help='follow appended rows with --witness-dir until the cover is complete')
    packing_option(parser)
    args=parser.parse_args()
    require(not args.require_witnesses or args.witness_dir is not None,
            '--require-witnesses needs --witness-dir')
    require(1<=args.jobs<=16 and args.E>=6 and args.E%2==0,'invalid parameters')
    work=(args.work or (ROOT/'.work'/f'native{args.E}')).resolve()
    (work/f'CheckedGrid{args.E}').mkdir(parents=True,exist_ok=True)
    flags,key=compile_args(args.no_dynlib)
    env=setup_env(work)
    start=monotonic()
    stop = Event()
    def process(group):
        if stop.is_set():
            raise RuntimeError("previous batch failed")
        try:
            return batch(group,work,env,flags,key,args.fresh,args.replay_grid,
                         args.witness_dir,args.require_witnesses)
        except Exception:
            stop.set()
            raise
    if args.follow:
        require(args.witness_dir and args.first is None and not args.pack_steps,
                '--follow needs --witness-dir and an unfiltered, unpacked journal')
        print(f"Following {args.journal} workers={args.jobs} witnesses={args.witness_dir}", flush=True)
        return follow(args, process)
    rows=rows_from(args.journal,args.E)
    if args.first:
        rows=rows[:args.first]
    groups=list(modules(rows,args.pack_steps))
    print(f"E={args.E} batches={len(rows)} modules={len(groups)} workers={args.jobs}",flush=True)
    count=steps=0
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        for i,(group,action) in enumerate(zip(groups,pool.map(process,groups)),1):
            if action=='built':
                count+=1
                steps+=sum(r['steps'] for r in group)
            if i<=4 or i%20==0 or i==len(groups):
                print(f"{i}/{len(groups)} {count} built, {steps:,} steps this run, "
                      f"{steps/max(.01,monotonic()-start):,.0f}/s",flush=True)
    print(f"PASS {len(rows)} batch theorems, {sum(r['steps'] for r in rows):,} steps. "
          f"Lean launches={count} in {monotonic()-start:.3f}s. "
          f"Remaining endpoint gaps: {len(list(gaps(rows)))}.", flush=True)


if __name__ == '__main__':
    main()

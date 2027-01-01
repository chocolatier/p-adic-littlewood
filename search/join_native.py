"""After native_grid.py, compose the actual Lean theorem with no batch premise.
Run with lake env so mathlib is on LEAN_PATH. The setup file gives Lean the
public artifacts of each verified batch, as for an ordinary module import.
"""
from argparse import ArgumentParser
from pathlib import Path
import json
import subprocess
from native_grid import DEN, HALF, ROOT, PARTS, setup_env, identifier, digest, rows_from
from native_grid import packing_option, modules, module_record
from grid import require, gaps


def render(e, rows, labels, *, partial=False):
    if not partial:
        require(not list(gaps(rows)), "cannot build a theorem from an incomplete cover")
    result = ['module', 'public import PadicLittlewood.SegmentProof']
    for label in labels:
        result.append(f'import CheckedGrid{e}.{label}')
    result.append(f'''
namespace PadicLittlewood.Cover{e}
set_option maxRecDepth 65536
set_option maxHeartbeats 80000000

private theorem nil_ok : SegmentsVerified {e} {DEN} [] := by
  intro r hr
  contradiction

private theorem prepend {{hi lo : ℕ}} {{tail : List (ℕ × ℕ)}}
    (step : ∃ steps, checkSegment {e} lo {DEN} hi {DEN} steps = true)
    (rest : SegmentsVerified {e} {DEN} tail) :
    SegmentsVerified {e} {DEN} ((hi,lo) :: tail) := by
  intro r hr
  rcases List.mem_cons.mp hr with h|h
  · subst r
    exact step
  · exact rest r h

private theorem combine {{u v : List (ℕ × ℕ)}} (a : SegmentsVerified {e} {DEN} u)
    (b : SegmentsVerified {e} {DEN} v) : SegmentsVerified {e} {DEN} (u ++ v) := by
  intro r hr
  exact (List.mem_append.mp hr).elim (a r) (b r)
''')
    names = []
    for i in range(0, len(rows), 32):
        group = rows[i:i+32]
        name = f'piece{i//32}'
        names.append(name)
        result.append(f'private def {name} : List (ℕ × ℕ) := [')
        result.append(',\n'.join(f"  ({r['hi']}, {r['lo']})" for r in group)+']')
        result.append(f'private theorem {name}_ok : SegmentsVerified {e} {DEN} {name} :=')
        for r in group:
            result.append(f'  prepend checked_{identifier(r)} (')
        result.append('  nil_ok'+')'*len(group)+'\n')
    # The proof and the data must use the same append tree. An infix
    # chain parses left-associatively, so with a long journal Lean can
    # otherwise try to match piece0 against the entire left prefix.
    def join(parts):
        if len(parts) == 1:
            return parts[0], parts[0] + '_ok'
        mid = len(parts) // 2
        xs, xproof = join(parts[:mid])
        ys, yproof = join(parts[mid:])
        return f'({xs} ++ {ys})', f'(combine {xproof} {yproof})'

    expr, proof = join(names)
    result.append('private def ranges : List (ℕ × ℕ) := ' + expr)
    result.append(f'private theorem covered : SegmentsVerified {e} {DEN} ranges :=\n  {proof}\n')

    if partial:
        # This output can test imports and proof composition on a running
        # calculation. It deliberately contains no coverage or bound theorem.
        result.append(f"#print axioms covered\nend PadicLittlewood.Cover{e}\n")
        return '\n'.join(result)

    result.append(f'''private theorem endpoints : joined {HALF} ranges = true := by
  decide +kernel

public theorem bound (x : ℝ) : lowerLimit 2 x < 1 / {e} := by
  have h := bound_of_joined (E := {e}) (den := {DEN}) (top := {HALF})
    (by decide) (by decide) (by decide) ranges endpoints covered x
  push_cast at h
  exact h

#check bound
#print axioms endpoints
#print axioms bound
end PadicLittlewood.Cover{e}
''')
    return '\n'.join(result)


def main():
    cli=ArgumentParser(description=__doc__)
    cli.add_argument('E',type=int)
    cli.add_argument('journal',type=Path)
    cli.add_argument('--work',type=Path)
    packing_option(cli)
    args=cli.parse_args()
    e=args.E
    work=(args.work or ROOT/'.work'/f'native{e}').resolve()
    rows=rows_from(args.journal,e)
    # Match the build's journal order before sorting the endpoint proof.
    records={identifier(r):r for r in map(module_record,modules(rows,args.pack_steps))}
    rows.sort(key=lambda r:(r['hi'],r['lo']),reverse=True)
    text=render(e,rows,records)
    name=f'Combine{e}'
    source=work/(name+'.lean')
    setup=work/(name+'.setup.json')
    out=work/(name+'.olean')
    log=work/(name+'.log')
    imports={}
    for label,r in records.items():
        p=work/f'CheckedGrid{e}'
        rec=json.loads((p/(label+'.json')).read_text(encoding='utf-8'))
        require(rec['row']==r and all(digest(p/(label+t))==rec['artifacts'][t] for t in PARTS),label)
        files=[str(p/(label+ext)) for ext in PARTS]
        imports[f'CheckedGrid{e}.{label}']=[files[:2],files[2:]]
    source.write_text(text,encoding='utf8')
    config=dict(name=name,package='padicLittlewood',plugins=[],dynlibs=[],
                options=dict(autoImplicit=False),isModule=True,importArts=imports)
    setup.write_text(json.dumps(config),encoding='utf8')
    proc=subprocess.run(['lean','-j2','-R',str(work),'--setup',str(setup),str(source),'-o',str(out)],
                        cwd=ROOT,env=setup_env(work),capture_output=True)
    message=(proc.stdout+proc.stderr).decode('utf8',errors='replace')
    log.write_text(message,encoding='utf-8')
    if proc.returncode or 'sorry' in message or 'error:' in message:
        raise SystemExit(f'Lean failed ({proc.returncode}). See {log}\n{message[:1600]}')
    require(message.count('native_decide.ax_') == len(rows), f"Review axiom listing {log}")
    require(all('checked_'+identifier(r) in message for r in rows), "unexpected proof dependency")
    print(f"PASS {len(rows)} native checks, joined by kernel reduction. {log}")
    print(message[:425])


if __name__ == '__main__':
    main()

"""Read-only receipt and artifact consistency checks. Run with Python -IB."""
import ast
import hashlib
from pathlib import Path
import re

root=Path(__file__).resolve().parents[1]

def verify(test,what):
    if not test:
        raise RuntimeError(what)

def read(name):
    return (root/name).read_text()

def validate():
    keys='PROBLEM PRIOR_MODEL_DIR STATUS CLOSURE_TYPE PRIOR_ART_CHECK EXACT_RESULT WITNESS_OR_PROOF_PATH INDEPENDENT_ORACLE NEGATIVE_CONTROLS LEAN4_STATUS R4_PARITY CORE_FLOATS BARE_ASSERTS PYCACHE HONEST_CONFIDENCE KNOWN_GAPS_OR_CAVEATS'.split()
    lines=(root.parents[1]/'full_solve_1210_astra_receipt.txt').read_text().splitlines()
    info=dict(line.split('=',1) for line in lines)
    verify(len(lines)==len(keys) and list(info)==keys and all(info.values()),'fields')
    verify(info['WITNESS_OR_PROOF_PATH']==str(root/'REPORT.md'),'report')
    verify(info['PRIOR_MODEL_DIR']==str(root.parent/'full_solve_1210'),'prior')
    verify(info['PROBLEM']=='#1210' and 'PARTIAL' in info['STATUS'],'problem status')
    verify(all(info[k]=='0' for k in ('CORE_FLOATS','BARE_ASSERTS','PYCACHE')),'core')
    verify('lake env leanchecker --fresh -v Final1210 RC=0' in read('lean/results.log'),'Lean replay')
    verify('replaying Final1210 with --fresh' in read('lean/checker.log'),'checker entry')
    verify('Build completed successfully' in read('lean/build.log') and 'sorryAx' not in read('lean/build.log'),'Lean build')
    for p in (root/'lean').glob('*.lean'):
        verify(not re.search(r'\b(sorry|admit|native_decide|axiom)\b',p.read_text()),p)
    for file in ['verify/replay.log','verify/generator.log','verify/periods.log']:
        for mode in ('isolated','optimized','warnings'):
            verify('PASS '+mode in read(file),file)
    check=read('verify/logs/A.isolated')
    verify('rejected 115\nPASS\n' in check,'controls')
    for name in ('A','B'):
        for mode in ('isolated','optimized','warnings'):
            verify(read('verify/logs/'+name+'.'+mode)==check,mode)
    verify(read('verify/logs/list_a')==read('verify/logs/list_b')==read('verify/shortlist.a'),'survivors')
    verify(read('verify/logs/periods.a')==read('verify/logs/periods.b'),'periods')
    for src in root.rglob('*.py'):
        code=ast.parse(src.read_text())
        for node in ast.walk(code):
            verify(not isinstance(node,ast.Assert),src)
            verify(not isinstance(node,ast.Constant) or type(node.value).__name__!='float',src)
            verify(not isinstance(node,ast.Name) or node.id!='float',src)
    for src in ('verify/events.c','verify/blocks.cpp'):
        verify(not re.search(r'\b(float|double|assert)\b',read(src)),src)
    for p in root.rglob('*.md'):
        for link in re.findall(r'\]\(([^)]+)\)',p.read_text()):
            if not link.startswith(('http:','https:','#')):
                verify((p.parent/link.split('#')[0]).exists(),link)
    for cache in ('*.pyc','__pycache__'):
        verify(not any(root.rglob(cache)),cache)
    for base,manifest in [(root,'evidence/live.sha256'),(Path(info['PRIOR_MODEL_DIR']),'prior.sha256')]:
        for row in read(manifest).splitlines():
            checksum,name=row.split('  ',1)
            verify(hashlib.sha256((base/name).read_bytes()).hexdigest()==checksum,name)
    print('PASS 16 receipt fields, hashes, local links, final kernel replay, 3 R4 modes, exact core hygiene')

if __name__=='__main__':
    validate()

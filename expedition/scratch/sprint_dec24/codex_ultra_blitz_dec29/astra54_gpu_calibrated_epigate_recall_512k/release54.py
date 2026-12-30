"""Portable release boundaries, invariants and atomic receipts."""
import sys,os
from pathlib import Path
os.chdir(Path(__file__).resolve().parent)
sys.path.insert(0,str(Path.cwd()))
from checks54 import *
FLAGS=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
SCRIPTS=['verify_study54.py','mutate_study54.py']
ENV=dict(CUDA_VISIBLE_DEVICES='',LC_ALL='C',PYTHONDONTWRITEBYTECODE='1')
REPORT='ASTRA54_GPU_REPORT.md'
def check_environment():
    check(sys.flags.isolated and sys.dont_write_bytecode,'use -I -B')
    check(not {'torch','numpy','scipy'}.intersection(sys.modules),'stdlib only')
    for f in SCRIPTS:
        tree=ast.parse(Path(f).read_text())
        check(all(not isinstance(n,ast.Assert) for n in ast.walk(tree)),'bare assertion')
def exposed():
    exclude={'BRIEF_ASTRA54_GPU.md','astra54_gpu.log','SHA256SUMS'}
    return sorted(str(p) for p in Path('.').rglob('*') if p.is_file() and not set(p.parts)&{'.cache','__pycache__'} and str(p) not in exclude)
def make_sums():
    return ''.join(digest(f)+'  '+f+'\n' for f in exposed())
def seal_release():Path('SHA256SUMS').write_text(make_sums())
def validate_release():
    check(Path('SHA256SUMS').read_text()==make_sums(),'manifest coverage or SHA256')
    for f in exposed():
        check(not Path(f).is_symlink(),'symlink')
        if f.endswith(('.md','.py','.sh','.cu','.json','.csv','.log')):check(b'/'+b'home/' not in Path(f).read_bytes(),'host path '+f)
def check_r4(d):
    check(d['environment']==ENV and sorted(d['scripts'])==sorted(SCRIPTS),'R4 environment')
    for f in SCRIPTS:
        runs=d['scripts'][f]
        check([r['flags'] for r in runs]==FLAGS and len({r['stdout'] for r in runs})==1,'R4 parity')
        for r in runs:
            check(r['exit']==0 and r['stderr_bytes']==0 and r['stdout'] and r['stdout_sha256']==sha(r['stdout'].encode()),'R4 capture')
    return 3
def verify_mutations(m):
    check(m['survivors']==[] and m['count']==len(set(m['killed']))==sum(m['counts'].values())>=500,'mutation counts')
    check(dict(Counter(z.split('/')[0] for z in m['killed']))==m['counts'],'mutation classes')
    check(set(m['counts'])==set('leakage seal calibration frozen ledger telemetry table'.split()),'mutation coverage')
    return m['count']
def summary(t):
    groups=list(dict.fromkeys(r['gate'] for r in t['GATES']))
    return {k:'PASS' if all(r['result']=='PASS' for r in t['GATES'] if r['gate']==k) else 'FAIL' for k in groups}

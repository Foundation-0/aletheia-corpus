from pathlib import Path
from hashlib import sha256
import json,re,subprocess
p=Path('work/join')
def check(value,msg):
    if not value: raise RuntimeError(msg)
def digest(f):
    return sha256(f.read_bytes()).hexdigest()
def same(paths):
    check(len({digest(x) for x in paths})==1,str(paths))
m=Path('STAGE_S1_JOIN_ASTRA_LEAN.md')
t=Path('SOP27_RECURSIVE_BEDROCK_PEEL_ANTI_HOLOSPHERE.md')
for path in [m,t]:
    check(path.stat().st_size>4500,path)
    for url in re.findall(r'\]\(([^)]+)\)',path.read_text()):
        check(Path(url).exists(),url)
receipt=(p/'lean-receipt.txt').read_text()
for mod in ['Cancellation']+['Cancellation.'+s for s in ('Chart','M2','M3','Simplex','Dual','Quadratic','Scalar','Order')]:
    for replay in ['regular','fresh']:
        check(f'{replay}-{mod} rc 0' in receipt,(replay,mod))
check('PASS 9 modules' in receipt and 'theorems checked 82' in receipt,receipt)
check('Build completed successfully' in (p/'build.log').read_text(),'build')
check('4.36.0' in (p/'version.log').read_text(),'version')
print('PASS 9 modules, 18 replay calls, 82 declarations')
for f in ['gate.json','live.json','factorial.txt']:
    name,ext=f.split('.')
    same([p/f,p/(name+'-opt.'+ext),p/(name+'-strict.'+ext)])
g=json.loads((p/'gate.json').read_bytes())
check(g['verdict']=='PASS' and len(g['gates'])==8 and all(r['pass'] for r in g['gates'].values()),'gate')
print('PASS 8 gates')
for f in ['pkg-inverse_cancellation_exact','source-inverse_cancellation_exact','pkg-tooling_imprint_cancellation','source-tooling_imprint_cancellation']:
    same([p/(f+'-'+mode+'.out') for mode in ('normal','opt','strict')])
    check(digest(p/(f+'-normal.out')) in m.read_text(),f)
check(all(x.stat().st_size==0 for x in p.glob('*.err')),'stderr')
check((p/'python-receipt.txt').read_text().endswith('PASS\n'),'R4')
print('PASS source and staged R4, supplement parity, hashes, document links')
for script,report in [('audit_stage','staging'),('audit_treatise','citations')]:
    r=subprocess.check_output(['python3','-I','-B','work/'+script+'.py'])
    check(r==(p/(report+'.txt')).read_bytes(),report)
    print(r.decode().splitlines()[-1])
print('PASS')

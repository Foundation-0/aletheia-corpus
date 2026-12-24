from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import subprocess,re,hashlib
out=Path('work/join').resolve()
pkg=Path('../pr_stage/pr_math0_anti_holospheric_cancellation/pkg').resolve()
files=[*sorted(pkg.glob('Cancellation/*.lean')),pkg/'Cancellation.lean']
mods=[str(f.relative_to(pkg).with_suffix('')).replace('/','.') for f in files]
audit=['import Cancellation']
for f in files:
    ns=[]
    for line in f.read_text().splitlines():
        if line.startswith('namespace '):ns.append(line.split()[1])
        if line.startswith('end '):ns.pop()
        m=re.match(r'theorem (\w+)',line)
        if m:audit.append('#print axioms '+'.'.join(ns+[m[1]]))
    if ns:raise ValueError(ns)
(out/'Audit.lean').write_text('\n'.join(audit)+'\n')
def run(label,args):
    p=subprocess.run(args,cwd=pkg,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    (out/(label+'.log')).write_bytes(p.stdout)
    print(label,'rc',p.returncode,flush=True)
    if p.returncode:
        print(p.stdout.decode()[:1400],flush=True)
        p.check_returncode()
    return p.stdout.decode()
run('version',['lean','--version'])
run('clean',['lake','clean'])
run('build',['lake','build','--wfail'])
a=run('axioms',['lake','env','lean','-DwarningAsError=true',str(out/'Audit.lean')])
if len(a.splitlines())!=len(audit)-1: raise ValueError(a)
for l in a.splitlines():
    if 'does not depend on any axioms' in l: continue
    if not set(l.split('[')[1].split(']')[0].split(', ')) <= {'propext','Classical.choice','Quot.sound'}:raise ValueError(l)
print('theorems checked',len(audit)-1,flush=True)
def check(mod):
    for mode in ['regular','fresh']:
        s=run(mode+'-'+mod,['lake','env','leanchecker','-v']+(['--fresh'] if mode=='fresh' else [])+[mod])
        if 'replaying '+mod+(' with --fresh' if mode=='fresh' else '') not in s: raise ValueError(s)
with ThreadPoolExecutor(max_workers=5) as pool:list(pool.map(check,mods))
print('PASS',len(mods),'modules',flush=True)

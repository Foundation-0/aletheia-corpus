"""Compile the unmodified note and just its Shared dependencies into a private directory.
Usage: python3 -I -B audit_note_build.py NOTE_DIR LOCAL_PAPERS_DIR BUILD_DIR [jobs]
LOCAL_PAPERS_DIR must already have the pinned Mathlib .lake/packages available.
"""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys

note, shared, out = (Path(v).resolve() for v in sys.argv[1:4])
jobs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
out.mkdir(exist_ok=True, parents=True)
pkgs = shared/'.lake/packages'
env = dict(os.environ, ELAN_TOOLCHAIN=(note/'lean/lean-toolchain').read_text().strip())
env['LEAN_PATH'] = os.pathsep.join(map(str, [out] + list(sorted(pkgs.glob('*/.lake/build/lib/lean')))))
print(subprocess.check_output(['lean', '--version'], env=env, text=True).strip(), flush=True)
rev = subprocess.check_output(['git','-C',str(pkgs/'mathlib'),'rev-parse','HEAD'], text=True).strip()
if rev != 'd13f23b723b8a846827a245b89c10fc7d3f11612':
    raise ValueError('wrong Mathlib: '+rev)
print('Mathlib',rev)
project=json.loads((note/'lean/project.json').read_text())['checks']['main']
sources = {}
deps = {}
def scan(mod):
    if mod in sources:
        return
    root = note/'lean' if mod.startswith('DelsarteLimit.') else shared/'lean/shared'
    f = root/(mod.replace('.', '/')+'.lean')
    sources[mod] = (root, f)
    imports = re.findall(r'^(?:(?:public|meta) )*import\s+((?:Shared|DelsarteLimit)\.[\w.]+)',f.read_text(),re.M)
    deps[mod] = set(imports)
    for dep in imports:
        scan(dep)

for f in (note/'lean/DelsarteLimit').rglob('*.lean'):
    scan('.'.join(f.relative_to(note/'lean').with_suffix('').parts))
print('modules',len(sources),'note',sum(m.startswith('DelsarteLimit.') for m in sources),flush=True)
with (out/'modules.sha256').open('w') as manifest:
    for mod, (_, f) in sorted(sources.items()):
        print(hashlib.sha256(f.read_bytes()).hexdigest(),mod,file=manifest)
def build(mod):
    root, src = sources[mod]
    dest = out/(mod.replace('.', '/')+'.olean')
    dest.parent.mkdir(exist_ok=True, parents=True)
    cmd=['lean','-j2','--tstack=65536','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
         '-Dlinter.all=false','-o',str(dest),str(src.relative_to(root))]
    p=subprocess.run(cmd,cwd=root,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.stdout:
        (out/(mod+'.log')).write_text(p.stdout)
    if p.returncode:
        print('FAIL',mod,p.returncode,p.stdout[:1200],flush=True)
        raise RuntimeError(mod)
    return mod

def priority(mod):
    return (not ('Curve.' in mod or mod.endswith(('Codes.Defs','Hamming','MeanValue','Definitions','Statements'))),mod)

done=set()
pending=set(sources)
running={}
with ThreadPoolExecutor(max_workers=jobs) as pool:
    while pending or running:
        ready=sorted((m for m in pending if deps[m]<=done),key=priority)
        for mod in ready[:jobs-len(running)]:
            pending.remove(mod)
            running[pool.submit(build,mod)]=mod
        if not running:
            raise RuntimeError('import cycle')
        for t in wait(running,return_when=FIRST_COMPLETED)[0]:
            done.add(t.result())
            print(len(done),'OK',running.pop(t),flush=True)
roots=project['theorems']+project['steps']
src=''.join('import '+m+'\n' for m in project['modules'])+''.join('#print axioms '+m+'\n' for m in roots)
(out/'Audit.lean').write_text(src)
p=subprocess.run(['lean','-j2','Audit.lean'],cwd=out,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
print(p.stdout,flush=True)
p.check_returncode()
reports=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",p.stdout))
for root in roots:
    if root not in reports or set(reports[root].replace(' ','').replace('\n','').split(','))-{'propext','Quot.sound','Classical.choice'}:
        raise ValueError(root)
print('PASS',len(done),'modules,',len(roots),'axiom lists')

#!/usr/bin/env python3
"""Cross-check the project, the named-theorem audit and each replay receipt."""
if not __debug__:
    raise RuntimeError('Verification requires Python assertions to be enabled')
from pathlib import Path
import hashlib, re, sys, subprocess as sp
here = Path(__file__).resolve().parents[1]
project=here/'lean_project'
receipts=here/'receipts'
def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()
sources=sorted(project.rglob('*.lean'),key=str)
assert sources and (project/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.37.1'
allowed={'Init'}|{'.'.join(p.relative_to(project).with_suffix('').parts) for p in sources}
declarations=0
for path in sources:
    code=path.read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide|sorryAx|Lean\.ofReduceBool|Lean\.trustCompiler|unsafe|extern)\b',code),path
    imports=re.findall(r'^import (\S+)',code,re.M)
    assert imports and all(s in allowed for s in imports),path
    declarations+=len(re.findall(r'^(?:@\[.*?\]\s*)?(?:theorem|lemma)\s+',code,re.M))
print(f'{len(sources)} Lean sources, {declarations} named theorems. Import and source checks passed.',flush=True)
sha=''.join(digest(p)+'  '+str(p.relative_to(here))+'\n' for p in sources)
assert (receipts/'lean.sha256').read_text()==sha
assert declarations==(project/'Audit.lean').read_text().count('#print axioms ')
sp.run([sys.executable,here/'scripts/axioms.py',receipts/'axioms.log'],cwd=project,check=True)
assert not re.search(r'error|warning|sorryAx|ofReduceBool|trustCompiler',(receipts/'axioms.log').read_text())
assert (receipts/'axioms.exit').read_text().strip()=='0'
build=(receipts/'build.log').read_text()
assert 'Build completed successfully' in build and not re.search(r'warning|error|sorry',build,re.I)
assert (receipts/'build.exit').read_text().strip()=='0'
print('lake build passed without warnings.')
base=project/'.lake/build/lib/lean'
modules={'.'.join(p.relative_to(base).with_suffix('').parts):p for p in base.rglob('*.olean')}
assert set(modules)==allowed-{'Init','Audit'},set(modules)
assert set(modules.values())==set(project.rglob('*.olean'))
for m,p in sorted(modules.items()):
    ref=(receipts/'replay'/(m+'.txt')).read_text()
    assert f'replaying {m} with --fresh' in ref and 'olean SHA256 '+digest(p) in ref and ref.endswith('exit 0\n'),m
    print('leanchecker --fresh',m,'exit 0',digest(p))
print('PASS')

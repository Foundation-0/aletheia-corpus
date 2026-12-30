import json,re,ast,hashlib
from pathlib import Path
doc=Path('BLINDED_AUDIT_VERDICT.md').read_text()
for s in re.findall(r'\]\(([^)]+)\)',doc):
 if not s.startswith("https://") and not Path(s).is_file(): raise ValueError(s)
if doc.split(chr(96)*3+'bash')[0].count('$')%2: raise ValueError('math')
for f in Path('.').glob('*.py'):
 ast.parse(f.read_text())
for f in Path('.').glob('*.json'):
 d=json.loads(f.read_text())
 print(f.name,len(d))
for name in ['independent_audit_conj33.json','candidate_hardening.patch','runs/final_patch/SHA256SUMS','runs/baseline/SHA256SUMS']:
 if hashlib.sha256(Path(name).read_bytes()).hexdigest() not in doc: raise ValueError(name)
for fname in ['runs/final_R4.json','runs/original_R4.json','audit_R4.json']:
 d=json.loads(Path(fname).read_text())
 if not d['all_rc0_no_stderr_identical'] or any(r['rc'] or r['stderr_bytes'] for r in d['runs']): raise ValueError(fname)
print('ALL ARTIFACT CONSISTENCY CHECKS PASSED')

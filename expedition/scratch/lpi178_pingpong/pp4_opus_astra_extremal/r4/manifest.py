from pathlib import Path
import os,json,hashlib
dir=Path(os.environ['S'])
fin=Path(os.environ['A'])/'final'
out=json.loads((dir/'manifest.json').read_text())
out.pop('branch',None)
out['title']='Bipartite Ramsey multiplicity for an even number of rows'
names,heads=json.loads((fin/'names.json').read_text())
out.update(theorem_count=len(names),theorems=names,headline_theorems=heads)
out['axiom_audit']='Every public theorem was checked with #print axioms.'
out['python_verification']=json.loads((fin/'verifier.json').read_text())
out['files']={f:hashlib.sha256((dir/f).read_bytes()).hexdigest() for f in out['files']}
(dir/'manifest.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n')

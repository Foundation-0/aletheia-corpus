"""Check native arithmetic limits on higher reduced rows without changing either experiment."""
import subprocess,json,tempfile,re,sys,os
from pathlib import Path
import jsonschema
wt=Path(sys.argv[1]).resolve()
schema=json.loads((wt/'schemas/alg_sieve_v1.schema.json').read_text())
src=Path('repo/lean/Conjectures/DukesRevstackFiniteRows008To015.lean').read_text()
with tempfile.TemporaryDirectory() as td:
    p=Path(td)/'probe.json'
    for m in re.finditer(r'def (p0\d+) : List ℤ := (\[[^\]]+\])',src):
        name=m[1]
        obj=dict(id=name,kind='poly',coeffs=json.loads(m[2]))
        pair=dict(source_objects=[obj],target_objects=[obj])
        p.write_text(json.dumps(pair))
        try: jsonschema.validate(pair,schema)
        except jsonschema.ValidationError:
            print(name,'degree',len(obj['coeffs'])-1,'outside schema')
            continue
        r=subprocess.run([sys.executable,'-B','-m','aletheia','alg-sieve','--input',str(p),'--perms','1','--seed','42'],env={**os.environ,'PYTHONPATH':str(wt)},capture_output=True,text=True)
        print(name,'schema OK','exit',r.returncode,r.stderr.strip()[-220:])

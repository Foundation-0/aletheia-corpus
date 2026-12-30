"""Run audit and mutations in each required interpreter mode."""
from pathlib import Path
import hashlib
import json
import subprocess
import sys

root=Path(__file__).resolve().parent
out=root/'r4'
out.mkdir(exist_ok=True)
modes=[['-I','-B'],['-I','-O','-B'],['-I','-B','-W','error']]
results={'modes':modes}
for program in ['verify_astra21_audit','mutations']:
    streams=[]
    for index,flags in enumerate(modes):
        proc=subprocess.run([sys.executable,*flags,str(root/(program+'.py'))],cwd=root,
                            stdout=subprocess.PIPE,stderr=subprocess.PIPE)
        if proc.returncode or proc.stderr:
            raise RuntimeError(proc.stderr.decode())
        streams.append(proc.stdout)
        (out/f'{program}.{index}.json').write_bytes(proc.stdout)
    if len(set(streams))!=1:
        raise RuntimeError('R4 mismatch')
    evidence=json.loads(streams[0])
    evidence.pop('reasons',None)
    results[program]=dict(**evidence,sha256=hashlib.sha256(streams[0]).hexdigest())
audit=results['verify_astra21_audit']
tests=results['mutations']
if audit['status']!='PASS' or tests['killed']!=tests['count'] or tests['count']<100 or tests['survivors']:
    raise RuntimeError('C failed')
results['C.audit']='PASS'
(root/'R4.json').write_text(json.dumps(results,indent=2,sort_keys=True)+'\n')
print(json.dumps(results,indent=2,sort_keys=True))

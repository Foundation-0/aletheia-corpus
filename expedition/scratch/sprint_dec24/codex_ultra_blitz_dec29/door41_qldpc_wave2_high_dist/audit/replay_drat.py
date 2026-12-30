"""Check every stored refutation and compare the original CNF hashes."""
from pathlib import Path
import subprocess, hashlib, json
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
num=0
print("slug,side,W,cnf_sha256,drat_sha256,outcome",flush=True)
for s in Path("selection.txt").read_text().split():
    r=Path('receipts')/s
    cert=json.loads((Path('certs')/(s+'.json')).read_bytes())
    for side in 'XZ':
        ladder=cert['sides'][side]['ladder']
        if [a['W'] for a in ladder]!=list(range(1,cert['d'])): raise ValueError((s,side,ladder))
        for a in ladder:
            f=next((r/'proof').glob(f"*-{side}-W{a['W']}.cnf"))
            g=f.with_suffix('.trim.drat')
            if digest(f)!=a['cnf_sha256'] or a['proof']!='verified' or a['status']!='UNSAT': raise ValueError(f)
            res=subprocess.run(['drat-trim',f,g],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            if res.returncode!=0 or 's VERIFIED' not in res.stdout: raise ValueError((g,res.stdout[-500:]))
            num+=1
            print(s,side,a['W'],digest(f),digest(g),'VERIFIED',sep=',',flush=True)
if num==0:raise ValueError('missing proofs')

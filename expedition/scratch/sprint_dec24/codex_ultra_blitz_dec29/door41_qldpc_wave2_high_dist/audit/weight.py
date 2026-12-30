"""Prove inequivalence for all length and dimension matches, including non-CSS."""
import subprocess,json,csv
from pathlib import Path
from functools import cache
D=Path('audit/final')
ROOT=Path('.combined-'+(D/'head.txt').read_text().strip()[:12])
def mask(s):
    return sum(1<<i for i in s)
@cache
def prepare(s,mode="stabilizer"):
    a=json.loads((ROOT/'codes'/(s+'.json')).read_bytes())
    n,k,h=a['n'],a['k'],a['checks']
    if 'S' in h:
        rows=[mask(r.get('X',[])) | mask(r.get('Z',[]))<<n for r in h['S']]
    else:
        rows=[mask(r) for r in h['X']]+[mask(r)<<n for r in h['Z']]
    piv={}
    for r in rows:
        while r:
            i=r.bit_length()-1
            if i not in piv:
                piv[i]=r
                break
            r^=piv[i]
    free=[i for i in range(2*n) if i not in piv]
    if len(free)!=n+k or n+k>128: raise ValueError(s)
    def label(v):
        if mode=="normalizer":
            dual=(v>>n)|((v&((1<<n)-1))<<n)
            return sum(((dual&r).bit_count()&1)<<i for i,r in enumerate(piv.values()))
        for i in sorted(piv,reverse=True):
            if v>>i&1:v^=piv[i]
        return sum(((v>>i)&1)<<j for j,i in enumerate(free))
    words=[]
    for q in range(n):
        x,z=label(1<<q),label(1<<(n+q))
        words.extend(f'{a>>64} {a%2**64}' for a in [x,z,x^z])
    return n,'\n'.join(words),min(((r|(r>>n))&((1<<n)-1)).bit_count() for r in rows)
@cache
def count(s,w,mode):
    n,atoms,_=prepare(s,mode)
    return int(subprocess.check_output(['.tmp/weight'],text=True,input=f'{n} {w}\n{atoms}\n'))
with open(D/'inequivalence.csv','w') as f:
    out=csv.writer(f)
    out.writerow(['candidate','peer','weight','candidate_count','peer_count','group'])
    for s,b in json.loads((D/'pack.json').read_text()).items():
        for t in b['same_n_k_any_type']:
            cases=[("stabilizer",min(prepare(s)[-1],prepare(t)[-1]))]
            if prepare(t)[0]<=44:
                cases.extend([("stabilizer",8), ("normalizer",int(s.split("-")[2]))])
            else:cases.append(("stabilizer",6))
            for mode,w in cases:
                p,q=count(s,w,mode),count(t,w,mode)
                print(s,t,w,p,q,mode,flush=True)
                if p!=q:
                    out.writerow([s,t,w,p,q,mode]);f.flush()
                    break
            else: raise ValueError((s,t))

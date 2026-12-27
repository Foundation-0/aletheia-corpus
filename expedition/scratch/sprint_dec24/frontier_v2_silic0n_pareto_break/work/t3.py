import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from bench import *
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from random import Random
b=Bench('../work/sim',load('proof_tile'))
rng=Random(1)
def cls(r):
    if r['broken']: return 'VERIFIER BROKEN'
    if r['hang']: return 'hang->recompute ok' if r['recompute_wrong']==0 else 'RECOMPUTE WRONG'
    if r['verdict']!=r['algebra']: return 'VERDICT WRONG'
    if r['verdict']==1: return 'SILENT' if r['wrong'] else 'pass right'
    return ('reject bad' if r['wrong'] else 'false alarm')+(' recompute ok' if r['recompute_wrong']==0 else ' RECOMPUTE WRONG')
mk="B 4 2 4 %d 0 0 1"
jobs={}
pv=[i for i,a in enumerate(b.arcs)]
jobs['single any 100x']=[[mk%s,"U",f"A {rng.choice(pv)} 100000",f"R 7 {s} 0"] for s in range(300)]
dp=[i for i,a in enumerate(b.arcs) if a[2]==0]
jobs['single datapath 100x']=[[mk%s,"U",f"A {rng.choice(dp)} 100000",f"R 7 {s} 0"] for s in range(300)]
for sc,n in ((1,'datapath'),(6,'trusted'),(7,'all')):
  for ppm in (1000,10000,100000,500000):
    jobs[f'{ppm/1e4}% at 100x {n}']=[[mk%s,f"H {s} {ppm} {sc}",f"R 7 {s} 0"] for s in range(60)]
  jobs[f'log-uniform {n}']=[[mk%s,f"L {s} {sc}",f"R 7 {s} 0"] for s in range(60)]
flat=[(k,l) for k,v in jobs.items() for l in v]
def go(part): 
    return [r for r in b.rows([x for _,l in part for x in l])]
chunks=[flat[i:i+20] for i in range(0,len(flat),20)]
res={}
with ThreadPoolExecutor(8) as p:
    for ch,rs in zip(chunks,p.map(go,chunks)):
        for (k,_),r in zip(ch,rs): res.setdefault(k,Counter())[cls(r)]+=1
for k,v in res.items(): print(k,dict(v))

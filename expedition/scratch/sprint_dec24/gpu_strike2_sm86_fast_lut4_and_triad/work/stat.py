import sys
from pathlib import Path
sys.path.insert(0,str(Path('deliverable').resolve()))
from summarize import *
root=Path('work/results')
rows=select(read(root/'fast.csv'),method='packed')
for name in ('Scalar-4','W80','LUT-4'):
 for cache in ('hot','flush'):
    q=select(rows,codec=name,cache=cache)
    if not q: continue
    print(name,cache,len(q),sum(speed(r)>1 for r in q),sum(speed(r)>1 and float(r['energy_ratio'])>1 for r in q),sum(float(r['max_pointwise'])<1e-4 for r in q))
    for b in (1,4,8):
        s=select(q,batch=b)
        if not s:continue
        print(b,'speed',*[round(speed(r),3) for r in s],'energy',*[round(float(r['energy_ratio']),3) for r in s])

from pathlib import Path
from collections import Counter
for d,pattern in [('logs','*.log'),('logs','a*.log'),('logs','b*.log'),('logs','c*.log'),('sym','*.log'),('lower_runs','*.log'),('deep','*.log')]:
    z=Counter();hits=Counter()
    for f in sorted(Path(d).glob(pattern)):
        row=f.read_text().strip().splitlines()[-1]
        e={k:int(v) for k,v in (s.split('=') for s in row.split() if '=' in s)}
        hits[e.pop('best')]+=1
        for k in ('seed','initial','partition','M','keep'):e.pop(k,None)
        z.update(e)
    print(d,pattern,dict(z),dict(hits))

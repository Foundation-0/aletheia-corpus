import json
from pathlib import Path
r=Path("deliverable/results")
def read(n):return json.loads((r/(n+".json")).read_text())
def win(x,y):
 return [sum(v["kl"]<u["kl"] for u,v in zip(y[k]["windows"],x[k]["windows"],strict=True)) for k in x]
a=read("A")
for path in sorted(r.glob("N_*.json")):
 n=path.stem[2:]
 null=read(path.stem)
 b=read(n)
 ratio=[(null[k]["kl"]-a[k]["kl"])/abs(b[k]["kl"]-a[k]["kl"]) for k in a]
 print(n,win(null,a),[round(v,5) for v in ratio])

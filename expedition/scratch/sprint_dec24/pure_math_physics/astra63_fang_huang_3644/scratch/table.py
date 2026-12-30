from little import parts,make
from itertools import combinations
import json
data={}
for d in range(2,5):
 for r,p in [(0,0)]+[(r,1) for r in range(2,d+1)]+[(2,p) for p in range(2,d+1)]:
    ok=[]
    for b in parts(2*d-r*p):
        if max(b or (0,))>d:continue
        b=b+(0,)*p
        m=sum(1 for U in combinations(range(len(b)),p) for _ in make([t+r*(i in U) for i,t in enumerate(b)]))
        if m:ok.append(m)
    data[f'{d}{r}{p}']=sorted(ok)
print(data,sum(map(len,data.values())))
w=json.load(open('witnesses.json'))
w['degree_cases']=data
with open('witnesses.json','w') as file:
    print(json.dumps(w,indent=2,sort_keys=True),file=file)

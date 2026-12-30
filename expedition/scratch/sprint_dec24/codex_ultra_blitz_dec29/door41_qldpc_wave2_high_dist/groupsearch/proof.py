from itertools import combinations
from pathlib import Path
import json,sys,math
from promote import basis

def check(x,z,n,d):
 b=basis(x)
 c=[sum(((v>>i)&1)<<j for j,v in enumerate(basis(z).values())) for i in range(n)]
 tab={}; best=d+1; nn=0; witness=None
 for w in range((d+1)//2+1):
  for q in combinations(range(n),w):
   nn+=1
   s=0; v=0
   for i in q:s^=c[i];v|=1<<i
   if s in tab:
    u=tab[s]^v
    if u.bit_count()>=best:continue
    r=u
    while r and r.bit_length() in b:r^=b[r.bit_length()]
    if r:best=u.bit_count();witness=[i for i in range(n) if u>>i&1]
   else:tab[s]=v
 if best!=d:raise ValueError((best,d))
 return dict(d=best,witness=witness,states=nn,syndromes=len(tab))

for f in sys.argv[1:]:
 p=Path(f)
 n,k,d=map(int,p.stem.split('-')[:3])
 a=json.loads(p.read_text())
 x,z=a['X'],a['Z']
 c=a['coordinates']
 if n-len(basis(x))-len(basis(z))!=k or any(len(set(i)&set(j))%2 for i in x for j in z):raise ValueError('CSS')
 if min(math.dist(i,j) for i,j in combinations(c,2))<1-1e-9:raise ValueError('min spacing')
 if max(math.dist(c[i],c[j]) for r in x+z for i,j in combinations(r,2))>4+1e-9:raise ValueError('diameter')
 print(json.dumps(dict(file=p.name,X=check(x,z,n,d),Z=check(z,x,n,d))),flush=True)

from pathlib import Path
import json,csv,sys
from fractions import Fraction
def bench(name):
 return [tuple(map(int,row[:4])) for row in list(csv.reader(open('deliverable/data/'+name+'.csv')))[1:]]
def win(source,n,k,d,w):
 dp=[0]*(n+1)
 for j,a,m,v in source:
  if v<=w and m>=d and j<=n:
   for i in range(j,n+1):dp[i]=max(dp[i],dp[i-j]+a)
 return dp[-1]
allcand={}
ref=bench('board')+bench('prior')
for path in sorted(Path('work/cert').glob('*.json')):
 r=json.loads(path.read_bytes())
 n,k,d,w=tup=tuple(r[i] for i in 'nkdw')
 if n>350 and w!=6:continue
 if win(ref,*tup)<k:allcand[tup]=path
patterns={};codes=Path('deliverable/data/codes')
for tup,path in sorted(allcand.items(),key=lambda t:(t[0][3],t[0][2],t[0][0])):
 n,k,d,w=tup
 b=win(ref,*tup);o=win(ref+[t for t in allcand if t!=tup],*tup)
 if o>=k:continue
 print(n,k,d,w,Fraction(k*d*d,n),b,k-b,o,path.stem)
 name=f'{n}-{k}-{d}'
 spec=json.loads((Path('work/cand')/path.name).read_bytes())
 patterns[name]=spec
 if '--save' in sys.argv:(codes/(name+'.json')).write_bytes(path.read_bytes())
if '--save' in sys.argv:
 Path('deliverable/data/patterns.json').write_text('{\n'+',\n'.join(json.dumps(tag)+': '+json.dumps(spec)for tag,spec in sorted(patterns.items()))+'\n}\n')
 for p in codes.glob('*.json'):
  if p.stem not in patterns:p.unlink()
print(len(patterns),'codes')

from pathlib import Path
import json,subprocess,sys
seen=set()
for file in sys.argv[1:]:
 for line in open('work/'+file+'.log'):
  if not line.startswith('hit'):continue
  header,u,shifts=line.split('|')
  _,seed,p,n,k,d,w=header.split()
  p,n,k,d,w=map(int,(p,n,k,d,w))
  if (n,k,d,w) in seen:continue
  seen.add((n,k,d,w))
  name=f'{n}-{k}-{d}-{w}'
  if Path(f'work/cand/{name}.json').exists():continue
  h=[list(map(int,s.split())) for s in open(seed)]
  C,X,Z,E,F=h[0]
  rows=[[] for i in range(X+Z)]
  for (i,c,*v),off in zip(h[1:],map(int,shifts.split()),strict=True):
   if sum(x*y for x,y in zip(v,map(int,u.split()),strict=True))%p!=off:raise ValueError(name)
   rows[i].append([c,off])
  item=dict(period=p,base=dict(X=rows[:X],Z=rows[X:]))
  Path(f'work/cand/{name}.json').write_text(json.dumps(item))
  Path(f'work/cand/{name}.src').write_text(seed+' '+u)

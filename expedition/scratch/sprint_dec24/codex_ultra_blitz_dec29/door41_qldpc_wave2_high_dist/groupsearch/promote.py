from itertools import combinations
from pathlib import Path
import json,math

def basis(R):
 b={}
 for row in R:
  v=sum(1<<i for i in row)
  while v and v.bit_length() in b:v^=b[v.bit_length()]
  if v:b[v.bit_length()]=v
 return b
def logical(A,B,n,w):
 a=basis(A)
 b=basis(B)
 c=[sum(((v>>i)&1)<<j for j,v in enumerate(b.values())) for i in range(n)]
 s={}
 for q in combinations(range(n),w//2):
  j=0
  for i in q:j^=c[i]
  s.setdefault(j,[]).append(q)
 for p in combinations(range(n),w-w//2):
  j=0
  for i in p:j^=c[i]
  for q in s.get(j,[]):
   if q[-1]>=p[0]:continue
   v=sum(1<<i for i in q+p)
   while v and v.bit_length() in a:v^=a[v.bit_length()]
   if v:yield list(q+p)

if __name__=='__main__':
 for a in sorted(Path('solutions').glob('30-4-6-*.json')):
  doc=json.loads(a.read_text()); C=doc['coordinates']
  choices=[]
  for t,opp in ('XZ','ZX'):
   for row in logical(doc[t],doc[opp],len(C),6):
    radius=max(math.dist(C[i],C[j]) for i,j in combinations(row,2))
    if radius<=4.0000001:
     D=[sum(i in r for r in doc['X']+doc['Z']) for i in row]
     choices.append((max(D),sum(D),radius,t,row))
  print('count',len(choices)); print(sorted(choices)[:10])
  for i,(_,_,_,t,row) in enumerate(sorted(choices)[:4]):
   out=dict(doc);out[t]=doc[t]+[row]
   Path('solutions',a.name.replace('30-4','30-3').replace('.json','-promotion'+str(i)+'.json')).write_text(json.dumps(out)+'\n')

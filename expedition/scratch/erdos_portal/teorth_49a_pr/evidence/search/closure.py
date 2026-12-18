from collections import defaultdict
from pathlib import Path
import itertools,sys
edges=defaultdict(list)
for l in Path(sys.argv[1]).read_text().splitlines():
 k,w=map(int,l.split())
 edges[divmod(k,10)].append(w)
e=list(edges)
f=Path(sys.argv[2])
def dump(S):
 with f.open('w') as o:
  print(10,len(S),sep='\n',file=o)
  for t in sorted(S):print(*t,file=o)
  print(len(e),file=o)
  for edge in e:print(*edge,len(edges[edge]),*edges[edge],file=o)
if len(sys.argv)==3:
 dump([])
else:
 succ=defaultdict(set)
 for l in Path(sys.argv[3]).read_text().splitlines():
  i,j,k,c=map(int,l.split())
  if c:
   a,b=zip(e[i],e[j],e[k])
   bad=len(set(b))==1 and (i!=j or j!=k or c!=len(edges[e[i]]))
   succ[a].add((b,bad))
 R={(0,0,0),(0,0,1),(0,1,0),(1,0,0),(1,1,1)}
 O=set(R)
 while O:
  a=O.pop()
  for b,bad in succ[a]:
   if bad or sorted(b)==[0,1,1]:
    print("BAD",a,b)
   if b not in R:O.add(b);R.add(b)
 print('closure',len(R))
 dump(R)

from collections import Counter
from itertools import combinations
import glob
def read(g):
 b=g.strip()
 n= b[0]-63 if b[0]!=126 else (b[2]-63)*64+b[3]-63
 adj=[set() for i in range(n)]
 k=0
 b=b[1 if n<63 else 4:]
 for i in range(n):
  for j in range(i):
   if (b[k//6]-63)>>(5-k%6)&1:
    adj[i].add(j)
    adj[j].add(i)
   k+=1
 return adj
def examples(n):
 for f in sorted(glob.glob(f'iter*/n{n}.g6'),reverse=True):
  yield from open(f,'rb')
def weight(g):
 return sum((x-63).bit_count() for x in g.strip()[4:])
for n in [96,128,160,180]:
 a=read(open(f'best{n}','rb').readline())
 side=int(open(f'side{n}').read(),2)
 for s in (0,1):
  xs={i for i in range(n) if side>>i&1==s};ys=set(range(n))-xs
  ns={i:a[i]&ys for i in xs}
  parts={tuple(sorted(j for j in xs if i==j or not ns[i]&ns[j])) for i in xs}
  print(n,s,len(parts))
  for q in sorted(parts)[:12] if n<180 else []:
   print(len(q),sum(len(a[i]&set(q)) for i in q)//2,sorted(len(a[i]&set(q)) for i in q),q)

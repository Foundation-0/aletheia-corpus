from itertools import combinations
from time import perf_counter
import json,sys

def pop(v):
 while v:
  i=v.bit_length()-1
  yield i
  v ^=1<<i

def matrix(rows):
 return [sum(1<<i for i in row) for row in rows]

def basis(rows,n):
 out=[0]*n
 for p in rows:
  while p:
   j=p.bit_length()-1
   if out[j]:p^=out[j]
   else:
    out[j]=p
    break
 return out

def reduce(w,base):
 while w:
  b=base[w.bit_length()-1]
  if not b:return w
  w ^=b
 return 0

def search(n,H,S,d,t=3):
 cols=[sum(1<<j for j,m in enumerate(H) if m>>q&1) for q in range(n)]
 stab=basis(S,n)
 table={0:0}
 for i in range(1,t+1):
  for ids in combinations(range(n),i):
   syn=0; mask=0
   for q in ids:
    syn ^= cols[q]
    mask ^= 1<<q
   a=table.setdefault(syn,mask)
   if a!=mask and reduce(a^mask,stab):
    print('bad',a,mask)
    return
 md=max(map(int.bit_count,cols))
 print('table',len(table),perf_counter()-start,flush=True)
 nodes=[0]*d
 def step(syn,used,avail,r):
  nodes[r]+=1
  if not syn:
   if reduce(used,stab):raise ValueError(used)
   return
  if syn.bit_count()>md*r:return
  if r==t:
   a=table.get(syn)
   if a is not None and reduce(used^a,stab):raise ValueError(used,a)
   return
  c=n+1
  u=syn
  blocked=0
  left=r
  while u:
   i=u.bit_length()-1
   u ^=1<<i
   m=H[i]&avail
   if not m:return
   if not m&blocked:
    left-=1
    if left<0:return
    blocked|=m
   b=m.bit_count()
   if b<c:c=b; choices=m
  while choices:
   q=choices.bit_length()-1
   bit=1<<q
   choices ^=bit
   avail ^=bit
   step(syn^cols[q],used|bit,avail,r-1)
 avail=(1<<n)-1
 for j,q in enumerate(reversed(range(n))):
  avail ^=1<<q
  step(cols[q],1<<q,avail,d-2)
  if j in (0,4,9):print('first',j+1,nodes,perf_counter()-start,flush=True)
 print('done',nodes,perf_counter()-start,flush=True)

for p in sys.argv[1:]:
 doc=json.load(open(p))
 print(p)
 start=perf_counter()
 search(doc['n'],matrix(doc['checks']['Z']),matrix(doc['checks']['X']),doc['distance']['X']['value'])

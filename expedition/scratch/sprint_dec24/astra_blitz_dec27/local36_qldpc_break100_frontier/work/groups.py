from hunt import *
from collections import defaultdict,Counter
import itertools
def inv(x):return tuple(-a for a in reversed(x))
def red(x):
 y=[]
 for a in x:
  if y and y[-1]==-a:y.pop()
  else:y.append(a)
 return tuple(y)
def make(t):
 key,width,f,m,_=data(t,0)
 spec=templates[key]
 p=spec['period']
 x,z=(spec["base"][t] for t in "XZ")
 rows=x+z
 edges=[(i,j,s) for i,row in enumerate(rows) for j,s in row]
 parent=list(range(len(rows)+width))
 def root(i):
  while parent[i]!=i:i=parent[i]
  return i
 g=[]
 for pos,(i,j,_) in enumerate(edges):
  u,v=root(i),root(len(rows)+j)
  if u!=v:
   parent[u]=v
   g.append(())
  else:g.append((pos+1,))
 eq=[]
 for i in range(len(x)):
  for j in range(len(x),len(rows)):
   groups=defaultdict(list)
   for a,(r,c,u) in enumerate(edges):
    if r!=i:continue
    for b,(w,k,v) in enumerate(edges):
     if j==w and c==k: groups[(u-v)%p].append((a,b))
   for pairs in groups.values():
    while pairs:
     a,b=pairs.pop();c,d=pairs.pop()
     eq.append(red(g[a]+inv(g[b])+g[d]+inv(g[c])))
 while True:
  pivot=next(((j,k) for j,r in enumerate(eq) for k,b in enumerate(r) if r.count(b)+r.count(-b)==1),None)
  if not pivot:break
  j,k=pivot
  a=eq.pop(j)
  b=a[k]
  v=inv(a[k+1:]+a[:k])
  def sub(r):
   return red(a for x in r for a in (v if x==b else inv(v) if x==-b else (x,)))
  eq=[sub(r) for r in eq]
  g=[sub(r) for r in g]
 free=[i+1 for i,a in enumerate(g) if a==(i+1,)]
 print(t,m,free,[r for r in eq if r])
 vals={u:i+1 for i,u in enumerate(free)}
 out=[{} for _ in rows]
 for (i,j,_),r in zip(edges,g):
  out[i][j]=tuple(vals[abs(u)]*(1 if u>0 else -1)for u in r)
 return out[:len(x)],out[len(x):]
if __name__=='__main__':
 for t in (984,210,154,468,972,472,940,550):make(t)

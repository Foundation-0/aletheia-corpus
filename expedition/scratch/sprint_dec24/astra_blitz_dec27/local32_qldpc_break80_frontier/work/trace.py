from hunt import *
from itertools import combinations
import random,collections
def c6(rows,p):
 m=list(map(dict,rows))
 c=0
 for a,b,e in combinations(m,3):
  for j in a.keys()&b.keys():
   for k in b.keys()&e.keys():
    if k==j:continue
    for i in e.keys()&a.keys():
     if i!=j and i!=k and (a[j]-b[j]+b[k]-e[k]+e[i]-a[i])%p==0:c+=1
 return c
def c4(rows,p):
 m=list(map(dict,rows))
 return sum(len(a.keys()&b.keys())-len(set((a[j]-b[j])%p for j in a.keys()&b.keys())) for a,b in combinations(m,2))
for t,p,u in [(210,47,[7,1,36,13]),(210,64,None),(154,24,[6,21,7,12]),(192,32,None),(468,34,[25,21,6])]:
 k,C,f,m,e=data(t,p)
 def compute(u):
  h=ls['evaluate'](f,u,p)
  if sum(c4(r,p) for r in h.values()):return -1
  return sum(c6(r,p) for r in h.values())
 print(t,p,compute(u)if u else None,collections.Counter(compute(random.choices(range(p),k=m))for _ in range(300)))
def c8(rows,p):
 m=list(map(dict,rows));res=0
 for i,a in enumerate(m):
  cnt=collections.Counter()
  for j,b in enumerate(m):
   if i!=j:
    for x in a.keys()&b.keys():
     for k,c in enumerate(m):
      if k!=j:
       for y in b.keys()&c.keys():
        if y!=x:
         key=k,(a[x]-b[x]+b[y]-c[y])%p
         res+=cnt[key];cnt[key]+=1
 return res
k,C,f,m,e=data(210,1)
for p,u in [(47,[7,1,36,13]),(64,None),(63,None)]:
 a=[]
 for _ in range(600):
  h=ls['evaluate'](f,u or random.choices(range(p),k=4),p)
  if not sum(c4(r,p)for r in h.values()) and sum(c6(r,p) for r in h.values())==16:
   a.append(sum(c8(r,p)for r in h.values()))
 print(p,min(a),max(a),sum(a)/len(a),sorted(a)[:20])

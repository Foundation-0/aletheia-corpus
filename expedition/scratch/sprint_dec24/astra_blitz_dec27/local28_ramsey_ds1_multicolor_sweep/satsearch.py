import sys
sys.path.insert(0,'tmp/python')
from pysat.solvers import Solver
from itertools import combinations
from math import gcd
def solver(n,kind='cyc'):
 m=n//2
 ver=range(n)
 if kind=='cyc':
  def add(x,y):return (x+y)%n
  autos=[[(x*k)%n for x in ver]for k in range(1,n)if gcd(n,k)==1]
 if kind=='dih':
  def add(x,y):return (x%m+(1-2*(x//m))*(y%m))%m+m*((x//m+y//m)%2)
  autos=[[(x*k+l*(x//m))%m+m*(x//m) for x in ver]for k in range(1,m)if gcd(m,k)==1 for l in range(m)]
 if kind=='split':
  def add(x,y):return (x%m+y%m)%m+m*((x//m+y//m)%2)
  autos=[[(x*k+l*(x//m))%m+m*(x//m) for x in ver]for k in range(1,m)if gcd(m,k)==1 for l in [0,m//2]]
 def images(d):return [{add(x,y) for y in d}for x in ver]
 inv=[next(y for y in ver if add(x,y)==0)for x in ver]
 orbs=[{x,inv[x]}for x in ver if 0<x<=inv[x]]
 def ok(d):return not any(add(x,y) in d for x in d for y in d)
 def gen(d,k):
  if len(d)>11:return
  if len(d)>=n-11-10:yield d
  for j in range(k,len(orbs)):
   a=d|orbs[j]
   if ok(a):yield from gen(a,j+1)
 good=list(gen(set(),0))
 print(n,kind,'single',len(good),flush=True)
 good.sort(key=len,reverse=True)
 skip=set()
 candidates={}
 def canon(d):
  return min(sum(1<<p[x]for x in d)for p in autos)
 for a in good:
  if frozenset(a) in skip:continue
  skip.update(frozenset(p[x]for x in a)for p in autos)
  for b in good:
   if len(b)>len(a):continue
   if len(b)+len(a)<n-1-10:break
   if a&b:continue
   left=set(range(1,n))-a-b
   if any(ok(a|o)or ok(b|o)for o in orbs if o<=left): continue
   key=canon(left)
   if key in candidates: continue
   g=images(left)
   if any(all(y in g[x] for x,y in combinations(z,2)) for z in combinations(sorted(left),5)):continue
   count=sum(len(set(g[0])&row)*(len(set(g[0])&row)-1)//2 for row in g[1:])
   candidates[key]=(count,a,b,g)
 print(n,kind,'pairs',len(candidates),flush=True)
 for i,(cnt,a,b,g) in enumerate(sorted(candidates.values(),key=lambda p:p[0])):
  ed={(x,y) for x in ver for y in g[x] if x<y}
  lab={e:k for k,e in enumerate(sorted(ed),1)}
  lab.update({(y,x):lab[x,y]for x,y in ed})
  cls=[[1]]
  for x,y in combinations(ver,2):
   for u,v in combinations(g[x]&g[y],2):
    if min(u,v)<x:continue
    cl=[lab[x,u],lab[x,v],lab[y,u],lab[y,v]]
    cls.extend([cl,[-j for j in cl]])
  with Solver(name='cadical195',bootstrap_with=cls)as S:
   S.conf_budget(10000)
   status=S.solve_limited()
   if i<8 or status:print(n,kind,i,cnt,len(ed),len(cls),status,a,b,flush=True)
   if status:
    val=set(S.get_model())
    A=images(a)
    open('runs/success_%s%d'%(kind,n),'w').write(''.join(''.join('x' if x==y else str(int(lab[x,y] in val)) if y in g[x]else '2'if y in A[x]else '3'for y in ver)+'\n' for x in ver))
    return True
for n in (30,31,32):
 for k in (['cyc','dih'] if n==30 else ['cyc'] if n==31 else ['cyc','split']):
  if solver(n,k):sys.exit(0)

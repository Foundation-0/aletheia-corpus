from itertools import combinations,permutations,product
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog
from collections import Counter
V=range(6)
P=list(combinations(V,2))
B={(min(i,j),max(i,j)):1<<k for k,(i,j) in enumerate(P)}
R=[[B[tuple(sorted((p[i],p[j])))] for i,j in P] for p in permutations(V)]
tris=[sum(B[x] for x in combinations(t,2)) for t in combinations(V,3)]
masks=[m for m in range(32768) if all(m&t!=t for t in tris)]
def reps():
 seen=set()
 for m in masks:
    if m in seen:continue
    ids=[k for k in range(15) if m>>k&1]
    seen.update(sum(p[k] for k in ids) for p in R)
    yield m
U=list(reps())
def adj(m):
 return [sum(1<<(i^j^v) for i,j in P if m&B[i,j] and v in (i,j)) for v in V]
def ep(m):
 a=adj(m)
 for i,j in P:
  if not m&B[i,j]:continue
  K=[k for k in V if k!=i and k!=j]
  yield K,a[i],a[j]
def info(m):
 a=adj(m)
 return str(m)+'('+''.join(map(str,sorted(x.bit_count() for x in a)))+')'
def features(m):
 L=Counter()
 for K,I,J in ep(m):
  i=I.bit_count()-1; j=J.bit_count()-1
  L['b',min(i,j),max(i,j)]+=1
  for x,y in permutations(K,2):
   t=a0=adj(m)[x]>>y&1
   u=(I>>x&1)+2*(I>>y&1)
   v=(J>>x&1)+2*(J>>y&1)
   L[t,min(u,v),max(u,v)]+=1
 return L
A=[features(m) for m in U]
keys=sorted(set().union(*A),key=str)
C=np.array([[c[k] for c in A] for k in keys],int)
rho=np.array([m.bit_count() for m in U])/15
def row(t,s):
 if t!='b':return np.array([(1+s[i]*s[j] if k==t else 0) for k,i,j in keys])@C/720
 return np.array([sum(1+s[a]*s[b] for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b)/sum(1 for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b) if k==t else 0 for k,i,j in keys])@C/60
def solve(d,more=[],dval=[],cuts=None):
 cuts={} if cuts==None else cuts
 for l in range(100):
  rows=np.array([[*v,-(1-d if k[0]==0 else d if k[0]==1 else 1)] for k,v in cuts.items()]) if cuts else None
  fit=linprog([0]*38+[-1],A_eq=[[*x,0] for x in [rho,np.ones(38)]+more],b_eq=[d,1]+dval,A_ub=-rows if cuts else None,b_ub=np.zeros(len(rows)) if cuts else None,bounds=[(0,1)]*38+[(0,d/4)])
  if not fit.success:print('failed');break
  z=fit.x[:-1];f=fit.x[-1]
  print(l,d,f,[(info(u),round(x,6)) for u,x in zip(U,z) if x>1e-9])
  W=C@z
  progress=False
  for t in (0,1,'b'):
   if t!='b':
    cost,s=min((sum((1+s[i]*s[j])*w for (k,i,j),w in zip(keys,W) if k==t)/720/(d if t else 1-d),s) for s in product([-1,0,1],repeat=4))
   else:
    M=[(a,b,w/60/sum(1 for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b)) for (k,i,j),w in zip(keys,W) if k==t for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b]
    cost,s=min((sum((1+s[a]*s[b])*w for a,b,w in M),s) for s in product([-1,1],repeat=15) for s in [s+(1,)])
   if cost<f-1e-8:
    print('add',t,cost,s)
    cuts[t,s]=row(t,s)
    progress=True
  if not progress:
   print('dual',fit.eqlin.marginals,[(k,x) for k,x in zip(cuts,fit.ineqlin.marginals) if x])
   break
 return cuts
if __name__=='__main__':
 print(keys)
 cuts=solve(5/16)
 for d in [.2486,.28,.30,.3197,.4]:
  cuts=solve(d,cuts=cuts)

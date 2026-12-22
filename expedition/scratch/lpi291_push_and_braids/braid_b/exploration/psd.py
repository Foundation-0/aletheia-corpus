from verify_braid_b_exact import *
import numpy as np
from scipy.optimize import linprog
m=Model()
ids=[i for i,(_,s) in enumerate(m.cols) if s==0]
gs=[m.cols[i][0] for i in ids]
def canon(g,P,q):
 def edges(r):
  return sum(1<<i for i,e in enumerate(combinations(r,2)) if g&BIT[e])
 return min(edges(P+r) for r in permutations(q))
def blocks():
 dic={}
 for gi,g in enumerate(gs):
  for k in (0,2,4):
   n=(6-k)//2
   for p in permutations(V):
    roots=p[:k]
    h=canon(g,roots,())
    i=canon(g,roots,p[k:k+n]);j=canon(g,roots,p[k+n:])
    dic.setdefault((k,h),Counter())[gi,i,j]+=1
 for key,values in dic.items():
  flags=sorted({i for _,i,j in values})
  a=np.zeros((38,len(flags),len(flags)),int)
  for (r,i,j),v in values.items():a[r,flags.index(i),flags.index(j)]=v
  yield key,flags,a
bl=list(blocks())
print([(k,len(l)) for k,l,a in bl])
rho=np.array([g.bit_count() for g in gs])/15
def rule(t):return np.array(m.cut(t))[ids]/720
def solve(d=None,maxiter=100):
 A=[rule((2,(-1,1,1,1)*4)),rule((2,(-1,1)*8)),rule((2,(-1,1,1,-1)*4))]
 if d:
  for k in [0,1]:
   for s in [(-1,1,1,1),(-1,1,1,-1),(0,-1,1,-1),(-1,-1,1,1)]:
    A.append(rule((k,s))/(1-d if k==0 else d))
 a0=len(A)
 cert=[]
 for it in range(maxiter):
  rows=np.column_stack((-np.array(A),[1]*a0+[0]*len(cert)))
  E=np.array([[1]*38+[0],[*rho,0]])
  fit=linprog([0]*38+[-1],A_eq=E if d else E[:1],b_eq=[1,d] if d else [1],A_ub=rows if d else np.vstack((rows,E[1])),b_ub=[0]*len(rows) if d else [0]*len(rows)+[.3197])
  val=-fit.fun
  z=fit.x[:38]
  if it%10==0 or it<10:
   print('solve',it,val,rho@z,[(i,round(float(x),6)) for i,x in enumerate(-fit.ineqlin.marginals[:a0]) if x],sum(fit.ineqlin.marginals<0))
  good=[]
  for key,flags,a in bl:
   R=np.einsum('ijk,i->jk',a,z)
   l,v=np.linalg.eigh(R)
   if l[0]<-1.e-6:
    u=np.round(v[:,0]*1e4).astype(int)
    col=(a@u)@u
    if min(col@z,0)<0:good.append((l[0],key,u,col))
  if not good:break
  for _,key,u,col in sorted(good,key=lambda t:t[0])[:2]:
   A.append(col/(720*1e8));cert.append((key,u))
 print([(x,round(float(w),6)) for x,w in zip(gs,z) if w])
 print([(i,r[0],round(float(w),6)) for i,(r,w) in enumerate(zip(cert,-fit.ineqlin.marginals[a0:])) if w])
if __name__=='__main__':
 solve()
 solve(.3197)
 solve(.3125)

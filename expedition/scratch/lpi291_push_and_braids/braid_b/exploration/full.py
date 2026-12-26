from survey import *
from functools import lru_cache
# 38 unlabelled graphs, all labels mod aut and colour swap
def make():
 A=[]; index=[]; H=[]; col=[]
 for idx,m in enumerate(U):
  aut=[p for p,r in zip(permutations(V),R) if all(m&r[k] for k in range(15) if m>>k&1)]
  seen=set()
  for s in range(32):
   if s in seen:continue
   for p in aut:
    b=sum(1<<p[i] for i in V if s>>i&1);seen.update([b,63-b])
   m2=sum(B[i,j] for i,j in P if m&B[i,j] and (s>>i^s>>j)&1==0)
   n=m2.bit_count()
   t=sum(1 for x,y in combinations(P,2) if m2&B[x] and m2&B[y] and not set(x)&set(y))
   index.append(idx); H.append((n,t));col.append((m,s))
 return np.array(index),np.array(H).T,col
idx,H,cols=make()
@lru_cache(None)
def flags(m,i,j):
 k=[v for v in V if v!=i and v!=j]
 return min(sum(1<<t for t,(r,c) in enumerate(combinations((i,)+perm,2)) if m&B[tuple(sorted((r,c)))]) for perm in permutations(k))
keysF=sorted({flags(m,i,j) for m in U for i,j in permutations(V,2)})
def stat(m,s):
 N=np.zeros((2,len(keysF)),int)
 for i,j in permutations(V,2):
  k=keysF.index(flags(m,i,j))
  N[0,k]+=1
  N[1,k]+=int(m&B[tuple(sorted((i,j)))]>0 and (s>>i^s>>j)&1==0)
 return N
L,G=np.stack([stat(*c) for c in cols],axis=2)
def makecut():
 Qc=[(0,(0,-1,1,-1)),(0,(-1,1,1,1)),(0,(-1,-1,1,1)),(1,(-1,1,1,-1)),(1,(0,-1,1,-1)),(1,(-1,-1,1,-1))]
 Qc+= [('b',tuple(map(int,t))) for t in []]
 return {c:row(*c) for c in Qc}
def sep(z,d,f,cuts,show=True):
 W=C@z;progress=False
 for t in (0,1,'b'):
   if t!='b':
    cost,s=min((sum((1+s[i]*s[j])*w for (k,i,j),w in zip(keys,W) if k==t)/720/(d if t else 1-d),s) for s in product([-1,0,1],repeat=4))
   else:
    M=[(a,b,w/60/sum(1 for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b)) for (k,i,j),w in zip(keys,W) if k==t for a in range(16) for b in range(16) if a.bit_count()==i and b.bit_count()==j and not a&b]
    cost,s=min((sum((1+s[a]*s[b])*w for a,b,w in M),s) for s in product([-1,1],repeat=15) for s in [s+(1,)])
   if cost<f-1e-9:
    if show:print('add',t,cost,s)
    cuts[t,s]=row(t,s)
    progress=True
 return progress
def solve(d=5/16,cuts=None,v=True,show=False,lo=.04,hi=.08,stop=2.e-11):
 cuts=makecut() if cuts is None else cuts
 last=0
 for i in range(90):
  f=(lo+hi)/2
  A=np.array([v-(1-rho if k[0]==0 else rho if k[0]==1 else 1)*f for k,v in cuts.items()])[:,idx]
  E=np.vstack((np.ones(len(idx)),rho[idx],G-2*f*L,*([H[1:]] if v else [])))
  b=np.array([1,d,*np.zeros(len(keysF)),*([180*f*f] if v else [])])
  fit=linprog(np.zeros(len(idx)),A_ub=-A*1e2,b_ub=np.zeros(len(A)),A_eq=E,b_eq=b,options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
  if fit.success:
   lo=f;last=fit
  else:hi=f
  if hi-lo<stop or i==89:
   z=np.bincount(idx,weights=last.x)
   print('LP',d,lo,hi,'support',sum(last.x>1e-8),'ung',sum(z>1e-8),'tight',np.where(last.slack<1e-7)[0])
   if show:print([(info(m),round(float(x),7)) for m,x in zip(U,z) if x>1e-8])
   if not sep(z,d,lo,cuts,show=True):break
   lo=.04;last=0
 return cuts,lo
if __name__=='__main__':
 print(len(cols),len(keysF))
 cuts,f=solve(show=True)
 for d in [.3197,.31,.30,.29,.28,.27,.26,.2486]:
  cuts,f=solve(d,cuts,show=True)

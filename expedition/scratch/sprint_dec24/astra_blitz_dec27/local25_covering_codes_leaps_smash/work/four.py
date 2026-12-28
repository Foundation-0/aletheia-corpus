from cand import *
import numpy as np
from scipy.spatial import ConvexHull
@cache
def faces(q):
 if q==1:return [(1,1,1,1)]
 return [(1,b/a,c/a,-d/a) for a,b,c,d in ConvexHull(pts3(q)).equations if a<-.000001 and b<0 and c<0 and d>0]
@cache
def pts4(q):
 out=[(0,0,0,q)]
 for a in range(q):
  s=q-a
  F=np.unique(np.round([(s-1+l,(s-1)*l+h,s*d) for _,l,h,d in faces(s)],7),axis=0)
  for b in range(1+math.ceil(max(d/k for _,k,d in F)-1e-6)):
   f=F[:,2]-b*F[:,1]
   cmax=max(0,math.ceil(max(f/F[:,0])-1e-6))
   c=np.arange(cmax+1)
   e=np.maximum(0,np.ceil(np.max(f-c[:,None]*F[:,0],axis=1)-1e-5))
   drop=np.where(np.diff(e,n=2)>0)[0]+1
   for i in [0,*drop,cmax]:out.append((e[i],i,b,a))
 return out
if __name__=='__main__':
 for (q,n,r),(lo,hi) in sorted(P.items()):
  if q<4 or r<2 or r>5:continue
  z,c=calc(q,n,r,4,pts4(q))
  if z*1.025>lo:print(q,n,r,lo,z,round(z/lo,4),c,flush=True)

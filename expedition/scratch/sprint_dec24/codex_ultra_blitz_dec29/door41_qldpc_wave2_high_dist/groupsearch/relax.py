import sys,json,math,itertools
from pathlib import Path
import numpy as np
from scipy.optimize import minimize

def attempt(src):
 doc=json.loads(src.read_text()); c=np.array([[x+y/2,y*math.sqrt(3)/2] for x,y in doc['coordinates']]).flatten()
 n=len(c)//2
 I,J=np.triu_indices(n,1)
 M=np.zeros((n,n),dtype=bool)
 for row in doc['X']+doc['Z']:
  for i,j in itertools.combinations(row,2): M[min(i,j),max(i,j)]=True
 D=M[I,J]
 Mx=np.where(D,4-0.0001,100)
 Mn=1+0.00004
 def score(v):
  x,y=v[::2],v[1::2]
  dx,dy=x[I]-x[J],y[I]-y[J]
  d=np.sqrt(dx*dx+dy*dy)
  e=np.maximum(d-Mx,0)+np.minimum(d-Mn,0)
  s=e/d;gx,gy=dx*s,dy*s
  g=np.empty_like(v)
  g[::2]=np.bincount(I,gx,n)-np.bincount(J,gx,n)
  g[1::2]=np.bincount(I,gy,n)-np.bincount(J,gy,n)
  return .5*np.dot(e,e),g
 r=minimize(score,c,jac=True,method='L-BFGS-B',options=dict(ftol=1e-15,gtol=1e-11,maxiter=1000))
 print(src.name,r.fun,r.nit,flush=True)
 if r.fun<1e-12:
  doc['coordinates']=r.x.reshape(n,2).tolist()
  Path('solutions',src.name).write_text(json.dumps(doc)+'\n')
if __name__=='__main__':
 for s in sys.argv[1:]:attempt(Path(s))

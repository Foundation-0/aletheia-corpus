from math import factorial
from psd import *
import sympy as sy
def clebsch():
 edge={1,2,4,8,15}
 orbit={sum(BIT[p[i],p[j]] for i,j in PAIRS if g&BIT[i,j]):k for k,g in enumerate(gs) for p in permutations(V)}
 import itertools
 q=Counter()
 for p in itertools.combinations_with_replacement(range(16),6):
  mask=sum(BIT[i,j] for i,j in PAIRS if p[i]^p[j] in edge)
  n=720
  for v in Counter(p).values():
   n//=factorial(v)
  q[orbit[mask]]+=n
 return np.array([q[i] for i in range(38)])
z=clebsch()
# reduce by root sym equivalence
bb=[]
for key,flags,a in bl:
 b=np.einsum('ijk,i->jk',a,z)
 N=sy.Matrix(b).nullspace()
 if not N:continue
 if key[0]==4 and key[1] not in [0,1,3,7,12,13,30]:continue
 N=np.array(sy.Matrix.hstack(*N),float)
 Q0=np.linalg.qr(N)[0]
 bb.append((key,flags,Q0, Q0.T@a@Q0))
 print(key,len(flags),Q0.shape)
if __name__=='__main__':
 cost=rule((0,(-1,1,1,1)))
 r=np.hstack([a.reshape((38,-1)) for k,fl,q,a in bb]+[(z==0).reshape(-1,1),np.ones((38,1)),rho.reshape(-1,1)])
 print('rank',np.linalg.matrix_rank(r))
 print('missing',[(gs[i]) for i,x in enumerate(z) if not x])
 print('check',cost@z/16**6,135/4096)
 print('aug',np.linalg.matrix_rank(np.column_stack((r,cost))))
 print('slopes',np.linalg.lstsq(r,cost,rcond=None)[0][-2:])
 for g in [0,1,3,7,12,13,30]:
  pass

from kern import *
from scipy.optimize import linprog
# find nonnegative combination of squares + missing indicators + affine b*(rho-d) = c*(1-rho) - cost.
cost=rule((0,(-1,1,1,1)))
h=135/2816*(1-rho)-cost
V1=(rho-5/16)
def fit(limit=500):
 cols=[np.eye(38)[i] for i,x in enumerate(z) if not x]
 cert=[(gs[i],None) for i,x in enumerate(z) if not x]
 for b,(k,fl,q,a) in enumerate(bb):
  for u in np.eye(q.shape[1]):
   cols.append(u@a@u/720)
   cert.append((b,u))
 for it in range(limit):
  # s: upper bound C0<= c*(1-rho)+s*(rho-d)
  mat=np.column_stack(cols)
  sol=linprog(-h*100,A_ub=mat.T,b_ub=np.zeros(len(cols)),A_eq=V1[None,:],b_eq=[0],bounds=(-1,1),options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
  if not sol.success:print(sol.message);return
  if it%20==0:print('fit',it,-sol.fun,sol.eqlin.marginals/100)
  if -sol.fun<1.e-7:
   print('solved',it,sol.eqlin.marginals/100)
   break
  adds=[]
  for b,(k,fl,q,a) in enumerate(bb):
   R=np.einsum('ijk,i->jk',a,sol.x)
   l,v=np.linalg.eigh(R)
   if l[-1]>1e-8:
    u=v[:,-1]
    adds.append((l[-1],b,u))
  if not adds: print('no progress');return
  for l,b,u in sorted(adds,reverse=True,key=lambda v:v[0])[:6]:
   cols.append(u@bb[b][3]@u/720)
   cert.append((b,u))
 else:return
 ids=np.where(-sol.ineqlin.marginals>1e-9)[0]
 print('support',len(ids),'slope',sol.eqlin.marginals/100)
 for s in [-1,1]:
  r=linprog(np.r_[np.zeros(len(cols)),s],A_eq=np.column_stack((mat,-V1)),b_eq=h,bounds=[(0,None)]*len(cols)+[(None,None)])
  print('slope',s,r.fun,r.success)
 import pickle
 with open('exploration/cone.pkl','wb') as f:pickle.dump((cols,cert),f)
if __name__=='__main__':fit()

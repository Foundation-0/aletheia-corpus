from full import *
def cuts1():
 cuts=makecut()
 for lst in [[-1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,1],[-1,-1,-1,-1,1,1,1,-1,1,1,1,-1,1,1,1,1],[-1,-1,1,-1,1,-1,1,1,1,-1,1,1,1,1,1,1]]:
  key=('b',tuple(lst))
  cuts[key]=row(*key)
 return cuts
def mat(f,d,cuts):
 A=np.array([v for v in cuts.values()])[:,idx]*720
 E=np.vstack((np.ones(len(idx)),rho[idx]*15,G-2*f*L,H[1:]))
 b=np.array([1,15*d,*np.zeros(len(keysF)),180*f*f])
 h=np.array([(1-d if k[0]==0 else d if k[0]==1 else 1)*720*f for k in cuts])
 return A,E,b,h
def master(f,d,cuts,show=False):
 A,E,b,h=mat(f,d,cuts)
 fit=linprog(-A[0],A_ub=-A[1:],b_ub=-h[1:],A_eq=E,b_eq=b,options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
 if not fit.success:print(fit.message);return
 active=[0]+[i+1 for i,v in enumerate(fit.ineqlin.marginals) if v<-1e-9]
 S=np.where(fit.x>1e-9)[0]
 tight=np.where(fit.lower.marginals<1e-9)[0]
 if show:
  print(f,d,-fit.fun-h[0],'basis',len(S),len(tight),len(active)+37,active,min(fit.x[S]))
  print('S',S,'extra',set(map(int,tight))-set(map(int,S)))
  print('dual',-fit.eqlin.marginals,-fit.ineqlin.marginals)
  print('sens',-fit.eqlin.marginals[1]*15+sum((1 if k[0]==0 else -1 if k[0]==1 else 0)*w*720*f for k,w in zip(cuts,np.r_[1,-fit.ineqlin.marginals])))
  z=np.bincount(idx,weights=fit.x)
  sep(z,d,f,cuts)
 return S,active,fit
if __name__=='__main__':
 for f,d in [(.06588362527,.3197),(.06520563932,.3125),(.067,.3197),(.069,.3197)]:
  master(f,d,cuts1(),True)
 import sympy
 print(sympy.external.gmpy.GROUND_TYPES)

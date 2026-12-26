from psd import *
cost=rule((0,(-1,1,1,1)))
sel=[x for x in bl if x[0][0]!=4 or x[0][1] in [0,1,3,7,12,13,30]]
L=[]
for it in range(601):
 sol=linprog(-cost,A_eq=[1-rho],b_eq=[1],A_ub=[rho-.3197,.2486-rho]+L,b_ub=[0]*(len(L)+2),options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9})
 if not sol.success:print(sol.message);break
 z=sol.x/sol.x.sum()
 if it%20==0:print(it,-sol.fun,rho@z,sol.ineqlin.marginals[:2])
 ad=[]
 for k,f,a in sel:
  l,q=np.linalg.eigh(np.einsum('ijk,i->jk',a,z))
  for v,u in zip(l,q.T):
   if v<-1e-7:
    ad.append((v,-u@a@u/720))
 if not ad:break
 for _,c in sorted(ad,key=lambda t:t[0])[:10]:L.append(c)
print('done',it,-sol.fun,rho@z)
print([(g,round(float(w),8)) for g,w in zip(gs,z)])
for k,f,a in sel:
 print(k,np.linalg.eigvalsh(np.einsum('ijk,i->jk',a,z)).round(5))

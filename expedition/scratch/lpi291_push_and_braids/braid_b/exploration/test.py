from basis import *
import scipy.linalg as la
for f,d in [(.06588362527,.3197),(.06520563932,.3125)]:
 cuts=cuts1()
 S,act,x=master(f,d,cuts)
 A,E,b,h=mat(f,d,cuts)
 M=np.vstack((E,-A[act[1:]]))
 y=np.r_[-x.eqlin.marginals,-x.ineqlin.marginals[np.array(act[1:])-1]]
 T=np.where(x.lower.marginals<1e-9)[0]
 print('zero rows',np.where(~M[:,S].any(axis=1)), 'rank',np.linalg.matrix_rank(M[:,S]),np.linalg.matrix_rank(M[:,T]))
 print('interior',x.slack)
 print('S',list(map(int,S)))
 print('T',list(map(int,T)))
 print('extra1',[(int(i),cols[i]) for i in T if i not in S])
 print('free',np.where(abs(y)<1e-9))
 print('min slack',min(t for t in x.lower.marginals if t>1e-9))
 print('coeffs',sum((1-d if k[0]==0 else d if k[0]==1 else 1)*w*720 for k,w in zip(cuts,np.r_[1,-x.ineqlin.marginals])),max(y[2:37])*60)
 print('unlabelled', [(u,round(float(mass),6)) for u,mass in zip(U,np.bincount(idx,weights=x.x)) if mass>1e-10])

import numpy as np
from lin import *
from scipy.optimize import brentq
rng=np.random.default_rng(0)
def g(x,b):
    return np.array([brentq(lambda A:phi(A,b)-xx,-400,400,xtol=1e-14) for xx in np.atleast_1d(x)])
worst=0
for M in (2,3,4,5):
  n=M; I=list(range(M)); Jn=[(i+1)%M for i in I]
  N=20000
  b=rng.uniform(.1,.9,size=(N,1))
  K=3
  G=rng.normal(0,1,size=(N,K,M))*rng.choice([1,4,12],size=(N,1,1)); G[...,0]=0
  dG=-rng.uniform(0,40,size=(N,K))   # reaction free energy per phase (potential forced)
  D=[];
  step=np.empty((N,K,M))
  for s in range(M-1): step[...,s]=G[...,s+1]-G[...,s]
  step[...,M-1]=dG-G[...,M-1]
  bb=b[:,None,:]
  kp=np.exp(-bb*step); km=np.exp((1-bb)*step)
  ts=10**rng.uniform(-6,4,size=(N,1))*rng.dirichlet(np.ones(K)*.7,size=N)
  Ws=[gen(kp[:,k],km[:,k],I,Jn,n) for k in range(K)]
  ps,occ,pend=periodic(Ws,[ts[:,k] for k in range(K)])
  T=ts.sum(1)
  # mean fluxes and dissipation from exact energy balance: T*sigma = -sum_k flux_kj*step_kj  + lattice entropy (0 over period)
  fl=np.stack([kp[:,k]*occ[k][:,I]-km[:,k]*occ[k][:,Jn] for k in range(K)],1) # N,K,M (integrated)
  Jm=fl.sum(1)/T[:,None]
  J=Jm.mean(1); 
  diss=-(fl*step).sum((1,2))/T
  # entropy of switching jumps: free energy forced at switches: work included since sum flux*step + state change sums zero
  ok=(J>1e-9)&(np.abs(Jm-J[:,None]).max(1)<1e-6*np.abs(J))&(diss>0)
  Sig=diss[ok]/J[ok]
  bound=phi(Sig/M,b[ok,0])/M
  r=J[ok]/bound
  print(M,ok.sum(),'max J/bound',r.max(), 'median',np.median(r), 'closure',np.abs(pend-ps[0]).max())

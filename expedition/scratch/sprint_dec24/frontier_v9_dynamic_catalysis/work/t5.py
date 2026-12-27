import time
from nlpy import *; from base import *
o=setN([1e3,1e2,1e3,1e3,10],1.3,.6,.6,.1)
X=np.array([[-0.397,0.065,-0.323,-9.502,-10.308,-4.16],[-0.436,0.047,-0.223,-7.62,-8.445,-2.588]])
w=np.exp(X[:,3:5]);T=np.exp(X[:,5]);ts=w/w.sum(1,keepdims=True)*T[:,None];U=X[:,1:3]
st=(lad(o,X[:,0])[:,None,:]+U[...,None]*o.z)/RT;fl,occ=ev(I,Jn,4,st,o.lk,o.b,ts);print(fl.sum(1))
ra=[[i,-1] for i in I];pr=[[j,-1] for j in Jn];t=time.time()
for tol in (1e-2,1e-3,1e-4):
    t=time.time();f2,y,bad=nls(ra,pr,o.z,o.b,o.lk,np.zeros((4,4)),lad(o,X[:,0])/RT,U/RT,ts,[0],np.ones((2,1)),tol);print(tol,bad,f2.sum(1),time.time()-t)

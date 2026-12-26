"""Seeded discovery only. Joint optimisations do not certify minima or exclusions."""
import numpy as np
from scipy.optimize import least_squares
def general(p,al,sep=0.12):
    # General convex quadrilateral via the two diagonals. First diagonal fixed.
    j,k,b,h=p[:4]
    b,t=np.exp(b),np.exp(h)
    T=np.array([[1.,0.],[j+k*t,t],[-1.,0.],[j-k*b,-b]])
    v=T[None,:,:]-p[7:].reshape(3,1,2)
    R=(v**2).sum(axis=2)+1e-24
    s=al+2
    logs=np.r_[0,p[4:7]]-s/2*np.log(R)
    w=np.exp(logs-logs.max(axis=1,keepdims=True))
    w/=w.sum(axis=1,keepdims=True)
    l=np.sqrt(R.min(axis=1))
    force=(v*w[:,:,None]).sum(axis=1)/l[:,None]
    Z=abs((w*(v[:,:,0]+1j*v[:,:,1])**2/R).sum(axis=1))
    gaps=np.linalg.norm(v[:,0]-np.roll(v[:,0],1,axis=0),axis=1)/np.maximum(l,np.roll(l,1))
    return np.r_[force.ravel(),np.maximum(0,Z*s-(al-.001))*.1,np.minimum(gaps-sep,0)*.1]
if __name__=='__main__':
    rng=np.random.default_rng(76121)
    for a in [10,5,4,2,1,.5,.1,0]:
        best=1e5
        for it in range(60):
            p=rng.uniform(-1,1,13)
            p[0]*=.95
            p[2:4]=rng.uniform(-.6,2.3,2)
            p[4:7]=rng.normal(size=3)+(a+2)*np.array([p[3],0,p[2]])
            p[7:]*=rng.uniform(.2,1)
            r=least_squares(general,p,args=(a,),max_nfev=240,bounds=([-.9999,-5,-4,-4]+[-120]*9,[.9999,5,8,8]+[120]*9),gtol=2e-11)
            if r.cost<best:
                best=r.cost
                v=r.x
            if best<1e-17: break
        print('general',a,best,v,flush=True)

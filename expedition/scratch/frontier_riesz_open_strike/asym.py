"""Seeded exploratory continuation on free quadrilaterals."""
import numpy as np
from scipy.optimize import minimize
def data(p):
    a,j,k,b,h=p[:5]
    b,t=np.exp(b),np.exp(h)
    T=np.array([[1.,0.],[j+k*t,t],[-1.,0.],[j-k*b,-b]])
    v=T[None,:,:]-p[8:].reshape(3,1,2)
    R=(v**2).sum(axis=2)+1e-24
    s=a+2
    logs=np.r_[0,p[5:8]]-s/2*np.log(R)
    w=np.exp(logs-logs.max(axis=1,keepdims=True))
    w/=w.sum(axis=1,keepdims=True)
    l=np.sqrt(R.min(axis=1))
    force=(v*w[:,:,None]).sum(axis=1)
    Z=abs((w*(v[:,:,0]+1j*v[:,:,1])**2/R).sum(axis=1))
    gaps=np.linalg.norm(v[:,0]-np.roll(v[:,0],1,axis=0),axis=1)
    return np.r_[force.ravel(),a-s*Z,gaps-[.4,.05,.4]]
if __name__=='__main__':
    rng=np.random.default_rng(6910)
    original=np.array([20.,0,0,np.log(9),np.log(7),14*np.log(10),0,19*np.log(10),.174859114896447,1.153675267284341,-.174859114896447,1.153675267284341,0,-.339229261305754])
    p=original
    bounds=[(.2,30),(-.9999,.9999),(-5,5),(-4,12),(-4,10)]+[(-210,210)]*3+[(-10,10)]*6
    for j in range(16):
        if j: p=original+rng.normal(size=14)*(.03 if j<8 else .15)
        r=minimize(lambda p:p[0],p,method='SLSQP',bounds=bounds,constraints=[dict(type='eq',fun=lambda p:data(p)[:6]),dict(type='ineq',fun=lambda p:data(p)[6:]-1e-5)],options=dict(ftol=1e-10,maxiter=620))
        print(r.success,r.x,data(r.x),flush=True)

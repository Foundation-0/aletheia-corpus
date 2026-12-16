"""Search only. Use three balance equations for pairs of candidate wells."""
import numpy as np
from scipy.optimize import minimize
# Fix two sites at +1,-1 and prescribe three points. Parameterize the pole
# charges by balanced field at center of first two wells.
def build(p):
    a,j,k,b,h,x,y,e,f,l,m=p
    b,t=np.exp(b),np.exp(h)
    T=np.array([[1.,0.],[j+k*t,t],[-1.,0.],[j-k*b,-b]])
    v=T[None,:,:]-np.array([[x+e,y+e*f],[x-e,y-e*f],[l,m]])[:,None,:]
    R=(v**2).sum(axis=2)+1e-24
    s=a+2
    scale=R[:2].mean(axis=0)
    w=np.exp(-s/2*np.log(R/scale))
    A=(v*w[:,:,None]).transpose(0,2,1)
    P=(A[0]+A[1])/2
    Q=(A[0]-A[1])/(2*e)
    U=np.vstack([P,Q[:1]])
    try: C=np.r_[1,np.linalg.solve(U[:,1:],-U[:,0])]
    except np.linalg.LinAlgError: C=np.ones(4)
    w*=C
    total=w.sum(axis=1)
    w/=total[:,None]
    force=(v*w[:,:,None]).sum(axis=1)
    Z=abs((w*(v[:,:,0]+1j*v[:,:,1])**2/R).sum(axis=1))
    H=a-s*Z
    return np.r_[force[0,1]/e,force[2],H[:2]/e**2,H[2],C[1:]*np.array([t,1,b]),(l-x)**2+(m-y)**2]
original=np.array([20.,0,0,np.log(9),np.log(7),0,1.153675267284341,.174859114896447,0,0,-.339229261305754])
if __name__=='__main__':
    rng=np.random.default_rng(6910)
    p=original
    bounds=[(.2,30),(-.99999,.99999),(-5,5),(-4,14),(-4,9),(-.95,.95),(-4,4),(.016,.85),(-2,2),(-.99,.99),(-4,4)]
    for j in range(32):
        if j: p=original+rng.normal(size=11)*(.03 if j<8 else .15)
        r=minimize(lambda p:p[0],p,method='SLSQP',bounds=bounds,constraints=[dict(type='eq',fun=lambda p:build(p)[:3]),dict(type='ineq',fun=lambda p:build(p)[3:]-[.0001,.0001,.0001,.001,.001,.001,.13])],options=dict(ftol=1e-9,maxiter=320))
        print(r.success,r.x,build(r.x),flush=True)

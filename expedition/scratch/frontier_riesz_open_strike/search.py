"""Seeded discovery only. Joint optimisations do not certify minima or exclusions."""
import numpy as np
from scipy.optimize import differential_evolution
def margin(p,a):
    x,y,b,h,z=p
    b,t=np.exp(b),y+np.exp(h)
    s=a+2
    d=s/2
    L=np.tanh(d*np.arctanh(2*x/(1+x*x+y*y)))
    W=L/x-1
    u=(y+W*(b+y))/(t+b)
    v=W-u
    R=(1-x)**2+y*y
    U=u*((x*x+(t-y)**2)/(t-z)**2/R*(1+z*z))**d/(1+L)
    V=v*((x*x+(b+y)**2)/(b+z)**2/R*(1+z*z))**d/(1+L)
    F=(U*(t-z)-V*(b+z)-z)/(1+abs(U)+abs(V))
    A=s/(1+z*z)/(1+abs(U)+abs(V))-1
    X=Y=0
    for i,j,w in [(1-x,-y,(1+L)/2),(-1-x,-y,(1-L)/2),(-x,t-y,u),(-x,-b-y,v)]:
        X+=w*i*i/(i*i+j*j)
        Y+=w*i*j/(i*i+j*j)
    X=X*s/(1+W)-1
    Y=Y*s/(1+W)
    det=X*(a-X)-Y*Y
    return -np.minimum.reduce([u,v*b,A,det/x**2,F, ((v*b*((x*x+(b+y)**2)/b**2/R)**d-u*t*((x*x+(t-y)**2)/t**2/R)**d)/(1+L))])
if __name__=='__main__':
    rng=np.random.default_rng(76121)
    for a in [20,16,14,13,12,11.5,11.4,10,5,4,2,1,.5,.1,0]:
        res=differential_evolution(margin,[(.002,.95),(.01,3),(.1,13),(-3,5),(-1,-.0001)],args=(a,),seed=rng,maxiter=350,popsize=25,vectorized=True,updating='deferred',tol=1e-8,polish=False)
        print('kite',a,-res.fun,res.x,flush=True)

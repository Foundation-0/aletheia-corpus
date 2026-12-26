"""Exploratory differential evolution for two reflected pairs of sites."""
import numpy as np
from scipy.optimize import differential_evolution
def probe(p,a,display=False):
    x,y,t,w,h=np.exp(p)
    d=1+a/2
    def pair(u,v):
        r=(u-x)**2+v*v
        R=(u+x)**2+v*v
        left=(r/R)**d
        f=(u*(1-left)/(1+left)-x)
        z=(((u-x+1j*v)**2/r)+left*(u+x-1j*v)**2/R)/(1+left)
        return f,z,d*np.log(r)-np.log1p(left)
    f,z,L=pair(1,-y)
    g,Z,M=pair(w,t)
    H=y+t
    off=(t*f+y*g)/(H*x)
    det=((a/2)**2-d*d*abs((t*z+y*Z)/H)**2)/x**2
    B=H/(1+h)
    T=H-B
    eq=M-L+np.log(y/t)-np.log(B/T)-d*np.log((w*w+T*T)/(1+B*B))
    A=2*d*(T/(1+B*B)+B*w*w/(w*w+T*T))/H-1
    C=a-A
    margins=np.minimum.reduce([det,A,C,(x*x+(B-y)**2)/(1+y*y)-.0025])
    if display: return off,eq,det,A,C,margins
    return (off**2+eq**2)*500+np.maximum(0,.00001-margins)**2
if __name__=='__main__':
    for a in [10,5,4,2,1,.5,.1,0]:
        for seed in [7139,7230]:
            res=differential_evolution(probe,[(-4,.5),(-4,4),(-4,4),(-5,0),(-5,5)],args=(a,),seed=seed,maxiter=800,popsize=32,vectorized=True,updating='deferred',tol=1e-10,polish=True)
            print(a,res.fun,res.x,probe(res.x,a,True),flush=True)

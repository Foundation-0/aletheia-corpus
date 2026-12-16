"""Discovery only. Optimise geometry, weight ratios and exponent jointly."""
import numpy as np
from scipy.optimize import minimize
from math import tanh,atanh,exp,log
def score(p,show=False):
    x,y,b,t,z,a=map(float,p)
    s=a+2
    d=s/2
    L=tanh(d*atanh(2*x/(1+x*x+y*y)))
    W=L/x-1
    u=(y+W*(b+y))/(t+b)
    v=W-u
    R=(1-x)**2+y*y
    U=u*((x*x+(t-y)**2)/(t-z)**2/R*(1+z*z))**d/(1+L)
    V=v*((x*x+(b+y)**2)/max(1e-5,b+z)**2/R*(1+z*z))**d/(1+L)
    F=(U*(t-z)-V*(b+z)-z)/(1+abs(U)+abs(V))
    A=s/(1+z*z)/(1+abs(U)+abs(V))-1
    C=a-A
    X=Y=0
    for i,j,w in [(1-x,-y,(1+L)/2),(-1-x,-y,(1-L)/2),(-x,t-y,u),(-x,-b-y,v)]:
        X+=w*i*i/(i*i+j*j)
        Y+=w*i*j/(i*i+j*j)
    X=X*s/(1+W)-1
    Y=Y*s/(1+W)
    det=X*(a-X)-Y*Y
    if show: print('q',2*u*((x*x+(t-y)**2)/R)**d/(1+L),2*v*((x*x+(b+y)**2)/R)**d/(1+L))
    return np.array([F,u,v,A,C,det/x**2,b+z,t-y])
if __name__=='__main__':
    for p in [[.174859114896447,1.153675267284341,9,7,-.339229261305754,20],[.03162,1.1579,8.4585,4.215,-.2597,14]]:
        for eps in [.01,.001,.0001,1e-5,1e-6,1e-7,1e-8]:
            res=minimize(lambda x:x[5],p,method='SLSQP',bounds=[(.002,.97),(.01,5),(.1,100),(.1,100),(-1.5,0),(.001,22)],constraints=[dict(type='eq',fun=lambda x:score(x)[0]),dict(type='ineq',fun=lambda x:score(x)[1:]-eps)],options=dict(ftol=1e-11,maxiter=600))
            p=res.x
            print(res.success,p,score(p,True))

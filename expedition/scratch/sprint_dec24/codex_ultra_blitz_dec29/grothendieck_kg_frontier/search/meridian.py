import numpy as np
from scipy.optimize import minimize
from scipy.special import roots_legendre
def params(n):
    e=1/n;B=(1+2*e)*(1+4*e)
    return e,(1+4*e)/3,B,(1+3*e)*B/6,.5+3*e,(1+5*e+2*e**2)/2
def prof(n,P,H,k,th,N=500):
    e,A,B,C,b,c=params(n)
    s,g=roots_legendre(N)
    s=(1+s)*np.pi/4
    t=np.tan(s)/np.sqrt(e)
    g=g*np.pi/4/np.sqrt(e)*np.cos(s)**(n+2)
    D=t*(1+e*t*t)
    U=t*(P+H*t*t)
    def calc(x):
        a,z=x
        V=abs(a+z*(t*t-th))-U
        F=g@np.maximum.reduce([V,V/2+D/4,D-U,np.zeros(N)])
        return a*a/4+z*z/4/k-F
    sols=[]
    for x in [[.2,.2],[.7,-.7],[1.4,0],[1.7,.3],[2.,.9],[.3,-1.2],[0.,.8]]:
        r=minimize(calc,x,method='BFGS')
        sols.append((-r.fun,*r.x))
    h=max(sols)
    delta=c-k+(b-k*th)**2/(2+k*th*th)
    return h,delta
def bound(n,P,H,k,th,verbose=False):
    e,A,B,C,b,c=params(n)
    v,delta=prof(n,P,H,k,th)
    h=v[0]
    r=C+e*delta-(1-e)*delta**2/(2*B)
    print(n,'params',P,H,k,th,'h',np.round(v,6),'delta',round(delta,6),'Z2',round(r,6))
    for X in np.arange(.01,.51,.01):
        Z=np.linspace(0,n*X,101)
        f=(2-P)*X+4*e*X**2-h+(A+P*e-H-(B+delta)*X)*Z+r*Z**2
        if verbose or min(f)>0: print(round(X,3),round(min(f),6),round(Z[f.argmin()],4),end='; ')
    print()
if __name__=='__main__':
 for n in range(4,8):
    for P,H,th in [(1.745,.138,.26),(1.68,0,.49),(1.45,0,.64),(1.6,.1,.5),(1.9,.1,.3)]:
        e=1/n
        l=1/(1+2*e); k=1/(l*((8+4*th-2*th**2)/5+(1-l)*th**2))
        bound(n,P,e+(1+4*e)*H,k,l*th)

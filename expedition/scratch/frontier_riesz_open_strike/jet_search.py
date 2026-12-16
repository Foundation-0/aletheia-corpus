"""Discovery only. Reduced horizontal jet on symmetric kites."""
import numpy as np
from scipy.optimize import differential_evolution
def jet(p,a,full=False):
    y,h,k=p
    d=1+a/2
    R=1+y*y
    W=2*d/R-1
    b=np.exp(k)
    t=y+np.exp(h)
    u=(y+W*(b+y))/(b+t)
    v=W-u
    # Substitute (x,y+c*x^2) into U/alpha. Coefficients at powers 4 and 6.
    # one summand w R times series in (A x+B x^2+C x^4).
    A2=4/R**2
    e2=d/4
    e3=-d*(d+1)/12
    e4=-e3*(d+2)/4
    e5=-e4*(d+3)/5
    e6=-e5*(d+4)/6
    linear=(2*e2/R+3*e3*A2)*2*y+2*e2*(-2*u/(t-y)+2*v/(b+y))
    c=-linear/(a*(1+W))
    f=g=0
    for w,z,l,A in [(1,-y,R,A2),(u,t-y,(t-y)**2,0),(v,-b-y,(b+y)**2,0)]:
        B=(1-2*c*z)/l
        C=c*c/l
        f+=w*l*(-C/2+e2*B**2+3*e3*A*B+e4*A**2)
        g+=w*l*(2*e2*B*C+e3*(B**3+3*A*C)+6*e4*A*B**2+5*e5*A**2*B+e6*A**3)
    if full: return u,v,c,f,g,t,b
    return -np.minimum.reduce([u,v,g-f**2*10,-abs(f)])
if __name__=='__main__':
    rng=np.random.default_rng(95007)
    for a in [.1,.5,1,2,4,5,8,10,11,12,15,20]:
        def cost(p):
            u,v,c,f,g,t,b=jet(p,a,True)
            return -np.minimum.reduce([u,v*(1+b),g,1e-4-abs(f)])
        r=differential_evolution(cost,[(.0001,np.sqrt(1+a)),(-4,6),(-6,6)],seed=rng,popsize=50,maxiter=600,vectorized=True,updating='deferred',tol=1e-8,polish=False)
        print(a,r.x,jet(r.x,a,True),flush=True)

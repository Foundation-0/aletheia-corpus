"""Discovery by unstructured seeds and arbitrary-precision polishing. No proof role."""
import mpmath as mp
import numpy as np
from scipy.optimize import root
mp.mp.dps=65
for a,t,b,A,B in [(20,7,9,10**14,10**19),(30,5,5,10**13,10**20),(50,3,3,mp.mpf(1)/10,10**22)]:
    data=[(1,0,1),(-1,0,1),(0,t,A),(0,-b,B)]
    def f(x,y):
        v=[(i-x,j-y,q/((i-x)**2+(j-y)**2)**(1+a//2)) for i,j,q in data]
        return [sum(o[k]*o[2] for o in v)/sum(o[2] for o in v) for k in (0,1)]
    def fun(p):
        r=P-p
        logw=Q-(1+a/2)*np.log(np.maximum(1.e-60,(r*r).sum(axis=1)))
        w=np.exp(logw-max(logw))
        return w@r/w.sum()
    P=np.array([h[:2] for h in data],float)
    Q=np.log(np.array([h[2] for h in data],float))
    roots=[]
    rng=np.random.default_rng(117)
    for p in np.vstack((rng.uniform([0,-float(b)],[1,float(t)],size=(800,2)),np.stack((np.zeros(40),np.linspace(-.5,1.6,40)),axis=1))):
        z=abs_x,y=root(fun,p).x
        z[0]=abs(abs_x)
        if min(np.linalg.norm(z-P,axis=1))>1e-5 and max(abs(np.array(fun(z))))<1e-8 and all(np.linalg.norm(z-r)>1e-5 for r in roots):
            roots.append(z)
    for p in sorted(roots,key=lambda r:r[1]):
        z=mp.findroot(f,p.tolist())
        precision=30 if a>20 and z[0]>.7 else 15
        print(a,precision,*[int(mp.nint(u*10**precision)) for u in z], 'eig', *[float(v) for v in mp.eigsy(mp.jacobian(f,z),eigvals_only=True)])

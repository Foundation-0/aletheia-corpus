import numpy as np, json
from scipy.linalg import null_space
from scipy.optimize import brentq
from itertools import combinations
from pathlib import Path
out=Path(__file__).resolve().parent
def scan(X,q,d,P):
    n=X.shape[1]
    def field(P):
        v=X-P[:,None,:]
        R=(v*v).sum(2).clip(1e-24)
        w=q/R**d
        w/=w.sum(1)[:,None]
        f=(w[:,:,None]*v).sum(1)
        H=2*d*((w/R)[:,:,None]*v).transpose(0,2,1)@v-np.eye(n)
        return f,H,w
    for _ in range(48):
        f,H,w=field(P)
        step=np.linalg.solve(H+1e-14*np.eye(n),f[...,None])[...,0]
        P=P-step/np.maximum(1,np.linalg.norm(step,axis=1)[:,None]*2)
    f,H,w=field(P)
    good=(np.linalg.norm(f,axis=1)<1e-10)&(w.min(1)>1e-14)&(abs(np.linalg.eigvalsh(H)).min(1)>1e-6)
    ids=np.where(good)[0]
    ids=ids[np.unique(P[ids].round(7),axis=0,return_index=True)[1]]
    return P[ids],np.linalg.eigvalsh(H[ids])
def flat():
    rng=np.random.default_rng(345)
    cases=[]
    for i in range(121):
        u=np.exp(rng.uniform(-(.04 if i<41 else 1.1),(.04 if i<41 else 1.1),4)) if i else np.ones(4)
        u/=np.linalg.norm(u)
        X=null_space(u[None,:])* (u/(1-u*u))[:,None]
        q=u**3/np.sqrt(1-u*u)
        P,e=scan(X,q,1.5,np.vstack([rng.dirichlet(np.ones(4),300)@X,rng.normal(size=(150,3))*.02]))
        cases.append(dict(u=u.tolist(),X=X.tolist(),q=q.tolist(),roots=P.tolist()))
    print('flat',np.unique([len(c['roots']) for c in cases],return_counts=True))
    return cases
import mpmath as mp
mp.mp.dps=80
def boxes(c):
    u=list(map(mp.mpf,map(str,c['u'])))
    a=[x*x/mp.fdot(u,u) for x in u]
    t=[x/(1-x) for x in a]
    b=[x**3/(1-x) for x in a]
    def eq(*l):
        L=list(l)+[1-sum(l)]
        m=[(1+x)*x*y-x*mp.fdot(t,L) for x,y in zip(t,L)]
        z=[y**2*(x-2*v+mp.fdot(m,L))**3/h for x,y,v,h in zip(t,L,m,b)]
        return mp.matrix([w-z[-1] for w in z[:3]])
    roots=[]
    for p in c['roots']:
        l=np.linalg.solve(np.vstack([np.array(c['X']).T,np.ones(4)]),p+[1])
        try:
            r=mp.findroot(eq,tuple(l[:3]),tol=mp.mpf('1e-64'),maxsteps=100)
        except ValueError: continue
        if max(abs(r[j]-(1-a[j])/3) for j in range(3))<mp.mpf('1e-12') or any(mp.norm(r-v)<1e-15 for v in roots):continue
        roots.append(r)
    def fmt(x):return mp.nstr(x,55)
    return dict(u=list(map(str,c['u'])),boxes=[dict(center=list(map(fmt,r)),inverse=list(map(fmt,mp.inverse(mp.mp.jacobian(eq,r))))) for r in roots])
def runflat():
    data=[boxes(c) for c in flat()]
    print('refined',np.unique([len(c['boxes']) for c in data],return_counts=True))
    (out/'flat_boxes.json').write_text(json.dumps(data,sort_keys=True))
if __name__=='__main__':runflat()

def triangles():
    result={}
    for name,h in [('equilateral',np.sqrt(3)),('isosceles',2.5),('right',1.),('obtuse',.55)]:
        X=np.array([[-1,0],[1,0],[0,h]])
        M=np.linalg.inv(np.vstack([X.T,np.ones(3)]))
        L=np.linalg.norm(X-np.roll(X,1,axis=0),axis=1)[[2,0,1]]
        L/=L.sum()
        for d in [1.5,2,3,5]:
            def point(theta):
                b=M@np.array([np.cos(theta),np.sin(theta),0])
                b/=max(-b/L)
                def level(t):
                    l=L+t*b
                    v=X-l@X
                    R=(v*v).sum(1)
                    return 4*d*d*(2*h)**2*np.prod(l)*(l@R)-(2*d-1)*np.prod(R)
                t=brentq(level,0,1-1e-10,xtol=1e-14)
                l=L+t*b
                p=l@X
                v=X-p
                R=(v*v).sum(1)
                S=(v.T*(l/R))@v
                n=np.linalg.eigh(S)[1][:,0]
                a=v@n
                cubic=l@(3*a/R-2*(d+1)*a**3/R**2)
                q=l*R**d
                return np.r_[l,p,q/q.sum()],n,cubic
            angles=.00123+np.linspace(0,2*np.pi,721)
            curve=[point(t) for t in angles]
            cusps=[]
            for i,(_,n,c) in enumerate(curve[:-1]):
                def test(t):
                    _,m,a=point(t)
                    return a*np.sign(m@n)
                if c*test(angles[i+1])<0:
                    cusps.append(point(brentq(test,*angles[i:i+2]))[0].tolist())
            result[f'{name}-{d-1}']=dict(cusps=cusps,curve=[r.tolist() for r,_,_ in curve[:-1:5]])
            print(name,d-1,len(cusps))
    (out/'triangle_maps.json').write_text(json.dumps(result))
def plane():
    rng=np.random.default_rng(22234)
    S=np.array([[-1.,0],[1,0],[0,-1],[0,1]])
    shapes=dict(square=S,kite=S*[1,1]+[[0,0],[0,0],[0,0],[0,.6]],
        dart=S+[[0,0],[0,0],[0,0],[0,-1.4]],rhombus=S*[1,2],
        thin=S*[1,.03],perturbed=S+[[0,0],[0,0],[0,0],[.04,.02]],
        trapezoid=np.array([[-1.,0],[1,0],[-.7,1.4],[.7,1.4]]))
    rows=[]
    for name,X in shapes.items():
        for alpha in [.5,1,2,4,*rng.uniform(.005,4,8)]:
            d=1+alpha
            y=5/12
            h=2 if name=='rhombus' else 1
            w=2*y/(1+y*y)**d/((h-y)**(1-2*d)-(h+y)**(1-2*d))
            for q in [np.ones(4),np.array([1,1,w,w]),*[np.exp(rng.uniform(-2,2,4)) for _ in range(5)]]:
                P,e=scan(X,q,d,rng.dirichlet(np.ones(4),100)@X)
                rows.append([name,alpha,q.tolist(),P[e[:,0]>0].tolist()])
    print('planar',np.unique([len(r[-1]) for r in rows],return_counts=True))
    (out/'planar.json').write_text(json.dumps(rows))
    from scipy.optimize import minimize_scalar
    # Square, horizontal slice, endpoints parameterized by total horizontal mass
    slices=[]
    for q in (np.ones(4),np.array([1,4,1,4]),np.array([1,1,.3,.3])):
        for x in np.linspace(-.9,.9,181):
            def F(t):
                l=np.array([t-x,t+x,1-t,1-t])/2
                return 3*np.log(q**(2/3)@np.cbrt(l))-np.log(1-x*x)
            a=F(abs(x)); b=F(1.)
            slices.append([q.tolist(),x,min(a,b),-minimize_scalar(lambda t:-F(t),bounds=(abs(x),1),method='bounded').fun])
    (out/'fibers.json').write_text(json.dumps(slices))
if __name__=='__main__':
    triangles()
    plane()

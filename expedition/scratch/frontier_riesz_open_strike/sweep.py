"""Sampled, independent of the exact certificate. Fixed primary and replay seeds."""
import json
from pathlib import Path
import numpy as np
from scipy.optimize import minimize, root
from scipy.special import logsumexp

def search(rng,sites,a,q):
    P=np.array(sites,dtype=float)
    v=P-np.roll(P,1,axis=0)
    dP=np.roll(v,-1,axis=0)
    if min(v[:,0]*dP[:,1]-v[:,1]*dP[:,0])<=0:
        raise ValueError('nonconvex sample')
    def data(p):
        u=P-p
        R=np.maximum(np.sum(u*u,axis=1),1e-60)
        h=np.log(q)-a/2*np.log(R)
        return u,R,h
    def obj(p):
        u,R,h=data(p)
        L=logsumexp(h)
        return L/a,np.exp(h-L)@(u/R[:,None])
    def field(p,ev=False):
        u,R,h=data(p)
        z=h-np.log(R)
        w=np.exp(z-max(z))
        w/=sum(w)
        if ev:return np.linalg.eigvalsh((a+2)*u.T@np.diag(w/R)@u-np.eye(2))
        return w@u
    center=np.mean(P,axis=0)
    pts=np.vstack((center,(4*center-P)/3,rng.dirichlet(np.ones(4),size=6)@P))
    bounds=list(zip(P.min(axis=0),P.max(axis=0)))
    seen=[]
    for start in pts:
        res=minimize(obj,start,jac=True,method='L-BFGS-B',bounds=bounds,options={'maxiter':65})
        for init in (start,res.x):
            p=root(field,init).x
            if min(field(p,True))>1e-6 and max(abs(field(p)))<1e-9 and all(np.linalg.norm(p-x)>1e-5 for x in seen):
                seen.append(p)
    return [list(map(float,p)) for p in seen]

def quad(seed):
    rng=np.random.default_rng(seed)
    rec=[]
    for a in [.01,.5,1,2,4,10,50]:
        for i in range(6):
            U=lambda: rng.uniform(.3,2)
            b=10**rng.uniform(-9,-2)
            C=np.sort(rng.random(4)*2*np.pi)
            for k,P in {
              'kite':[(1,0),(0,U()),(-1,0),(0,-U())],
              'near_dart':[(1,0),(0,U()),(-1,0),(rng.uniform(-.9,.9),-b)],
              'thin':[(1,0),(.2,b),(-1,0),(-.1,-b*U())],
              'trapezoid':[(1,0),(U(),1),(-U(),1),(-1,0)],
              'cyclic':np.stack((np.cos(C),np.sin(C)),axis=1).tolist(),
              'square':[(1,0),(0,1),(-1,0),(0,-1)]}.items():
                q=[np.ones(4),np.array([1,.999/(a+1),1,.999/(a+1)]),
                   np.array([1e-4,1,1e4,.5]),10**rng.uniform(-4,4,4),
                   10**rng.uniform(-2,2,4),10**rng.uniform(-.3,.3,4)][i]
                rec.append([k,a,i,len(search(rng,P,a,q))])
    for a,t,b,h,j in [(20,7,9,14,19),(30,5,5,13,20)]:
        P=[(1,0),(0,t),(-1,0),(0,-b)]
        rec.append(['targeted',a,0,len(search(rng,P,a,[1,10.**h,1,10.**j]))])
    return rec

def tri(P,a):
    P=np.asarray(P,dtype=float)
    sides=np.linalg.norm(np.roll(P,-1,axis=0)-np.roll(P,1,axis=0),axis=1)
    I=sides/sum(sides)
    d=1+a/2
    # Subdivide boundary in barycentrics, then bisect along each segment from I.
    N=1536
    tau=np.arange(N)/N
    L=np.stack((tau,1-tau,np.zeros(N)),axis=1)
    L=np.vstack([np.roll(L,-i,axis=1) for i in range(3)])
    def ev(t):
        W=I+(L-I)*t[:,None]
        u=P[None,:,:]-(W@P)[:,None,:]
        z=u[:,:,0]+1j*u[:,:,1]
        Z=(W*z/z.conj()).sum(axis=1)
        return W,z,Z
    lo=np.zeros(len(L))
    hi=lo+1
    for _ in range(51):
        mid=(lo+hi)/2
        m=abs(ev(mid)[2])<1-1/d
        lo=np.where(m,mid,lo)
        hi=np.where(m,hi,mid)
    W,z,Z=ev(lo)
    null=1j*np.exp(.5j*np.unwrap(np.angle(Z)))
    R=abs(z)**2
    s=(z*null.conj()[:,None]).real
    cubic=np.sum(W*((2*d+2)*s**3/R**2-3*s/R),axis=1)
    q=W*R**d
    if not np.all(q>0): raise ValueError('positive weights lost')
    changes=np.flatnonzero(np.diff(np.signbit(np.r_[cubic,-cubic[0]])))
    return [a,len(changes),float(max(abs(abs(Z)-(1-1/d)))),(W[changes]@P).tolist()]

def run():
    samples={k:[tri(P,a) for a in [.01,.05,.5,1,2,4,10,25,50]] for k,P in {
        'equilateral':[[-1,0],[1,0],[0,np.sqrt(3)]],
        'right':[[0,0],[1,0],[0,2]],
        'acute':[[-1,0],[1,0],[.31,1.61]],
        'tall':[[-1,0],[1,0],[0,80]],
        'flat':[[-1,0],[1,0],[0,.01]],
        'obtuse':[[-1,0],[1,0],[.29,.27]],
        'exterior_foot':[[-1,0],[1,0],[1.7,.41]],
        'needle':[[-1,0],[1,0],[-.994,.005]]}.items()}
    print('triangle counts',[(k,[u[1] for u in v]) for k,v in samples.items()],flush=True)
    results={'triangle':samples}
    for seed in (21171,40557):
        data=quad(seed)
        results[str(seed)]=data
        print(seed,np.bincount([i[-1] for i in data[:-2]]),data[-2:],flush=True)
    Path(__file__).with_name('sampled.json').write_text(json.dumps(results,sort_keys=True,indent=1)+'\n')
if __name__=='__main__':
    run()

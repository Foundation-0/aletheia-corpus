import numpy as np, sys
from scipy.linalg import solve_continuous_are, expm
from scipy.optimize import minimize
from explore1 import plant, vproj, crit
B=np.array([0,0,1.]); e1=np.array([1.,0,0])
def setup(g=8,tw=.15,tc=1.,dg=.05,dt=.10,um=2.,dm=.01,q=(1e4,1e2,1e2)):
    A,_=plant(g,tw,tc); Q=np.diag(q)*(1.0)   # u in m/s
    S=solve_continuous_are(A,B[:,None],Q,np.eye(1)); K=B@S
    box=[(g*(1+i*dg),tw*(1+j*dt)) for i in(-1,1) for j in(-1,1)]
    return dict(g=g,tw=tw,tc=tc,um=um,dm=dm,K=K,S=S,box=box,A=A)
def barrier_path(s,z0,T):
    # upper comparison trajectory under u=-um (x-w<=0, z+w sign switch)
    g=[b[0] for b in s['box']];t_=[b[1] for b in s['box']]
    h=2e-4;x=np.array([z0,0,0.]);wl=0.;out=[];t=0
    while t<T:
        out.append((t,x.copy(),wl))
        def f(x,wl):
            z,w,c=x
            return np.array([(max(g) if z+w>0 else min(g))*(z+w)+s['dm'],(c-w)/max(t_),-c/s['tc']-s['um']]),(c-wl)/min(t_)
        a,b=f(x,wl);a2,b2=f(x+h/2*a,wl+h/2*b);x=x+h*a2;wl+=h*b2;t+=h
    return out
def optP(s,p,al=0.5,bfrac=.5,x0=None,mar=1e-3):
    K=s['K'];um=s['um'];dm=s['dm'];Acl=[]
    iu=np.tril_indices(3)
    sc=np.array([.1,.3,.5])  # scaling
    def unpack(v):
        L=np.zeros((3,3));L[iu]=v[:6];P=L@L.T;P=P/np.outer(sc,sc);H=v[6:9]/sc*um
        return P,H
    def cons(v):
        P,H=unpack(v);c=[]
        D=np.diag(sc)
        for g,t in s['box']:
            A,_=plant(g,t,s['tc'])
            for G in (K,H):
                M=A-np.outer(B,G);X=M.T@P+P@M+al*P
                X=X+np.outer(P[:,0],P[:,0])*dm*dm/(bfrac*al)
                c.append(-np.linalg.eigvalsh(D@X@D)[-1]-mar)
        c.append(1-H@np.linalg.solve(P,H)/um**2)
        return np.array(c)
    obj=lambda v:np.log(max(np.max([q@unpack(v)[0]@q for q in p]),1e-12))
    best=None
    r=minimize(obj,x0,constraints={'type':'ineq','fun':cons},method='SLSQP',options=dict(maxiter=400,ftol=1e-7))
    return unpack(r.x),r,cons(r.x).min()
def start(s,al=.5):
    # start from ARE of nominal, scaled
    sc=np.array([.1,.3,.5]);S=s['S'];K=s['K'];H=.7*K
    lev=s['um']**2/(H@np.linalg.solve(S,H));P=S/lev*1.05
    L=np.linalg.cholesky(P*np.outer(sc,sc));return np.concatenate([L[np.tril_indices(3)],H*sc/s['um']])
if __name__=="__main__":
    for kw in [dict(),dict(dg=.1,dt=.2),dict(tc=.5)]:
        s=setup(**kw);print(kw,"K",s['K'].round(2),[ (round(vproj(g,t,s['tc'])[2]*s['um']/g-s['dm']/g,4)) for g,t in s['box']], "nom",vproj(s['g'],s['tw'],s['tc'])[2]*s['um']/s['g'])
        print(' crits',[round(crit(plant(g,t,s['tc'])[0],B,s['K'],s['um'],.12),4) for g,t in s['box']+[(s['g'],s['tw'])]])
        for frac in (.85,.9,.95):
            lim=min(vproj(g,t,s['tc'])[2]*s['um']/g-s['dm']/g for g,t in s['box'])
            path=barrier_path(s,frac*lim,.6)
            vv=vproj(s['box'][3][0],s['box'][3][1],s['tc'])
            # choose time where v small
            for vt in (.4,.2,0,-.2):
                k=next((i for i,(t,x,wl) in enumerate(path) if vv@x<vt*lim),None)
                if k is None: print('none');continue
                t,x,wl=path[k]
                try:
                    (P,H),r,c=optP(s,[x],x0=start(s))
                    print(frac,vt,'t',round(t,3),'x',x.round(3),'V',round(np.exp(r.fun),3),'feas',round(c,6),r.status,'zaxis',round(P[0,0]**-.5,4),'zext',round(np.linalg.inv(P)[0,0]**.5,3),'peak',round(max(y[1][0] for y in path[:k+1]),3))
                except Exception as e:print('err',e)

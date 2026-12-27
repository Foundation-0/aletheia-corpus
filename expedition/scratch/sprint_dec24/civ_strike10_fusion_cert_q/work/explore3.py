import numpy as np
from scipy.linalg import solve_continuous_are
from scipy.optimize import minimize
from explore1 import plant, vproj, crit
from explore2 import setup, barrier_path, B
sc=np.array([.1,.3,.5]);iu=np.tril_indices(3);D=np.diag(sc)
def unpack(v,um):
    L=np.zeros((3,3));L[iu]=v[:6];P=L@L.T/np.outer(sc,sc);return P,v[6:9]/sc*um
def opt2(s,p,al,bf,x0,mar=1e-3):
    um=s['um'];dm=s['dm']
    def cons(v):
        P,H=unpack(v,um);c=[]
        for g,t in s['box']:
            A,_=plant(g,t,s['tc']);M=A-np.outer(B,H);X=M.T@P+P@M+al*P+np.outer(P[:,0],P[:,0])*dm*dm/(bf*al)
            c.append(-np.linalg.eigvalsh(D@X@D)[-1]-mar)
        c.append(1-H@np.linalg.solve(P,H)/um**2);return np.array(c)
    r=minimize(lambda v:np.log(max(p@unpack(v,um)[0]@p,1e-12)),x0,constraints={'type':'ineq','fun':cons},method='SLSQP',options=dict(maxiter=500,ftol=1e-8))
    return unpack(r.x,um),r,cons(r.x).min()
def start2(s,q=1e-2):
    A,_=plant(s['box'][3][0],s['box'][3][1],s['tc']);S=solve_continuous_are(A+1.0*np.eye(3),B[:,None],np.eye(3)*q,np.eye(1))
    H=.8*(B@S);lev=s['um']**2/(H@np.linalg.solve(S,H));P=S/lev*1.05
    L=np.linalg.cholesky(P*np.outer(sc,sc));return np.concatenate([L[iu],H*sc/s['um']])
if __name__=="__main__":
    for kw in [dict(),dict(dg=.1,dt=.2),dict(tc=.5),dict(tc=.5,dg=.1,dt=.2)]:
        s=setup(**kw);lim=min(vproj(g,t,s['tc'])[2]*s['um']/g-s['dm']/g for g,t in s['box']);print(kw,'lim',lim)
        vv=vproj(s['box'][3][0],s['box'][3][1],s['tc'])
        for al in (.3,1.):
          for frac in (.8,.85,.9,.95):
            path=barrier_path(s,frac*lim,.6);res=[]
            for vt in (.6,.4,.2,0):
                k=next((i for i,(t,x,wl) in enumerate(path) if vv@x<vt*lim),None)
                t,x,wl=path[k]
                try:
                    (P,H),r,c=opt2(s,x,al,.3,start2(s));res.append((vt,round(t,3),round(np.exp(r.fun),3),round(c,5),round(x[0],3),round(P[0,0]**-.5,4)))
                except Exception as e:res.append(str(e)[:30])
            print(al,frac,res)

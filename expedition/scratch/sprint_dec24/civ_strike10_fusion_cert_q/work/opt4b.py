import numpy as np, sys, json
from scipy.linalg import solve_continuous_are, eigh
from scipy.optimize import minimize
from explore1 import plant, vproj
B=np.array([0,0,1.]);sc=np.array([.1,.3,.5]);iu=np.tril_indices(3);D=np.diag(sc)
MAR=.04;UM=1.5;DM=.0075;TC=1.;box=[(g,t) for g in(7.2,8.8) for t in(.12,.18)];ZW=.3
A0,_=plant(8,.15,TC);S=solve_continuous_are(A0,B[:,None],np.diag([1e4,1e2,1e2]),np.eye(1));K=B@S
def unpack(v):
    L=np.zeros((3,3));L[iu]=v[:6];return L@L.T/np.outer(sc,sc),v[6:9]/sc*UM
def lm(P,G,g,t,al,be):
    A,_=plant(g,t,TC);M=A-np.outer(B,G);X=M.T@P+P@M+al*P+np.outer(P[:,0],P[:,0])*DM**2/be
    return np.linalg.eigvalsh(D@X@D)[-1]
def solve(obj,gains,al,be,x0,zext,extra=None,mar=MAR):
    def cons(v):
        P,H=unpack(v);Pi=np.linalg.inv(P);c=[]
        for g,t in box:
            for G in gains+[H]: c.append(-lm(P,G,g,t,al,be)-mar)
        c.append(.999-H@Pi@H/UM**2); c.append((zext**2-Pi[0,0])/zext**2)
        if extra: c+=extra(P)
        return np.array(c)
    r=minimize(lambda v:obj(*unpack(v)),x0,constraints={'type':'ineq','fun':cons},method='SLSQP',options=dict(maxiter=300,ftol=1e-7))
    return unpack(r.x),r.fun,cons(r.x).min(),r.x
def st(SS,f):
    H=f*(B@SS);P=SS/(UM**2/(H@np.linalg.solve(SS,H)))*1.05
    L=np.linalg.cholesky(P*np.outer(sc,sc));return np.concatenate([L[iu],H*sc/UM])
def path(z0,T=.45,h=5e-4):
    x=np.array([z0,0,0,0.]);M=np.array([[8.8,8.8,0,0],[0,-1/.18,0,1/.18],[0,0,-1/.12,1/.12],[0,0,0,-1/TC]]);b=np.array([DM,0,0,-UM])
    out=[(0,x)];t=0
    while t<T:
        k=M@x+b;k2=M@(x+h/2*k)+b;x=x+h*k2;t+=h;out.append((t,x))
    return out
if __name__=="__main__":
    lim=min(vproj(g,t,TC)[2]*UM/g-DM/g for g,t in box);vv=vproj(8.8,.18,TC)
    mode=sys.argv[1]
    if mode=='E1':
        for al in (.5,):
            for be in (.2,):
                (P,H),f,c,x=solve(lambda P,H:np.log(P[0,0]),[K],al,be,st(S,.7),ZW)
                print('E1',al,be,'zaxis',round(P[0,0]**-.5,5),'feas',c,'zext',np.linalg.inv(P)[0,0]**.5,'H',H.round(4).tolist());print(json.dumps(P.tolist()))
    else:
        fr=float(sys.argv[2]);al=float(sys.argv[3])
        pa=path(fr*lim)
        A,_=plant(8.8,.18,TC);S2=solve_continuous_are(A+np.eye(3),B[:,None],np.eye(3)*1e-2,np.eye(1))
        for vt in (.6,.4,.2):
            k=next(i for i,(t,x) in enumerate(pa) if vv@x[[0,1,3]]<vt*lim);t,x=pa[k];q=x[[0,1,3]]
            for be in (.01,.03):
                try:
                    (P,H),f,c,_=solve(lambda P,H:np.log(q@P@q),[],al,be,st(S2,.8),ZW*.98)
                    print('E2',fr,al,'vt',vt,'be',be,'t',round(t,3),'peak',round(x[0],3),'V',round(np.exp(f),3),'feas',round(c,5),'zax',round(P[0,0]**-.5,4),'zext',round(np.linalg.inv(P)[0,0]**.5,3),'z0',round(fr*lim,5))
                except Exception as e: print(e)

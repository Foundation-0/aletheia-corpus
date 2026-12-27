import ctypes, numpy as np, os
L=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'k.so')); D=ctypes.POINTER(ctypes.c_double)
def _p(a): return a.ctypes.data_as(D)
def bsj(P,X,T,f,Pb=None,Db=None):
    c=np.ascontiguousarray; P,X,T=c(P),c(X),c(T); n,q=len(P),len(X); m=0 if Pb is None else Pb.shape[1]
    assert q<=256
    B=np.empty((n,3)); G=np.empty((n,3,3)); M=np.empty((n,3,3,max(m,1)))
    if m: Pb,Db=c(Pb),c(Db)
    else: Pb=Db=B
    L.bsj(n,q,m,_p(P),_p(X),_p(T),ctypes.c_double(f),_p(Pb),_p(Db),_p(B),_p(G),_p(M)); return B,G,M
def field(s,P,geos,Js,jac=True):
    """drop-in for Problem.field"""
    n=len(P); B=np.zeros((n,3)); G=np.zeros((n,3,3)); JB=[]
    for c,g,J,gr in zip(s.coils,geos,Js,s.grp):
        if c.kind=='tf':
            R2=P[:,0]**2+P[:,1]**2; e=np.stack([-P[:,1],P[:,0],0*R2],1); b=e/R2[:,None]; B+=J*b
            if jac: G+=J*(np.array([[0,-1.,0],[1,0,0],[0,0,0]])/R2[:,None,None]-2*b[:,:,None]*(P*[1,1,0])[:,None,:]/R2[:,None,None]); JB.append(b[:,:,None])
            continue
        if c.kind=='mono':
            Q=g[0]; jb=np.zeros((n,3,1+c.nd))
            for S,sg in gr:
                r=P[:,None]-(c.p@S.T)[None]; i2=1/np.einsum('pqi,pqi->pq',r,r); i3=sg*i2**1.5
                jb[:,:,1:]+=np.swapaxes(r*i3[...,None],1,2)
                if jac: G+=np.einsum('pq,q->p',i3,Q)[:,None,None]*np.eye(3)-3*np.einsum('pqi,pqj,pq->pij',r,r,i3*i2*Q)
            B+=jb[:,:,1:]@Q
            if jac: JB.append(jb)
            continue
        f=np.pi/c.nq; Ss=np.array([S for S,_ in gr]); sg=np.array([a for _,a in gr]); ng=len(gr)
        PP=np.einsum('pi,gia->gpa',P,Ss).reshape(-1,3)
        four=c.kind=='mod'
        if jac:
            if four: b,Gb,M=bsj(PP,g[0],g[1],f,c.P,c.D); M=M.reshape(ng,n,3,-1)
            else:       # exact low-order Fourier representation of ring (order 1) / planar (order M+1) positions
                if not hasattr(c,'_pr'):
                    from ss import Fourier
                    c._F=Fourier(1 if c.kind=='ring' else c.M+1,c.nq); c._pr=np.linalg.pinv(c._F.P)
                b,Gb,M=bsj(PP,g[0],g[1],f,c._F.P,c._F.D); dc=np.einsum('bq,qjd->jbd',c._pr,g[3]).reshape(-1,c.nd)
                M=(M.reshape(-1,dc.shape[0])@dc).reshape(ng,n,3,-1)
        else: b,Gb,M=bsj(PP,g[0],g[1],f)
        Bb=np.einsum('g,gia,gpa->pi',sg,Ss,b.reshape(ng,n,3)); B+=J*Bb
        if jac:
            G+=J*np.einsum('g,gia,gpab,gjb->pij',sg,Ss,Gb.reshape(ng,n,3,3),Ss,optimize=True)
            jb=np.empty((n,3,1+c.nd)); jb[:,:,0]=Bb
            jb[:,:,1:]=J*np.einsum('gia,gpad->pid',sg[:,None,None]*Ss,M,optimize=True); JB.append(jb)
    return (B,G,JB) if jac else B

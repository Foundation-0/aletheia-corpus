import numpy as np, math, scipy.linalg as sl
S3=math.sqrt(3)
def cell_lineweights(m,wt,present=lambda i,j:True):
    """fine triangular lattice constant 1, period m; wt(family,index)"""
    nodes={};st=[]
    for j in range(m):
        for i in range(m):
            if present(i,j): nodes[(i,j)]=len(nodes)
    for (i,j),n in nodes.items():
        for f,d in enumerate(((1,0),(0,1),(-1,1))):
            q=(i+d[0],j+d[1]); w=wt(f,(j,i,i+j)[f])
            a,b=q[0]%m,q[1]%m
            if w>0 and (a,b) in nodes: st.append((n,nodes[(a,b)],(q[0]-a)//m,(q[1]-b)//m,d,w))
    P=np.array([(i+.5*j,j*S3/2) for (i,j) in nodes]); A=np.array([[m,0],[m*.5,m*S3/2]])
    S=[]
    for a,b,c1,c2,d,w in st: S.append((a,b,(c1,c2),w))
    return P,A,S
def scale(P,A,S,rho):
    area=abs(np.linalg.det(A)); L=sum(w*np.hypot(*(P[b]+c[0]*A[0]+c[1]*A[1]-P[a])) for a,b,c,w in S); f=rho*area/L
    return [(a,b,c,w*f) for a,b,c,w in S]
class Bl:
    def __init__(s,P,A,S,ne=2):
        s.A=A; s.area=abs(np.linalg.det(A)); X=[tuple(p) for p in P]; el=[]
        for a,b,c,t in S:
            pa=np.array(P[a]);pb=P[b]+c[0]*A[0]+c[1]*A[1]; prev=(a,(0,0))
            for k in range(1,ne+1):
                if k<ne: X.append(tuple(pa+(pb-pa)*k/ne)); cur=(len(X)-1,(0,0))
                else: cur=(b,c)
                el.append((prev[0],cur[0],np.array(cur[1])-np.array(prev[1]),t,(pb-pa)/ne)); prev=cur
        s.X=np.array(X);s.el=el;s.n=len(X); s.t=np.array([e[3] for e in el]); d=np.array([e[4] for e in el]); s.L=np.hypot(d[:,0],d[:,1]); s.c=d[:,0]/s.L; s.s=d[:,1]/s.L
        s.a=np.array([e[0] for e in el]); s.b=np.array([e[1] for e in el]); s.R=np.array([e[2] for e in el]); s.strut_of=np.repeat(np.arange(len(S)),ne)
        m=len(el); T=np.zeros((m,6,6)); c,sn=s.c,s.s
        for o in (0,3): T[:,o,o]=c;T[:,o,o+1]=sn;T[:,o+1,o]=-sn;T[:,o+1,o+1]=c;T[:,o+2,o+2]=1
        s.T=T; L=s.L; EA=s.t; EI=s.t**3/12; k=np.zeros((m,6,6))
        k[:,0,0]=k[:,3,3]=EA/L;k[:,0,3]=k[:,3,0]=-EA/L
        for i,j,v in ((1,1,12/L**3),(1,2,6/L**2),(1,4,-12/L**3),(1,5,6/L**2),(2,2,4/L),(2,4,-6/L**2),(2,5,2/L),(4,4,12/L**3),(4,5,-6/L**2),(5,5,4/L)):
            k[:,i,j]=EI*v;k[:,j,i]=EI*v
        s.ke=np.einsum('eji,ejk,ekl->eil',T,k,T)
        g=np.zeros((m,6,6)); g[:,0,0]=g[:,3,3]=0
        for i,j,v in ((1,1,6/5/L),(1,2,.1+0*L),(1,4,-6/5/L),(1,5,.1+0*L),(2,2,2*L/15),(2,4,-.1+0*L),(2,5,-L/30),(4,4,6/5/L),(4,5,-.1+0*L),(5,5,2*L/15)):
            g[:,i,j]=v;g[:,j,i]=v
        s.kg=np.einsum('eji,ejk,ekl->eil',T,g,T)
        s.I=np.concatenate([3*s.a[:,None]+np.arange(3),3*s.b[:,None]+np.arange(3)],1)
    def asm(s,k,q):
        ph=np.exp(1j*(s.R@s.A@q)) if q is not None else np.ones(len(s.t)); K=np.zeros((3*s.n,3*s.n),complex if q is not None else float)
        D=np.ones((len(s.t),6),ph.dtype); D[:,3:]=ph[:,None]; kk=np.conj(D)[:,:,None]*k*D[:,None,:]
        np.add.at(K,(s.I[:,:,None],s.I[:,None,:]),kk); return K
    def homog(s):
        """C (Voigt, engineering shear) and unit-strain member axial forces"""
        K=s.asm(s.ke,None); F=[];U=[]; 
        for E in (np.array([[1,0],[0,0.]]),np.array([[0,0],[0,1.]]),np.array([[0,.5],[.5,0]])):
            du=np.zeros((len(s.t),6)); r=np.stack([s.c*s.L,s.s*s.L],1)@E; du[:,3:5]=r; f=np.einsum('eij,ej->ei',s.ke,du); F.append((du,f))
        ub=[]
        for du,f in F:
            b=np.zeros(3*s.n); np.add.at(b,s.I,f); u=np.zeros(3*s.n); u[2:]=np.linalg.lstsq(K[2:,2:],-b[2:],rcond=None)[0]; ub.append(du+u[s.I])
        C=np.array([[np.einsum('ei,eij,ej',x,s.ke,y) for y in ub] for x in ub])/s.area
        N=np.array([s.t/s.L*((x[:,3]-x[:,0])*s.c+(x[:,4]-x[:,1])*s.s) for x in ub]); return C,N
    def buckle(s,sig,nk=8):
        """critical multiplier for macro stress sig (Voigt, compressive given as negative entries)"""
        C,N=s.homog(); e=np.linalg.solve(C,np.array(sig,float)); n=e@N; B=2*np.pi*np.linalg.inv(s.A).T; best=np.inf;kb=None
        kg=s.kg*n[:,None,None]
        for i in range(0,nk+1):
            for j in range(-nk+1,nk+1):
                x,y=i/(2*nk),j/(2*nk)
                if i==0 and j<=0:
                    if j<0: continue
                    x,y=0.004,0.0023
                q=x*B[0]+y*B[1]; Ke=s.asm(s.ke,q);Kg=s.asm(kg,q)
                try: mu=sl.eigh(-Kg,Ke,eigvals_only=True,subset_by_index=[3*s.n-1,3*s.n-1])[0]
                except Exception: continue
                if mu>0 and 1/mu<best: best=1/mu;kb=(x,y)
        return best,kb
def hs(rho): return rho/(3-2*rho)
def props(C):
    S=np.linalg.inv(C); return 1/S[0,0],1/S[1,1],-S[0,1]/S[1,1],C[2,2],C

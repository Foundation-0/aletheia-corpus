import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","RAYON_NUM_THREADS"):os.environ.setdefault(v,"1")
import numpy as np, clarabel, scipy.sparse as sp, time
def cint(xi,a,b): return (np.sin(xi*b)-np.sin(xi*a))/xi
def sint(xi,a,b): return (np.cos(xi*a)-np.cos(xi*b))/xi
def solve(freqs,boxE,boxa,boxb,nf=300,nM=600,sym=False,concave=(2,),verbose=False,nobox=False):
    """freqs: list of m (xi=pi m/2). concave: freqs with reverse secant constraint (box on alpha_m,beta_m given in boxa/boxb dict or tuple for m=2)"""
    lo=0. if sym else -1.; 
    ef=np.linspace(lo,1,nf+1);eM=np.linspace(2*lo,2,nM+1);w=2. if sym else 1.
    n=nf+nM+1;iO=n-1
    rows=[];rhs=[];cones=[]
    A=[];b=[]
    def fr(v):r=np.zeros(n);r[:nf]=v;return r
    def Mr(v):r=np.zeros(n);r[nf:nf+nM]=v;return r
    hf=np.diff(ef);hM=np.diff(eM)
    # eq
    A.append(fr(w*hf));b.append(1.)
    A.append(Mr(w*hM));b.append(1.)
    Ef=fr(np.diff(ef**2)/2) ; EM=Mr(np.diff(eM**2)/2);M2=Mr(w*np.diff(eM**3)/3)
    neq=2
    if not sym:
        A.append(EM+2*Ef);b.append(0.);neq+=1
    al={};be={};Am={};Bm={};s={}
    for m in freqs:
        xi=np.pi*m/2
        al[m]=fr(w*cint(xi,ef[:-1],ef[1:]));Am[m]=Mr(w*cint(xi,eM[:-1],eM[1:]));s[m]=2*np.sin(xi)/xi
        if abs(s[m])<1e-12:s[m]=0.
        if not sym:
            be[m]=fr(sint(xi,ef[:-1],ef[1:]));Bm[m]=Mr(sint(xi,eM[:-1],eM[1:]))
            A.append(Bm[m]+s[m]*be[m]);b.append(0.);neq+=1
    cones.append(clarabel.ZeroConeT(neq))
    # ineq  A x <= b
    I=[];ib=[]
    e0,e1=boxE
    I.append(M2-2*(e0+e1)*Ef);ib.append(2/3-2*e0*e1)
    if not sym:
        if not nobox:I+= [Ef,-Ef];ib+=[e1,-e0]
    else: I+=[ -M2];ib+=[-2/3]
    boxes=boxa if isinstance(boxa,dict) else {2:boxa}
    bb=boxb if isinstance(boxb,dict) else {2:boxb}
    for m in concave:
        a0,a1=boxes[m]
        # A_m = s al - al^2 - be^2 >= s al -(a0+a1)al + a0a1 -...
        r=-Am[m]+(s[m]-(a0+a1))*al[m];rb=-(a0*a1)
        if not nobox:I+=[al[m],-al[m]];ib+=[a1,-a0]
        if not sym:
            b0,b1=bb[m];r=r-(b0+b1)*be[m];rb-=b0*b1
            if not nobox:I+=[be[m],-be[m]];ib+=[b1,-b0]
        I.append(r);ib.append(rb)
    ni=len(I)
    A+=I;b+=ib
    D=sp.vstack([sp.csc_matrix(np.array(A)),
        sp.hstack([-sp.eye(nf),sp.csc_matrix((nf,nM+1))]),sp.hstack([sp.eye(nf),sp.csc_matrix((nf,nM+1))]),
        sp.hstack([sp.csc_matrix((nM,nf)),-sp.eye(nM),sp.csc_matrix((nM,1))]),
        sp.hstack([sp.csc_matrix((nM,nf)),sp.eye(nM),-np.ones((nM,1))])])
    b+=[0.]*nf+[1.]*nf+[0.]*nM+[0.]*nM
    cones.append(clarabel.NonnegativeConeT(ni+2*nf+2*nM))
    # SOC: |F|^2 <= s al - A =: t  -> |(2al,2be,t-1)|<=t+1
    S=[]
    for m in freqs:
        t=s[m]*al[m]-Am[m]
        S+=[-t,-2*al[m]];b+=[1.,0.]
        if not sym:S.append(-2*be[m]);b.append(0.)
        S.append(-t);b.append(-1.)
        cones.append(clarabel.SecondOrderConeT(3 if sym else 4))
    if not sym: # 2E^2 <= M2-2/3
        t=M2/2;S+=[-t,-2*Ef,-t];b+=[1-1/3,0,-1-1/3];cones.append(clarabel.SecondOrderConeT(3))
    G=sp.vstack([D,sp.csc_matrix(np.array(S))]).tocsc()
    q=np.zeros(n);q[iO]=1
    st=clarabel.DefaultSettings();st.verbose=verbose;st.time_limit=3.0;st.max_iter=80
    sol=clarabel.DefaultSolver(sp.csc_matrix((n,n)),q,G,np.array(b),cones,st).solve()
    x=np.array(sol.x);z=np.array(sol.z)
    return dict(val=sol.obj_val,dual=sol.obj_val_dual,status=str(sol.status),f=x[:nf],M=x[nf:nf+nM],z=z,neq=neq,ni=ni,al={m:al[m]@x for m in freqs},be={m:be[m]@x for m in be},E=Ef@x)
if __name__=="__main__":
    import sys
    K=int(sys.argv[1]);nf=int(sys.argv[2])
    fr=list(range(1,K+1))
    for c in [.375,.38,.385,.39,.395]:
        t=time.time();r=solve(fr,(0,0),(c,c+1e-6),(0,0),nf,2*nf,sym=True)
        print(K,nf,c,r["status"],round(r["val"],7),round(time.time()-t,1),flush=True)

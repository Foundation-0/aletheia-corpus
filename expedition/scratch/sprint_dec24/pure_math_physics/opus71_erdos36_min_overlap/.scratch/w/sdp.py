import os
for v in("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","RAYON_NUM_THREADS"):os.environ.setdefault(v,"1")
import numpy as np, clarabel, scipy.sparse as sp, time, sys
def run(N,diag=False,rlt=False,tri=False,boxes=(),sym=False,maxit=12,verbose=False):
    """discrete Shor: f in[0,1]^N,sum=N/2, X>=ff^T. boxes: list of (vec v, lo, hi): secant <X,vv^T> <= (lo+hi) v.f - lo*hi"""
    h=2/N;iu=[(i,j) for j in range(N) for i in range(j+1)];pos={p:k for k,p in enumerate(iu)}
    nx=len(iu);n=N+nx+1
    X=lambda i,j:N+pos[(min(i,j),max(i,j))]
    R=[];C=[];V=[];b=[];r=0
    def add(items,rhs):
        nonlocal r
        for c,v in items:R.append(r);C.append(c);V.append(v)
        b.append(rhs);r+=1
    add([(i,1.) for i in range(N)],N/2)
    # sum of all X = (N/2)^2 , and X1 = N/2 f (RLT equality)
    for i in range(N):add([(X(i,j),1.) for j in range(N)]+[(i,-N/2)],0.)
    if sym:
        for i in range(N//2):add([(i,1.),(N-1-i,-1.)],0.)
        for (i,j) in iu:
            p=(N-1-j,N-1-i)
            if p>(i,j):add([(X(i,j),1.),(X(*p),-1.)],0.)
    neq=r
    for k in range(-(N-1),N):
        # M_k = h sum_i f_i(1-f_{i+k})
        it=[(i,h) for i in range(N) if 0<=i+k<N]+[(X(i,i+k),-h) for i in range(N) if 0<=i+k<N]
        add(it+[(n-1,-1.)],0.)
        add([(c,-v) for c,v in it],0.)
    for i in range(N):add([(i,1.)],1.);add([(i,-1.)],0.)
    if diag or rlt:
        for i in range(N):add([(X(i,i),1.),(i,-1.)],0.)
    if rlt:
        for (i,j) in iu:
            if i<j:
                add([(X(i,j),-1.)],0.);add([(X(i,j),1.),(i,-1.)],0.);add([(X(i,j),1.),(j,-1.)],0.);add([(i,1.),(j,1.),(X(i,j),-1.)],1.)
    for v,lo,hi in boxes:
        add([(X(i,j),(1 if i==j else 2)*v[i]*v[j]) for (i,j) in iu]+[(i,-(lo+hi)*v[i]) for i in range(N)],-lo*hi)
        add([(i,v[i]) for i in range(N)],hi);add([(i,-v[i]) for i in range(N)],-lo)
    nin=r-neq
    # PSD [[1,f],[f,X]] svec upper column order
    s2=np.sqrt(2);base=r
    k=0
    for j in range(N+1):
        for i in range(j+1):
            if i==0 and j==0:b.append(1.)
            elif i==0:R.append(r);C.append(j-1);V.append(-s2);b.append(0.)
            else:R.append(r);C.append(X(i-1,j-1));V.append(-1. if i==j else -s2);b.append(0.)
            r+=1
    A=sp.csc_matrix((V,(R,C)),shape=(r,n));q=np.zeros(n);q[-1]=1
    st=clarabel.DefaultSettings();st.verbose=verbose
    sol=clarabel.DefaultSolver(sp.csc_matrix((n,n)),q,A,np.array(b),[clarabel.ZeroConeT(neq),clarabel.NonnegativeConeT(nin),clarabel.PSDTriangleConeT(N+1)],st).solve()
    return sol.obj_val,str(sol.status),np.array(sol.x[:N]),sol,pos
if __name__=="__main__":
    N=int(sys.argv[1]);mode=sys.argv[2]
    x=(np.arange(N)+.5)/N*2-1;h=2/N
    c=h*np.cos(np.pi*x);d=h*np.sin(np.pi*x);e=h*x
    t=time.time()
    kw=dict(diag='d' in mode,rlt='r' in mode,sym='s' in mode)
    bx=[]
    if 'b' in mode:
        v=float(sys.argv[3]);bx=[(c,v-1e-4,v+1e-4),(d,-1e-4,1e-4),(e,-1e-4,1e-4)]
    o=run(N,boxes=bx,**kw)
    print(N,mode,sys.argv[3:],round(o[0],6),o[1],round(time.time()-t,1),flush=True)

import numpy as np,itertools as it,PyNormaliz as nm,time,sys
nm.NmzSetNumberOfNormalizThreads(1)
C=2*np.eye(7,dtype=int)
for a,b in [(0,2),(1,3)]+[(j,j+1) for j in range(2,6)]:
 C[a,b]=C[b,a]=-1
T=np.zeros((15,21),int)
T[0,3]=1
T[1:8,7:14]=np.eye(7,dtype=int)
T[:8,14:]=-T[:8,:7]-T[:8,7:14]
T[8:,14:]=C
R=np.loadtxt('RQ4',dtype=int)
R=R//np.gcd.reduce(R,axis=1)[:,None]
X=R@T
H=np.loadtxt('MQ4',dtype=int)
assert X.min()==0
J=[6,0,1,5,2,4,3]
assert len(H)==36150 and len(R)==21169
assert len(set(map(tuple,H)))==len(H)
def run(j):
 begin=time.time();found=set();ncone=nsum=ngood=0
 def examine(I,ej=None):
    nonlocal ncone,nsum,ngood
    if not len(I):return
    st=time.time()
    z=nm.Cone(cone=R[I].tolist())
    z.Compute('HilbertBasis','PrimalMode','NoBottomDec')
    Y=np.array(z.HilbertBasis(),dtype=np.int64)
    ncone+=1;nsum+=len(Y)
    if ej is not None:
      a,h=ej
      d=Y@a
      assert (d>=0).all() and (d<=h).all()
      Y=Y[(d>0)&(d<h)]
    Z=Y@T
    assert not len(Z) or Z.min()>=0
    V=Z[Z.reshape(-1,3,7).sum(2).min(1)>=3]
    if j>=0:
      U=V.reshape(-1,3,7)[:,1:,J[:J.index(j)]]
      V=V[~(U>0).all(1).any(1)]
    ngood+=len(V)
    for x in V:
      a,b,c=map(tuple,x.reshape(3,7))
      found.add(a+min(b,c)+max(b,c))
    if time.time()-st>0.5:print('long',j,ncone,len(I),len(Y),round(time.time()-st,3),flush=True)
 if j<0:
   for s in range(64):
     K=[7+(7 if s&(1<<k) else 0)+k for k in range(7)]
     I=np.flatnonzero(~X[:,K].any(1))
     examine(I)
 else:
   iw=np.flatnonzero((X.sum(1)==2)&(X[:,7+j]==1)&(X[:,14+j]==1))
   assert len(iw)==1
   w=R[iw[0]];r=X[iw[0]]
   M=H[(H@w)>=2]
   for u in range(0,len(M),128):
    B=M[u:u+128]@R.T
    assert B.min()>=0
    for i,b in enumerate(B):
      I=np.flatnonzero(b==0)
      while len(I):
        Y=X[I]
        p=((Y>0).sum(0)==1)&(Y.max(0)==1)
        if p[3]:
          I=[];break
        D=p&(r==0)
        if not D.any():break
        I=I[~Y[:,D].any(1)]
      if len(I):examine(np.r_[I,iw],(M[u+i],M[u+i]@w))
    if u%1280==0:print('mid',j,u,len(M),ncone,nsum,ngood,len(found),round(time.time()-begin,1),flush=True)
 print('done',j,ncone,nsum,ngood,len(found),round(time.time()-begin,1),flush=True)
 V=np.array(sorted(found),dtype=np.int64).reshape(-1,21)
 assert not len(V) or V.max()<256
 V.astype(np.uint16).tofile('m4cand'+str(j))
for arg in sys.argv[1:]:run(int(arg))

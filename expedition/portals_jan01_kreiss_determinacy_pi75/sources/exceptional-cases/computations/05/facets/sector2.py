exec(open("expand.py").read().split("R={'A1'")[0].replace("['A','D']","['A','D','E']").replace("if d=='D'", "if d=='E' and len(t)!=6:continue\n        if d=='D'"))
W={};G=set()
for i in range(7):
  X=[]
  for g,p in lab('E7',i):
    R=np.loadtxt('R'+g,dtype=np.int32) if g!='A1' else np.ones((3,3),np.int32)-np.eye(3,dtype=np.int32)
    V=np.zeros((len(R),3,7),np.int32)
    V[:,:,p]=R.reshape(-1,3,len(p))
    X.append(V.reshape(len(R),-1))
  W[i]=np.vstack(X);print(i,len(W[i]),flush=True)
import time, PyNormaliz as nm,sys
nm.NmzSetNumberOfNormalizThreads(1)
sys.stdout.reconfigure(line_buffering=True)
n=int(sys.argv[1]);m=int(sys.argv[2]);rem=int(sys.argv[3]);minimum=int(sys.argv[4]);maximum=int(sys.argv[5])
start=int(sys.argv[6]);end=int(sys.argv[7])
e=np.eye(21,dtype=np.int64)
R=[(i,s,e[(s+1)%3*7+i]+e[(s+2)%3*7+i]) for i in range(7) for s in range(3)]
p=np.array([0,1,0,0,1,0,1]*3)
U=[];num=0;found=set();gens=0;res=0;cones=0;begin=time.time()
for ln in open('A7r'):
 if ln[0]=='A':a=np.fromstring(ln[2:],sep=' ',dtype=np.int64)
 elif ln[0]=='R':U.append(np.fromstring(ln[2:],sep=' ',dtype=np.int64))
 elif ln[0]=='F':
  i=int(ln[2]);rays=np.array(U);U=[]
  if i+1!=n:continue
  num+=1
  if not start<=num<end or (num-1)%m!=rem or not minimum<=len(rays)<=maximum:continue
  M=np.fromstring(ln[4:],sep=' ',dtype=np.int64).reshape(21,21)
  X=W[i]@M;X=X[X.max(1)>0];X=X//np.gcd.reduce(X,axis=1)[:,None]
  X=np.unique(X,axis=0)
  assert X.min()>=0 and rays.min()>=0
  assert (X@a==0).all() and (rays@a==0).all()
  assert (rays@p%2==0).all()
  piv=~X.any(0);u=rays[:,piv]
  assert u.shape==(len(rays),len(rays)) and (u.sum(0)==1).all() and (u.sum(1)==1).all()
  rays=rays[np.argmax(u,axis=0)]
  if len(X)>74:
   X=np.array(nm.Cone(cone=X.tolist()).ExtremeRays(),dtype=np.int64)
  if not int(sys.argv[8])<=len(X)<int(sys.argv[9]):continue
  print('begin',num,len(rays),len(X),round(time.time()-begin,2),flush=True)
  for j,s,r in R:
   h=a@r//2
   if h<2:continue
   F=np.vstack((X,rays[r[piv]>0],r))
   F*=2;F[:,1]=(F@p)//2
   F//=np.gcd.reduce(F,axis=1)[:,None]
   while len(F):
    W0=F.copy(); W0[:,1]=3*W0[:,1]-W0@p
    assert W0.min()>=0
    singles=((W0>0).sum(0)==1)&(W0.max(0)==1)
    if not singles.any():break
    ok=~W0[:,singles].any(1)
    F=F[ok] if ok[-1] else F[:0]
   if len(F)<2:continue
   tt=time.time()
   z=nm.Cone(cone=F.tolist())
   z.Compute('HilbertBasis','PrimalMode','NoBottomDec')
   Y=np.array(z.HilbertBasis(),dtype=np.int64)
   Y[:,1]=3*Y[:,1]-Y@p
   assert Y.min()>=0 and (Y@p%2==0).all() and (Y@a%2==0).all()
   E=Y@a//2
   assert (E>=0).all() and (E<=h).all()
   V=Y[(E>0)&(E<h)].reshape(-1,3,7)
   V=V[((V>0).sum(2).min(1)>=2)&(V.sum(2).min(1)>=3)]
   if len(V):
    order=[6,0,1,5,2,4,3]
    V=V[~((V[:,:,order[:order.index(j)]]>0).sum(1)>=2).any(1)]
   if len(V):
    assert V.max()<65536
    T=np.ascontiguousarray(V,dtype=np.uint16).view('S14').reshape(-1,3)
    T.sort(axis=1)
    found.update(T.view('S42').ravel().tolist())
   gens+=len(Y);res+=len(V);cones+=1
   if time.time()-tt>1:print('long',num,j,s,len(Y),round(time.time()-tt,3))
  if num%100<m:print('mid',num,cones,gens,res,len(found),round(time.time()-begin,2))
print('done',num,cones,gens,res,len(found),round(time.time()-begin,2))
np.save('q'+'_'.join(sys.argv[1:]),np.array(sorted(found),dtype='S42').view(np.uint16).reshape(-1,21))

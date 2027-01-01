exec(open('sector1.py').read().split('for ln in open(')[0])
import functools,ctypes
fast=ctypes.CDLL('./smallcone2.so').candidates
fast.argtypes=[ctypes.c_void_p,ctypes.c_int,ctypes.c_void_p,ctypes.c_int]
out=np.empty((4096,21),dtype=np.int64)
nout=0;nfallback=0;tested=0;tfallback=0;tsmall=0

lo=int(sys.argv[8]);hi=int(sys.argv[9]);threshold=int(sys.argv[10])
def elems(t):
 while t:
  u=t&-t;yield u.bit_length()-1;t-=u
@functools.lru_cache(maxsize=1500)
def split(mask):
 I=list(elems(mask))
 L=G[:,I]
 e=np.argmin(L.sum(0))
 candidates=set()
 U=L[L[:,e]]
 for bits in np.packbits(~U,axis=1,bitorder='little'):candidates.add(int.from_bytes(bits.tobytes(),'little'))
 cover=[[] for k in I];Y=[]
 for t in sorted(candidates,key=int.bit_count,reverse=True):
  if not t:continue
  M=list(elems(t))
  u=min(M,key=lambda v:len(cover[v]))
  if any((t&h)==t for h in cover[u]):continue
  for k in M:cover[k].append(t)
  Y.append([I[k] for k in M])
 assert Y
 return I[e],tuple(Y)
def go(I,B,depth):
 global gens,res,cones
 I=np.asarray(I,dtype=int);Y=np.vstack((X[I],B))
 D=np.arange(len(Y))
 while True:
   piv=((Y>0).sum(0)==1)&(Y.max(0)==1)
   if not piv.any():break
   K=~Y[:,piv].any(1)
   if not K[-1]:return
   D=D[K];Y=Y[K]
 I=I[D[D<len(I)]]
 if (Y.max(0).reshape(3,7)>0).sum(1).min()<2:return
 if len(I)>threshold:
   mask=sum(1<<int(k) for k in I)
   e,L=split(mask);B=np.vstack((X[e],Y[len(I):]))
   for J in L:go(J,B,depth+1)
   return
 tt=time.time()
 global nout,nfallback,tested,tfallback,tsmall
 Y=np.ascontiguousarray(Y,dtype=np.int64)
 count=fast(Y.ctypes.data,len(Y),out.ctypes.data,len(out))
 test=(count>=0 and cones%103==0)
 if count<0 or test:
   t1=time.time()
   F=Y.copy();F[:,1]=F@p//2
   z=nm.Cone(cone=F.tolist())
   z.Compute('HilbertBasis','PrimalMode','NoBottomDec')
   Y=np.array(z.HilbertBasis(),dtype=np.int64)
   Y[:,1]=3*Y[:,1]-Y@p
   E=Y@a//2
   assert (E>=0).all() and (E<=h).all()
   if test:
     assert set(map(tuple,Y[(E>0)&(E<h)])).issubset(set(map(tuple,out[:count])))
     tested+=1
   else:
     nfallback+=1;tfallback+=time.time()-t1
 if count>=0:
   nout+=1;tsmall+=time.time()-tt
   if count==0:
      cones+=1
      return
   Y=out[:count]
   E=Y@a//2
 assert Y.min()>=0 and (Y@p%2==0).all() and (Y@a%2==0).all()
 V=Y[(E>0)&(E<h)].reshape(-1,3,7)
 if len(V):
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
 if time.time()-tt>1:print('long',num,j,s,len(I),depth,len(Y),round(time.time()-tt,3))
 if cones%5000==0:print('mid',nout,nfallback,tested,round(tfallback,2),round(tsmall,2),num,j,s,cones,gens,res,len(found),round(time.time()-begin,2))
for ln in open('A7r'):
 if ln[0]=='A':a=np.fromstring(ln[2:],sep=' ',dtype=np.int64)
 elif ln[0]=='R':U.append(np.fromstring(ln[2:],sep=' ',dtype=np.int64))
 elif ln[0]=='F':
  i=int(ln[2]);rays=np.array(U);U=[]
  if i+1!=n:continue
  num+=1
  if not start<=num<end or (num-1)%m!=rem or not minimum<=len(rays)<=maximum:continue
  M=np.fromstring(ln[4:],sep=' ',dtype=np.int64).reshape(21,21)
  canonical=num==1 and n in [1,7]
  X=W[i]@M;X=X[X.max(1)>0];X=X//np.gcd.reduce(X,axis=1)[:,None]
  if not canonical:X=np.unique(X,axis=0)
  assert X.min()>=0 and rays.min()>=0
  assert (X@a==0).all() and (rays@a==0).all()
  assert (rays@p%2==0).all()
  piv0=~X.any(0);u=rays[:,piv0]
  assert u.shape==(len(rays),len(rays)) and (u.sum(0)==1).all() and (u.sum(1)==1).all()
  rays=rays[np.argmax(u,axis=0)]
  if not canonical:z=nm.Cone(cone=X.tolist())
  if not canonical and len(X)>74:
   X=np.array(z.ExtremeRays(),dtype=np.int64)
  if not lo<=len(X)<hi:continue
  X=X*(1+(X@p%2))[:,None]
  split.cache_clear()
  if canonical:
   T='E6' if n==7 else 'D6'
   V=np.loadtxt('R'+T,dtype=np.int32)
   H=np.vstack((np.loadtxt(T,dtype=np.int32),np.eye(18,dtype=np.int32)))
   assert len(V)==len(X)
   G=np.empty((len(H),len(X)),bool)
   for t in range(0,len(H),128):
    S=H[t:t+128]@V.T;assert S.min()>=0
    G[t:t+128]=S>0
  elif len(X)>threshold:
   H=np.array(z.SupportHyperplanes(),dtype=np.int64)
   G=np.empty((len(H),len(X)),bool)
   for t in range(0,len(H),128):
    S=H[t:t+128]@X.T;assert S.min()>=0
    G[t:t+128]=S>0
  print('begin',num,len(rays),len(X),round(time.time()-begin,2),flush=True)
  for j,s,r in R:
   h=a@r//2
   if h<2:continue
   if len(sys.argv)>11 and j not in [int(k)-1 for k in sys.argv[11]]:continue
   if canonical and j==n-1:continue
   P=rays[r[piv0]>0]
   def restrict(I,k):
    order=[6,0,1,5,2,4,3]
    if len(I)<=threshold or k>=order.index(j) or len(X)<110:
      go(I,np.vstack((P,r)),0);return
    J=np.arange(3)*7+order[k]
    forced=(P[:,J]>0).any(0)
    if forced.sum()>=2:return
    S=X[I[:,None],J]>0
    if (S.any(0)|forced).sum()<=1:
      restrict(I,k+1);return
    if forced.any():
      restrict(I[~S[:,~forced].any(1)],k+1);return
    for l in np.flatnonzero(S.any(0)):
      restrict(I[~S[:,np.arange(3)!=l].any(1)],k+1)
   restrict(np.arange(len(X)),0)
   print('r',num,j,s,cones,gens,res,len(found),round(time.time()-begin,2))
  print('end',num,cones,gens,res,len(found),round(time.time()-begin,2),split.cache_info())
print('done',nout,nfallback,tested,round(tfallback,2),round(tsmall,2),num,cones,gens,res,len(found),round(time.time()-begin,2))
np.save('t'+'_'.join(sys.argv[1:]),np.array(sorted(found),dtype='S42').view(np.uint16).reshape(-1,21))

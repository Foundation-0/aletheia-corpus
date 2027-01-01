import numpy as np,sys,itertools as it,PyNormaliz as nm
nm.NmzSetNumberOfNormalizThreads(1)
D=range(7)
U=np.loadtxt(sys.argv[1],dtype=np.int32).reshape(-1,3,7)
U=U[((U>0).sum(1)<=1).all(1)]
U=np.vstack([U[:,p,:].reshape(-1,21) for p in it.permutations(range(3))])
print('available',len(U),flush=True)
E=np.loadtxt('E7',dtype=np.int32)
c=np.tile([0,1,0,0,1,0,1],3)
def cone(a,b,d):
 S=list(a)+[7+i for i in b]+[14+i for i in d]
 M=np.setdiff1d(np.arange(21),S)
 R=U[~U[:,M].any(1)][:,S]
 R=np.unique(R,axis=0)
 z=nm.Cone(cone=R.tolist())
 print(S,len(R),z.Rank(),flush=True)
 assert z.Rank()==7
 H=set(map(tuple,z.SupportHyperplanes()))-set(map(tuple,np.eye(7,dtype=np.int32)))
 P=E[:,S];P=P[P.any(1)]
 P=P//np.gcd.reduce(P,axis=1)[:,None]
 H.difference_update(map(tuple,P))
 assert not H,(S,len(H))
 k=c[S];j=np.argmax(k); assert k[j]==1
 R*=2;R[:,j]=R@k//2;R=R//np.gcd.reduce(R,axis=1)[:,None]
 z=nm.Cone(cone=R.tolist())
 z.Compute('HilbertBasis','PrimalMode','NoBottomDec')
 V=np.array(z.HilbertBasis(),dtype=np.int64)
 V[:,j]=3*V[:,j]-V@k
 Y=np.zeros((len(V),21),np.int64)
 Y[:,S]=V
 print('HB',len(Y),Y.max(),flush=True)
 return Y
allx=[]
for a in it.combinations(D,3):
 for b in it.combinations(sorted(set(D)-set(a)),2):
  d=tuple(sorted(set(D)-set(a)-set(b)))
  if b>d:continue
  allx.append(cone(a,b,d))
print(len(allx),sum(map(len,allx)))
np.savetxt('disjoint.rows',np.vstack(allx),fmt='%d')

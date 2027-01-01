import numpy as np,itertools as it
def A(g):
  n=int(g[1]);D=np.eye(n,dtype=int)*2
  for j in range(1,n):
    i=j-1
    if g[0]=='D' and j==n-1:i=n-3
    if g[0]=='E' and j in [1,2]:i=3 if j==1 else 0
    D[i,j]=D[j,i]=-1
  return D
def lab(g,i):
  M=A(g);n=len(M);s=set(range(n))-{i}
  while s:
    h=next(iter(s));t={h}
    while True:
      K={l for l in s if any(M[l,m] for m in t)}
      if K==t:break
      t=K
    s-=t
    def find():
      for d in ['A','D']:
        if d=='D' and len(t)<4:continue
        typ=d+str(len(t))
        Y=A(typ)
        for p in it.permutations(sorted(t)):
          if np.array_equal(M[np.ix_(p,p)],Y):return typ,list(p)
      raise ValueError
    yield find()
def norm(X):
  return np.unique(X//np.gcd.reduce(X,axis=1)[:,None],axis=0)
R={'A1':np.ones((3,3),int)-np.eye(3,dtype=int)}
for g in ['A2','A3','A4','A5','D4','D5','D6','E6']:
  n=int(g[1]);W={};Q=set()
  def add(x):
    S=tuple(sorted(tuple(int(y) for y in v) for v in x.reshape(3,n)))
    if sum(map(sum,S)):Q.add(S)
  for i in range(n):
    L=[]
    for d,pos in lab(g,i):
      f=np.zeros((len(R[d]),3,n),np.int32);f[:,:,pos]=R[d].reshape(-1,3,len(pos));L.append(f.reshape(len(f),-1))
    W[i]=np.vstack(L)
  for l in open('r'+g):
    if l[0]=='R':add(np.fromstring(l[2:],sep=' ',dtype=np.int32));continue
    i=int(l[2])
    M=np.fromstring(l[4:],sep=' ',dtype=np.int32).reshape(3*n,3*n)
    X=W[i]@M;assert X.min()>=0,(l,X.min())
    for a in X:add(a)
  X=norm(np.array(list(Q),np.int32).reshape(-1,3*n))
  print(g,len(Q),'sorted',len(X),flush=True)
  F=np.loadtxt(g,dtype=np.int32)
  Y=[]
  for j in range(0,len(X),100):
    dot=X[j:j+100]@F.T
    assert dot.min()>=0
    for a,b in zip(X[j:j+100],dot):
      if np.linalg.matrix_rank(np.vstack([F[b==0],np.eye(3*n)[a==0]]))==3*n-1:Y.append(a)
  Y=np.array(Y).reshape(-1,3,n)
  R[g]=np.unique(np.vstack([Y[:,p,:].reshape(-1,3*n) for p in it.permutations(range(3))]),axis=0)
  print(g,'rays',len(R[g]),'maxheight',max(np.min(R[g].reshape(-1,3,n).sum(axis=2),axis=1)),flush=True)
  np.savetxt('R'+g,R[g],fmt='%d')

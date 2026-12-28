exec(open("lp.py").read())
def decomp(m):
 m=m.copy();L=[]
 while np.any(m):
  i,j=np.argwhere(m)[0];u=m[:,j].copy();v=m[i,:].copy()
  L.append((u,v));m^=np.outer(u,v)
 return np.array(L)
def ranks(A):
 A=A.astype(np.uint8);idx=np.arange(len(A));r=np.zeros(len(A),int)
 for j in range(8):
  piv=A[idx,A[:,:,j].argmax(1)].copy()
  r+=piv[:,j];A^=piv[:,None,:]*A[:,:,j,None]
 return r
G=decomp(M[1])
for k in range(10):
 for _ in range(30):
  i,j=np.random.choice(4,2,False);G[i,0]^=G[j,0];G[j,1]^=G[i,1]
 E=np.einsum('ai,ij,ik->ajk',X[:16,:4],G[:,0],G[:,1])%2
 A=ranks((M[::2,None]^E).reshape(-1,8,8)).reshape(-1,16)
 for b in [A.min(1),np.minimum.reduce(np.maximum(A-np.sum(X[:16],1),A[:,::-1]-(4-np.sum(X[:16],1))),1)]:
  l=linprog(np.ones(127),-D[2::2,2::2],-b[1:],options=dict(threads=1))
  print(l.fun,Counter(b))

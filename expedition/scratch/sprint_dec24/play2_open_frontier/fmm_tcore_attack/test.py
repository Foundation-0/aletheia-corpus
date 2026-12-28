exec(open('distribution.py').read().split('for i in range(8):')[0])
for k in range(8):
 for _ in range(30):
  i,j=np.random.choice(4,2,False);G[i,0]^=G[j,0];G[j,1]^=G[i,1]
 E=np.einsum('ai,ij,ik->ajk',X[:16,:4],G[:,0],G[:,1])%2
 A=ranks((M[::2,None]^E).reshape(-1,8,8)).reshape(-1,16)
 b=A.min(1)
 # parity p: bounds on all subspaces (size 8)
 H=[]
 for i in range(1,128):
  for j in range(i+1,128):
   if j>i^j:continue
   if b[i]+b[j]+b[i^j]<13:continue
   for l in range(j+1,128):
    if l>min(l^i,l^j,l^i^j):continue
    H.append([i,j,i^j,l,l^i,l^j,l^i^j])
 L=b[:,None]+(b[:,None]^D[::2,::2])%2
 print(sum(b),min(L.sum(0)),Counter(L[H].sum(1).max(0)))

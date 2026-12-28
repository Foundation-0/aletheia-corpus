exec(open("distribution.py").read().split('for i in range(8):')[0])
cases=json.load(open("cases.json"))
def get(x,g):
 G=X[g]
 E=np.einsum('ai,ij,ik->ajk',X[:16,:4],G[:,0],G[:,1])%2
 A=ranks((M[X[:,(x&-x).bit_length()-1]==0,None]^E).reshape(-1,8,8)).reshape(-1,16)
 # choose flag by high min/mean
 v=A.mean(1)*.6+A.min(1)*.4
 S=[0]
 for i in range(7):
  z=v[np.arange(128)[:,None]^S].sum(1);z[S]=-1
  S+=list(np.argmax(z)^np.array(S))
 return A[S],S
for k,line in enumerate(open("survive")):
 x,g=cases[81 if k<25 else 83];A,S=get(x,g)
 C=(X[:128,:7]@X[list(map(int,line.split()))]%2)@(1<<np.arange(8))
 G=X[g];E=np.einsum('ai,ij,ik->ajk',X[:16,:4],G[:,0],G[:,1])%2
 Y=(M[np.array(S)*2]^E[C%16])
 P=Y[1<<np.arange(7)]
 b=A[np.arange(128),C%16];R=b+((C>>4)^b)%2
 D1=D[:128,:128]
 for x in range(1,128):
  if R[x]>4: continue
  for wt in range(R[x],5,2):
   l=linprog(np.ones(127),-D1[1:,1:],-R[1:],A_eq=D1[x:x+1,1:],b_eq=[wt],options=dict(threads=1))
   if l.success and l.fun<=12.00001:print(x,wt,l.fun)
 break

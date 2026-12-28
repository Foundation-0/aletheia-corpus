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
 return A[S]
with open('cases.dat','w') as f:
 for case in cases:
  A=get(*case)
  print(*A.ravel(),file=f)

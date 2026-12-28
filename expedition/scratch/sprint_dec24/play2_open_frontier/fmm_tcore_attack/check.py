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
 L=[]
 for i in (1,2):
  b=ranks((X@np.rollaxis(P,i).reshape(8,-1)%2).reshape(256,7,8))
  B=b[:,None]+(b[:,None]^D)%2
  L.append((sum(b),min(B.sum(0)),sum(B.sum(0)<=1536)))
 print(k,*[list(map(int,z)) for z in L])

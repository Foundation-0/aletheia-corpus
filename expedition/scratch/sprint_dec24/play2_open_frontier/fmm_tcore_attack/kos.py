import numpy as np,itertools,json
from flint import nmod_mat,fmpz_mat
T=np.array(json.load(open('ref.json'))['T_core'])
def kos(T,k):
 m=len(T);I=list(itertools.combinations(range(m),k));J=list(itertools.combinations(range(m),k+1))
 M=np.zeros((len(J),8,len(I),8),int)
 for b,Y in enumerate(J):
  for j,i in enumerate(Y):M[b,:,I.index(Y[:j]+Y[j+1:]),:]=(-1)**j*T[i]
 return M.reshape(len(J)*8,-1)
g=np.random.default_rng(456)
for i in range(6):
 A=g.integers(0,2,(7,8));K=kos((A@T.reshape(8,64)).reshape(-1,8,8),3)
 print(A.tolist(),[nmod_mat(K.tolist(),p).rank() for p in [2,3,1009]])

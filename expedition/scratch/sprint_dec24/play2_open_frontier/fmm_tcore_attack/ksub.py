import numpy as np,itertools,json
from flint import nmod_mat,fmpz_mat
T=np.array(json.load(open('ref.json'))['T_core'])
def kos(T,k):
 m=len(T);I=list(itertools.combinations(range(m),k));J=list(itertools.combinations(range(m),k+1))
 M=np.zeros((len(J),8,len(I),8),int)
 for b,Y in enumerate(J):
  for j,i in enumerate(Y):M[b,:,I.index(Y[:j]+Y[j+1:]),:]=(-1)**j*T[i]
 return M.reshape(len(J)*8,-1)
from collections import Counter
for p in [3,5]:
 L=[]
 for i in range(8):
  for x in itertools.product(range(p),repeat=7-i):
   S=np.delete(T,i,axis=0)
   S[i:]-=np.array(x)[:,None,None]*T[i]
   r=nmod_mat(kos(S,3).tolist(),p).rank()
   L.append(r)
   if len(L)==500:print(Counter(L),flush=True)
   if p==5 and len(L)==500:quit()
 print(Counter(L))

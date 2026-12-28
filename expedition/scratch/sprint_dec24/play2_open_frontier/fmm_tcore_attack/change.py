import numpy as np,itertools
from flint import fmpz_mat
A=np.loadtxt('hit172',dtype=int).reshape(-1,3,8)
L=[]
for i in range(3):
 X=np.array(list(itertools.product([0,1,-1],repeat=8)))
 X=X[(abs(X@A[:,i].T)<=1).all(1)]
 M=[]
 for x in sorted(X.tolist(),key=lambda t:sum(map(abs,t))):
  if fmpz_mat(M+[x]).rank()>len(M):M.append(x)
 print(len(X),len(M),M)
 if len(M)==8:print(fmpz_mat(M).det())
 L.append(M)
import json;json.dump(L,open('deliverable/data/bases.json','w'))

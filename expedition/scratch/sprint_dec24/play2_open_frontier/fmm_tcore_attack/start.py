import numpy as np,json,itertools,random
from flint import fmpz_mat
from collections import Counter
T=np.array(json.load(open('ref.json'))['T_core'])
G=random.Random(42)
def dec(M):
 L=[]
 while np.any(M):
  idx=np.argwhere(abs(M)==1); G.shuffle(ids:=list(range(len(idx))))
  for j in ids:
   a,b=idx[j]
   x=M[:,b].copy();y=M[a].copy()*M[a,b]
   if max(abs(x))>1 or max(abs(y))>1:continue
   M=M-np.outer(x,y);L.append((x,y));break
  else:return
 return L
C=[]
for a in itertools.product([0,1,-1],repeat=8):
 if next((x for x in a if x),0)!=1:continue
 M=(a@T.reshape(8,-1)).reshape(8,8)
 if fmpz_mat(M.tolist()).rank()!=4:continue
 for _ in range(4):
  D=dec(M)
  if D:
   C.append((a,D));break
print(len(C),Counter(sum(map(abs,a)) for a,D in C))
C.sort(key=lambda t:sum(map(abs,t[0])))
A=[]
for a,D in C:
 if fmpz_mat(A+[list(a)]).rank()>len(A):A.append(list(a))
print(A);print(fmpz_mat(A).inv())
Z=np.array(fmpz_mat(A).inv().tolist(),int)
with open('seed','w') as f:
 for j in range(8):
  for u,v in next(D for a,D in C if list(a)==A[j]):print(*Z[:,j],*u,*v,file=f)

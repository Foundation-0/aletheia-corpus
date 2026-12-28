import numpy as np,json,itertools as it
from collections import Counter
T=np.array(json.load(open('ref.json'))['T_core'])
X=np.arange(256)[:,None]>>np.arange(8)&1
def perm(A):return tuple(map(int,X@A%2@(1<<np.arange(8))))
gens=[(perm(X[a]),perm(X[np.argsort(X@X[b]%2@(1<<np.arange(8)))[1<<np.arange(8)]].T),perm(X[c])) for a,b,c in json.load(open("aut.json"))]
D=X@X.T%2
M=(X@T.reshape(8,-1)).reshape(-1,8,8)%2
r=np.load("r.npy")
seen=set();reps=[]
for x in np.where(r==4)[0]:
 def orbit(obj):
  L=[obj];seen.add(obj)
  for a,vs in L:
   for U,V,W in gens:
    nv=(U[a],tuple(sorted((V[v],W[w]) for v,w in vs)))
    if nv not in seen:seen.add(nv);L.append(nv)
  return len(L)
 if (x,()) in seen:continue
 print(x,orbit((x,())))
 vs=sorted(set(X@M[x].T%2@(1<<np.arange(8))))[1:]
 for G in it.combinations(vs,4):
  A=D[:,G]@(1<<np.arange(4))
  if len(set(A))!=16:continue
  W=X[[list(A).index(1<<i) for i in range(4)]]@M[x]%2@(1<<np.arange(8))
  obj=(int(x),tuple(zip(map(int,G),map(int,W))))
  if obj not in seen:reps.append((obj,orbit(obj)))
print(len(reps),Counter(n for g,n in reps))
json.dump([g for g,n in reps],open("correct.json","w"))

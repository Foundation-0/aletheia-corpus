import numpy as np
from collections import Counter
X=np.arange(256)[:,None]>>np.arange(8)&1
D=X@X.T%2
r=np.load("r.npy")
def grow(S):
 for x in range(S[-1]+1,256):
  t=[x^y for y in S]
  if min(t)==x and min(r[t])==8:
   yield sorted(S+t)
L=[[0]]
for i in range(4):
 L=[a for S in L for a in grow(S)]
 print(i+1,len(L),Counter(Counter(x for S in L for x in S).values()))
 if i==2:
  H=np.array(L)
  print(H[:6],Counter((D[H].sum(1)==0).sum(0)))
  np.save('H',H)

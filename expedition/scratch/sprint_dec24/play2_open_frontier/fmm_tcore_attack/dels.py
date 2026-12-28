from math import comb
from scipy.optimize import linprog
import numpy as np
for n,k,d in [(16,8,5),(17,8,6),(16,8,6),(15,7,5),(12,7,4),(15,8,4)]:
 I=[0]+list(range(d,n+1,2 if n==17 else 1))
 K=np.array([[sum((-1)**i*comb(a,i)*comb(n-a,j-i) for i in range(j+1)) for a in I] for j in range(n+1)])
 def opt(c):
  l=linprog(c,-K, np.zeros(n+1),[K[0],np.eye(len(I))[0]],[2**k,1],options=dict(threads=1))
  return round(l.fun,4) if l.success else None
 print(n,k,d,[opt(-c/(2**k)) for c in K[1:7]],opt(np.eye(len(I))[1]))

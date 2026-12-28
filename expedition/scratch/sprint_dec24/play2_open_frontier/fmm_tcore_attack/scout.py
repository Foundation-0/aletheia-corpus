import numpy as np, sympy as s, json, itertools as it,sys
from collections import Counter
from fractions import Fraction as F
def read(n):
 d=json.load(open('deliverable/data/q'+n+'.json'))
 a,b,c=map(lambda k:np.array([[F(y) for y in x] for x in d[k]]),'UVW')
 t=np.array([x[:,None,None]*y[None,:,None]*z for x,y,z in zip(a,b,c)])
 D=[np.lcm.reduce([v.denominator for v in r.flat]) for r in t]
 print(n,Counter(D),np.argwhere(t.sum(0))[:10].T)
 B=t[np.array(D)>1].sum(0)
 print([s.Matrix(np.moveaxis(B,i,0).reshape(l,-1)).rank() for i,l in enumerate(B.shape)])
 return t,B
def rank(M,p=2):
 A=np.array(M,int)%p;r=0
 for a in A:
  for i,v in enumerate(a):
   if v:
    A[:]=(A-A[:,i,None]*v*a)%p;r+=1;break
 return r
if __name__=="__main__":
    t,B=read("444")
    I=[list(s.Matrix(np.moveaxis(B,i,0).reshape(16,-1)).T.rref()[1]) for i in range(3)]
    T=B[np.ix_(*I)].astype(int)
    print(I,np.count_nonzero(T))
    if __name__=='__main__':
     for i in range(3):
      U=np.rollaxis(T,i)
      print(Counter(rank(x@U.reshape(8,64).reshape(8,64) if False else (x@U.reshape(8,64)).reshape(8,8)) for x in list(it.product(range(2),repeat=8))))
      print(s.factor(s.Matrix(sum(x*y for x,y in zip(s.symbols('x:8'),U))).det(method='domain-ge')))
     for n in ['245','347']:read(n)

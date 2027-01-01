import numpy as np,PyNormaliz as nm
nm.NmzSetNumberOfNormalizThreads(1)
def prim(A):
 return set(map(tuple,A//np.gcd.reduce(A,axis=1)[:,None]))
for g in ['A2','A3','A4','A5','A6','D4','D5']:
 n=int(g[1])*3
 H=np.vstack([np.eye(n,dtype=int),np.loadtxt(g,dtype=int)])
 R=np.loadtxt('R'+g,dtype=int)
 z=nm.Cone(cone=R.tolist())
 J=np.array(z.SupportHyperplanes(),dtype=np.int64)
 assert z.Rank()==n and prim(J)<=prim(H)
 assert (R@H.T).min()>=0
 print(g,len(R),len(J))

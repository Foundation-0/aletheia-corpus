"""Run after ./facets E7 >E7. python slice.py 7 1 6 2 3 5 4"""
import sys
import numpy as np
import PyNormaliz as nm
nm.NmzSetNumberOfNormalizThreads(5)
A=np.loadtxt("E7",dtype=np.int64)
assert A.shape==(396120,21)
C=2*np.eye(7,dtype=int)
for a,b in [(0,2),(1,3)]+[(j,j+1) for j in range(2,6)]:
    C[a,b]=C[b,a]=-1
def run(i):
    T=np.zeros((15,21),int)
    T[0,i-1]=1
    T[1:8,7:14]=np.eye(7,dtype=int)
    T[:8,14:]=-T[:8,:7]-T[:8,7:14]
    T[8:,14:]=C
    B=np.vstack([A@T.T,T.T])
    B=B[np.any(B,axis=1)]
    B=set(map(tuple,B//np.gcd.reduce(B,axis=1)[:,None]))
    R=np.loadtxt("RQ"+str(i),dtype=int)
    R=R//np.gcd.reduce(R,axis=1)[:,None]
    if '--rows' in sys.argv:
        H=np.loadtxt("MQ"+str(i),dtype=int)
    else:
        z=nm.Cone(cone=R.tolist())
        z.Compute("SupportHyperplanes","PrimalMode")
        assert z.Rank()==15
        H=np.array(z.SupportHyperplanes())
    assert set(map(tuple,H))<=B
    print('node',i,'rays',len(R),'facets',len(H),'necessary',len(B),flush=True)
    if '--supports' in sys.argv or '--rows' in sys.argv:return
    z.Compute("HilbertBasis")
    vals=np.array(z.HilbertBasis())@T
    assert vals.min()>=0
    print('HB',i,len(vals),'max',vals.max(),flush=True)
    np.savetxt('hh'+str(i),vals,fmt="%d")
for i in sys.argv[1:]:
    if i.isdigit():run(int(i))

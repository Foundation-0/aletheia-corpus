"""D6/E6 tensor cone in the root-sum lattice. Run without -O."""
import sys,time
import numpy as np
import PyNormaliz as nm
g=sys.argv[1]
assert g in ("E6","D6")
mode=sys.argv[2]
assert mode in ("cover","basis","both")
nm.NmzSetNumberOfNormalizThreads(int(sys.argv[3]))
t0=time.time()
d=3 if g=="E6" else 4
F=np.loadtxt(g,dtype=int)
R=np.loadtxt("R"+g,dtype=int)
assert R.shape==((9223 if d==3 else 3258),18)
assert F.shape==((26661 if d==3 else 12144),18)
assert np.max(abs(F))<10000 and np.max(abs(R))<10000
assert np.min(R)>=0
A=np.vstack([F,np.eye(18,dtype=int)])
B=2*np.eye(6,dtype=int)
edges=[(0,2),(1,3),(2,3),(3,4),(4,5)] if d==3 else [(0,1),(1,2),(2,3),(3,4),(3,5)]
for i,j in edges:B[i,j]=B[j,i]=-1
L=np.eye(18,dtype=int)
L[:6,12:]=L[6:12,12:]=-np.eye(6,dtype=int)
L[12:,12:]=B
D=np.rint(d*np.linalg.inv(L)).astype(int)
assert np.max(abs(D))<100 and np.array_equal(D@L,d*np.eye(18,dtype=int))
def primitive(X):
    ds=np.gcd.reduce(X,axis=1)
    assert min(ds)>0
    return X//ds[:,None]
R=primitive(R@D)
A=primitive(A@L.T)
print(g,'rays',len(R),'normals',len(A),flush=True)
if mode!='basis':
    z=nm.Cone(cone=R.tolist())
    z.Compute('SupportHyperplanes','PrimalMode')
    fs={tuple(y) for y in z.SupportHyperplanes()}
    known={tuple(y) for y in A}
    print('support',len(fs),'outside',len(fs-known),'unused',len(known-fs),'elapsed',time.time()-t0,flush=True)
    assert fs==known and z.Rank()==18
    assert {tuple(x) for x in z.ExtremeRays()}=={tuple(x) for x in R}
if mode!='cover':
    # Running basis alone assumes the preceding two checks have been made.
    z=nm.Cone(support_hyperplanes=A.tolist(),extreme_rays=R.tolist())
    z.SetVerbose(True)
    z.Compute("HilbertBasis")
    H=z.HilbertBasis()
    print('elapsed',time.time()-t0,'basis size',len(H),flush=True)
    assert max(abs(i) for v in H for i in v)<10**6
    np.savetxt("H"+g,np.array(H,dtype=int)@L,fmt="%d")

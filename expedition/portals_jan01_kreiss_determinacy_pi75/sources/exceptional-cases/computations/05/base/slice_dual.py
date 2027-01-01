"""Check in the other direction. Run python slice.py --rows 4 first."""
import numpy as np
import PyNormaliz as nm
import sys
nm.NmzSetNumberOfNormalizThreads(5)
for h in sys.argv[1:]:
 H=np.loadtxt("MQ"+h,dtype=int)
 R=np.loadtxt("RQ"+h,dtype=int)
 R=R//np.gcd.reduce(R,axis=1)[:,None]
 z=nm.Cone(inequalities=H.tolist())
 z.Compute("ExtremeRays","SupportHyperplanes")
 assert z.Rank()==15 and z.IsPointed()
 assert set(map(tuple,z.ExtremeRays()))==set(map(tuple,R))
 assert set(map(tuple,z.SupportHyperplanes()))==set(map(tuple,H))
 print(h,len(R),len(H),"exact",flush=True)

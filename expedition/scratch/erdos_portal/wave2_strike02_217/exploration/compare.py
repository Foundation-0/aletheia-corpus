import sys
sys.path.insert(0,sys.argv[1])
import oracle, geometry, lattice
from collections import Counter
for n,D,g in ((5,20,True),(7,40,True),(8,21,False),(9,21,False)):
 b=oracle.palette_counts(n,D,g)
 a=Counter((geometry.norm(x[1],g),*geometry.defects(x,g)) for x in lattice.spectra(n,D,g))
 print(n, D, sum(b.values()), a==b,flush=True)

import sys
sys.path.insert(0,sys.argv[1])
import geometry as g,lattice as l
from collections import Counter
for n,D,gaussian in [(5,20,True),(7,40,True),(8,81,False),(9,81,False)]:
 hist=Counter()
 count=0
 for X in l.spectra(n,D,gaussian):
  count+=1
  c,q=g.defects(X,gaussian)
  if c+q<=(3 if n==9 else 0):
   hist[c,q,g.norm(X[1],gaussian),gaussian or l.shape(X)==l.shape(g.SEED if n==8 else g.FORUM)]+=1
 print(n,D,count,hist,flush=True)

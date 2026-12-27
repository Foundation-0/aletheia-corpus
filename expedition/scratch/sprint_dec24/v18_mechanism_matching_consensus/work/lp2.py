import sys; sys.path.insert(0,"../work")
from lp import *
fr=lambda rows:[[F(v) for v in r] for r in rows]
# public project: cost 4 shared equally (keep 2 each if not built), values v if built
for (na,nb) in ((2,2),(2,3),(3,3)):
  for ir in (False,True):
    best=None
    for A in itertools.combinations(range(0,6),na):
      for B in itertools.combinations(range(0,6),nb):
        r=farkas(fr([[2,a] for a in A]),fr([[2,b] for b in B]),ir)
        if r!="tie" and r[1]<0:
          print("project",na,nb,ir,A,B,r[1],r[0],[(str(w),s,a) for w,s,a in r[2]]);best=1;break
      if best:break
    if not best: print("project",na,nb,ir,"none")
# single item auction, 2x2 with IR
for (na,nb) in ((2,2),(2,3)):
  for ir in (False,True):
    best=None
    for A in itertools.combinations(range(0,7),na):
      for B in itertools.combinations(range(0,7),nb):
        r=farkas(fr([[a,0] for a in A]),fr([[0,b] for b in B]),ir)
        if r!="tie" and r[1]<0:
          print("auction",na,nb,ir,A,B,r[1],r[0],[(str(w),s,a) for w,s,a in r[2]]);best=1;break
      if best:break
    if not best: print("auction",na,nb,ir,"none")

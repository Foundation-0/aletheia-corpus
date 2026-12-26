import sys
sys.path.insert(0,sys.argv[1])
import extensions as e, geometry as g,lattice as l
S=g.SEED
singles=[p for p in e.census(S)[0] if g.audit(S+(p,))[1:]==(0,0)]
for k in e.extensions(S,singles):
 if len(k)==4:
  X=S+tuple((int(a),int(b)) for a,b in k)
  for z in l.disk(100):
   if z in X:continue
   h,c,q=g.audit(X+(z,))
   if len(h)<=14 and c==q==0:print(X,z,len(h))

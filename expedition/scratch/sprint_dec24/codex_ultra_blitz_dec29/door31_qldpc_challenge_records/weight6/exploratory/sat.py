from ring import ring
import sys,json
sys.path.append('../weight5')
from cyclic_incidence import exact,layout,partition
from cnot import schedule
for m in [13,14,16]:
 for b in [-3,2]:
  x,z=[list(map(frozenset,T)) for T in ring(m,1,b)]
  dx=exact(3*m,x,z)
  dz=exact(3*m,z,x)
  print(m,b,[len(v) for v in dx.values()],[len(v) for v in dz.values()],flush=True)
  for depth in (5,6):
   s=schedule(x,z,dx,dz,depth)
   print(m,b,depth,bool(s),flush=True)
   if s:
    json.dump(s,open(f'rs-{m}-{b}-{depth}.json','w'));break

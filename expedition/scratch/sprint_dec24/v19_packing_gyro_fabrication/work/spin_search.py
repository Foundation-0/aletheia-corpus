import sys, itertools, importlib.util
from fractions import Fraction as F
spec=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(spec); spec.loader.exec_module(t)
pts=[p for p in itertools.product(range(-7,8),repeat=3) if t.dot(p,p)==49 and 0 not in p]
mom=[3,5,8]
def nexts(p):
    out=[]
    for q in pts:
        if t.energy(mom,q)<t.energy(mom,p):
            try: h,k=t.spin_step(mom,p,q)
            except ZeroDivisionError: continue
            if h>0 and k>=0: out.append((q,h,k))
    return out
best=[]
def go(path,maxk):
    p=path[-1]
    if abs(p[2])==6 and len(path)>=4: best.append((maxk,len(path),path)); return
    if len(path)>=5: return
    for q,h,k in nexts(p): go(path+[q],max(maxk,k,h))
for s in [(6,3,2),(6,2,3)]: go([s],0)
best.sort(key=lambda x:(x[0],x[1])); print(len(best)); print(best[:6])
for m,_,p in best[:1]:
    print([t.spin_step(mom,a,b) for a,b in zip(p,p[1:])],[t.energy(mom,a) for a in p])
print([ (p,q,t.spin_step([3,4,5],p,q)) for p,q in [((6,-2,3),(6,2,3)),((6,2,3),(6,-2,3))]])

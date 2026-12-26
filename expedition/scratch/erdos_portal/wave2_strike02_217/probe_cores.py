"""Local six-vertex deletion experiment, using all mixed minors and up to 8 lengths."""
from pathlib import Path
from itertools import combinations
import sys
import json
from collections import Counter
base=Path(__file__).resolve().parent / "replay"
sys.path.insert(0,str(base))
from geometry import SEED, FORUM, audit, distance
from extensions import census
from oracle import audit as other

# Include minors involving all five non-anchor sites.
source=(base/'rigidity.py').read_text()
if source.count("c, i, j, k}) > 4") != 1:
    raise AssertionError("mixed minors patch")
namespace={}
exec(compile(source.replace('c, i, j, k}) > 4','c, i, j, k}) > 5'),'full_minors','exec'),namespace)
def investigate(core):
    h, c, q=audit(core)
    if q+c or len(h)<5:
        return None
    budget=8-len(h)
    if budget<0 or budget>3:
        return None
    rank,factor=namespace['certify'](core) if len(h)<=6 else (None,None)
    rat,irr=census(core)
    if any(len(t)<=budget for t in irr):
        return {'distances':len(h),'unresolved_irrational':True}
    allowed=[]
    for p in rat:
        if len({distance(p,z) for z in core}-set(h))>budget: continue
        record=audit(core+(p,))
        if record!=other(core+(p,)):
            raise AssertionError(p)
        if record[1:]==(0,0): allowed.append(p)
    def go(pts,left):
        kinds=Counter()
        for i,p in enumerate(left):
            trial=pts+(p,)
            distances,c,q=audit(trial)
            if c+q or len(distances)>8:continue
            if (distances,c,q)!=other(trial):
                raise AssertionError(trial)
            kinds[len(trial)]+=1
            if len(trial)==9:
                if sorted(distances.values())==list(range(1,9)):
                    raise AssertionError(('witness',trial))
            else:kinds.update(go(trial,left[i+1:]))
        return kinds
    return {'distances':len(h),'rank':rank,'factor':factor,'extensions':dict(go(core,sorted(allowed)))}

data={}
for name,pts in [('seed',SEED),('forum',FORUM)]:
    for I in combinations(range(len(pts)),6):
        result=investigate(tuple(pts[i] for i in I))
        if result is not None:
            data[name+''.join(map(str,I))]=result
print(json.dumps(data,indent=2,sort_keys=True))

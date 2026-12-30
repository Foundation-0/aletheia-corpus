from gross_orders import *
from functools import lru_cache
c,_,p=read('144-12-12')
@lru_cache(None)
def rank(k):
    x,z=next((a,b) for a,b in candidates if key(a)==k)
    cols=sector(c,expand(x,z),p,'X')[0]
    F,stat=run(cols,9,0)
    w=min(map(len,F),default=10)
    print(k,w,len(F),flush=True)
    return w,-len(F)
candidates=json.loads(Path('.work/gross_final').read_bytes())
def score(p):
 x,z=p
 return min(rank(key(x)),rank(key(z))),max(rank(key(x)),rank(key(z)))
sc=sorted(candidates,key=score,reverse=True)
print([(p,score(p)) for p in sc[:3]],flush=True)
Path('.work/ranked').write_text(json.dumps(sc))

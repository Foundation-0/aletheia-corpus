import sys,time; sys.path.insert(0,'.')
from tile_common import *
nl=load("asynctile_nrz"); nm=nl["names"]
start={b:3 for k in("ar","br") for b in nm[k]}; start.update({b:2 for b in nm["v"]}); start.update({b:-9999 for b in nm["acc"]})
hi,lo={},{}
hi=dict(start)
lo=dict(start)
order=topo(nl["cells"])
for t,_,ins,y in order:
    if all(b in hi for b in ins):
        hi[y]=1+max(hi[b] for b in ins); k=[lo[b] for b in ins if lo[b]>-5000]; lo[y]=1+min(k) if k else 10**6
D=[next(c[2][0] for c in nl["cells"] if c[3]==b) for b in nm["acc"]]
print([(hi[d],lo[d]) for d in D])

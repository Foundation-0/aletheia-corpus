import sys; sys.path.insert(0,'.')
from tile_common import *
src=read_rtl()
for t in ASYNC+SYNC:
    n=synth(t,src); save(n)
    c=Counter(x[0] for x in n["cells"])
    print(t,len(n["cells"]),dict(sorted(c.items())),{k:len(v) for k,v in n["names"].items()})
    nm=n["names"]
    s={b:0 for k in("ar","br") for b in nm[k]}
    acc=[x for x in n["cells"] if x[3] in nm["acc"]]
    hi,lo=arrival(n,s); print(" ops->D",max(hi[x[2][0]] for x in acc),min(lo[x[2][0]] for x in acc))
    if "v" in nm:
        hi,lo=arrival(n,{b:0 for b in nm["v"]}); print(" v->D",max(hi[x[2][0]] for x in acc))
    hi,lo=arrival(n,{b:0 for b in nm["acc"]}); print(" acc->D",max(hi[x[2][0]] for x in acc),min(lo[x[2][0]] for x in acc if x[2][0] in lo))
    if "nz" in nm and "a" in n["ports"]:
        hi,lo=arrival(n,{b:0 for k in"ab" for b in n["ports"][k][1]}); print(" nz",[hi.get(b) for b in nm["nz"]+nm["tnz"]])

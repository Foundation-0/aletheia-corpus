"""Stage two only gets rows accepted by the corresponding factual gate."""
from engine55 import *
from calibration55 import *

def prompts(enc,heads,ss,stage,threshold,arms,params=None):
    mask=[bool(operand(a,threshold)[2]) for a,l,h in stage]
    pr=[[None]*4 for _ in ss]
    def query(ix,col,letters):
        values=enc.score([PROMPTS[col].format(clause=ss[i]) for i in ix],letters)
        for i,z in zip(ix,values,strict=True):pr[i][col]=z
    ix=[i for i,m in enumerate(mask) if m]
    if CTRL in arms or NP in arms:query(ix,0,'ANR')
    if HYBRID in arms:query(ix,1,'AN')
    routes={}
    for arm in (PURE,HYBRID):
        if arm not in arms:continue
        if params is None:routes[arm]=needed(arm,stage,pr,mask)
        else:
            w=params[arm]
            routes[arm]=[i for i in ix if fact(arm,stage[i][2],pr[i][1],w)>=w['f']]
    accepted=sorted({i for v in routes.values() for i in v})
    if accepted:query(accepted,2,'AR')
    hybrid_rows=routes.get(HYBRID,[])
    if hybrid_rows:
        text=[ss[i] for i in hybrid_rows]
        for js,(a,b,c,d) in batches(text,enc.encode(text)):
            x=enc.embed(cuda(a),cuda(b))
            z=heads['time'](x,cuda(c)[:,:,2]>0)[:len(js)].tolist()
            for j,v in zip(js,z,strict=True):pr[hybrid_rows[j]][3]=v
            del x
    return pr,routes

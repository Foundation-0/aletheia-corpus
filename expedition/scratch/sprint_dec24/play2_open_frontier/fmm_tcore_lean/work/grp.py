import json
from common import *
acts=json.load(open(SRC+'actions.json'))
# each action: (a,b,c) images of basis vectors e_j for U,V,W as bytes
def lin(imgs):
    return tuple(span_img(imgs))
def span_img(imgs):
    out=[0]*256
    for x in range(256):
        v=0
        for j in range(8):
            if x>>j&1: v^=imgs[j]
        out[x]=v
    return out
gens=[tuple(tuple(span_img(m)) for m in g) for g in acts]
def comp(g,h): # apply h then g
    return tuple(tuple(g[i][h[i][x]] for x in range(256)) for i in range(3))
idt=tuple(tuple(range(256)) for _ in range(3))
seen={idt}; q=[idt]
while q:
    g=q.pop()
    for s in gens:
        h=comp(s,g)
        if h not in seen: seen.add(h); q.append(h)
print('group order',len(seen))
# orbits on X under U-part
U=[g[0] for g in seen]
orb=[]; done=set()
S=slices(0); R=[mrank(mat(S,x)) for x in range(256)]
for x in range(1,256):
    if x in done: continue
    o={u[x] for u in U}; done|=o; orb.append((len(o),R[x]))
print(sorted(orb))

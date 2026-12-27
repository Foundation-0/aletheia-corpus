import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
from energy import *
M=M31
def add(d,x):
    t=[a+(x>>j&1) for j,a in enumerate(d)]
    return [t[j]%2+t[j-1]//2 for j in range(31)]
rng=Random(9)
vr=[random_words(rng,8,0) for _ in range(8)]; vb=random_words(rng,8)
for s in (0,1):
    r2=Random(s); pos=[r2.sample(range(31),4) for _ in vr]
    u=[sum((r[t]>>8*k&255)<<e for r,ps in zip(vr,pos) for e in ps)%M for t in range(8) for k in range(8)]
    y=[sum(dot(a,c) for a,c in zip(r,vb)) for r in vr]
    d=[1]*31; tr=[]
    for e in range(30,-1,-1):
        if e<30: d=d[-1:]+d[:-1]
        for yi,ps in zip(y,pos):
            if e in ps: d=add(d,M^yi)
        if e<8:
            for k in range(64):
                if vb[k//8]>>(8*(k%8)+e)&1: d=add(d,u[k])
    print(''.join(map(str,d[::-1])), sum(v<<j for j,v in enumerate(d))%M)

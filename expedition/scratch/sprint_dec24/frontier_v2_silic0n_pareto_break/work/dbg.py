import sys; sys.dont_write_bytecode=True; sys.path.insert(0,'../deliverable')
import energy as en
from energy import *
b=Bench('../work/sim',load('proof_tile'))
rng=Random(9); M=M31
def sim_alg(rows,x,pos):
    # pure integer model of the operation sequence
    u=[sum((r[t]>>8*k&255)<<e for r,ps in zip(rows,pos) for e in ps)%M for t in range(len(x)) for k in range(8)]
    y=[sum(dot(a,c) for a,c in zip(r,x)) for r in rows]
    D=0
    for e in range(30,-1,-1):
        if e<30: D=2*D%M
        for yi,ps in zip(y,pos):
            for q in ps:
                if q==e: D=(D+(M^yi))%M
        if e<8:
            for k in range(8*len(x)):
                if x[k//8]>>(8*(k%8)+e)&1: D=(D+u[k])%M
    return D
bad=0
for s in range(12):
    vr=[random_words(rng,8,0) for _ in range(8)]; vb=random_words(rng,8)
    r2=Random(s); pos=[r2.sample(range(31),4) for _ in vr]
    d,_,_=simulate(b,vr,vb,10,w=4,seed=s)
    print(s,d['verdict'],sim_alg(vr,vb,pos), d['adds'], 4*8+sum(bin(w).count('1') for w in vb))
print('---')
b.exe='./simdbg'
for s in (0,1):
    rng=Random(9)
    vr=[random_words(rng,8,0) for _ in range(8)]; vb=random_words(rng,8)
    r2=Random(s); pos=[r2.sample(range(31),4) for _ in vr]
    d,_,_=simulate(b,vr,vb,10,w=4,seed=s)
    print(s,d['verdict'],'y0',sum(dot(p,q) for p,q in zip(vr[0],vb)),'u0',sum((r[0]&255)<<e for r,ps in zip(vr,pos) for e in ps)%M31)

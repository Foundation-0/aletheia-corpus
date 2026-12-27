from fractions import Fraction as F
from math import comb
def lc(n,m): return comb(n-m+1,m) if n-m+1>=m else 0
def light(n,M):
    t=w=0
    for m in range(n+1):
        k=min(lc(n,m),M-t); t+=k; w+=k*m
        if t==M: return F(w,M)
for b in (8,16,24,32,64):
    M=1<<b; out=[]
    for n in range(b,8*b+1):
        ms=[m for m in range(n) if lc(n,m)>=M]
        if not ms: continue
        sy=light(n-2,M)   # strobe shielded: n-2 data + shield + strobe = n
        out.append((n,ms[0],None if sy is None else round(float(sy)+1,4), sy is None or ms[0]<sy+1))
    print(b,'feasible n',out[0][0],'first',out[:6],'wins',sum(o[3] for o in out),'/',len(out))
print(float(light(65,1<<16)+1),float(light(25,1<<16)+1))

import sys,time
from coset import Coset, solve
S=Coset('../deliverable/data/seeds/optf444.fac')
A,B,C=S.A,S.B,S.C
def pos(mode,i,m):
    if mode==1: return S.idx(i,m//C,m%C)
    if mode==2: return S.idx(m//C,i,m%C)
    return S.idx(m//B,m%B,i)
def vec_gens(mode,p):
    out=[]
    for m in range(256):
        x=0
        for i in range(16):
            if (p>>i)&1: x|=1<<pos(mode,i,m)
        out.append(x)
    return out
cb=S.canon(S.b)
print('b weight',bin(S.b).count('1'))
for mode,p1,p2 in [(1,16,2184),(2,1,20480),(2,2,24576),(3,8,4128)]:
    gens=vec_gens(mode,p1)+vec_gens(mode,p2)
    r=solve([S.canon(g) for g in gens],cb)
    if r is None: print(mode,p1,p2,'infeasible'); continue
    c,kern=r
    print('mode',mode,'P=',p1,p2,'feasible, affine dim',len(kern))
# scheme factor vectors as ints
def toint(v): return sum(1<<i for i,x in enumerate(v) if x)
print('u_r', sorted(set(toint(u) for u in S.U)))
print('v_r', sorted(set(toint(v) for v in S.V)))
print('w_r', sorted(set(toint(w) for w in S.W)))

import itertools,sys,numpy as np
from scipy.optimize import linprog
D=int(sys.argv[1])
# corners: X:(XL,XR) R:(XR,ZR) Z:(ZL,ZR) L:(XL,ZL); variables lam[c][t1][t2], t1!=t2
var={};
def V(c,a,b): return var.setdefault((c,a,b),len(var))
for c in 'XRZL':
    for a in range(D):
        for b in range(D):
            if a!=b: V(c,a,b)
A=[];B=[]
def add(d,ub):
    r=np.zeros(len(var));
    for k,w in d: r[k]+=w
    A.append(r);B.append(ub)
eps=len(var)  # none
for c in 'XRZL':
    for p in itertools.permutations(range(D),4):
        f,g=p[:2],p[2:]
        blk= c=='X' and (max(f)<min(g) or min(f)>max(g))
        add([(V(c,a,b),1) for a in f for b in g], -1 if blk else 0)
for xl,xr,zl,zr in itertools.product(range(D),repeat=4):
    if xl==xr or zl==zr or xl==zl or xr==zr: continue
    if (xl<zl)!=(xr<zr): continue
    add([(V('X',xl,xr),-1),(V('R',xr,zr),-1),(V('Z',zl,zr),-1),(V('L',xl,zl),-1)],0)
n=len(var)
# minimize L1 norm
A=np.array(A);B=np.array(B)
c=np.ones(2*n)
r=linprog(c,A_ub=np.hstack([A,-A]),b_ub=B,bounds=[(0,None)]*(2*n),method='highs')
print('D',D,r.status,r.message, r.fun)
if r.status==0:
    x=r.x[:n]-r.x[n:]
    for ch in 'XRZL':
        print(ch);
        for a in range(D): print('   ',['%6.3f'%(x[var[ch,a,b]]) if a!=b else '  .   ' for b in range(D)])

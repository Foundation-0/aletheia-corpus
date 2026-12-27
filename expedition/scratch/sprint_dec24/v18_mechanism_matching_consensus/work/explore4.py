import importlib.util, itertools
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location("ck","mechanism_consensus_cert_checker.py");CK=importlib.util.module_from_spec(sp);sp.loader.exec_module(CK)
p4=[list(p) for p in itertools.permutations(range(4))]
def borda1(n):
  for P in itertools.combinations_with_replacement(p4,n):
    P=list(P);h=CK.outcome("borda",P,4)
    if h is None: continue
    for i in range(n):
      for l in p4:
        Q=P[:i]+[l]+P[i+1:];w=CK.outcome("borda",Q,4)
        if w is not None and P[i].index(w)<P[i].index(h): return P,i,l,h,w
for n in (2,3): print(n,borda1(n))
print(CK.outcome("plurality",[[0,1,2]]*3+[[1,0,2]]*2+[[2,1,0]]*2,3),CK.outcome("plurality",[[0,1,2]]*3+[[1,0,2]]*2+[[1,2,0]]*2,3))
# clarke examples
items=[(a,b) for b in range(3) for a in range(3)]  # owner of item1, item2
def bundle(i,both,one,two): return [both if (a,b)==(i,i) else one if a==i else two if b==i else F(0) for a,b in items]
V=[bundle(0,F(5),F(0),F(0)),bundle(1,F(3),F(3),F(0)),bundle(2,F(7,2),F(0),F(7,2))]
def show(V):
  x=max(range(len(V[0])),key=lambda x:CK.welfare(V,x)); print("best",x,CK.best(V,x),[str(CK.clarke_pay(V,x,i)) for i in range(len(V))]);return x
x=show(V);print(items[x])
W=[V[0],bundle(1,F(5),F(5),F(0)),bundle(2,F(5),F(0),F(5))]
W=[V[0],bundle(1,F(6),F(6),F(0)),bundle(2,F(6),F(0),F(6))]
show(W)
show([[F(0),F(3)],[F(2),F(0)],[F(2),F(0)]])
show([[F(4),F(0)],[F(0),F(2)]])
# rebate gain scan, 2 agents auction 4,2 share 1/2 agent 1 lie 3

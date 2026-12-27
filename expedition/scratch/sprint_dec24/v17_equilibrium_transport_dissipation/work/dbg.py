import sys, importlib.util, itertools
from fractions import Fraction as F
sp=importlib.util.spec_from_file_location("t",sys.argv[1]); t=importlib.util.module_from_spec(sp); sp.loader.exec_module(t)
draw=t.Random(11)
for _ in range(120):
    size=[[0]*4 for _ in range(4)]
    for i,j in [(0,1),(1,2),(2,3)]+[e for e in ((0,2),(0,3),(1,3)) if draw.below(2)]:
        size[i][j]=size[j][i]=1+draw.below(3)
    d,_=t.shortest(size)
    a=[draw.below(3) for _ in range(4)]; b=list(a)
    for _ in range(3):
        i,j=draw.below(4),draw.below(4)
        if b[i]>0: b[i],b[j]=b[i]-1,b[j]+1
    plan,u,v=t.cheapest(d,[F(x) for x in a],[F(x) for x in b])
    dual=sum(x*y for x,y in zip(u,a))+sum(x*y for x,y in zip(v,b))
    feas=all(u[i]+v[j]<=d[i][j] for i in range(4) for j in range(4))
    marg=[sum(r) for r in plan]==a and [sum(c) for c in zip(*plan)]==b
    if t.value(d,plan)!=dual or not feas or not marg: print("cheapest bad",a,b,plan,t.value(d,plan),dual,feas,marg); break
    if any(d[i][k]>d[i][j]+d[j][k] for i in range(4) for j in range(4) for k in range(4)): print("d bad",size,d); break
    top=int(max(max(r) for r in d))
    best=None
    for f in itertools.product(range(-top,top+1),repeat=3):
        f=(0,)+f
        if all(f[i]-f[j]<=d[i][j] for i in range(4) for j in range(4)):
            x=sum(f[i]*(a[i]-b[i]) for i in range(4)); best=x if best is None else max(best,x)
    if best!=t.value(d,plan): print("diff",a,b,best,t.value(d,plan),d); break

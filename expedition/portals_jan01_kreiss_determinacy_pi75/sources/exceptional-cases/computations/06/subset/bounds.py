"""Check input bounds and display the E8 rows supporting the dual and period tests."""
from pathlib import Path
import sys,json
base=Path(__file__).resolve().parent.parent
sys.path.insert(0, str(base))
from lie import *
assert __debug__ and n in (7,8)
if n==7:
    def input_ok(x):return -1<=x[0]<=15 and all(0<=t<=5 for t in x[1:])
    def vec(s):return tuple(map(int,s.split(',')))
    for line in (base/'complete.cert').read_text().splitlines():
        op,*args=line.split()
        if op in ('r','l'): assert input_ok(vec(args[0])),line
        if op=='r':assert vec(args[1]) in [w(i) for i in (7,1,2,6,77)]
        if op=='y':
            x=vec(args[2])
            assert sum(x[:6])<=2 and min(x[:6])>=0 and -17<=x[6]<=6
    print("E7 tensor, incidence and adjacent twist input bounds verified.")
    sys.exit()
from generate8 import *
def input_ok(x):return -8<=x[7]<=27 and all(0<=t<=7 for t in x[:7])
for name in ['period8.cert','single8.cert']:
    for line in (base/name).read_text().splitlines():
        op=json.loads(line)
        if name=='single8.cert':assert op[0] in 'krld'
        for tag,x,b in entries(op):
            if tag in ('r','l'): assert input_ok(x), line
            if tag=='r':assert b in (1,2,7,8,88)
    print(name,"tensor and adjacent twist input bounds verified.")
tests=[
 (5,777777,7,7777,-4,"8765423143542654317654234567"),
 (7,677777,3,22,-2,"87654231435426543176542"),
 (4,7777777,5,777,-3,"8765423143542654317654234567"),
 (6,6777777,2,5,-2,"8765423143542654317654234"),
 (3,66677,1,77,-2,"876542314354265431"),
 (2,22222,7,2,-1,"8765423143542654376542876543")]
for i,a,t,b,r,word in tests:
    x=twist(w(a),t)
    regular=[(y,z,m) for y in Q[i] for z,m in mul(dual(x),y).items() if bb(z)]
    (y,z,m),=regular
    assert y==twist(w(b),r) and m==1 and bb(z)==(O,len(word))
    u=add(z,rho)
    for j in word:
        assert u[int(j)-1]<0
        u=sr(u,int(j)-1)
    assert u==rho
    print("dual",i,label(x),[j for j in range(8) if support(x,j)],label(y),label(z),len(word))
S=set()
step=0
for line in (base/'period8.cert').read_text().splitlines():
    op=json.loads(line)
    if op[0]=='p':
        step+=1
        row=Counter()
        for src,lo,hi,c in op[2]:
            for x,m in members(src,S,1).items():
                if x in S:continue
                assert degree(x) in (lo,hi)
                row[x]+=Fraction(c)*m*(1 if degree(x)==lo else -2)
        assert all(a>=0 for a in row.values()) and any(a>0 for a in row.values())
        print("step",step,"inputs",len(op[2]),"positive",[(label(x),str(a)) for x,a in row.items() if a])
        S.update(x for x,a in row.items() if a)
    elif op[0]=='l':S.add(twist(tuple(op[1]),op[2]))
    else:S.update(members(op,S,1))
assert len(S)==1412 and all(twist(x,15) in S for x in Q[8])

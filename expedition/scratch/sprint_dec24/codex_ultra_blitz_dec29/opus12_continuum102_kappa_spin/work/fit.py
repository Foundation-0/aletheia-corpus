import json,math
from asym import solve
D={}
for f in ('res2.txt','res3.txt'):
    for l in open(f):
        r=json.loads(l); k=(r['a'],r['Q'],float('%.6g'%r['X']))
        if k not in D or r['m']>D[k]['m']: D[k]=r
T={(.3,0.):(-.00413772,34.0707735),(.6,0.):(-.04421158,22.4629126),(.9,0.):(-.26726298,19.8533949),(.3,.5):(.0691472,.1102883),(.6,.5):(.02924178,.6456217)}
for (a,Q),(S,C) in T.items():
    X=[1e4,1e5,1e6,1e7,1e8]; k=[D[a,Q,x]['kappa'] for x in X]; L=[math.log(x) for x in X]; e=[x**-.5 for x in X]
    s5=solve([[1,l,E,E*l,E*E] for l,E in zip(L,e)],k); s4=solve([[1,l,E,E*l] for l,E in zip(L[1:],e[1:])],k[1:])
    b=[x-S*l for x,l in zip(k,L)]; c4=solve([[1,E,E*l,E*E] for l,E in zip(L[1:],e[1:])],b[1:])
    print(a,Q,"derived S=%.5f C=%.5f | 5-par S=%.5f C=%.5f | 4-par S=%.5f C=%.5f | S fixed: C=%.5f"%(S,C,s5[1],s5[0],s4[1],s4[0],c4[0]),[round(x-C-S*l,6) for x,l in zip(k,L)])

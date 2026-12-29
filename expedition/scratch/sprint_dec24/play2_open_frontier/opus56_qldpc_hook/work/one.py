from lib import *
import sys
nm,u,v=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
m=GR.get(nm) or abel(*map(int,nm[1:].split('x')));n=len(m)
E=tbga(m,(0,u),(0,v))
def ed(g,l): return g*8+dict(XL0=0,ZR0=1,XL1=2,ZR1=3,XR0=4,ZL0=5,XR1=6,ZL1=7)[l]
def block(D,X,Z=(),keep=None):
    sc=Sched(E,D)
    for k,gs in(('X',X),('Z',Z)):
      for g in gs:
        x=[ed(g,k+l) for l in('L0','L1','R0','R1')]
        sc.nv+=1;o=sc.nv
        for i in x[:2]:
            for j in x[2:]:
                b=sc.b(i,j); sc.s.add_clause([-o,b]); sc.s.add_clause([o,-b])
    return sc.solve() is not None
print(nm,u,v,'products',len({m[a][b] for a in(0,u) for b in (0,v)}),'one X check:',[block(D,[0]) for D in (4,5,6)],'all X',[block(D,range(n)) for D in (4,5,6)],'one X, one Z',[block(D,[0],[h]) for D in (5,) for h in range(min(n,6))],flush=True)

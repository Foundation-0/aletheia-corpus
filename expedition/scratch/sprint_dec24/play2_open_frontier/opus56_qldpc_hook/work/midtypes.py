from lib import *
import sys
nm,u,v=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
m=GR.get(nm) or abel(*map(int,nm[1:].split('x')));n=len(m)
E=tbga(m,(0,u),(0,v))
S={k:Side(E,k) for k in 'XZ'};d=S['X'].dist()[0]
# edge order in tbga for each g: XL0 ZR0 XL1 ZR1 XR0 ZL0 XR1 ZL1
def ed(g,l): return g*8+dict(XL0=0,ZR0=1,XL1=2,ZR1=3,XR0=4,ZL0=5,XR1=6,ZL1=7)[l]
T={'LL':('L0','L1'),'par':('L0','R0'),'cross':('L0','R1')}
for k in 'XZ':
    for t,p in T.items():
        ex=[]
        for g in range(n):
            vec=0
            for l in p: vec^=1<<S[k].ix[E[ed(g,k+l)][2]]
            ex.append((g,vec))
        print(nm,(u,v),f'n={2*n} d={d}',k,t,'uniform hook distance',S[k].dist(ex)[0], 'one hook + data',min(S[k].dist([x])[0] for x in ex))
def block(D,kinds='XZ'):
    sc=Sched(E,D)
    for g in range(n):
        for k in kinds:
            x=[ed(g,k+l) for l in('L0','L1','R0','R1')]
            sc.s.add_clause; o=sc.nv+1; sc.nv+=1
            for i in x[:2]:
                for j in x[2:]:
                    b=sc.b(i,j); sc.s.add_clause([-o,b]); sc.s.add_clause([o,-b])
    return sc.solve() is not None
print(nm,'block-ordered schedulable at 4,5,6:',[block(D) for D in (4,5,6)],'X only',[block(D,'X') for D in (4,5,6)],flush=True)

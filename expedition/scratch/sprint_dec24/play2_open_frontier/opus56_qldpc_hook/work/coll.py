from lib import *
E=tbga(GR['Z4'],(0,1,2),(0,1,2)); S=Sched(E,6); r=S.s.solve(); print(r)
M=set(x for x in S.s.get_model() if x>0)
tau=[next(t for t in range(6) if S.v(i,t) in M) for i in range(len(E))]
import collections
m=GR['Z4']; print(m)
i=0;tab=collections.defaultdict(lambda:[None]*4)
for g in range(4):
    for s in range(3):
        tab['xl',s][g]=tau[i];i+=1;tab['zr',s][g]=tau[i];i+=1
    for t in range(3):
        tab['xr',t][g]=tau[i];i+=1;tab['zl',t][g]=tau[i];i+=1
print(dict(tab))

import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/scratch_work')
from search import *
S=lambda l:' '.join(str(x) for x in l)
lines=((0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)); p=(4, 1, -1, -1, -3)
C=[F(1),F(2),F(3),F(1),F(3,2),F(1),F(1),F(1)]
b=[F(1)]*8; n=5
on=[True]*8; v=solve(n,lines,b,on,p); print('v0',S(v),'| f',S(flows(lines,b,on,v)))
on[4]=False
while True:
    v=solve(n,lines,b,on,p)
    if v is None: print('blackout', [e for e in range(8) if on[e]]); break
    f=flows(lines,b,on,v); o=[e for e in range(8) if on[e] and abs(f[e])>C[e]]
    print('v',S(v),'| f',S(f),'| over',o)
    for e in o:on[e]=False
# worst post outage flow per line
worst=[abs(x) for x in flows(lines,b,[True]*8,solve(n,lines,b,[True]*8,p))]
for l in range(8):
    on=[e!=l for e in range(8)]; v=solve(n,lines,b,on,p); f=flows(lines,b,on,v)
    print(l,S(f))
    worst=[max(a,abs(x)) for a,x in zip(worst,f)]
print('needed',S(worst))

import sys; sys.path.insert(0,'[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v14_grid_resilience_braess_n1/scratch_work')
from search import *
n=5
allp=[(i,j) for i in range(n) for j in range(i+1,n)]
levels=[F(1),F(3,2),F(2),F(5,2),F(3),F(4)]
best=[]
for m in (6,7,8):
  for lines in combinations(allp,m):
    for p in [(4,0,-1,0,-3),(4,-1,0,0,-3),(5,-1,-1,0,-3),(4,1,-1,-1,-3),(6,-1,-1,-1,-3),(3,2,-1,-1,-3),(4,2,-1,-2,-3)]:
        b=[F(1)]*m; on=[True]*m
        v=solve(n,lines,b,on,p)
        if v is None: continue
        f=flows(lines,b,on,v)
        if any(x==0 for x in f): continue
        for marg in (F(11,10),F(6,5),F(5,4),F(4,3)):
            C=[next((c for c in levels if c>=marg*abs(x)),None) for x in f]
            if None in C: continue
            for l in range(m):
                r=cascade(n,lines,b,C,p,l)
                if r and r[1] and all(len(o)==1 for o in r[0]) and len(r[0])>=3:
                    den=max(x.denominator for x in f)
                    best.append((-len(r[0]),den,-marg,lines,p,[str(c) for c in C],l,r[0],[str(x) for x in f]))
best.sort(key=lambda t:(t[0],t[1],t[2]))
print(len(best))
for x in best[:14]: print(*x)

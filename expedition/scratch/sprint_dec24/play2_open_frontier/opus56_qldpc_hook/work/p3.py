from lib import *
import sys
# 2BGA m=n=2 codes over Z_N / small groups : code d vs best hook distance at depth 4,5,6
seen=set()
for nm in sys.argv[1:]:
    m=GR.get(nm) or abel(*map(int,nm[1:].split('x')));n=len(m)
    for u in range(1,n):
        for v in range(u,n):
            E=tbga(m,(0,u),(0,v)); X=Side(E,'X');Z=Side(E,'Z')
            if X.k==0: continue
            d=X.dist()[0];dz=Z.dist()[0]
            if min(d,dz)<3: continue
            row=[]
            for D in (4,5,6):
                for sides in (('X',),('X','Z')):
                    r=None
                    for t in range(d,0,-1):
                        s,it=best(E,D,t,sides,3000)
                        if s=='cap': r=('?',t);break
                        if s: r=t;break
                    row.append((D,len(sides),r))
                if row[-1][2]==d: break
            key=(nm,X.n,X.k,d,dz,tuple(row))
            if key in seen: continue
            seen.add(key); print(nm,(u,v),f'[[{X.n},{X.k},{d}/{dz}]]',row,flush=True)

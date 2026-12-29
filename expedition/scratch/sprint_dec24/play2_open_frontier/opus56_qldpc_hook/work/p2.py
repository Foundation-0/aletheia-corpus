from lib import *
for nm in ['Z2x2','Z4','Z5','Z6','S3','Z2x4','Z8','D4','Q8','A4']:
    m=GR[nm];n=len(m);res=collections.Counter()
    for u in range(1,n):
        for v in range(1,n):
            if u==v or m[u][v]==0: continue
            E=twin(m,(0,u),(0,v)); S=Side(E,'X');d0=S.dist()[0];
            if len(res)>0 and sum(res.values())>=12: continue
            row=[d0,Side(E,'Z').dist()[0],S.n,S.k]
            for D in (4,5,6,7):
                a=Sched(E,D).solve() is not None
                x=best(E,D,2,('X',))[0] is not None if a else False
                b=best(E,D,2)[0] is not None if a else False
                row.append((D,a,x,b))
                if b: break
            res[tuple(row)]+=1
    print(nm)
    for r,c in res.items(): print('   ',c,r,flush=True)

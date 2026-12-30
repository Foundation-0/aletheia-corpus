import itertools as it
def solve(m,dist=3):
    edges=sorted(set(tuple(sorted([i,j%m])) for i in range(m) for j in [i+1,i+dist-1])+set()) if False else list(it.combinations(range(m+1),2))
    edges=[(i,j) for i,j in edges if j==m or min(j-i,m+i-j) in [1,dist-1]]
    rows=[set(a for a,(i,j) in enumerate(edges) if i==v or j==v) for v in range(m)]
    cycles=[set(s)for s in it.combinations(range(len(edges)),5) if all(len(set(s)&r)%2==0 for r in rows)]
    print(m,edges,'num cycles',len(cycles),flush=True)
    mandatory=set(range(len(edges)))
    def loop(opts,rows_,once,twice):
        if len(rows_)==m:
            if once|twice==mandatory and all(len(r&once)==1 for r in rows_):
                print('success',list(map(sorted,rows)), list(map(sorted,rows_)))
                return rows,rows_
            return
        openedges=mandatory-(once|twice)
        if len(openedges)>5*(m-len(rows_)):return
        if len(openedges):
            e=min(openedges,key=lambda e:sum(e in r for r in opts))
            cands=[r for r in opts if e in r]
        else:cands=opts[:]
        opts=opts[:]
        for r in cands:
            opts.remove(r)
            once2=once^r; twice2=twice|(once&r)
            if any(len(s&once2)<1 or len(s&once2)>m-len(rows_) for s in rows_+[r]):continue
            newopts=[s for s in opts if len(r&s)<=1 and not s&twice2]
            result=loop(newopts,rows_+[r],once2,twice2)
            if result:return result
    return loop(cycles,[],set(),set())
for m in [5,6,7]:
 solve(m)

import json,sys
from itertools import combinations
from ortools.sat.python import cp_model as cp
from pathlib import Path
def solve(n,z,perm):
    # orbit of a row permutation, respecting majority split
    k=7; v=14
    q=3*n//13
    j=(n%26)//4
    corr=(n%26)%4==1
    m=n//26*6+j
    d=[n//2+(i<7)*(n%2) for i in range(14)]
    seen=set(); orbits=[]
    for s in combinations(range(v),k):
        c=sum(1<<i for i in s)
        if c in seen: continue
        orb=[]
        while c not in seen:
            seen.add(c);orb.append(c)
            c=sum(1<<perm[i] for i in range(v) if c>>i&1)
        orbits.append(orb)
    model=cp.CpModel()
    y=[model.new_int_var(0,min(4,n//len(o)),str(i)) for i,o in enumerate(orbits)]
    model.add(sum(len(o)*x for o,x in zip(orbits,y))==n)
    def load(t): return sum(x*sum(c&t==t for c in o) for o,x in zip(orbits,y))
    for i in range(14):
        if perm[i]>=i: model.add(load(1<<i)==d[i])
    seen=set()
    for a,b in combinations(range(14),2):
        if (a,b) in seen: continue
        i,t=a,b
        while tuple(sorted((i,t))) not in seen:
            seen.add(tuple(sorted((i,t))))
            i,t=perm[i],perm[t]
        if not corr:
            lo=q+(n%2)*(b<7);hi=q+1-(n%2)*(a>=7)
        elif a<7<=b: lo=hi=m+int(j%2 and a==0 and b==7)
        else: lo=m-int(a>=7);hi=lo+1
        model.add_linear_constraint(load((1<<a)+(1<<b)),lo,hi)
    solver=cp.CpSolver()
    solver.parameters.max_time_in_seconds=3
    solver.parameters.num_workers=2
    status=solver.solve(model)
    print(n,z,len(y),solver.status_name(status),flush=True)
    if status in (cp.OPTIMAL,cp.FEASIBLE):
        cols=[c for o,x in zip(orbits,y) for c in o for _ in range(solver.value(x))]
        Path(f'orb_{n}.json').write_text(json.dumps(cols))
for slices in [[7],[6],[3,3],[5],[4,2],[3,2]]:
    def nxt(i):
        if i>=7:return 7+nxt(i-7)
        for k in slices:
            if i>=7-k:return (i-(7-k)+1)%k+(7-k)
        return i
    perm=list(range(14))
    for j in (0,7):
        p=7+j
        for k in slices:
            p-=k
            for i in range(k): perm[p+i]=p+(i+1)%k
    for n in [14,15,16,17,18,19,21,22,23,39,40,48]:
        if Path(f'orb_{n}.json').exists() or n in (21,39) and slices==[7]: continue
        solve(n,slices,perm)

import sys, itertools, json, time
from ortools.sat.python import cp_model
from law import law_profile
def solve(k,n,prof,timeout=60,workers=8,balanced=True):
    R=2*k
    types=[c for c in itertools.combinations(range(R),k)] if balanced else \
          [c for a in range(R+1) for c in itertools.combinations(range(R),a)]
    m=cp_model.CpModel()
    y=[m.NewIntVar(0,n,f"y{i}") for i in range(len(types))]
    m.Add(sum(y)==n)
    vals=sorted(prof)
    cnt={v:[] for v in vals}
    for i,j in itertools.combinations(range(R),2):
        red=[y[a] for a,c in enumerate(types) if i in c and j in c]
        blue=[y[a] for a,c in enumerate(types) if i not in c and j not in c]
        for lst in (red,blue):
            bs=[m.NewBoolVar("") for v in vals]
            m.AddExactlyOne(bs)
            m.Add(sum(lst)==sum(v*b for v,b in zip(vals,bs)))
            for v,b in zip(vals,bs): cnt[v].append(b)
    for v in vals: m.Add(sum(cnt[v])==prof[v])
    deg=[sum(y[a] for a,c in enumerate(types) if i in c) for i in range(R)]
    for i in range(R-1): m.Add(deg[i]>=deg[i+1])
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=timeout; s.parameters.num_workers=workers
    st=s.Solve(m)
    name=s.StatusName(st)
    cols=None
    if st in (cp_model.OPTIMAL,cp_model.FEASIBLE):
        cols=[types[a] for a in range(len(types)) for _ in range(s.Value(y[a]))]
    return name,cols
if __name__=="__main__":
    k=int(sys.argv[1]); ns=[int(x) for x in sys.argv[2].split(',')]
    bump=int(sys.argv[3]) if len(sys.argv)>3 else 0  # adjust c by bump (test c-1 infeasibility)
    to=float(sys.argv[4]) if len(sys.argv)>4 else 60
    for n in ns:
        prof,c=law_profile(k,n)
        if bump and c:
            lo=min(prof); hi=max(prof)
            prof=dict(prof)
            if lo in prof and prof.get(lo,0) and (min(prof)==sorted(prof)[0]) and len(prof)==3:
                # shift: remove one from extreme and one from opposite extreme of middle
                a,b,cc=sorted(prof)
                # deficit (q-1,q,q+1): c=#q-1 ; surplus (q,q+1,q+2): c=#q+2
                if prof[a]==c and abs(bump)==1 and (a+1)==b:
                    pass
        t0=time.time(); st,cols=solve(k,n,prof,timeout=to)
        print(f"k={k} n={n} c={c} prof={dict(sorted(prof.items()))} -> {st} ({time.time()-t0:.1f}s)",flush=True)
        if cols: print("  cols:", ' '.join(''.join(map(str,c)) for c in cols),flush=True)

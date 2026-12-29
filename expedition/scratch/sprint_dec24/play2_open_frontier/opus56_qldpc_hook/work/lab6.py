# label schedules of depth D for the twin, paired and hook-safe on both X and Z checks; also for 1x1 2BGA
import itertools
for D in (5,6):
    out=[]
    for X in itertools.permutations(range(D),4):   # (T,0),(F,0),(T,1),(F,1)
        o=sorted(range(4),key=lambda i:X[i])
        if set(o[:2]) in ({0,1},{2,3}): continue
        for Z in itertools.permutations(range(D),4):
            o=sorted(range(4),key=lambda i:Z[i])
            if set(o[:2]) in ({0,1},{2,3}): continue
            if any(X[2*s+r]==Z[2*t+r] for s in(0,1) for t in (0,1) for r in (0,1)): continue
            if all((X[2*s]<Z[2*t])==(X[2*s+1]<Z[2*t+1]) for s in (0,1) for t in (0,1)): out.append((X,Z))
    print(D,len(out),out[:6])

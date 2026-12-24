from pathlib import Path
from itertools import combinations
exec(Path('normal_oracle.py').read_text().split("if __name__")[0])
V=set(range(32))
subs={frozenset((0,))}
spaces=[]
for _ in range(3):
    subs={S|{x^v for x in S} for S in subs for v in V-S}
    spaces.append(subs)
def expand(holes,norm,floor=3):
    poss={}
    for q in holes:
        B={p^q for p,v in norm if not ((p^q)&v).bit_count()%2}
        poss[q]=[S for d in reversed(range(floor,4)) for S in spaces[d-1] if not S&B]
    print([len(a) for a in poss.values()],flush=True)
    def rec(opts,chosen):
        if not opts:return chosen
        p=min(opts,key=lambda p:len(opts[p]))
        for S in opts[p]:
            new={q:[T for T in opts[q] if p^q not in S&T] for q in opts if q!=p}
            a=rec(new,chosen+[(p,S)])
            if a:return a
    return rec(poss,[])
for holes in [set(range(8)),{*range(7),8}]:
    norm=cover(V-holes)
    print(norm,flush=True)
    print(expand(holes,norm),flush=True)
    print(expand(holes,norm,2),flush=True)

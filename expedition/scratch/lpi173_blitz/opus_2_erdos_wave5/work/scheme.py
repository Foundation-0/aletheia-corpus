import pulp, sys
from pnl3 import conf, bj
def run(N):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    info={}
    for e in ev:
        c,k=bj(e); info[e]=(k,c,(2**k-1)*c,(2**k+1)*c)
    Lpre={}
    for e in ev:
        Lpre.setdefault(info[e][2],[]).append(e)
    prob=pulp.LpProblem('s',pulp.LpMaximize)
    x={e:pulp.LpVariable(f'x{e}',cat='Binary') for e in ev}
    for i,e in enumerate(ev):
        for e2 in ev[i+1:]:
            if conf(e,e2): prob+=x[e]+x[e2]<=1
    blk={}  # blk[e]=1 iff some lower-level element in L(left slot of e) present
    l={};r={}
    for e in ev:
        a=info[e][2]; lower=[e2 for e2 in Lpre[a] if info[e2][0]<info[e][0]]
        blk[e]=pulp.LpVariable(f'b{e}',cat='Binary')
        for e2 in lower: prob+=blk[e]>=x[e2]
        prob+=blk[e]<=pulp.lpSum(x[e2] for e2 in lower) if lower else blk[e]==0
        l[e]=pulp.LpVariable(f'l{e}',cat='Binary'); r[e]=pulp.LpVariable(f'r{e}',cat='Binary')
        # l = x and not blk ; r = x and blk
        prob+=l[e]>=x[e]-blk[e]; prob+=l[e]<=x[e]; prob+=l[e]<=1-blk[e]
        prob+=r[e]>=x[e]+blk[e]-1; prob+=r[e]<=x[e]; prob+=r[e]<=blk[e]
        if info[e][3]>N: prob+=r[e]==0  # would be out of range -> separately flagged
    slots={}
    for e in ev:
        slots.setdefault(info[e][2],[]).append(l[e])
        slots.setdefault(info[e][3],[]).append(r[e])
    viol=[]
    for a,vs in slots.items():
        if len(vs)>=2:
            v=pulp.LpVariable(f'v{a}',cat='Binary'); viol.append(v)
            prob+=2*v<=pulp.lpSum(vs)
    # also check out-of-range right assignments
    oor=[]
    for e in ev:
        if info[e][3]>N:
            w=pulp.LpVariable(f'o{e}',cat='Binary'); oor.append(w)
            prob+=w<=x[e]; prob+=w<=blk[e]
    prob+=pulp.lpSum(viol)+pulp.lpSum(oor)
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    val=round(pulp.value(prob.objective) or 0)
    return val, sorted(e for e in ev if (x[e].value() or 0)>0.5)
for N in range(6,int(sys.argv[1])):
    v,A=run(N)
    if v>0: print("FAIL",N,v,A); break
print("end")

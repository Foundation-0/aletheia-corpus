import pulp, sys
def conf(x,y):
    if x>y: x,y=y,x
    d=y-x; return d>=2 and y%d==0
def check(N):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    od=list(range(1,N+1,2))
    prob=pulp.LpProblem('e',pulp.LpMaximize)
    x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in ev}
    z={a:pulp.LpVariable(f'z{a}',cat='Binary') for a in od}
    prob+=pulp.lpSum(x.values())-pulp.lpSum(z.values())
    for i,h in enumerate(ev):
        for h2 in ev[i+1:]:
            if conf(h,h2): prob+=x[h]+x[h2]<=1
        for a in od:
            if conf(h,a): prob+=z[a]>=x[h]
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return round(pulp.value(prob.objective))
for N in range(2,int(sys.argv[1])):
    v=check(N)
    if v>0: print("FAIL",N,v)
print("ok")

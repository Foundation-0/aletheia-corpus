import pulp, sys
def conf(x,y):
    if x>y: x,y=y,x
    d=y-x; return d>=2 and y%d==0
def oddpart(h):
    while h%2==0: h//=2
    return h
def check(N,valid=True):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    prob=pulp.LpProblem('e',pulp.LpMaximize)
    x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in ev}
    z={}
    for h in ev:
        b=oddpart(h)
        for g in range(3,b+1,2):
            if b%g==0:
                a=h-g
                if a not in z: z[a]=pulp.LpVariable(f'z{a}',cat='Binary')
                prob+=z[a]>=x[h]
    prob+=pulp.lpSum(x.values())-pulp.lpSum(z.values())
    if valid:
      for i,h in enumerate(ev):
        for h2 in ev[i+1:]:
            if conf(h,h2): prob+=x[h]+x[h2]<=1
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return round(pulp.value(prob.objective)), sorted(h for h in ev if x[h].value()>0.5)
for N in range(6,int(sys.argv[1])):
    v,H=check(N)
    if v>0: print("FAIL",N,v,H); break
print("done")

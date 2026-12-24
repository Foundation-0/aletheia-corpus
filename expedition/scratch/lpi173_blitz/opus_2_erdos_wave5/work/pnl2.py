import pulp, sys
from pnl import conf, oddnb
def test(N):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    prob=pulp.LpProblem('p',pulp.LpMinimize)
    x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in ev}
    prob+=pulp.lpSum(x.values())
    prob+=pulp.lpSum(x.values())>=1
    for i,h in enumerate(ev):
        for h2 in ev[i+1:]:
            if conf(h,h2): prob+=x[h]+x[h2]<=1
    for h in ev:
        for a in oddnb(h,N):
            prob+=pulp.lpSum(x[h2] for h2 in ev if h2!=h and conf(h2,a))>=x[h]
    st=prob.solve(pulp.PULP_CBC_CMD(msg=0))
    if pulp.LpStatus[st]=='Optimal': return sorted(h for h in ev if (x[h].value() or 0)>0.5)
for N in range(6,int(sys.argv[1])):
    r=test(N)
    if r: print("PNL FAILS",N,r); break
print("end")

import pulp, sys
from pnl3 import conf, oddnb, bj
def search(N,mode):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    for astar in range(3,N+1,2):
        nbE=[h for h in ev if conf(h,astar)]
        if len(nbE)<2: continue
        prob=pulp.LpProblem('p',pulp.LpMaximize)
        # allowed elements: those whose odd nbrs are all <= astar (mode max) or >= astar (mode min)
        if mode=='max': allowed=[h for h in ev if all(a<=astar for a in oddnb(h,N))]
        else: allowed=[h for h in ev if all(a>=astar for a in oddnb(h,N))]
        nbA=[h for h in nbE if h in allowed]
        if len(nbA)<2: continue
        x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in allowed}
        prob+=0
        prob+=pulp.lpSum(x[h] for h in nbA)>=2
        for i,h in enumerate(allowed):
            for h2 in allowed[i+1:]:
                if conf(h,h2): prob+=x[h]+x[h2]<=1
        st=prob.solve(pulp.PULP_CBC_CMD(msg=0))
        if pulp.LpStatus[st]=='Optimal':
            return astar,sorted(h for h in allowed if (x[h].value() or 0)>0.5)
    return None
mode=sys.argv[1]
for N in range(6,int(sys.argv[2])):
    r=search(N,mode)
    if r: print("FAIL",mode,N,r); break
print("end",mode)

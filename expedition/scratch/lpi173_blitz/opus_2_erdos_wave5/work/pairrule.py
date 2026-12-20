import pulp, sys
from pnl3 import conf, bj, oddnb
KEYS={
 'maxg':lambda e,a:(abs(a-e),a),
 'maxg_mina':lambda e,a:(abs(a-e),-a),
 'ming':lambda e,a:(-abs(a-e),a),
 'maxa':lambda e,a:(a,abs(a-e)),
 'mina':lambda e,a:(-a,abs(a-e)),
 'maxratio':lambda e,a:(abs(a-e)*10**6//e, a),
 'maxa_over_g':lambda e,a:(-(a//abs(a-e)), a),
}
def search(N,key):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    nb={e:sorted(oddnb(e,N)) for e in ev}
    for es in ev:
        for a_s in nb[es]:
            k=key(es,a_s)
            if any(key(es,a)>k for a in nb[es] if a!=a_s): continue
            others=[e for e in ev if e!=es and not conf(e,es) and all(key(e,a)<k for a in nb[e])]
            rivals=[e for e in others if conf(e,a_s)]
            if not rivals: continue
            prob=pulp.LpProblem('p',pulp.LpMaximize)
            x={e:pulp.LpVariable(f'x{e}',cat='Binary') for e in others}
            prob+=0
            prob+=pulp.lpSum(x[e] for e in rivals)>=1
            for i,e in enumerate(others):
                for e2 in others[i+1:]:
                    if conf(e,e2): prob+=x[e]+x[e2]<=1
            st=prob.solve(pulp.PULP_CBC_CMD(msg=0))
            if pulp.LpStatus[st]=='Optimal':
                return es,a_s,sorted(e for e in others if (x[e].value() or 0)>0.5)
    return None
name=sys.argv[1]
for N in range(6,int(sys.argv[2])):
    r=search(N,KEYS[name])
    if r: print("FAIL",name,N,r); sys.exit()
print("OK",name)

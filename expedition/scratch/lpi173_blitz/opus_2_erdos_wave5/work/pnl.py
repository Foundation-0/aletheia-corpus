import pulp, sys
def conf(x,y):
    if x>y: x,y=y,x
    d=y-x; return d>=2 and y%d==0
def op(h):
    while h%2==0: h//=2
    return h
def oddnb(h,N):
    b=op(h); out=set()
    for g in range(3,b+1,2):
        if b%g==0:
            for a in (h-g,h+g):
                if 1<=a<=N: out.add(a)
    return out
def fails(N,hstar,rule):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    if rule=='max': others=[h for h in ev if h<hstar]
    elif rule=='min': others=[h for h in ev if h>hstar]
    elif rule=='maxodd': others=[h for h in ev if h!=hstar and (op(h)<op(hstar) or (op(h)==op(hstar)))]
    elif rule=='minodd': others=[h for h in ev if h!=hstar and (op(h)>op(hstar) or (op(h)==op(hstar)))]
    others=[h for h in others if not conf(h,hstar)]
    prob=pulp.LpProblem('p',pulp.LpMaximize)
    x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in others}
    prob+=0
    for i,h in enumerate(others):
        for h2 in others[i+1:]:
            if conf(h,h2): prob+=x[h]+x[h2]<=1
    for a in oddnb(hstar,N):
        nb=[x[h] for h in others if conf(h,a)]
        if not nb: return None
        prob+=pulp.lpSum(nb)>=1
    st=prob.solve(pulp.PULP_CBC_CMD(msg=0))
    if pulp.LpStatus[st]=='Optimal': return sorted(h for h in others if (x[h].value() or 0)>0.5)
    return None
if __name__=='__main__':
  pass

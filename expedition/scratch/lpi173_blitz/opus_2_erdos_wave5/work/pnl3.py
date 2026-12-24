import pulp, sys
def conf(x,y):
    if x>y: x,y=y,x
    d=y-x; return d>=2 and y%d==0
def bj(h):
    j=0
    while h%2==0: h//=2; j+=1
    return h,j
def oddnb(h,N):
    b,_=bj(h); out=set()
    for g in range(3,b+1,2):
        if b%g==0:
            for a in (h-g,h+g):
                if 1<=a<=N: out.add(a)
    return out
KEYS={
 'minj_maxb':lambda h:(-bj(h)[1],bj(h)[0]),
 'minj_minb':lambda h:(-bj(h)[1],-bj(h)[0]),
 'maxj_maxb':lambda h:(bj(h)[1],bj(h)[0]),
 'maxj_minb':lambda h:(bj(h)[1],-bj(h)[0]),
 'minj_max':lambda h:(-bj(h)[1],h),
 'minj_min':lambda h:(-bj(h)[1],-h),
 'maxb_minj':lambda h:(bj(h)[0],-bj(h)[1]),
 'minb_minj':lambda h:(-bj(h)[0],-bj(h)[1]),
}
def fails(N,hstar,key):
    ev=[h for h in range(2,N+1,2) if h&(h-1)]
    k=key(hstar)
    others=[h for h in ev if h!=hstar and key(h)<k and not conf(h,hstar)]
    nbs=oddnb(hstar,N)
    prob=pulp.LpProblem('p',pulp.LpMaximize)
    x={h:pulp.LpVariable(f'x{h}',cat='Binary') for h in others}
    prob+=0
    for a in nbs:
        nb=[x[h] for h in others if conf(h,a)]
        if not nb: return None
        prob+=pulp.lpSum(nb)>=1
    for i,h in enumerate(others):
        for h2 in others[i+1:]:
            if conf(h,h2): prob+=x[h]+x[h2]<=1
    st=prob.solve(pulp.PULP_CBC_CMD(msg=0))
    if pulp.LpStatus[st]=='Optimal': return sorted(h for h in others if (x[h].value() or 0)>0.5)
    return None
if __name__=='__main__':
    name=sys.argv[1]; NM=int(sys.argv[2]); key=KEYS[name]
    for N in range(6,NM):
        for hstar in [h for h in range(2,N+1,2) if h&(h-1)]:
            r=fails(N,hstar,key)
            if r is not None: print("FAIL",name,N,hstar,r); sys.exit()
    print("OK",name,NM)

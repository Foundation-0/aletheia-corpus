import pulp, sys
def F(N):
    L=N.bit_length()-1; return (N+1)//2+(L+1)//2
def cliques(N, allow_pow3=False, allow_ee=False):
    C=set()
    for x in range(1,N+1): C.add((x,))
    for g in range(3,N+1,2):
        for u in range(1,N//g+1,2):
            a=u*g
            if u>=3: C.add(tuple(sorted((a,a-g))))
            if a+g<=N:
                C.add(tuple(sorted((a,a+g))))
                if u>=3: C.add(tuple(sorted((a-g,a,a+g))))
    p=2
    while 2*p<=N: C.add((p,2*p)); p*=2
    if allow_pow3:
        p=2
        while 2*p<=N: C.add((p,3*p//2,2*p)) if p>=4 else None; p*=2
    return list(C)
def solve(N,**kw):
    C=cliques(N,**kw)
    prob=pulp.LpProblem('c',pulp.LpMinimize)
    y=[pulp.LpVariable(f'y{i}',cat='Binary') for i in range(len(C))]
    prob+=pulp.lpSum(y)
    cov={v:[] for v in range(1,N+1)}
    for i,c in enumerate(C):
        for v in c: cov[v].append(y[i])
    for v in cov: prob+=pulp.lpSum(cov[v])==1
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return round(pulp.value(prob.objective)), [C[i] for i in range(len(C)) if y[i].value()>0.5]
if __name__=='__main__':
    bad=[]
    for N in range(2,int(sys.argv[1])):
        v,_=solve(N)
        if v!=F(N): bad.append((N,v,F(N)))
    print(bad[:30],len(bad))

import networkx as nx, pulp, sys
def G(N):
    g=nx.Graph(); g.add_nodes_from(range(1,N+1))
    for a in range(1,N+1):
        for b in range(a+2,N+1):
            if b%(b-a)==0: g.add_edge(a,b)
    return g
def F(N):
    L=N.bit_length()-1; return (N+1)//2+(L+1)//2
def solve(N,integer=True):
    g=G(N); cl=list(nx.find_cliques(g))
    prob=pulp.LpProblem('c',pulp.LpMinimize)
    y=[pulp.LpVariable(f'y{i}',0,1,pulp.LpInteger if integer else pulp.LpContinuous) for i in range(len(cl))]
    prob+=pulp.lpSum(y)
    for v in g.nodes: prob+=pulp.lpSum(y[i] for i,c in enumerate(cl) if v in c)>=1
    prob.solve(pulp.PULP_CBC_CMD(msg=0))
    return pulp.value(prob.objective), [sorted(cl[i]) for i in range(len(cl)) if y[i].value()>0.5]
if __name__=='__main__':
    res=[]
    for N in range(2,int(sys.argv[1])):
        th,_=solve(N); lp,_=solve(N,False)
        if round(th)!=F(N) or abs(lp-F(N))>1e-6: res.append((N,F(N),th,round(lp,3)))
    print(res)

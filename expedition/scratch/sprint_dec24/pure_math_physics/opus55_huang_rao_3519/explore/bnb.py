# exact feasibility: exists intersecting F ⊆ C([n],k), shifted on outside points {k+2..n-1}, with d_i >= t for all i in T={0..k+1}?
import sys
from math import comb
from itertools import combinations
sys.setrecursionlimit(100000)
def solve(k,n,t,verbose=False):
    Tn=k+2
    sets=list(combinations(range(n),k)); N=len(sets)
    masks=[sum(1<<x for x in s) for s in sets]; idx={m:i for i,m in enumerate(masks)}
    dis=[[j for j in range(N) if masks[i]&masks[j]==0] for i in range(N)]
    # shift implications: A in F => S_ij(A) in F for outside i<j (j in A, i not in A)
    up=[[] for _ in range(N)]   # up[a]: sets forced in when a in
    down=[[] for _ in range(N)] # down[b]: sets forced out when b out
    out=list(range(Tn,n))
    for a in range(N):
        for i in out:
            for j in out:
                if i<j and (masks[a]>>j&1) and not (masks[a]>>i&1):
                    b=idx[masks[a]^(1<<j)^(1<<i)]
                    up[a].append(b); down[b].append(a)
    contain=[[a for a in range(N) if masks[a]>>i&1] for i in range(Tn)]
    state=[0]*N  # 0 undecided, 1 in, -1 out
    ub=[len(contain[i]) for i in range(Tn)]  # in + undecided containing i
    trail=[]
    def setv(a,v):
        state[a]=v; trail.append(a)
        if v==-1:
            for x in sets[a]:
                if x<Tn: ub[x]-=1
    def propagate(q):
        while q:
            a,v=q.pop()
            if state[a]==v: continue
            if state[a]==-v: return False
            setv(a,v)
            if v==1:
                for b in dis[a]:
                    if state[b]==1: return False
                    if state[b]==0: q.append((b,-1))
                for b in up[a]: q.append((b,1))
            else:
                for b in down[a]: q.append((b,-1))
        for i in range(Tn):
            if ub[i]<t: return False
        return True
    def undo(mark):
        while len(trail)>mark:
            a=trail.pop()
            if state[a]==-1:
                for x in sets[a]:
                    if x<Tn: ub[x]+=1
            state[a]=0
    nodes=[0]
    def cnt_in(i): return sum(1 for a in contain[i] if state[a]==1)
    def dfs():
        nodes[0]+=1
        # choose T point with smallest slack among those with in-count < t
        best=None
        for i in range(Tn):
            c=cnt_in(i)
            if c>=t: continue
            sl=ub[i]-t
            if best is None or sl<best[0]: best=(sl,i)
        if best is None: return True
        i=best[1]
        # branch: pick undecided set containing i with most T-points
        cands=[a for a in contain[i] if state[a]==0]
        a=max(cands,key=lambda a:(sum(1 for x in sets[a] if x<Tn),-len(dis[a])))
        for v in (1,-1):
            mark=len(trail)
            if propagate([(a,v)]):
                if dfs(): return True
            undo(mark)
        return False
    ok=dfs()
    F=[sets[a] for a in range(N) if state[a]==1] if ok else None
    return ok,nodes[0],F
if __name__=='__main__':
    k,n=int(sys.argv[1]),int(sys.argv[2])
    D=comb(n-2,k-2)
    t=int(sys.argv[3]) if len(sys.argv)>3 else D+1
    ok,nodes,F=solve(k,n,t)
    print('k=%d n=%d target=%d D=%d feasible=%s nodes=%d'%(k,n,t,D,ok,nodes))
    if F: print(F)

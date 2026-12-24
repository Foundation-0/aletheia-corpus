"""Exact check of F*W_i <= e_i/2 (ball switching) on vertex-transitive graphs, uniform weights.
Vertex-transitivity gives stationarity by averaging a minimum cut over the group."""
from fractions import Fraction as Q
from itertools import combinations
from collections import deque
def odd_girth(n,adj):
    best=10**9
    for s in range(n):
        d={(s,0):0};q=deque([(s,0)])
        while q:
            v,p=q.popleft()
            for u in adj[v]:
                if (u,1-p) not in d: d[(u,1-p)]=d[(v,p)]+1;q.append((u,1-p))
        best=min(best,d.get((s,1),10**9))
    return best
def D2(n,adj):
    # Gray code over cuts with vertex n-1 fixed
    side=[0]*n; E=sum(map(len,adj))//2; mono=E; best=E
    for g in range(1,1<<(n-1)):
        v=(g&-g).bit_length()-1
        same=sum(side[u]==side[v] for u in adj[v]); mono+=len(adj[v])-2*same; side[v]^=1
        if mono<best: best=mono
    return best
def test(name,n,adj):
    og=odd_girth(n,adj)
    if og>10**8: return None
    k=(og-1)//2; F=Q(D2(n,adj),n*n)
    dist=[-1]*n;dist[0]=0;q=deque([0])
    while q:
        v=q.popleft()
        for u in adj[v]:
            if dist[u]<0: dist[u]=dist[v]+1;q.append(u)
    worst=0
    for i in range(k):
        W=Q(sum(0<=d<=i for d in dist),n)
        e=sum(1 for v in range(n) for u in adj[v] if dist[v]==i and dist[u]==i+1)
        r=F*W/(Q(e,2*n*n)); worst=max(worst,r)
        assert r<=1,(name,i,r)
    assert F<=Q(2,k*k) and F*(2*k+1)**2<=1,(name,F,k)
    return og,F,worst
cnt=0;top=[]
for n in range(5,18):
    for r in range(1,4):
        for S in combinations(range(1,n//2+1),r):
            adj=[sorted({(v+s)%n for s in S}|{(v-s)%n for s in S}) for v in range(n)]
            # connected only
            seen={0};st=[0]
            while st:
                for u in adj[st.pop()]:
                    if u not in seen: seen.add(u);st.append(u)
            if len(seen)<n or n>15 and r==3: continue
            og=odd_girth(n,adj)
            if og<5 or og>n: continue
            t=test((n,S),n,adj)
            if t: cnt+=1; top.append((float(t[1]*t[0]**2),n,S,t[0],str(t[1]),str(t[2])))
print("graphs tested",cnt); top.sort(reverse=True)
seen=set()
for t in top:
    if t[3] not in seen or t[0]<1: 
        print(t); seen.add(t[3])
    if len(seen)>8 : break

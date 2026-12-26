"""Universal finite upper via reset rounds and exact residual BFS."""
from itertools import permutations,combinations
from collections import deque,Counter
import json,random

def trees(n):
    # Rooted unordered trees by adjoining one leaf, quotient by all rerootings.
    items={():[]}
    for v in range(1,n):
        nxt={}
        for E in items.values():
            for j in range(v):
                edges=E+[(v,j)]
                adj=[[] for _ in range(v+1)]
                for x,y in edges:adj[x].append(y);adj[y].append(x)
                def enc(i,p):return tuple(sorted(enc(k,i) for k in adj[i] if k!=p))
                nxt[min(enc(i,-1) for i in range(v+1))]=edges
        items=nxt
    return list(items.values())

def kernels(n):
    def gen(x,r):
        if len(x)==n:
            if r<n:yield x,r
        else:
            for i in range(r+1):yield from gen(x+[i],max(r,i+1))
    yield from gen([],0)

def moves(n,E):
    return [[s^(1<<a)^(1<<b) for a,b in E if (s>>a^s>>b)&1] for s in range(1<<n)]

def length(adj,f,full):
    # Reverse BFS. The first full inverse image gives the shortest word.
    q=deque(1<<i for i in range(len(f)))
    dist=[-1]*(full+1)
    for x in q:dist[x]=0
    columns=[0]*len(f)
    for i,j in enumerate(f):columns[j]|=1<<i
    while q:
        s=q.popleft()
        t=s
        y=0
        while t:
            y|=columns[(t&-t).bit_length()-1]
            t&=t-1
        if y==full:return dist[s]+1
        for z in adj[s]+[y]:
            if z and dist[z]<0:dist[z]=dist[s]+1;q.append(z)
    raise ArithmeticError()

def check(n):
    full=(1<<n)-1
    vertices=range(n)
    subsets=[[s for s in range(1,full+1) if s.bit_count()==r] for r in range(n+1)]
    pairs=[(i,j,(1<<i)|(1<<j)) for i,j in combinations(vertices,2)]
    ranges={s:[[],[]]+[[t for t in subsets[r] if s&t==t] for r in range(2,s.bit_count()+1)] for s in range(1,full)}
    blocks=list(kernels(n))
    counts=Counter()
    worst=0
    import math
    for E in trees(n):
        adj=moves(n,E)
        cache={}
        for i,j,pair in pairs:
            d=[100]*(full+1)
            q=deque(x for x in range(full+1) if x&pair==pair)
            for x in q:d[x]=0
            while q:
                s=q.popleft()
                for z in adj[s]:
                    if d[z]>d[s]+1:d[z]=d[s]+1;q.append(z)
            cache[pair]=d
        for k,r in blocks:
            coll=[cache[b] for i,j,b in pairs if k[i]==k[j]]
            d=coll[0] if len(coll)==1 else list(map(min,zip(*coll)))
            for R in subsets[r]:
                bound=r+sum(max(map(d.__getitem__,ss)) for ss in ranges[R][2:])
                if bound<=n*(n+1)//2-2:
                    counts['round_bound']+=math.factorial(r)
                    continue
                for a in permutations(i for i in vertices if R>>i&1):
                    f=[a[j] for j in k]
                    value=length(adj,f,full)
                    worst=max(worst,value)
                    counts['bfs']+=1
                    if value>n*(n+1)//2-2:raise ArithmeticError((n,E,f,value))
        print(n,E,counts,worst,flush=True)
    if sum(counts.values())!=len(trees(n))*(n**n-math.factorial(n)):raise ArithmeticError()
    path=length(moves(n,[(i,i+1) for i in range(n-1)]),[1]+list(range(1,n)),full)
    return dict(n=n,trees=len(trees(n)),counts=counts,max_residual=worst,path=path)

if __name__=='__main__':
    results=[check(n) for n in range(3,8)]
    rng=random.Random(27195)
    for n in [7,8]:
        hist=Counter()
        for j in range(300):
            E=[(i,i+1) for i in range(n-1)]
            if j%2:E[-1]=(rng.randrange(n-2),n-1)
            f=[1]+list(range(1,n))
            a,b=rng.sample(range(n),2)
            f[a],f[b]=f[b],f[a]
            hist[length(moves(n,E),f,(1<<n)-1)]+=1
        results.append(dict(n=n,randomized=hist))
    print(json.dumps(results))
    with open('CERNY_CHECK.json','w') as f:json.dump(results,f,indent=1)

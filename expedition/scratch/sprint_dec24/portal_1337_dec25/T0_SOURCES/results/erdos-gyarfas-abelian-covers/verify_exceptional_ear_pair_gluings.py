from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict, Counter
from verify_exceptional_ear_exit_routing import LEFT, MACRO, ledger

def edge_list(arcs, joins):
    J={right:left for left,right in joins}
    E=[(a,b) for a,b,_ in MACRO]
    matched = set()
    for i,(a,b,l) in arcs:
        k=(l-1)//2
        nodes=[a]
        for j in range(k):
            block=J.get((i,j),(i,j))
            nodes.extend(((block,0),(block,1)))
        nodes.append(b)
        for j,(u,v) in enumerate(zip(nodes,nodes[1:])):
            if j%2==0:
                E.append((u,v))
            elif (u,v) not in matched:
                E.append((u,v))
                matched.add((u,v))
    return E

def dyadic(edges):
    adj=defaultdict(set)
    for a,b in edges:
        if b in adj[a]: return -1
        adj[a].add(b);adj[b].add(a)
    order={v:i for i,v in enumerate(adj)}
    targets=set()
    q=4
    while q<=len(adj):
        targets.add(q); q*=2
    top=max(targets,default=0)
    def dfs(start, u, size, visited):
        for v in adj[u]:
            if v==start:
                if size in targets: return size
            elif size<top and order[v]>order[start] and v not in visited:
                k=dfs(start,v,size+1,visited|{v})
                if k: return k
        return 0
    for v in adj:
        k=dfs(v,v,1,{v})
        if k: return k
    return 0

@lru_cache(None)
def pair_options(A,B):
    opts=[]
    for k in range(min((A[2]-1)//2,(B[2]-1)//2)+1):
        for a in combinations(range((A[2]-1)//2),k):
            for b in permutations(range((B[2]-1)//2),k):
                z=tuple(((0,x),(1,y)) for x,y in zip(a,b))
                if not dyadic(edge_list([(0,A),(1,B)],z)):
                    opts.append(tuple(zip(a,b)))
    return opts

def replay(limit=39):
    _, survivors = ledger(limit)
    checked = Counter()
    rejected = Counter()
    for total, choices in survivors.items():
        for perm, weights in choices:
            checked[total] += 1
            arcs = tuple(zip(LEFT, perm, weights))
            # Test pairs with fewer potential overlaps first.
            pairs = sorted(combinations(arcs, 2), key=lambda ab: (ab[0][2]-1)*(ab[1][2]-1))
            if any(not pair_options(a, b) for a, b in pairs):
                rejected[total] += 1
    assert dict(checked) == {35: 5, 37: 4, 39: 28}
    assert rejected == checked
    for total in sorted(checked):
        print(total, checked[total], rejected[total])


if __name__ == "__main__":
    replay()

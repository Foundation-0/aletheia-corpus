"""Exhaust all 2- and 4-sheeted possibilities by transport across a primal tree.

Gauge the transitions on the dual spanning tree to identity. A dart has
the sheet number of the face on its left. T[a,b] crosses to the other
face. Read the new outgoing edge at a by going round the left face.
The five-turn monodromy at a starting towards the parent determines
the sole remaining (parent-edge) transition. Global sheet conjugacy
allows a fixed first nonidentity monodromy. Counts here are search
survivors, not counts modulo isomorphism.
"""
from itertools import combinations_with_replacement,permutations,product
from collections import Counter,defaultdict
U=lambda i:i%5
V=lambda i:5+i%5
P,Q=10,11
faces=[x for i in range(5) for x in [(P,U(i),U(i+1)),(Q,V(i+1),V(i)),(U(i+1),U(i),V(i)),(V(i),V(i+1),U(i+1))]]
nxt={(a,b):c for f in faces for a,b,c in (f,f[1:]+f[:1],f[2:]+f[:2])}
adj=[[y for x,y in nxt if x==i] for i in range(12)]
assert all(len(j)==5 for j in adj)
def count(d):
    for sel in combinations_with_replacement(range(12),2*d-2):
        h=tuple(sel.count(i) for i in range(12))
        if all(sum(h[i] for i in f)<=d//2 for f in faces) and all(sum(h[j] for j in adj[i])+2*h[i]<=d for i in range(12)):
            yield h
def atlas(d):
    identity=tuple(range(d))
    syms=list(permutations(identity))
    inv={p:tuple(p.index(i) for i in identity) for p in syms}
    by=defaultdict(list)
    for p in syms:
        if inv[p]==p: by[sum(x!=i for i,x in enumerate(p))//2].append(p)
    prod={(p,q):tuple(p[i] for i in q) for p in syms for q in syms}
    def cycle(a,b):
        x=[b]
        for i in range(4):x.append(nxt[a,x[-1]])
        assert nxt[a,x[-1]]==b
        return x
    for h in count(d):
        root=h.index(max(h))
        order=[root];parent={root:adj[root][0]}
        for i in order:
            for j in adj[i]:
                if j not in parent:order.append(j);parent[j]=i
        order=order[::-1]
        links={a:cycle(a,parent[a]) for a in order}
        T={ab:identity for ab in nxt}
        first=next(a for a in order if a!=root and h[a])
        for choices in product(*(by[h[a]][:1] if a==first else by[h[a]] for a in order[:-1])):
            for a,perm in zip(order,choices):
                x=identity
                for b in links[a][1:]:x=prod[T[b,a],x]
                T[a,parent[a]]=prod[x,perm]
                T[parent[a],a]=inv[T[a,parent[a]]]
            x=identity
            for b in links[root][1:]+links[root][:1]:x=prod[T[b,root],x]
            if x not in by[h[root]]:continue
            seen={0}
            for _ in range(d):seen.update({p[i] for p in choices for i in seen})
            if len(seen)<d:continue
            def R(z):
                a,b,i=z
                c=nxt[a,b]
                return (a,c,T[c,a][i])
            def S(z):
                a,b,i=z
                return (b,a,T[a,b][i])
            roots={}
            for a in order:
                for i in range(d):
                    z=(a,parent[a],i)
                    if z in roots:continue
                    u=z
                    while u not in roots:
                        roots[u]=z
                        u=R(u)
                    assert u==z
            deg=Counter(roots.values());cen={u for u in deg if deg[u]==10}
            assert len(cen)==sum(h) and set(deg.values())=={5,10}
            if any(u in cen and roots[S(z)] in cen for z,u in roots.items()):continue
            graph={z:set() for z in deg}
            for z,u in roots.items():
                graph[u].add(roots[S(z)])
                assert R(S(R(S(R(S(z))))))==z
            assert all(len(nei)==deg[z] for z,nei in graph.items())
            def ecc(z,sub):
                layer={z}; k=0
                while not sub<=layer:
                    big=layer.union(*(graph[u] for u in layer))
                    assert len(big)>len(layer)
                    k+=1;layer=big
                return k
            yield h,(max(h),sum(h[i]*h[j] for i,j in nxt)//2,max(ecc(z,cen) for z in cen),max(ecc(z,graph.keys()) for z in cen),max(ecc(z,graph.keys()) for z in graph)),T.copy()

if __name__=='__main__':
    for d in (2,3,4,5,6):
        hh=list(count(d))
        print('Feasible vertex and face counts, degree',d,len(hh))
        assert len(hh)=={2:36,3:0,4:210,5:0,6:36}[d]
        if d==4:
            for h in hh:
                single={i for i,z in enumerate(h) if z==1}
                if single:
                    reached={min(single)}
                    for _ in range(6):
                        reached.update(single.intersection(set().union(*(adj[u] for u in reached))))
                    assert single==reached
    for d in (2,4):
        st=Counter(t for _,t,_ in atlas(d))
        print('degree',d,'(max branch count, weighted adjacency, center-to-center max, center eccentricity max, diameter):',st)
        assert set(st)==({(1,0,2,3,4),(1,0,3,3,3)} if d==2 else {(2,0,4,4,4),(2,1,4,4,5)})

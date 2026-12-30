"""Expand a row of the selected table into data, gates, automorphisms and sphere rotations."""
import csv
import json
from pathlib import Path

out = Path("results/sweep")

def rotations(cycles, match, vertices):
    adj=[[] for _ in range(vertices)]
    for a,b in cycles:
        adj[a].append(b)
        adj[b].append(a)
    rot=[[] for _ in range(vertices)]
    pairs=dict(match)
    for s in range(vertices):
        if rot[s]:
            continue
        u,v = s,adj[s][0]
        if u in pairs:
            while not rot[u]:
                i,j=adj[u]
                prev = i ^ j ^ v
                rot[u]=[prev,v,pairs[u]]
                rot[pairs[u]]=[pairs[v],pairs[prev],u]
                a,b=adj[v]
                u,v=v,a^b^u
        else:
            while not rot[u]:
                i,j=adj[u]
                rot[u]=[i^j^v,v]
                a,b=adj[v]
                u,v=v,a^b^u
    darts={(i,j) for i,r in enumerate(rot) for j in r}
    edges=len(darts)//2
    all_vertices=set(range(vertices))
    components=0
    while all_vertices:
        components+=1
        queue=[all_vertices.pop()]
        for v in queue:
            for w in rot[v]:
                if w in all_vertices:
                    all_vertices.remove(w)
                    queue.append(w)
    faces=0
    while darts:
        faces+=1
        a,b=next(iter(darts))
        while (a,b) in darts:
            darts.remove((a,b))
            a,b=b,rot[b][rot[b].index(a)-1]
    if vertices-edges+faces!=2*components:
        raise ValueError("genus")
    return dict(edges=edges,faces=faces,components=components,rotation=rot)

def expand(row,suffix=""):
    n,k,w,l,m,t,r,a0,a1,a2,b0,b1,b2,d,depth=[int(row[h]) for h in
        "n k w l m t r a0 a1 a2 b0 b1 b2 d depth".split()]
    g=n//2
    def mul(i,j):
        u=i//m+j//m
        return u%l*m+(i%m+pow(r,i//m,m)*(j%m)+(u//l)*t)%m
    inv=[next(i for i in range(g) if mul(i,j)==0) for j in range(g)]
    terms=[a0,a1,a2,b0,b1,b2]
    hx,hz=[],[]
    ticks=[[] for _ in range(depth)]
    edges=[[] for _ in terms]
    for i in range(g):
        X,Z=[],[]
        for h,a in enumerate(terms):
            if a<0:
                continue
            x=mul(a,i) if h<3 else g+mul(i,a)
            z=g+mul(inv[a],i) if h<3 else mul(i,inv[a])
            X.append(x)
            Z.append(z)
            ticks[int(row["x"][h])-1].append([2*g+i,x])
            ticks[int(row["z"][h])-1].append([z,3*g+i])
            edges[h].extend([(2*g+i,x),(z,3*g+i)])
        hx.append(sorted(X))
        hz.append(sorted(Z))
    layers=[rotations(edges[1]+edges[2],edges[3],4*g),
            rotations(edges[4]+edges[5],edges[0],4*g)]
    actual={(i,j) for layer in layers for i,adj in enumerate(layer["rotation"]) for j in adj if i<j}
    expected={tuple(sorted(e)) for tick in ticks for e in tick}
    if actual!=expected or sum(l["edges"] for l in layers)!=len(expected):
        raise ValueError("partition")
    L=[i for i in range(g) if all(mul(i,j)==mul(j,i) for j in terms[:3] if j>=0)]
    R=[i for i in range(g) if all(mul(i,j)==mul(j,i) for j in terms[3:])]
    shifts=sorted({tuple(mul(u,mul(i,v)) for i in range(g)) for u in L for v in R})
    permutations=[[block*g+j for block in range(4) for j in p] for p in shifts]
    schedule=dict(ticks=list(map(sorted,ticks)))
    if l==1:
        schedule["lift"]=g
    else:
        schedule["lift"]=1
    for role,obj in [
        ("code",dict(n=n,k=k,d=d,hx=hx,hz=hz)),
        ("schedule",schedule),
        ("planar",dict(theta=2,layers=layers)),
        ("permutations",permutations)
    ]:
        (out/f"{n}-{k}-{d}{suffix}.{role}.json").write_text(json.dumps(obj,separators=(",",":"))+"\n")

if __name__ == "__main__":
    with (out/"selected.csv").open() as fp:
        for row in csv.DictReader(fp):
            expand(row)
    with (out/"extra.csv").open() as fp:
        for row in csv.DictReader(fp):
            expand(row,"-b")

"""Least cutoff across generic and all hyperplane partitions, G16--22."""
from binary import *
def process(i):
    L,o,A,E,F,P=table(i)
    maxi=0
    def check(C,h):
        nonlocal maxi
        C=sorted(C)
        if len(C)<2:return
        bench=len(C)
        z=0;marks={a:k for k,a in enumerate(C)}
        edges=[]
        for (b,k),(e,l) in it.combinations(C,2):
            t=link(L,b,e,(k-l)%L);s=link(L,e,b,(l-k)%L)
            if t or s:edges.append((min(t or 61,s or 61),(b,k),(e,l)))
        for r,a,b in sorted(edges):
            x=marks[a];y=marks[b]
            if x==y:continue
            for c in marks:
                if marks[c]==x:marks[c]=y
            bench-=1;z=r
        assert bench==1
        if z>maxi:
            maxi=z
            if i==19:print(h,z,[siglabel(*c) for c in C])
    for A in F.values():check(A,())
    for h,pairs in P.items():
        G,_=components(L,F,pairs)
        for v,C in G.items():
            if min(C)==v and len(C)>1:check([x for a in C for x in F[a]],h)
    print('max',i,maxi)
for i in types:process(i)

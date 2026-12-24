from itertools import product
from sys import argv
from math import gcd

def partition(n,a=1):
    if n==0:yield ()
    else:
        for i in range(a,n+1):
            for t in partition(n-i,i):yield (i,)+t

def orbits(f):
    todo=set(range(len(f)))
    while todo:
        i=min(todo);o=[]
        while i in todo:todo.remove(i);o.append(i);i=f[i]
        yield o

def solve(n,k,u,v,bound):
    f=[(u*x+v)%n for x in range(n)]
    orb=sorted(list(orbits(f)),key=lambda x:-len(x))
    if not 2<=len(orb)<=bound:return
    edges=[tuple((x+i*d)%n for i in range(4)) for x in range(n) for d in range(1,(n+1)//2)]
    wh={x:j for j,o in enumerate(orb) for x in o}
    E=[[] for _ in orb]
    for e in edges:
        E[max(wh[x] for x in e)].append(e)
    for parts in partition(k):
        if not all(any(len(o)%a==0 for o in orb) for a in parts):continue
        perm=[]
        for t in parts:
            z=len(perm)
            perm.extend([*range(z+1,z+t),z])
        C=list(orbits(perm))
        if any(not any(len(o)%len(cc)==0 for cc in C) for o in orb):continue
        vals=[[[cc[(j+i)%len(cc)] for i in range(len(o))] for cc in C if len(o)%len(cc)==0 for j in range(len(cc))] for o in orb]
        c=[-1]*n
        def dfs(h,used):
            if h==len(orb):
                print(n,k,u,v,parts,''.join(map(str,c)),flush=True);raise SystemExit()
            new=set()
            for vec in vals[h]:
                x=vec[0];cycle=next(cc for cc in C if x in cc)
                if x not in used:
                    if len(cycle) in new:continue
                    new.add(len(cycle))
                for p,y in zip(orb[h],vec):c[p]=y
                for a,b,d,e in E[h]:
                    if len({c[a],c[b],c[d],c[e]})<3:break
                else:dfs(h+1,used.union(vec))
        dfs(0,set())
for n,k in [(27,7),(33,8),(29,7),(31,7),(35,8),(37,8),(39,8),(41,8)]:
    print(n,k,flush=True)
    done=set()
    for u,v in product(range(1,n),range(n)):
        if gcd(u,n)!=1:continue
        if v not in [0,gcd(u-1,n),1,3,5,7,9,11,13]:continue
        orbs=list(orbits([(u*x+v)%n for x in range(n)]))
        if len(orbs)>int(argv[1]):continue
        part=tuple(sorted(tuple(sorted(o)) for o in orbs))
        if part in done:continue
        done.add(part)
        solve(n,k,u,v,int(argv[1]))

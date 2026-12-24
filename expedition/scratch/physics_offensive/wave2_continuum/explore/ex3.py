from fractions import Fraction as Q
exec(open('ex2.py').read().split('random.seed')[0])
def harm2(n,E,pins):
    # zero on floating components
    adj={i:set() for i in range(n)}
    for (u,w),c in E:
        if c!=0: adj[u].add(w); adj[w].add(u)
    seen=set(); stack=list(pins)
    while stack:
        x=stack.pop()
        if x in seen: continue
        seen.add(x); stack+=list(adj[x])
    pins2=dict(pins)
    for i in range(n):
        if i not in seen: pins2[i]=Q(0)
    return harm(n,E,pins2)
def obs(n,Gs,Hs,m,nn,pins={0:Q(1),1:Q(0)}):
    p=harm2(n,Gs,pins); q=harm2(n,Gs+Hs,pins); r=harm2(n,sc(Gs,m)+sc(Hs,nn),pins)
    A=En(Hs,p); B=En(Gs+Hs,q)-En(Gs,p); D=En(Hs,q); Fv=En(sc(Gs,m)+sc(Hs,nn),r)-m*En(Gs,p)
    return A,B,D,Fv
A,B,D=Q(5),Q(2),Q(1); m,nn=1,2
X=m*D+nn*(B-D); Y=m*(B-D)+nn*(A-2*B+D); L=m*nn*B*B; U=nn*A*Y-nn*nn*(A-B)**2
print("interval",L/X,U/Y)
kmax=(A*D-B*B)/(A-2*B+D); print("kmax",kmax)
for k in [Q(0),kmax/4,kmax/2,kmax*3/4,kmax]:
    Gs=[((2,1),(B-k)**2/(B-D))]
    Hs=[((0,2),(B-k)**2/(D-k)),((0,1),k),((0,3),A-k-(B-k)**2/(D-k))]
    o=obs(4,Gs,Hs,m,nn)
    print(k,[str(x) for x in o], [str(c) for _,c in Gs+Hs])

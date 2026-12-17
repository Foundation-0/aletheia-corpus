from fractions import Fraction as Q
import random
exec(open('ex1.py').read().split('F=Q')[0])
def harm(n,E,pins):
    # pins: dict vertex->value; returns potential with free vertices harmonic (assume solvable)
    L=lap(n,E); free=[i for i in range(n) if i not in pins]
    if not free: return [pins[i] for i in range(n)]
    A=[[L[i][j] for j in free] for i in free]
    b=[-sum(L[i][j]*pins[j] for j in pins) for i in free]
    x=solve(A,b); v=[Q(0)]*n
    for i in pins: v[i]=pins[i]
    for k,i in enumerate(free): v[i]=x[k]
    return v
def En(E,p): return sum(c*(p[u]-p[w])**2 for (u,w),c in E)
def Bf(E,p,q): return sum(c*(p[u]-p[w])*(q[u]-q[w]) for (u,w),c in E)
def sc(E,k): return [(e,c*k) for e,c in E]
random.seed(7)
def rq(): return Q(random.randint(1,9),random.randint(1,5))
for trial in range(12):
    n=random.choice([3,4,5])
    Gs=[((u,w),rq()) for u in range(n) for w in range(u+1,n) if random.random()<0.8]
    Hs=[((u,w),rq()) for u in range(n) for w in range(u+1,n) if random.random()<0.5]
    if not Hs: continue
    # ensure connected-ish: add path
    Gs+= [((i,i+1),Q(1)) for i in range(n-1)]
    pins={0:Q(1),1:Q(0)}
    m,nn=random.randint(1,4),random.randint(1,4)
    try:
        p=harm(n,Gs,pins); q=harm(n,Gs+Hs,pins); r=harm(n,sc(Gs,m)+sc(Hs,nn),pins)
    except StopIteration: continue
    A=En(Hs,p); B=En(Gs+Hs,q)-En(Gs,p); D=En(Hs,q); Fv=En(sc(Gs,m)+sc(Hs,nn),r)-m*En(Gs,p)
    X=m*D+nn*(B-D); Y=m*(B-D)+nn*(A-2*B+D); L=m*nn*B*B; U=nn*A*Y-nn*nn*(A-B)**2
    W=sc(Gs,m)+sc(Hs,nn)
    a=[x-y for x,y in zip(p,r)]; b=[x-y for x,y in zip(q,p)]
    gram=En(W,a)*En(W,b)-Bf(W,a,b)**2
    feas = 0<=D<=B<=A and B*B<=A*D and L<=Fv*X and Fv*Y<=U
    print(n,len(Hs),m,nn,"feas",feas,"U-FY",U-Fv*Y,"gram",gram,"ratio",(U-Fv*Y)/gram if gram else None, "B=Bf(H,q,p)",B==Bf(Hs,q,p))

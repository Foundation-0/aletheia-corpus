from fractions import Fraction as Q
import itertools, random
def solve(A,b):
    n=len(A); M=[list(A[i])+[b[i]] for i in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if M[r][c]!=0); M[c],M[p]=M[p],M[c]
        pv=M[c][c]; M[c]=[x/pv for x in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[x-f*y for x,y in zip(M[r],M[c])]
    return [M[i][n] for i in range(n)]
def lap(n,E):
    L=[[Q(0)]*n for _ in range(n)]
    for (u,w),c in E:
        L[u][u]+=c;L[w][w]+=c;L[u][w]-=c;L[w][u]-=c
    return L
def pot(n,E,s,t):
    L=lap(n,E); keep=[i for i in range(n) if i!=t]
    v=solve([[L[i][j] for j in keep] for i in keep],[Q(1) if i==s else Q(0) for i in keep])
    out=[Q(0)]*n
    for k,i in enumerate(keep): out[i]=v[k]
    return out
F=Q
NETWORKS = [
    ("wheatstone_bridge", 4, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)), ((0, 2), F(11))]),
    ("complete_K4", 4, [((0, 1), F(1, 2)), ((0, 2), F(3, 2)), ((0, 3), F(2)),((1, 2), F(5, 2)), ((1, 3), F(3)), ((2, 3), F(7, 2))]),
    ("wheel_W5", 5, [((0, 1), F(2)), ((0, 2), F(3)), ((0, 3), F(5)), ((0, 4), F(7)),((1, 2), F(11)), ((2, 3), F(13)), ((3, 4), F(1, 2)), ((4, 1), F(3, 2))]),
    ("triangular_prism", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 0), F(5)),((3, 4), F(7)), ((4, 5), F(11)), ((5, 3), F(13)),((0, 3), F(1, 2)), ((1, 4), F(3, 2)), ((2, 5), F(5, 2))]),
    ("two_shell_ladder", 6, [((0, 1), F(2)), ((1, 2), F(3)), ((2, 3), F(5)), ((3, 0), F(7)),((0, 4), F(11)), ((2, 5), F(13)), ((4, 5), F(1, 2)), ((1, 4), F(2, 3))]),
]
def issq(q):
    import math
    if q<0: return False
    a,b=q.numerator,q.denominator
    return math.isqrt(a)**2==a and math.isqrt(b)**2==b
cnt=0; eqrho=0; viol=0; nonsq=0
for name,n,E in NETWORKS:
    for s in range(n):
        for t in range(s+1,n):
            v=pot(n,E,s,t); R0=v[s]-v[t]
            for (u,w),c in E:
                vu=pot(n,E,u,w); Ruw=vu[u]-vu[w]; d=v[u]-v[w]
                G=d*d/(R0*Ruw); rho=Ruw/R0
                cnt+=1
                if not (G<=min(rho,1/rho)): viol+=1
                if G==rho or G==1/rho: eqrho+=1; print("eq",name,s,t,(u,w),G,rho)
                if not issq(G*rho): nonsq+=1
                if name=="wheatstone_bridge" and (s,t)==(0,1) and (u,w)==(1,2): print("wit",G,rho,d,R0,Ruw)
print(cnt,viol,eqrho,nonsq)

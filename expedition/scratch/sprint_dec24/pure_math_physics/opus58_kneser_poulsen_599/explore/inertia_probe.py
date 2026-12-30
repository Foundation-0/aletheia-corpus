from fractions import Fraction as F
exec(open('ex_data.py').read().split('fifth=')[0])
def gram(P):
    n=len(P); d=len(P[0])
    c=[sum(p[t] for p in P)/n for t in range(d)]
    X=[[p[t]-c[t] for t in range(d)] for p in P]
    return [[sum(a*b for a,b in zip(X[i],X[j])) for j in range(n)] for i in range(n)]
def inertia(A):
    A=[list(r) for r in A]; n=len(A); pos=neg=0
    idx=list(range(n))
    while idx:
        k=None
        for i in idx:
            if A[i][i]!=0: k=i;break
        if k is None:
            pair=None
            for i in idx:
                for j in idx:
                    if A[i][j]!=0: pair=(i,j);break
                if pair: break
            if not pair: break
            i,j=pair
            sgn=1 if (2*A[i][j]+A[j][j])!=0 else -1
            for r in range(n): A[r][i]+=sgn*A[r][j]
            for r in range(n): A[i][r]+=sgn*A[j][r]
            k=i
        piv=A[k][k]
        if piv>0: pos+=1
        else: neg+=1
        idx.remove(k)
        for i in idx:
            f=A[i][k]/piv
            for j in range(n): A[i][j]-=f*A[k][j]
        for i in idx: A[i][k]=0; A[k][i]=0
    return pos,neg
P3=[(2,0,0),(0,2,0),(0,0,2),(0,0,0),(1,0,0),(0,1,0),(0,0,1)]
P3=[tuple(F(x) for x in p) for p in P3]
for ph in (1,2,3):
    Q=[list(p) for p in P3]
    for a in range(ph): Q[a][a]+=1
    G=gram(P3); G2=gram(Q)
    Dm=[[G2[i][j]-G[i][j] for j in range(7)] for i in range(7)]
    S=[[G2[i][j]+G[i][j] for j in range(7)] for i in range(7)]
    print(ph, "jrank", rank([[*p,*q,1] for p,q in zip(P3,Q)])-1, "rank(G+G')",rank(S), "inertia(G'-G)",inertia(Dm),"rank(G'-G)",rank(Dm))

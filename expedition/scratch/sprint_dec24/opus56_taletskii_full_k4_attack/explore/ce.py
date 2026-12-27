# exact check of first explicit counterexample to Phi<=1
import sys
from functools import lru_cache
sys.setrecursionlimit(10000)
class G:
    def __init__(s): s.adj=[]
    def v(s): s.adj.append(set()); return len(s.adj)-1
    def e(s,a,b):
        if a==b or b in s.adj[a]: raise ValueError((a,b))
        s.adj[a].add(b); s.adj[b].add(a)
def indep(adj,S):
    memo={}
    def comp(S):
        s=S&-S; f=s
        while f:
            nf=0;m=f
            while m:
                b=m&-m; nf|=N[b.bit_length()-1]; m^=b
            f=nf&S&~s; s|=f
        return s
    N=[sum(1<<u for u in a) for a in adj]
    def Z(S):
        if not S: return 1
        if S in memo: return memo[S]
        C=comp(S); r=1
        if C!=S: r=Z(C)*Z(S&~C)
        else:
            best=-1;m=S
            while m:
                b=m&-m; v=b.bit_length()-1; d=(N[v]&S).bit_count()
                if d>best: best=d;bv=v
                m^=b
            r=Z(S&~(1<<bv))+Z(S&~(1<<bv)&~N[bv])
        memo[S]=r; return r
    return Z(S)
def addQ(g,w):
    a,b,c3,c4,c5,c6,h=[g.v() for _ in range(7)]
    for x,y in [(a,b),(a,c3),(a,c6),(b,c4),(b,c5),(c3,c4),(c3,c5),(c6,c4),(c6,c5),(h,c3),(h,c4),(h,c5),(h,c6),(w,a),(w,b)]: g.e(x,y)
def ucluster(g):
    u=g.v();y=g.v();l=g.v();g.e(u,l)
    for _ in range(3):
        w=g.v();g.e(u,w);g.e(y,w);addQ(g,w)
    return y
def K(g):
    A=[g.v() for _ in range(4)];B=[g.v() for _ in range(4)]
    for X in(A,B):
        for i in range(4):
            for j in range(i): g.e(X[i],X[j])
    for i in range(3): g.e(A[i],B[i])
    return A[3],B[3]
if __name__=='__main__':
    for m in (0,1,2,3):
        g=G();y1=ucluster(g);y2=ucluster(g);p=y1
        for _ in range(m):
            a,b=K(g);g.e(p,a);p=b
        g.e(p,y2)
        n=len(g.adj);E=sum(map(len,g.adj))//2;S=2*E-4*n
        deg=[len(a) for a in g.adj]
        full=(1<<n)-1;V4=sum(1<<i for i in range(n) if deg[i]>=4)
        assert set(deg)<={1,4}
        D=indep(g.adj,V4);i=indep(g.adj,full)
        print(m,'n',n,'E',E,'S',S,'D4',D,'i',i,'violates',D**4*2**(-S)>i**4,(D**4*2**(-S)/i**4)**.5)

import sys; sys.path.insert(0,'../explore')
from ce import *
from conn import graphs,Zs
from fractions import Fraction as F
import math
def d4(adj,k=4):
    n=len(adj);N=[sum(1<<u for u in a) for a in adj];c=[len(a)-k for a in adj]
    # general: branch over vertices of cap>=1 , brute; rest independent
    hi=[v for v in range(n) if c[v]>=1]; lo=[v for v in range(n) if c[v]==0]
    tot=0;import itertools
    from functools import lru_cache
    memo={}
    base=sum(1<<v for v in lo)
    def go(j,A):
        nonlocal tot
        if j==len(hi):
            R=base
            for v in lo:
                if N[v]&A:R&=~(1<<v)
            # lo vertices adjacent to A excluded; lo set must be independent and not adjacent to A
            if R not in memo: memo[R]=sub(adj,R)
            tot+=memo[R];return
        go(j+1,A);v=hi[j];B=A|1<<v
        if all((N[u]&B).bit_count()<=c[u] for u in hi[:j+1] if B>>u&1): go(j+1,B)
    go(0,0);return tot
def sub(adj,R): return indep(adj,R)
def show(name,g,k=4):
    a=g.adj;n=len(a);E=sum(map(len,a))//2;S=2*E-k*n;D=d4(a,k);i=indep(a,(1<<n)-1)
    print(name,'n',n,'E',E,'S',S,'D',D,'i',i,'D/i',round(D/i,6),'Phi2>1',D**4*(1<<max(0,-S))>i**4*(1<<max(0,S)), 'rate',round(math.log(D/i)/S,6) if S else None, 'q',round(math.exp(6*math.log(D/i)/S),5) if S else None);return D,i
def K6e(g):
    V=[g.v() for _ in range(6)]
    for i in range(6):
        for j in range(i):
            if (i,j)!=(1,0): g.e(V[i],V[j])
    return V[0],V[1]
def Jd():
    for a in graphs(7,[2]+[0]*6):
        z=Zs(a,[0])
        if (z[(0,)],z[(1,)])==(11,5): return [sorted(x) for x in a]
J=Jd();print('J',J)
if __name__=='__main__':
    g=G();y1=ucluster(g);y2=ucluster(g);b=len(g.adj)
    for _ in range(7): g.v()
    for v in range(7):
        for u in J[v]:
            if u>v: g.e(b+v,b+u)
    g.e(b,y1);g.e(b,y2);show('G61',g)
    # S=0 bridging
    for m in range(3):
        g=G();y1=ucluster(g);y2=ucluster(g);t1,t2=K6e(g)
        p=y1
        for _ in range(m): a,b=K(g);g.e(p,a);p=b
        g.e(p,t1);p=y2
        for _ in range(m): a,b=K(g);g.e(p,a);p=b
        g.e(p,t2);show('S0bridge K^%d'%m,g)
    # K6-e with two leaves; triangle tail
    g=G();t1,t2=K6e(g);g.e(t1,g.v());g.e(t2,g.v());show('K6e+2leaves',g)
    g=G();t1,t2=K6e(g);c=g.v();g.e(c,t1);g.e(c,t2);g.e(c,g.v());g.e(c,g.v());show('n9 S0',g)
    # surplus closures
    g=G();t1,t2=K6e(g);a,b=K(g);g.e(t1,a);g.e(t2,b);show('K6e+K',g)
    g=G();t1,t2=K6e(g);a,b=K(g);c,d=K(g);g.e(t1,a);g.e(b,c);g.e(t2,d);show('K6e+KK',g)
    g=G();t1,t2=K6e(g);b=len(g.adj)
    for _ in range(7): g.v()
    for v in range(7):
        for u in J[v]:
            if u>v: g.e(b+v,b+u)
    g.e(b,t1);g.e(b,t2);show('K6e+J',g)
    # k=5 connected
    s="0:2,3,4,6,8,9 1:5,7 2:3,4,6,8,9 3:4,6,8,9 4:7,8,9 5:7 6:7,8 7:9 8:9"
    g=G()
    for _ in range(10): g.v()
    for t in s.split():
        a,bb=t.split(':')
        for u in bb.split(','): g.e(int(a),int(u))
    show('k5 n10',g,5)
    # H_r
    def arm(g):
        y=ucluster(g);a,b=K(g);g.e(y,a);return b
    for r in range(0,5):
        g=G();p=arm(g)
        for _ in range(r):
            q=[g.v() for _ in range(4)]
            for i in range(4):
                for j in range(i): g.e(q[i],q[j])
            g.e(p,q[0]);g.e(q[1],arm(g));g.e(q[2],arm(g));p=q[3]
        g.e(p,arm(g));D,i=show('H%d'%r,g)
        print('   Phi',(D/i)**2*8**(r+1))

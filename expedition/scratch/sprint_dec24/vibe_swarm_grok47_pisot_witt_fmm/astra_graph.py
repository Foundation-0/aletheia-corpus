"""Exact small-state pair and higher collision graphs. Python standard library."""
from itertools import product, combinations
from collections import Counter
from fractions import Fraction as Q


def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)

class Clock:
    def __init__(self,kind):
        self.kind=kind
        self.d=d=4 if kind=='T4' else 3
        self.f=f=(1,1,0) if kind=='P' else (1,)*d
        self.rule=([[(0,0),(1,4)]]+[[(0,i-1)] for i in range(1,5)] if kind=='P'
                   else [[(0,0)]+([(1,i+1)] if i<d-1 else []) for i in range(d)])
        self.period=len(self.rule)
        self.D=D=10**60
        l,r=D,2*D
        while r-l>1:
            m=(l+r)//2
            if m**d<sum(a*m**i*D**(d-i) for i,a in enumerate(f)):l=m
            else:r=m
        self.p=[l**i*D**(d-i-1) for i in range(d)]
        self.err=[r**i*D**(d-i-1)-self.p[i] for i in range(d)]
    def step(self,x,a):
        return (x[-1]+a,)+tuple(t+c*x[-1] for t,c in zip(x,self.f[1:]))
    def raw(self,x):return sum(a*b for a,b in zip(x,self.p))
    def cutoff(self):
        # v'=Bv+e1*gap. Rigorous fixed-point interval calculation of B^k.
        m=self.d-1
        scale=self.p[0]
        L=[[-self.p[j+1]-self.err[j+1]+(j==m-1)*self.f[1]*scale for j in range(m)]]
        H=[[-self.p[j+1]+(j==m-1)*self.f[1]*scale for j in range(m)]]
        rows=[[(int(j==i-1)+self.f[i+1]*(j==m-1))*scale for j in range(m)] for i in range(1,m)]
        L+=rows; H+=rows
        U=V=[[int(i==j)*scale for j in range(m)] for i in range(m)]
        A=[0]*m
        for n in range(1,151):
            A=[a+max(abs(u[0]),abs(v[0])) for a,u,v in zip(A,U,V)]
            def dot(i,j):
                T=[(L[i][k]*U[k][j],L[i][k]*V[k][j],H[i][k]*U[k][j],H[i][k]*V[k][j]) for k in range(m)]
                return sum(map(min,T))//scale,-(-sum(map(max,T))//scale)
            P=[[dot(i,j) for j in range(m)] for i in range(m)]
            U=[[u for u,v in row] for row in P];V=[[v for u,v in row] for row in P]
            norm=max(sum(max(abs(u),abs(v)) for u,v in row) for row in P)
            if norm*100<scale:
                return n,max(A)//(scale-norm)
        raise ValueError
    def pairs(self):
        n,b=self.cutoff()
        G=set()
        for x in product(range(-b,b+1),repeat=self.d-1):
            if not any(x):continue
            a=-(self.raw((0,)+x)//self.p[0])
            g=(a,)+x
            assert min(self.raw(g),self.p[0]-self.raw(g))>sum(abs(u)*v for u,v in zip(g,self.err))
            G.add(g); G.add(neg(g))
        R=self.rule
        N={(g,i,j):[(self.step(g,v-u),h,k) for (u,h),(v,k) in product(R[i],R[j]) if self.step(g,v-u) in G]
           for g in G for i,j in product(range(len(R)),repeat=2)}
        N=core(N)
        print(self.kind,'cutoff',n,b,'pair ordered states,edges,gaps',len(N),sum(map(len,N.values())),len({g for g,i,j in N}))
        self.N=N
        return N
    def configs(self,r):
        # Write each clique in descending real order, using gaps from top.
        z=(0,)*self.d
        P=[v for v in self.N if self.raw(v[0])>0]
        def extend(W):
            if len(W)==r:
                yield W
                return
            for g,i,j in P:
                if W[0][1]==i and all((sub(g,x),k,j) in self.N and self.raw(sub(g,x))>0 for x,k in W):
                    yield from extend(W+((g,j),))
        C={W for i in range(len(self.rule)) for W in extend(((z,i),))}
        N={}
        for W in sorted(C):
            row=[]
            for digits in product(*(self.rule[k] for g,k in W)):
                Y=[(self.step(g,u),h) for (g,k),(u,h) in zip(W,digits)]
                order=tuple(sorted(range(r),key=lambda i:self.raw(Y[i][0])))
                V=tuple((sub(Y[i][0],Y[order[0]][0]),Y[i][1]) for i in order)
                if V in C:
                    row.append((V,order,tuple(u for u,h in digits)))
            N[W]=row
        return core(N,True)

def core(N,tag=False):
    def target(w):return w[0] if tag else w
    while True:
        S={v for v in N if N[v]}&{target(w) for row in N.values() for w in row}
        if len(S)==len(N):break
        N={v:[w for w in N[v] if target(w) in S] for v in S}
    R={v:set(map(target,row)) for v,row in N.items()}
    for k in R:
        for v in R:
            if k in R[v]:R[v].update(R[k])
    return {v:[w for w in N[v] if v in R[target(w)]] for v in N if v in R[v]}

def det(A):
    if not A:return 1
    return sum((-1)**j*a*det([row[:j]+row[j+1:] for row in A[1:]]) for j,a in enumerate(A[0]))
def buckets(C,n):
    # Cyclic words as closed memory walks, incremental Horner evaluation mod J via its adjugate.
    d=C.d
    I=[[int(i==j) for i in range(d)] for j in range(d)]
    X=I
    for _ in range(n):X=[C.step(x,0) for x in X]
    J=[list(sub(x,y)) for x,y in zip(X,I)]
    K=abs(det(J))
    cof=[[(-1)**(i+j)*det([row[:j]+row[j+1:] for row in J[:i]+J[i+1:]]) for j in range(d)] for i in range(d)]
    v=(1,)+(0,)*(d-1);weights=[]
    for _ in range(n):
        weights.append(tuple(sum(a*b for a,b in zip(v,row))%K for row in cof))
        v=C.step(v,0)
    limit=n*(1 if C.kind=='P' else d-1)
    H=Counter()
    def words(start,state,t,m,x):
        if t==0:
            if start==state and m*C.period<limit:H[tuple(a%K for a in x)]+=1
            return
        for u,h in C.rule[state]:
            words(start,h,t-1,m+u,tuple(a+b for a,b in zip(x,weights[t-1])) if u else x)
    for i in range(len(C.rule)):words(i,i,n,0,(0,)*d)
    hist=Counter(H.values());hist[0]=K-len(H)
    e=sum(H.values())-K
    return K,e,e+2*hist[0],tuple(hist[i] for i in range(max(hist)+1))

def weights(p):
    r=len(p);i=0;cycle=0
    while True:
        i=p[i];cycle+=1
        if not i:break
    sign=(-1)**sum(p[i]>p[j] for i,j in combinations(range(r),2))
    e=(-1)**r*sign
    return e,e+r*(cycle==r),2*(-1)**r*(p==tuple(range(r)))-e

def trace(G,r,p,upto):
    # Components are signed E, all-periodic surplus D and unsigned fixed defect.
    L=[[0]*3 for n in range(upto+1)]
    I=tuple(range(r))
    for start in G:
        X={(start,I):1}
        for n in range(1,upto+1):
            Y=Counter()
            for (W,a),count in X.items():
                for V,b,u in G[W]:
                    y=tuple(a[i] for i in b)
                    Y[V,y]+=count
                    if V==start:
                        for k,w in enumerate(weights(y)):L[n][k]+=w*count
            X=Y
    # Subtract n-invariant subsets of the forbidden p-cycle, with their permutation.
    for n in range(1,upto+1):
        for S in combinations(range(p),r):
            if all((i+n)%p in S for i in S):
                perm=tuple(S.index((i+n)%p) for i in S)
                for k,w in enumerate(weights(perm)):L[n][k]-=w
    return L

def lucas(n,returns):
    # returns maps length to signed multiplicity in 1-sum a_j z^j.
    L=[0]
    for i in range(1,n+1):
        L.append(i*returns.get(i,0)+sum(a*L[i-j] for j,a in returns.items() if i>j))
    return L[n]

def verify(name):
    C=Clock(name);N=C.pairs()
    def nxt(i):return C.rule[i][-1][-1]
    H=core({u:[v for v in row if v[1]==nxt(u[1])] for u,row in N.items()})
    assert len(H)==C.period*(C.period-1) and all(v[2]==nxt(u[2]) for u,row in H.items() for v in row)
    total=[[0]*3 for i in range(41)]
    for r in range(2,9):
        G=C.configs(r)
        print('r, vertices, edges',r,len(G),sum(map(len,G.values())))
        if not G:break
        if r==2:
            x=dict.fromkeys(G,1)
            for k in range(46):
                y={u:sum(x[v] for v,p,d in row) for u,row in G.items()}
                if k==45:
                    h=max(Q(y[u],x[u]) for u in x)
                    assert h**C.d < Q(C.p[1],C.p[0])**(C.d-1)
                    print('Collatz ratio',h)
                x=y
        part=trace(G,r,C.period,40)
        for n in range(1,41):
            for k in range(3):total[n][k]+=part[n][k]
    print('age K E D U_fix hist')
    for n in range(1,41):
        e,d,u=total[n]
        if name=='P':
            assert u==d==lucas(n,{4:1,5:1})-5*(n%5==0)
            assert e==lucas(n,{4:-1,5:1})-5*(n%5==0)
        if name=='T3':
            assert d==lucas(n,{3:2,4:1})+2-6*(n%3==0) and u==d-(n%3!=0)
            assert e==lucas(n,{3:2,4:-1})-1-3*(n%3==0)
        if n<={'P':35,'T3':16,'T4':15}[name]:
            K,E,U,hist=buckets(C,n)
            assert (E,U)==(e,u),(name,n,E,U,e,d,u)
            print(n,K,e,d,u,hist)
if __name__=='__main__':
    for name in ('P','T3','T4'):verify(name)

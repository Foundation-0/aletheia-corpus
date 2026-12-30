"""Column pairing collision. Row-major output C, so use C^T in cyclic traces."""
from itertools import product
from collections import Counter


def require(cond, message):
    if not cond:
        raise ArithmeticError(message)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

I=[[int(i==j) for j in range(4)] for i in range(4)]
H=[[0,1,1,1],[1,0,1,1],[1,-1,0,1],[1,-1,-1,0]]
K=[[0,1,-1,1],[1,0,-1,1],[-1,1,0,-1],[1,-1,1,0]]


def generate(split):
    rows=[]
    for i,j,s in product(range(4),repeat=3):
        color=(i//2==j//2) if split else ((i-j)%4 in (0,1))
        M,N=(H,K) if color else (I,I)
        u=tuple(int(x==4*i+j) for x in range(16))
        v=tuple(int(y==j)*M[s][z] for y,z in product(range(4),repeat=2))
        w=tuple(int(x==i)*N[z][s] for x,z in product(range(4),repeat=2))
        rows.append((u,v,w))
    return rows


def pair_data(L):
    return tuple(sorted(col) for col in zip(*L))


def invariant(L,p):
    # C_rst = trace(U_r V_s W_t^T). Sparse evaluation when U is a matrix unit.
    data=[divmod(u.index(1),4) for u,v,w in L]
    edges=[]
    for h in range(3):
        N=[]
        for r in range(len(L)):
            adj=set()
            for s in range(len(L)):
                ok=True
                for a,b in ((r,s),(s,r)):
                    idx=[a]*3
                    idx[h]=b
                    i,j=data[idx[0]]
                    v=L[idx[1]][1]
                    w=L[idx[2]][2]
                    x=dot(v[4*j:4*j+4],w[4*i:4*i+4])
                    if (x%p if p else x)==0:
                        ok=False
                        break
                if ok:adj.add(s)
            N.append(frozenset(adj))
        edges.append(N)
    edges.sort(key=lambda A:sum(map(len,A)))
    require([[len(x) for x in E] for E in edges]==[[n]*64 for n in (4,8,8)],"trace degrees")
    blocks=sorted(set(edges[0]),key=min)
    require(len(blocks)==16 and len(set.union(*(set(b) for b in blocks)))==64,"trace blocks")
    graph=[set() for _ in blocks]
    for i,U in enumerate(blocks):
        for j,V in enumerate(blocks):
            if i==j:continue
            size=sum(len(E[r]&V) for E in edges[1:] for r in U)
            require(size in (0,4,12),"trace multiplicity")
            if size==4:graph[i].add(j)
    remaining=set(range(16))
    sizes=[]
    while remaining:
        C={min(remaining)}
        while True:
            N=C.union(*(graph[i] for i in C))
            if C==N:break
            C=N
        sizes.append(len(C))
        remaining-=C
    return sorted(sizes)


def verify():
    A,B=generate(False),generate(True)
    for M,N in ((H,K),(I,I)):
        require([[dot(row,col) for col in zip(*N)] for row in M]==I,"basis inverse")
    require(pair_data(A)==pair_data(B),"independent column multisets")
    for i in range(3):
        require(Counter(dot(x[i],y[i]) for x in A for y in A)==
                Counter(dot(x[i],y[i]) for x in B for y in B),"Gram histogram")
    for p in (0,2):
        a,b=invariant(A,p),invariant(B,p)
        require(a==[8,8] and b==[4,4,4,4],"cubic separation")
        print("trace components",p,a,b)
    return A,B


def support_example(t):
    """Returns an integer representation of a rational 2x2x2 scheme."""
    out=[]
    for i,j,k in product(range(2),repeat=3):
        if i==j:
            M=[[1,1],[1,t]]
            N=[[t,-1],[-1,1]]
            d=t-1
        else:
            M=N=[[1,0],[0,1]]
            d=1
        u=[int(x==2*i+j) for x in range(4)]
        v=[int(y==j)*M[k][z] for y,z in product(range(2),repeat=2)]
        w=[int(x==i)*N[z][k] for x,z in product(range(2),repeat=2)]
        out.append([d,u,v,w])
    return out


def support_test():
    from fractions import Fraction
    idx=range(8)
    records=[]
    for t in (2,3):
        L=support_example(t)
        def trace(r,s,h):
            i,j=divmod(L[r][1].index(1),2)
            return Fraction(dot(L[s][2][2*j:2*j+2],L[h][3][2*i:2*i+2]),L[h][0])
        support={p for p in product(idx,repeat=3) if trace(*p)}
        values=set()
        for a,b in product(idx,repeat=2):
            for i in range(3):
                x=[a]*3
                y=[b]*3
                x[i],y[i]=b,a
                values.add(trace(*x)*trace(*y))
        records.append((support,values))
    require(records[0][0]==records[1][0] and records[0][1]!=records[1][1],"support blind test")
    print("same cubic support",len(records[0][0]),*[sorted(map(str,r[1])) for r in records])
    return [support_example(t) for t in (2,3)]

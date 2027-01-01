"""Count prefixes of distinct periodic lifts of one residue class."""
from fractions import Fraction as F
from itertools import product


def graph(s):
    # β³ = sβ² + β + 1. Isolate the root with integer arithmetic.
    D = 10**10
    lo, hi = D, 2*D
    while hi-lo > 1:
        m = (lo+hi)//2
        if m**3 < s*m*m*D + m*D**2 + D**3:
            lo = m
        else:
            hi = m
    # Safe superset for |a+bβ+cβ²| < 1. Constant nonzero integer gaps are impossible.
    gaps = set()
    for b,c in product(range(-18,19),range(-10,11)):
        if not (b or c):
            continue
        x = b*lo*D+c*lo**2
        error = abs(b)*D+abs(c)*(hi+lo)
        a0 = (-x)//D**2
        for a in range(a0-1,a0+3):
            if abs(a*D**2+x) < D**2+error:
                gaps.add((a,b,c))
    # Digit and next state. Plastic uses cooldown, Tribonacci uses length of last run.
    rule = ([[(0,0),(1,4)]] + [[(0,i-1)] for i in range(1,5)] if s == 0 else
            [[(0,0),(1,1)], [(0,0),(1,2)], [(0,0)]])
    edges = {}
    for a,b,c in gaps:
        for i,j in product(range(len(rule)),repeat=2):
            row = []
            for (u,h),(v,k) in product(rule[i],rule[j]):
                d = (c-u+v,a+c,b+s*c)
                if d in gaps:
                    row.append((*d,h,k))  # retain parallel edges
            edges[a,b,c,i,j] = row
    while True:
        keep = {u for u in edges if edges[u]} & {v for row in edges.values() for v in row}
        if len(keep) == len(edges):
            break
        edges = {u:[v for v in edges[u] if v in keep] for u in keep}
    vertices = {u:i for i,u in enumerate(sorted(edges))}
    return F(lo,D),list(vertices),[[vertices[v] for v in edges[u]] for u in vertices]


def paths(s):
    b,V,G = graph(s)
    r = [1]*len(G)
    print(('plastic','tribonacci')[s], 'beta >', b, 'nodes',len(G),'arrows',sum(map(len,G)))
    print('k   min A^k 1   max A^k 1   max (A v)/v   upper exponent (hundredths)')
    for k in range(201):
        t = [sum(r[v] for v in row) for row in G]
        if k in (0,4,8,16,32,45,64,100,200):
            rho = max(F(y,x) for x,y in zip(r,t))
            e = next(i for i in range(1001) if rho**300 < b**i)
            print(k,min(r),max(r),rho,e)
        r = t


def cycles(s):
    b,V,G = graph(s)
    def positive(i):
        a,h,k,_,_ = V[i]
        z = a+h*b+k*b*b
        # |h| <= 18, |k| <= 10, beta < 2, enclosure width 10^-10
        if abs(z) <= F(58,10**10):
            raise ValueError("refine root enclosure")
        return z>0
    def mate(i):
        a,h,k,u,v = V[i]
        return V.index((-a,-h,-k,v,u))
    reach = [set(row) for row in G]
    for k in range(len(G)):
        for row in reach:
            if k in row:
                row.update(reach[k])
    print('Positive gap, memory, successors with order signs')
    H = {}
    for i,row in enumerate(G):
        if positive(i) and i in reach[i]:
            H[i] = [j if positive(j) else -mate(j) for j in row if i in reach[j]]
            print(i,V[i],H[i])
    return H


def direct(s,n):
    # Enumerate n-periodic greedy words, bucket via adj(M^n-I) modulo its determinant.
    from collections import Counter
    from math import gcd
    def step(v,d=0):
        a,b,c = v
        return (c+d,a+c,b+s*c)
    def cross(u,v):
        return tuple(u[i-2]*v[i-1]-u[i-1]*v[i-2] for i in range(3))
    def dot(u,v):
        return sum(x*y for x,y in zip(u,v))
    cols = [(1,0,0),(0,1,0),(0,0,1)]
    for _ in range(n):
        cols = list(map(step,cols))
    cols = [tuple(x-(i==j) for j,x in enumerate(col)) for i,col in enumerate(cols)]
    adj = [cross(cols[i-2],cols[i-1]) for i in range(3)]
    K = abs(dot(adj[0],cols[0]))
    e = K//gcd(K,*(x for row in adj for x in row))
    C = Counter()
    def words(w,v):
        if len(w) == n:
            cyc = w*5
            if s:
                if '111' in cyc or 3*w.count('1') == 2*n:
                    return
            elif 5*w.count('1') == n or any('1'+'0'*i+'1' in cyc for i in range(4)):
                return
            C[tuple(dot(r,v)%K for r in adj)] += 1
            return
        words(w+'0',step(v))
        if (not w.endswith('11') if s else '1' not in w[-4:]):
            words(w+'1',step(v,1))
    words('',(0,0,0))
    hist = Counter(C.values())
    hist[0] = K-len(C)
    # Triple in Tribonacci contributes a missing class unless 3|n, then three points.
    missing = hist[0]-int(s and n%3!=0)
    return e,K,sum(C.values())-K,hist[0],hist[1],hist[2],hist[3],missing+hist[2]+2*s


def ages(s,H):
    # Each closed walk is based. The exceptional period-5 component is included here.
    U = {i:{j:int(i==j) for j in H} for i in H}
    print('n e K E zero single double triple U_direct U_graph')
    for n in range(1,30 if not s else 15):
        U = {i:{j:sum(U[abs(k)][j] for k in H[i]) for j in H} for i in H}
        tr = sum(U[i][i] for i in H)
        val = tr-6*(n%3==0)+2 if s else tr-10*(n%5==0)
        print(n,*direct(s,n),val)


if __name__ == '__main__':
    for s in (0,1):
        paths(s)
        ages(s,cycles(s))

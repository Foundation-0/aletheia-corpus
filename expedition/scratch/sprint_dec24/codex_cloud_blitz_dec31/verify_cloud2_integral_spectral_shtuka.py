# verify_cloud2_shtuka_kdv_spectral.py
from itertools import product, permutations
from collections import Counter
from math import comb, factorial
from functools import lru_cache

def dec(v):
    return tuple(sorted(v, reverse=True))

def shapes(n, r):
    return [x for x in product(range(r+1), repeat=n) if x == dec(x)]

def successors(x, a, r):
    out = set()
    for b in set(permutations(a)):
        y = dec(i+j for i,j in zip(x,b))
        if 0 <= y[-1] and y[0] <= r:
            out.add(y)
    return out

def possible(legs, r):
    z = (0,)*len(legs[0])
    states = {z}
    for a in legs:
        states = {y for x in states for y in successors(x,a,r)}
    return z in states

# Subspaces of F_2^n encoded by masks of their member vectors.
# Intersection is bitwise AND.
def dim(mask):
    return mask.bit_count().bit_length()-1

def subspaces(n):
    S = {1}
    for d in range(n):
        for u in list(S):
            if dim(u) == d:
                for v in range(1,1 << n):
                    if not (u >> v)&1:
                        S.add(u | sum(1 << (v^i) for i in range(1 << n)
                                      if (u >> i)&1))
    return sorted(S)

# Direct intersection-dimension definition.
def pairs(P,Q):
    d = [[dim(a & b) for b in Q] for a in P]
    for i in range(len(P)-1):
        for j in range(len(Q)-1):
            for _ in range(d[i][j]+d[i+1][j+1]-d[i+1][j]-d[i][j+1]):
                yield i,j

def pos(P,Q):
    return dec(j-i for i,j in pairs(P,Q))

def rel(P,Q):
    return tuple(j for i,j in pairs(P,Q))

# Complete-flag Hecke products in path order.
def swap(u,i):
    return tuple(2*i+1-a if i <= a <= i+1 else a for a in u)

@lru_cache(None)
def word(v):
    for i in range(len(v)-1):
        if v.index(i) > v.index(i+1):
            return word(swap(v,i))+(i,)
    return ()

@lru_cache(None)
def hecke(u,v,q):
    c = Counter({u:1})
    for i in word(v):
        b = Counter()
        for a,t in c.items():
            z = swap(a,i)
            if a.index(i) < a.index(i+1):
                b[z] += t
            else:
                b[z] += q*t
                b[a] += (q-1)*t
        c = b
    return c

def dif(x,y,u):
    return dec(y[j]-x[i] for i,j in enumerate(u))

def fusion(x,z,w,a,b,r,q):
    perms = list(permutations(range(len(x))))
    ans = 0
    for y in shapes(len(x),r):
        U = [u for u in perms if dif(x,y,u)==a]
        V = [v for v in perms if dif(y,z,v)==b]
        count = sum(hecke(u,v,q)[w] for u in U for v in V)
        for m in Counter(y).values():
            for i in range(1,m+1):
                f = (q**i-1)//(q-1)
                assert count%f == 0
                count //= f
        ans += count
    return ans

def flags(n):
    S = subspaces(n)
    D = S[-1]
    F = [(D,a,b,1) for a in S for b in S if a & b == b]
    T = (D,1,1,1)
    X = shapes(n,2)
    shape = {P:pos(T,P) for P in F}
    direct = {(shape[P],pos(P,Q),shape[Q]) for P in F for Q in F}
    assert len(direct)=={2:45,3:164,4:486}[n]
    if n<=3:
        rank = {(P,Q):sum(i!=0 for i in pos(P,Q)) for P in F for Q in F}
        assert all(rank[P,R]<=rank[P,Q]+rank[Q,R]
                   for P,Q,R in product(F,repeat=3))
    A = [tuple(i-2 for i in t) for t in shapes(n,4)]
    test = {(x,a,y) for x in X for a in A for y in successors(x,a,2)}
    assert test == direct
    for x,a,y in test:
        for j in range(1,n+1):
            assert sum(y[:j]) <= sum(x[:j])+sum(a[:j])
    pad = (0,)*(n-2)
    assert not possible([(2,0)+pad,(1,-1)+pad,(-2,0)+pad],2)
    C = [(1,)]
    for d in range(1,n+1):
        C = [P+(a,) for P in C for a in S
             if dim(a)==d and P[-1]&a==P[-1]]
    P = C[0]
    reps = {rel(P,R):R for R in C}
    assert len(reps) == factorial(n)
    for w,R in reps.items():
        actual = Counter((rel(P,Q),rel(Q,R)) for Q in C)
        assert all(actual[u,v]==hecke(u,v,2)[w]
                   for u in reps for v in reps)
    print("n, flags(depth<=2), closed triples, full flags:",
          n,len(F),len(test),len(C))

for n in (2,3,4):
    flags(n)

# Fusion order and fusion-support counterexamples.
e,t = (0,1),(1,0)
for q in (2,3,5,7):
    a,b,c = (1,0),(2,0),(0,0)
    assert fusion(c,(2,1),e,a,b,2,q)==q
    assert fusion(c,(2,1),e,b,a,2,q)==1
    assert fusion((1,1),(4,2),e,b,b,4,q)==0
    assert fusion((2,1),(4,3),t,b,b,4,q)==q-1
    # Cyclic submodule in k[u]/u^3 + k[u]/u, generator (u,1).
    sub = {(0,i,j,i) for i in range(q) for j in range(q)}
    assert len(sub)==q*q
    assert (0,1,0,0) not in sub
    assert (0,0,1,0) in sub

def ceildiv(a,b):
    return (a+b-1)//b

# Minimum-leg theorem, independently computed by dynamic programming.
for n in (2,3,4):
    for r in (1,2,3):
        X = shapes(n,r)
        for s in range(1,n+1):
            for b in range(1,r+1):
                dist = {(0,)*n:0}
                moves = [a for a in shapes(n,b)
                         if 0<sum(i>0 for i in a)<=s]
                for x in sorted(X,key=sum):
                    h = [ceildiv(i,b) for i in x]
                    assert dist[x]==max(max(h),ceildiv(sum(h),s))
                    for a in moves:
                        for y in successors(x,a,r):
                            dist[y] = min(dist.get(y,n*r+1),dist[x]+1)

# Exhaustive positive-variation spectra.
for n in (1,2,3):
    for r in (1,2):
        z = (0,)*n
        X = list(product(range(r+1),repeat=n))
        for s in range(1,n+1):
            scores = {z:{0}}
            for m in range(1,8):
                nxt = {x:set() for x in X}
                for x,V in scores.items():
                    for y in X:
                        if sum(i!=j for i,j in zip(x,y))<=s:
                            gain = sum(max(0,j-i) for i,j in zip(x,y))
                            nxt[y].update(a+gain for a in V)
                scores = nxt
                assert scores[z]==set(range(1+r*min(n*(m//2),m*s//2)))

# Projective uniqueness.
def threshold(p,s):
    q = p**s
    return q//2+1 if q!=2 else 1

def projective(p,k,matrix):
    m = p**k
    F = (1,1,0,1) if matrix else (1,1)
    H = threshold(p,k-1)
    found = [False]*(k+1)
    for v in product(range(-H,H+1),repeat=len(F)):
        h = max(map(abs,v))
        if not any(x%p for x in v):
            continue
        if matrix:
            a,b,c,d = v
            # Ad(I+E12) applied to the matrix v.
            w = (a+c,b+d-a-c,c,d-c)
            j = next(i for i,x in enumerate(v) if x%p)
            if any((x*v[j]-y*w[j])%m for x,y in zip(w,v)):
                continue
        diff = [x-v[0]*f for x,f in zip(v,F)]
        if all(x%m==0 for x in diff):
            continue
        for s in range(k+1):
            if all(x%(p**s)==0 for x in diff):
                assert s<k and h>=threshold(p,s)
                if h==threshold(p,s):
                    found[s]=True
    assert found==[True]*k+[False]

for p,k in [(2,1),(2,2),(2,3),(2,4),(3,2),(3,3),(5,2)]:
    for matrix in (False,True):
        projective(p,k,matrix)

# Exponents of diagonal orders in the power basis.
for k in range(1,5):
    for d in range(2,6):
        for s in range(k+1):
            a = tuple(min(k,j*(k-s)) for j in range(d))
            orders = [(0,)+w for w in product(range(k+1),repeat=d-1)
                      if w[0]<=k-s and all(w[i+j+1]<=w[i]+w[j]
                      for i in range(d-1) for j in range(d-2-i))]
            H = sum(k-i for i in a)
            assert [v for v in orders if d*k-sum(v)<=H]==[a]
            if s<k:
                assert a[:-1]+(a[-1]-1,) in orders
print("height tests passed")

# Exact rational Darboux operator and difference-operator composition.
from fractions import Fraction as Q

def det(A):
    if not A:
        return 1
    return sum((-1)**j*x*det([r[:j]+r[j+1:] for r in A[1:]])
               for j,x in enumerate(A[0]))

@lru_cache(None)
def minors(g,t):
    rows = [[comb(t+i,2*j+1) for j in range(g)] for i in range(g+1)]
    return [(-1)**(g-i)*det(rows[:i]+rows[i+1:]) for i in range(g+1)]

def D(g,t):
    a = minors(g,t)
    return [Q(x,a[-1]) for x in a]

def conv(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            c[i+j] += u*v
    return c

@lru_cache(None)
def dressed(g,m,t):
    # Right division of D Delta^m by the shifted monic D.
    a = conv(D(g,t),[(-1)**(m-i)*comb(m,i) for i in range(m+1)])
    b = [0]*(m+1)
    for j in reversed(range(m+1)):
        b[j] = a[g+j]
        for i,u in enumerate(D(g,t+j)):
            a[i+j] -= b[j]*u
    assert not any(a)
    return b

def compose(g,ms,t):
    # (a_i tau^i)(b_j tau^j) = a_i(t)b_j(t+i) tau^(i+j).
    a = [1]
    for m in ms:
        c = [0]*(len(a)+m)
        for i,u in enumerate(a):
            for j,v in enumerate(dressed(g,m,t+i)):
                c[i+j] += u*v
        a = c
    return a

for g in (1,2,3):
    m = 2*g+1
    h = g*(g+1)//2
    for t in range(m,m+(m+2)*h+1):
        L = dressed(g,2,t)
        assert L[1]+2==D(g,t)[-2]-D(g,t+2)[-2]!=0
        assert compose(g,[2,m],t)==compose(g,[m,2],t)
        assert compose(g,[m,m],t)==compose(g,[2]*m,t)
    for j in range(1,2*g,2):
        assert sum(x*comb(m+i,j) for i,x in enumerate(D(g,m)))==0
    assert sum(D(g,m))
print("Darboux tests passed")

# Finite-ring matrix operations.
def mul(A,B,m):
    return [[sum(x*y for x,y in zip(a,b))%m for b in zip(*B)] for a in A]

def power(A,j,m):
    d = len(A)
    C = [[int(i==l) for l in range(d)] for i in range(d)]
    for _ in range(j):
        C = mul(C,A,m)
    return C

def defect(M,p,k):
    A = power(M,p,p**k)
    for i,row in enumerate(A):
        row[i] -= 1
        assert all(x%p==0 for x in row)
    return [[x//p%(p**(k-1)) for x in row] for row in A]

for p in (3,5,7,11,13):
    for g in range(1,(p+1)//2):
        d = 2*g+1
        I = range(d)
        M = [[int(j==i or j==i+1) for j in I] for i in I]
        W = set(range(1,d,2))

        # Semigroup stabilizer and conductor tests.
        for a in range(d+2):
            preserves = all(j-a in W for j in W if j>=a)
            assert preserves == (a%2==0 or a>=2*g)
            assert (preserves and (a%2==1 or a+1>=2*g))==(a>=2*g)

        for k in (2,3,4):
            # All-iterate factorization on representative exponents.
            for u in (1,2,p,2*p,p*p):
                A = power(M,u,p**k)
                for i in I:
                    A[i][i] -= 1
                    for j in I:
                        b = j-i
                        v = u*comb(u-1,b-1)*pow(b,-1,p**k) if b>0 else 0
                        assert A[i][j]==v%(p**k)

            E = defect(M,p,k)
            m = p**(k-1)

            # Unit pivots of E^a prove the exact free image rank.
            for a in range(d+1):
                T = power(E,a,m)
                assert all(T[i][j]==int(j-i==a)
                           for i in I for j in I if j-i<=a)

            # The projected odd-to-even defect is unit triangular.
            assert all(E[2*i][2*j+1]==int(i==j)
                       for i in range(g) for j in range(i+1))

            # Minimal lift-dependence witness.
            if p==d==3 and k==2:
                assert E==[[0,1,1],[0,0,1],[0,0,0]]
                assert defect([[-2,1,0],[-3,1,1],[0,0,1]],3,2)==[[0]*3]*3

print("conductor and lift tests passed")

# Matrix order extension at full precision.
for d in (2,3,4,5):
    for k in (1,2,3):
        m = 2**k
        J = [[int(j==i+1) for j in range(d)] for i in range(d)]
        X = [[(m//2)*int(i==0 and j==d-2)
              for j in range(d)] for i in range(d)]
        assert not any(map(any,mul(J,X,m)))
        assert mul(X,J,m)==[[(m//2)*v for v in row]
                            for row in power(J,d-1,m)]
        assert mul(X,X,m)==[[(m//2)*int(d==2)*v%m
                             for v in row] for row in X]
print("all exact checks passed")

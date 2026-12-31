# verify_cloud4_equilibrium_observer.py
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter

def histories(t, p):
    w = [()] * len(t)
    for _ in t:
        w = [(p[i],) + w[j] for i, j in enumerate(t)]
        yield w

def audit(t, p):
    n, m = len(t), max(p)+1
    size = Counter(p)
    c = Counter(zip(p, (p[j] for j in t)))
    P = [[F(c[i,j], size[i]) for j in range(m)] for i in range(m)]
    for j in range(m):
        assert sum(size[i]*P[i][j] for i in range(m)) == size[j]
    if len(set(size.values())) == 1:
        assert all(sum(col)==1 for col in zip(*P))
    D = 1-sum(size[i]*a*a for i,row in enumerate(P) for a in row)/n
    assert (D==0) == all(len({p[t[i]] for i in range(n) if p[i]==b})==1
                         for b in range(m))
    counts = [len(set(w)) for w in histories(t,p)]
    h = counts.index(counts[-1])+1
    assert h <= n-m+1 and counts[:h] == sorted(set(counts))
    assert counts[h-1:] == [counts[-1]]*(n-h+1)
    assert (h==1) == (D==0)
    k = h if counts[-1]==n else None
    if k:
        assert m**k >= n
    return P,D,counts,k

def census(n):
    X = tuple(range(n))
    perms = list(permutations(X))
    totals = [0]*3
    for p in product(X, repeat=n):
        if max(p)==n-1 or any(a>1+max(p[:i],default=-1)
                              for i,a in enumerate(p)):
            continue
        group = [s for s in perms if s!=X and tuple(p[j] for j in s)==p]
        for t in perms:
            P,D,counts,k = audit(t,p)
            sym = any(all(t[s[i]]==s[t[i]] for i in X) for s in group)
            assert sym == (k is None)
            totals[0 if not D else 1 if k else 2] += 1
    return totals

for n,expected in enumerate(([2,0,0],[12,12,0],[96,216,24],[720,4320,1080]),2):
    got = census(n)
    assert got==expected
    print(n,got)

def cycle(n):
    return tuple(range(1,n))+(0,)

for n in range(3,13):
    for m in range(2,n):
        a = n-m+1
        assert audit(cycle(n), (0,)*a+tuple(range(1,m)))[3]==a

def balanced(n,m):
    letters = range(m)
    c = {(i,):n//m+int(i<n%m) for i in letters}
    while max(c.values())>1:
        h = len(next(iter(c)))
        a = n//m**(h+1)
        new = {}
        for w in product(letters, repeat=h-1):
            cols = sorted(letters,key=lambda j:-c[w+(j,)])
            pos = 0
            for i in letters:
                r = c[(i,)+w]-m*a
                chosen = {cols[(pos+j)%m] for j in range(r)}
                pos += r
                for j in letters:
                    new[(i,)+w+(j,)] = a+int(j in chosen)
        c = new
    words = [w for w in c if c[w]]
    starts = {}
    for i,w in enumerate(words):
        starts.setdefault(w[:-1],[]).append(i)
    t = tuple(starts[w[1:]].pop() for w in words)
    p = tuple(w[0] for w in words)
    for j,W in enumerate(histories(t,p),1):
        assert len(set(W))==min(n,m**j)
        if m**j>=n:
            break

for m in range(2,9):
    for n in range(m+1,65):
        balanced(n,m)

def torus(q,b):
    t = tuple(((x+b*y)%q)*q+y for x,y in product(range(q),repeat=2))
    return t, tuple(i//q for i in range(q*q))

for q in range(2,9):
    t,p = torus(q,1)
    assert audit(t,p)[1:] == (F(q-1,q),[q]+[q*q]*(q*q-1),2)
    assert audit(t,tuple(i%q for i in range(q*q)))[1]==0
t,p = torus(4,2)
assert audit(t,p)[1:]==(F(1,2),[4]+[8]*15,None)
assert audit((0,1,3,2),(0,0,0,1))[1:]==(F(1,3),[2,3,3,3],None)
P,D,_,_ = audit((0,3,1,2),(0,2,1,0))
assert P==[[F(1,2),F(1,2),0],[0,0,1],[1,0,0]] and D==F(1,4)
P,D,_,_ = audit((1,2,0,3,4,5),(0,1,2,0,1,2))
assert D==F(1,2) and P[0][1]!=P[1][0]
for l in range(2,7):
    X = list(product(range(2),repeat=l))
    t = tuple(X.index(x[1:]+x[:1]) for x in X)
    assert audit(t,tuple(x[0] for x in X))[3]==l
    a = audit(t,tuple(x[0]^x[1] for x in X))
    assert a[2][:l]==[2**min(i,l-1) for i in range(1,l+1)] and a[3] is None

def tr(A):
    return list(map(list,zip(*A)))

def mul(A,B):
    return [[sum(x*y for x,y in zip(r,c)) for c in tr(B)] for r in A]

def eye(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]

def reduce_rows(A):
    B = [list(map(F,r)) for r in A]
    piv = []
    for j in range(len(B[0])):
        i = len(piv)
        u = next((u for u in range(i,len(B)) if B[u][j]),None)
        if u is None:
            continue
        B[i],B[u] = B[u],B[i]
        B[i] = [a/B[i][j] for a in B[i]]
        for v,row in enumerate(B):
            if v!=i:
                B[v] = [a-row[j]*b for a,b in zip(row,B[i])]
        piv.append(j)
    return B,piv

def inv(A):
    n = len(A)
    B,piv = reduce_rows([r+s for r,s in zip(A,eye(n))])
    assert piv[:n]==list(range(n))
    return [r[n:] for r in B]

def obs(O,M,k):
    A = []
    for _ in range(k):
        A.extend(O)
        O = mul(O,M)
    return A

def filt(A,W=None):
    W = eye(len(A)) if W is None else W
    B,piv = reduce_rows(A)
    if not piv:
        return tr(A)
    U = tr(B[:len(piv)])
    C = mul(A,U)
    H = mul(tr(C),W)
    R = mul(U,mul(inv(mul(H,C)),H))
    Q,J = mul(R,A),mul(A,R)
    assert mul(A,Q)==A and mul(Q,R)==R and Q==tr(Q)
    assert mul(W,J)==tr(mul(W,J))
    return R

def amp(A):
    G = inv(mul(tr(A),A))
    R = filt(A)
    assert mul(R,tr(R))==G
    return sum(row[i] for i,row in enumerate(G))

O = [[1,1]]
def medium(b):
    return [[1,0],[0,b]]

assert filt(obs(O,eye(2),2))==[[F(1,4)]*2]*2
assert filt(obs(O,medium(0),3),[[1,0,0],[0,2,0],[0,0,3]])==[
    [0,F(2,5),F(3,5)],[1,F(-2,5),F(-3,5)]]
for k in range(2,8):
    assert amp(obs([[1,0]],[[0,1],[1,0]],k))==F(1,k//2)+F(1,(k+1)//2)
    for b in [0,F(1,2),F(9,10),F(99,100)]:
        z = [b**i for i in range(k)]
        L = sum((z[i]-z[j])**2 for i in range(k) for j in range(i))
        a = amp(obs(O,medium(b),k))
        assert a==F(k+sum(x*x for x in z),L)
        if k==2:
            assert a==F(3+b*b,(1-b)**2)
            print(b,a)

def center(rows):
    mu = [F(sum(c),len(rows)) for c in zip(*rows)]
    return [[x-y for x,y in zip(r,mu)] for r in rows]

def norm2(A):
    return sum(x*x for r in A for x in r)

def risk(A,m):
    groups = {}
    for s in product((-1,1), repeat=2):
        y = mul([s],tr(A))[0]
        assert all(-2<=v<=2 for v in y)
        w = tuple(min(m-1,((v+2)*m)//4) for v in y)
        groups.setdefault(w,[]).append(s)
    R = filt(A)
    total = 0
    for S in groups.values():
        X = center(S)
        Z = mul(X,tr(A))
        V = mul(Z,tr(R))
        K = [[x-y for x,y in zip(u,v)] for u,v in zip(X,V)]
        assert norm2(X)==norm2(K)+norm2(V)
        total += norm2(X)
    e = F(total,4)
    assert e >= 4*F(4-len(groups),8)
    if len(reduce_rows(A)[1])==2:
        assert e <= amp(A)*len(A)*F(4,m*m)
    return e

A = obs(O,medium(F(1,2)),2)
assert A==obs(O,mul(medium(2),medium(F(1,4))),2)
assert risk(A,2)==F(1,2) and risk(A,4)==0
assert risk(obs(O,medium(F(1,2)),3),2)==F(1,2)
B = obs(O,[[F(3,4),F(1,4)],[F(1,4),F(3,4)]],2)
C = obs(O,[[1,F(-3,2)],[0,F(1,2)]],2)
assert amp(C)==1 and risk(A,3)==1 and risk(C,3)==0
assert risk(C,2)==F(1,2) and risk(C,4)==0
assert risk(B,3)==1
print([[risk(D,m) for m in (2,3,4)] for D in (A,B,C)])
assert risk(B,2)==F(4,3) and risk(B,4)==1
print("All checks passed")

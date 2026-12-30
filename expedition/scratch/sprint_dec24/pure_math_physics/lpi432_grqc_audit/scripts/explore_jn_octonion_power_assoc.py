"""Exploratory check (own code): for Hermitian octonionic n x n matrices with Jordan product
X o Y = (XY+YX)/2, test (a) Jordan identity and (b) power-associativity (X^2 o X^2 vs (X^2 o X) o X)
for n = 3, 4. Purpose: Paper V README says J_n(O), n>=4 'fail power-associativity'; its theorem
(thm:generations_bracket) actually exhibits a Jordan-identity failure. These are different properties.
Fano triples (oriented) as stated in the audited Paper II, eq:fano_triples (a fact, not copied code).
Run: python3 -I explore_jn_octonion_power_assoc.py
"""
import random, itertools, json
T = [(1,2,3),(1,4,5),(1,7,6),(2,4,6),(2,5,7),(3,4,7),(3,6,5)]
M = {}
for (a,b,c) in T:
    for (x,y,z) in [(a,b,c),(b,c,a),(c,a,b)]:
        M[(x,y)] = (1,z); M[(y,x)] = (-1,z)
def omul(p,q):
    r=[0.0]*8
    for i,pi in enumerate(p):
        if pi==0: continue
        for j,qj in enumerate(q):
            if qj==0: continue
            if i==0: r[j]+=pi*qj
            elif j==0: r[i]+=pi*qj
            elif i==j: r[0]-=pi*qj
            else:
                s,k=M[(i,j)]; r[k]+=s*pi*qj
    return r
def conj(p): return [p[0]]+[-x for x in p[1:]]
def add(p,q): return [a+b for a,b in zip(p,q)]
def scal(s,p): return [s*a for a in p]
Z=[0.0]*8
def mmul(X,Y):
    n=len(X); return [[ (lambda acc: acc)(sum_o([omul(X[i][k],Y[k][j]) for k in range(n)])) for j in range(n)] for i in range(n)]
def sum_o(L):
    r=[0.0]*8
    for v in L: r=add(r,v)
    return r
def jor(X,Y):
    A=mmul(X,Y); B=mmul(Y,X); n=len(X)
    return [[scal(0.5,add(A[i][j],B[i][j])) for j in range(n)] for i in range(n)]
def herm(n,rng):
    X=[[Z[:] for _ in range(n)] for _ in range(n)]
    for i in range(n):
        X[i][i]=[rng.uniform(-1,1)]+[0.0]*7
        for j in range(i+1,n):
            v=[rng.uniform(-1,1) for _ in range(8)]
            X[i][j]=v; X[j][i]=conj(v)
    return X
def diff(A,B):
    return max(abs(a-b) for ra,rb in zip(A,B) for x,y in zip(ra,rb) for a,b in zip(x,y))
rng=random.Random(12345); out={}
for n in (3,4):
    ja=[];pa=[];pa5=[]
    for _ in range(5):
        X=herm(n,rng); Y=herm(n,rng)
        X2=jor(X,X)
        ja.append(diff(jor(jor(X2,Y),X), jor(X2,jor(Y,X))))
        X3=jor(X2,X)
        pa.append(diff(jor(X2,X2), jor(X3,X)))
        pa5.append(diff(jor(jor(X2,X2),X), jor(X3,X2)))
    out[f"n={n}"]={"max_jordan_identity_violation":max(ja),"max_power_assoc_violation_deg4":max(pa),"max_power_assoc_violation_deg5":max(pa5)}
print(json.dumps(out,indent=2))

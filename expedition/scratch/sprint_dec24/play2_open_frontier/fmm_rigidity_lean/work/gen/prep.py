"""Prepare exact integer certificate data for the q444 Lean module."""
import json, itertools
from fractions import Fraction as F
SRC='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/'
d=json.load(open(SRC+'schemes/q444.json'))
rig=json.loads(open(SRC+'results/rigidity.jsonl').readline())
U=[[F(x) for x in r] for r in d['U']]; V=[[F(x) for x in r] for r in d['V']]; W=[[F(x) for x in r] for r in d['W']]
U2=[[int(2*x) for x in r] for r in U]; V2=[[int(2*x) for x in r] for r in V]; Wi=[[int(x) for x in r] for r in W]
assert all(2*x==y for r,s in zip(U,U2) for x,y in zip(r,s)) and all(2*x==y for r,s in zip(V,V2) for x,y in zip(r,s)) and all(x==y for r,s in zip(W,Wi) for x,y in zip(r,s))
def mul(a,b): return [sum(a[4*i+k]*b[4*k+j] for k in range(4)) for i in range(4) for j in range(4)]
def tr(a): return a[0]+a[5]+a[10]+a[15]
# Brent, cyclic convention: sum U[i,j] V[k,l] W[h,g] = 4 [j=k][l=h][g=i]
for a,b,c in itertools.product(range(16),repeat=3):
    i,j=divmod(a,4);k,l=divmod(b,4);h,g=divmod(c,4)
    s=sum(U2[t][a]*V2[t][b]*Wi[t][c] for t in range(48))
    assert s==4*(j==k and l==h and g==i)
A=rig['integral']; B=rig['fractional']
edges=[]
for i,j,a,b,val in rig['edges']:
    assert val=='1/2'
    ap=i+j-a; bp=i+j-b
    m=mul(mul(mul(mul(mul(U2[i],V2[a]),Wi[b]),U2[j]),V2[ap]),Wi[bp])
    assert tr(m)==8, tr(m)
    edges.append((A.index(i),B.index(j),a==i,b==i))
# integral outer products for A, fractional for B
def outer_int(t): return all((x*y*z).denominator==1 for x in U[t] for y in V[t] for z in W[t])
assert all(outer_int(t) for t in A) and not any(outer_int(t) for t in B)
facs=[U2,V2,Wi]
bases=[]
for k in range(3):
    def gen1(t):
        a,b,c=[facs[(k+s)%3][t] for s in range(3)]
        m=mul(mul(a,b),c); assert all(x%4==0 for x in m); return [x//4 for x in m]
    words=rig['bases'][k]['words']
    N=[gen1(w[0]) if len(w)==1 else mul(gen1(w[0]),gen1(w[1])) for w in words]
    # integer inverse of the 16x16 matrix with rows N
    M=[[F(x) for x in row] for row in N]
    n=16; aug=[M[r]+[F(int(r==c)) for c in range(n)] for r in range(n)]
    for c in range(n):
        p=next(r for r in range(c,n) if aug[r][c]!=0); aug[c],aug[p]=aug[p],aug[c]
        pv=aug[c][c]; aug[c]=[x/pv for x in aug[c]]
        for r in range(n):
            if r!=c and aug[r][c]!=0:
                f=aug[r][c]; aug[r]=[x-f*y for x,y in zip(aug[r],aug[c])]
    Minv=[[aug[r][n+c] for c in range(n)] for r in range(n)]  # Minv = M^-1
    assert all(x.denominator==1 for row in Minv for x in row)
    Minv=[[int(x) for x in row] for row in Minv]
    # we need E_e = sum_w C[e][w] N_w, i.e. C * M = I, so C = M^-1
    for e in range(16):
        for f in range(16):
            assert sum(Minv[e][w]*N[w][f] for w in range(16))==int(e==f)
            assert sum(N[e][w]*Minv[w][f] for w in range(16))==int(e==f)
    bases.append(dict(words=words,N=N,C=Minv))
    print('mode',k,'max |C| =',max(abs(x) for r in Minv for x in r))
json.dump(dict(U2=U2,V2=V2,W=Wi,A=A,B=B,edges=edges,bases=bases),open('q444_cert.json','w'))
from collections import Counter
print(len(edges), Counter(e[0] for e in edges).most_common(2), Counter(e[1] for e in edges).most_common(2))
print(Counter((e[2],e[3]) for e in edges))

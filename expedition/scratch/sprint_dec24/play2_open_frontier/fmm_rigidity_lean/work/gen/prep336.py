import json, itertools
from fractions import Fraction as F
SRC='[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/fmm_ternary_search/deliverable/'
d=json.load(open(SRC+'schemes/q336.json'))
n,m,p=d['shape']; r=d['rank']
U=[[F(x) for x in row] for row in d['U']]; V=[[F(x) for x in row] for row in d['V']]; W=[[F(x) for x in row] for row in d['W']]
print(len(U[0]),len(V[0]),len(W[0]))
U1=[[int(x) for x in row] for row in U]; V4=[[int(4*x) for x in row] for row in V]; W2=[[int(2*x) for x in row] for row in W]
assert all(F(a)==b for ra,rb in zip(U1,U) for a,b in zip(ra,rb))
assert all(F(a,4)==b for ra,rb in zip(V4,V) for a,b in zip(ra,rb))
assert all(F(a,2)==b for ra,rb in zip(W2,W) for a,b in zip(ra,rb))
# Brent: sum U[i,j] V[k,l] W[h,g] = 8 [j=k][l=h][g=i], U n x m, V m x p, W p x n
for i,j,k,l,h,g in itertools.product(range(n),range(m),range(m),range(p),range(p),range(n)):
    s=sum(U1[t][i*m+j]*V4[t][k*p+l]*W2[t][h*n+g] for t in range(r))
    assert s==8*(j==k and l==h and g==i)
def mul(A,B,a,b,c): return [sum(A[i*b+k]*B[k*c+j] for k in range(b)) for i in range(a) for j in range(c)]
tr=[]
for t in range(r):
    M=mul(mul(U1[t],V4[t],n,m,p),W2[t],n,p,n)
    s=sum(M[i*n+i] for i in range(n)); tr.append(s); assert s%8!=0
print(sorted(set(tr)))
json.dump(dict(U1=U1,V4=V4,W2=W2,traces=tr),open('q336_cert.json','w'))

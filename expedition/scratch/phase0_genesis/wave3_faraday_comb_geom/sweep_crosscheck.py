"""Independent permutation counts and prime-field checks without using Smith reduction."""
from collections import Counter
from itertools import product, combinations, permutations
from time import process_time
def rank(G,S,p):
    a=[[G[i][j]%p for j in S] for i in S]
    r=0
    for k in range(len(S)):
        i=next((i for i in range(r,len(a)) if a[i][k]),None)
        if i is None:continue
        a[r],a[i]=a[i],a[r]
        pivot=pow(a[r][k],-1,p)
        for i in range(r+1,len(S)):
            if a[i][k]:
                c=a[i][k]*pivot%p
                a[i]=[(x-y*c)%p for x,y in zip(a[i],a[r])]
        r+=1
    return r
t=process_time()
nons=[]
for n in range(1,5):
    pairs=list(product(range(n),repeat=2))
    h=0
    for perm in permutations(range(n)):
        if perm==tuple(range(n)):continue
        sigma=[(perm[i]*n+perm[j],i*n+j) for i,j in pairs if perm[i]!=i or perm[j]!=j]
        h+=sum(all(((x>>a)^(x>>b))&1==0 for a,b in sigma) for x in range(1<<(n*n)))
    nons.append(h)
print('all nonidentity full maps',nons,process_time()-t,flush=True)
assert nons==[0,4,112,7520]
t=process_time()
c=[[0,1,1,1],[-1,0,1,-1],[-1,-1,0,1],[-1,1,-1,0]]
G=[[c[i//4][j//4]*c[i%4][j%4] for i in range(16)] for j in range(16)]
# Paley(9) border, quadratic character via norm x^2+y^2 on F_3[i]
U=list(product(range(3),repeat=2))
H=[[0]+[1]*9]+[[1]+[(0,1,-1)[((x-u)**2+(y-v)**2)%3] for u,v in U] for x,y in U]
for A in (G,H):
    assert all(sum(x*y for x,y in zip(r,s))==9*(i==j) for i,r in enumerate(A) for j,s in enumerate(A))
    assert rank(A,range(len(A)),3)==4
    f=Counter()
    for n in range(len(A)+1):
        for S in combinations(range(len(A)),n):
            # Every minor is at most 3^16 by the row norm, hence the large prime gives Q-rank.
            diff=rank(A,S,2147483647)-rank(A,S,5)
            if diff:
                assert diff==1
                f[n]+=1
    print('independent rank checks',len(A),f,process_time()-t,flush=True)
    assert f==({8:72} if len(A)==16 else {4:180,5:72,6:180})

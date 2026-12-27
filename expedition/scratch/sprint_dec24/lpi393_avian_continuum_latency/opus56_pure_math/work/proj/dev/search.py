import itertools, random
from fractions import Fraction as F
def knn(P,k):
    n=len(P); A=[[0]*n for _ in range(n)]
    for i in range(n):
        d=[(sum((a-b)**2 for a,b in zip(P[i],P[j])),j) for j in range(n) if j!=i]
        ds=[x for x,_ in d]
        if len(set(ds))<len(ds): return None
        d.sort()
        for _,j in d[:k]: A[i][j]=1
    return A
def charpoly(M):
    n=len(M); c=[F(1)]; N=[[F(0)]*n for _ in range(n)]
    I=[[F(int(i==j)) for j in range(n)] for i in range(n)]
    for k in range(1,n+1):
        T=[[N[i][j]+c[-1]*I[i][j] for j in range(n)] for i in range(n)]
        N=[[sum(M[i][l]*T[l][j] for l in range(n)) for j in range(n)] for i in range(n)]
        c.append(-sum(N[i][i] for i in range(n))/k)
    return c
def trim(p):
    while p and p[0]==0: p=p[1:]
    return p
def rem(a,b):
    a=a[:]
    while len(a)>=len(b):
        q=a[0]/b[0]
        for i in range(len(b)): a[i]-=q*b[i]
        a=a[1:]
    return trim(a)
def divq(a,b):
    a=a[:]; q=[]
    while len(a)>=len(b):
        t=a[0]/b[0]; q.append(t)
        for i in range(len(b)): a[i]-=t*b[i]
        a=a[1:]
    return q
def der(p):
    n=len(p)-1; return [c*(n-i) for i,c in enumerate(p[:-1])]
def gcd(a,b):
    while b: a,b=b,rem(a,b)
    return a
def realroots(p):
    seq=[p,der(p)]
    while True:
        r=rem(seq[-2],seq[-1])
        if not r: break
        seq.append([-x for x in r])
    def var(signs):
        s=[x for x in signs if x]; return sum(1 for a,b in zip(s,s[1:]) if a*b<0)
    sg=lambda x:(x>0)-(x<0)
    plus=[sg(q[0]) for q in seq]; minus=[sg(q[0])*(-1)**((len(q)-1)%2) for q in seq]
    return var(minus)-var(plus)
def nonreal(A):
    n=len(A); L=[[F((sum(A[i]) if i==j else 0)-A[i][j]) for j in range(n)] for i in range(n)]
    p=charpoly(L); g=gcd(p,der(p)); q=divq(p,g)
    return (len(q)-1)-realroots(q), p
found={}
for n in (3,4,5):
    for k in range(1,n-1):
        for dim,rngs in ((1,range(0,14)),(2,None)):
            hit=None;cnt=0
            if dim==1:
                it=(tuple((x,) for x in (0,)+c) for c in itertools.combinations(range(1,14),n-1))
            else:
                rnd=random.Random(1); it=(tuple((rnd.randint(0,5),rnd.randint(0,5)) for _ in range(n)) for _ in range(6000))
            seen=set()
            for P in it:
                if len(set(P))<n: continue
                A=knn(P,k)
                if A is None: continue
                key=tuple(map(tuple,A))
                if key in seen: continue
                seen.add(key); cnt+=1
                nr,p=nonreal(A)
                if nr: hit=(P,A,[str(x) for x in p]); break
            print(n,k,dim,cnt,hit,flush=True)

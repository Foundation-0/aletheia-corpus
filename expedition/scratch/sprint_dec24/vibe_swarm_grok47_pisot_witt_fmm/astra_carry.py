"""Search for, then directly check, an obstruction to one more unrestricted lifting step."""
from astra_walsh import *
import random,json
def trial(name,n,A):
    m=n*n;L=m**3;N=3*m*len(A)
    T=[int(a%n==b//n and c==a//n*n+b%n) for a,b,c in product(range(m),repeat=3)]
    J=[0]*L
    def err(V):
        E=[-t for t in T]
        for u,v,w in V:
            for a,b,c in product(*([i for i,x in enumerate(row) if x] for row in (u,v,w))):
                E[(a*m+b)*m+c]+=u[a]*v[b]*w[c]
        return E
    for h,term in enumerate(A):
        for t in range(3):
            for a,b,c in product(*(range(m) if i==t else d for i,d in enumerate(term))):
                J[(a*m+b)*m+c]^=1<<(1+3*m*h+t*m+(a,b,c)[t])
    def factors(x):
        return [[[int(i in d)+2*((x>>(1+3*m*h+m*t+i))&1) for i in range(m)]
                 for t,d in enumerate(term)] for h,term in enumerate(A)]
    E=err(factors(0));assert all(e%2==0 for e in E)
    rank,X,_=solve([j^((e//2)&1) for j,e in zip(J,E)],N)
    if X is None:return
    rng=random.Random(481)
    for seq in range(8):
        y=rng.getrandbits(N)<<1|1
        x=sum(((a&y).bit_count()%2)<<i for i,a in enumerate(X))
        V=factors(x);E=err(V)
        assert all(e%4==0 for e in E)
        r,Y,z=solve([j^((e//4)&1) for j,e in zip(J,E)],N)
        if z is None:continue
        path=root/f'astra_carry_{name}.json'
        path.write_text(json.dumps({'factors':V,'cells':list(bits(z))})+'\n')
        data=json.loads(path.read_text());V=data['factors'];D=data['cells']
        E=err(V)
        assert all(e%4==0 for e in E) and sum(E[i]//4 for i in D)%2
        for h,term in enumerate(V):
            assert all({i for i,w in enumerate(v) if w%2}==set(A[h][t]) for t,v in enumerate(term))
            for t in range(3):
                C=Counter()
                for k in D:
                    p=k//(m*m),k//m%m,k%m
                    C[p[t]]+=term[t-1][p[t-1]]*term[t-2][p[t-2]]
                assert all(w%2==0 for w in C.values())
        print(name,len(A),rank,seq,len(D),path.name)
        return
if __name__=='__main__':
    for name,n,A in cases():
        if name in ('alpha3','laderman','strassen2','ghost26'):trial(name,n,A)

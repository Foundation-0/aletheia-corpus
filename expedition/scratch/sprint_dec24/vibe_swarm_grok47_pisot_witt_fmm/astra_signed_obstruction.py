"""Give an explicit obstructed *sign-only* mod 4 residue for Strassen squared."""
from astra_walsh import solve, bits
from astra_ghost import S
from itertools import product
from functools import reduce
from operator import xor
from collections import Counter
from pathlib import Path
import json

def join(i,j):
    return 4*(2*(i//2)+j//2)+2*(i%2)+j%2

def witness():
    R=[[] for _ in range(4096)]
    J=[0]*4096
    M=[];k=0
    for h,(u,v) in enumerate(product(S,repeat=2)):
        term=[]
        for t,(p,q) in enumerate(zip(u,v)):
            d={}
            for i in sorted(join(a,b) for a in p for b in q):
                if t==2 or d:k+=1;d[i]=1<<k
                else:d[i]=0
            term.append(d)
        M.append(term)
        for a,b,c in product(*term):
            R[256*a+16*b+c].append(term[0][a]^term[1][b]^term[2][c])
        for t in range(3):
            for a,b,c in product(*(range(16) if j==t else d for j,d in enumerate(term))):
                J[256*a+16*b+c]^=1<<(1+48*h+16*t+(a,b,c)[t])
    _,X,_=solve([reduce(xor,s,len(s)//2%2) for s in R],k)
    freq=[[reduce(xor,(X[i] for i in bits(u)),0) for u in s] for s in R]
    # Keep the supports of all row dependencies. A bit marks a nonzero error.
    P={};duals=[]
    for i,u in enumerate(J):
        v=1<<i
        while u and u.bit_length() in P:
            a,b=P[u.bit_length()];u^=a;v^=b
        if u:P[u.bit_length()]=u,v
        else:duals.append(v)
    assert len(P)==2101
    duals.sort(key=int.bit_count)
    free=list(bits(reduce(int.__or__,X)&~1))
    assert len(free)==45
    relevant=[(i,s) for i,s in enumerate(freq) if len(s)>2]
    best=None
    for i,j in product(free,repeat=2):
        if i>=j:continue
        y=(1<<i)|(1<<j)|1
        nz=sum(1<<h for h,s in relevant if sum((-1)**((u&y).bit_count()%2) for u in s)!=len(s)%2)
        d=next((v for v in duals if (v&nz).bit_count()%2),None)
        if d:
            record=(d.bit_count(),nz.bit_count(),d,y)
            if best is None or record<best:best=record
    _,_,d,y=best
    x=sum(((a&y).bit_count()%2)<<i for i,a in enumerate(X))
    V=[[[(-1)**bool(x&g[i]) if i in g else 0 for i in range(16)] for g in m] for m in M]
    return {'factors':V,'cells':list(bits(d))}

def check(data):
    V=data['factors'];cells=data['cells']
    assert len(V)==49 and all(0<=k<4096 for k in cells)
    err=[-int(a%4==b//4 and c==4*(a//4)+b%4) for a,b,c in product(range(16),repeat=3)]
    for F,(u,v) in zip(V,product(S,repeat=2)):
        assert len(F)==3
        for t,w in enumerate(F):
            assert len(w)==16 and set(w)<={-1,0,1}
            assert {i for i,k in enumerate(w) if k}=={join(i,j) for i in u[t] for j in v[t]}
            row=Counter()
            for k in cells:
                p=k//256,k//16%16,k%16
                row[p[t]]+=F[t-1][p[t-1]]*F[t-2][p[t-2]]
            assert all(a%2==0 for a in row.values())
        for a,b,c in product(*([i for i,k in enumerate(w) if k] for w in F)):
            err[256*a+16*b+c]+=F[0][a]*F[1][b]*F[2][c]
    assert all(e%4==0 for e in err)
    assert sum(err[i] for i in cells)%8==4
    print('verified all 2352 derivative columns, 4096 cells',dict(Counter(err)))
    print('dual size',len(cells),'dual RHS sum',sum(err[i] for i in cells)//4,'cells',cells)

if __name__=='__main__':
    path=Path(__file__).with_name('astra_signed_obstruction.json')
    path.write_text(json.dumps(witness())+'\n')
    check(json.loads(path.read_text()))

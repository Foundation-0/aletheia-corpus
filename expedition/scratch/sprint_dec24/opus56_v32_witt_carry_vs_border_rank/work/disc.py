import itertools, sys, random
def vecs(n,p): return list(itertools.product(range(p),repeat=n))
def tens(u,v,w,p): return tuple((a*b*c)%p for a in u for b in v for c in w)
def tensZ(u,v,w): return tuple(a*b*c for a in u for b in v for c in w)
def rref_add(basis,vec,p):
    # basis: dict pivot->row ; reduce vec
    vec=list(vec)
    for piv,row in basis.items():
        if vec[piv]%p:
            f=vec[piv]
            vec=[(x-f*y)%p for x,y in zip(vec,row)]
    return vec
def insert(basis,vec,p):
    vec=rref_add(basis,vec,p)
    for i,x in enumerate(vec):
        if x%p:
            inv=pow(x,p-2,p); vec=[(y*inv)%p for y in vec]
            for k in list(basis):
                r=basis[k]
                if r[i]: f=r[i]; basis[k]=[(a-f*b)%p for a,b in zip(r,vec)]
            basis[i]=vec; return True
    return False
def unit(n,i): return tuple(1 if j==i else 0 for j in range(n))
def tangent(U,dims,p):
    n1,n2,n3=dims; B={}
    for (u,v,w) in U:
        for i in range(n1): insert(B,tens(unit(n1,i),v,w,p),p)
        for i in range(n2): insert(B,tens(u,unit(n2,i),w,p),p)
        for i in range(n3): insert(B,tens(u,v,unit(n3,i),p),p)
    return B
def kappa(U,p):
    S=None
    for (u,v,w) in U:
        t=tensZ(u,v,w); S=t if S is None else tuple(a+b for a,b in zip(S,t))
    assert all(x%p==0 for x in S)
    return tuple((x//p)%p for x in S)
def run(dims,p,D,limit=None,seed=1):
    n1,n2,n3=dims
    trip=[(u,v,w) for u in vecs(n1,p) for v in vecs(n2,p) for w in vecs(n3,p)]
    bytens={}
    for t in trip: bytens.setdefault(tens(*t,p),[]).append(t)
    N=n1*n2*n3; bad=0; tot=0; ex=None
    it=itertools.product(trip,repeat=D-1) if limit is None else (tuple(random.Random(seed*1000003+k).choice(trip) for _ in range(D-1)) for k in range(limit))
    for pre in it:
        s=[0]*N
        for t in pre:
            x=tens(*t,p); s=[(a+b)%p for a,b in zip(s,x)]
        need=tuple((-a)%p for a in s)
        for last in bytens.get(need,[]):
            U=list(pre)+[last]; tot+=1
            k=kappa(U,p); B=tangent(U,dims,p)
            r=rref_add(B,k,p)
            if any(r):
                bad+=1
                if ex is None: ex=(U,k,len(B))
    return tot,bad,ex
if __name__=="__main__":
    dims=tuple(map(int,sys.argv[1].split('x'))); p=int(sys.argv[2]); D=int(sys.argv[3])
    lim=int(sys.argv[4]) if len(sys.argv)>4 else None
    print(dims,p,D,run(dims,p,D,lim))

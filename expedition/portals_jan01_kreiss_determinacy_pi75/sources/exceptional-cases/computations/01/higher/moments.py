"""Central character certificates for non-real groups with one order-two orbit."""
import sys,time,json
from functools import lru_cache
import numpy as np
sys.path.insert(0,'../g32')
from trunc import arr,p,key,matinv,inv,powers
now=time.monotonic()
N=int(sys.argv[1])
f=json.load(open(f'g{N}.json'))
n=len(f['V'][0]);I=np.eye(n,dtype=np.int64)
S=arr(f['sizes']);T=arr(f['Tmod']);gs=arr(f['Vmod'])
R=[]
for word in f['words']:
    w=I
    for i in word:w=w@gs[i-1]%p
    R.append(w)
R=arr(R)
assert (R.trace(axis1=1,axis2=2)%p==T[f['extRefl'][1]-1]).all()
assert np.all(gs@gs%p==I)
rng=np.random.default_rng(42105)
refs=[R[1]]
seen=set()
for w in refs:
    seen.add(key(w))
    for a in gs:
        b=a@w@a%p
        if key(b) not in seen:
            refs.append(b);seen.add(key(b))
assert len(refs)==S[1]
rows=[]
for s in refs:
    H=(s-I)%p
    r=next(v for v in H if np.any(v));j=next(j for j in range(n) if r[j])
    assert np.all((H*r[j]-H[:,j,None]*r)%p==0)
    rows.append(r)
refs=arr(refs);rows=arr(rows)
def samples():
    Y=np.tile(I,(8000,1,1)); Z=Y.copy()
    for k in range(66):
        g=gs[rng.integers(len(gs),size=len(Y))]
        Y=Y@g%p;Z=g@Z%p
    Y[:4000]=Y[:4000]@gs[0]%p; Z[:4000]=gs[0]@Z[:4000]%p
    return Y,Z
def lookup():
    # Baby steps and giant steps in a conjugacy orbit.
    D={}
    X=(refs[None,:,:,:]@R[:,None,:,:])%p
    U=X.reshape(-1,n,n)
    left=np.arange(len(U))
    L=np.zeros(len(U),int)
    G=np.zeros_like(U);B=np.zeros_like(U)
    for it in range(50):
        Y,Z=samples()
        for i,w in enumerate(R):
            m=min(8000,1+int(3*S[i]**.5))
            a=Y[:m]@w@Z[:m]%p
            for j,t in enumerate(a):D[key(t)]=(i,Y[j],Z[j])
        for k in range(40):
            ids=rng.integers(len(Y),size=len(left))
            Q=Y[ids]@U[left]@Z[ids]%p
            rest=[]
            for j,v in enumerate(Q):
                u=left[j];t=D.get(key(v))
                if t is None:rest.append(u);continue
                i,y,b=t;L[u]=i;G[u]=Z[ids[j]]@y%p;B[u]=b@Y[ids[j]]%p
            left=arr(rest)
            if not len(left):break
        if not len(left):break
    assert not len(left) and np.all(G@R[L]@B%p==U) and np.all(G@B%p==I)
    print(N,"classes checked",len(U),it,len(D),round(time.monotonic()-now,1),flush=True)
    return L.reshape(X.shape[:2]),G.reshape(X.shape),B.reshape(X.shape)
L,G,B=lookup()
def vec(i,d):
    if i==1:yield (d,);return
    for j in range(d+1):
        for u in vec(i-1,d-j):yield (j,)+u
@lru_cache(None)
def exps(d):return arr(list(vec(n,d)))
def evalm(X,d):
    P=[np.ones_like(X)]
    for j in range(d):P.append(P[-1]*X%p)
    e=exps(d);P=arr(P)
    a=P[e[:,0],:,0]
    for j in range(1,n):a=a*P[e[:,j],:,j]%p
    return a.T
@lru_cache(None)
def pts(d):
    P=exps(d) if d else arr([[1]*n])
    return P,matinv(evalm(P,d))
def initialize(d):
    x,A=pts(d);Y=0
    for s in refs:Y=Y+powers(x@(s-I).T@x.T%p,d)
    return A@(Y%p)%p@A.T%p
@lru_cache(None)
def grid(d):
    while True:
        x=pts(d)[0]@rng.integers(p,size=(n,n))%p
        if np.all((x@rows.T)%p):return x,matinv(evalm(x,d))
def step(Z,d):
    x,A=grid(d);out={}
    for j,w in enumerate(R):
        if not j:continue
        i=next(i for i in range(n) if np.any((I-w)[:,i]))
        keep=[k for k,v in enumerate(L[j]) if v in Z and rows[k,i]]
        if not keep:continue
        while True:
            y=pts(d)[0]@rng.integers(p,size=(n,n))%p
            div=y@(I-w)[:,i]%p
            if np.all(div):break
        M=0
        for k in keep:
            v,h,g,s,r=L[j,k],G[j,k],B[j,k],refs[k],rows[k]
            X=(evalm(x@g.T%p,d+1)-evalm(x@s.T@g.T%p,d+1))%p
            Y=evalm(y@s@h%p,d+1)
            U=(X@Z[v]%p@Y.T)%p
            M=M-U*(r[i]*inv(x@r%p)%p)[:,None]
        U=A@(M%p*inv(div)%p)%p@matinv(evalm(y,d)).T%p
        if np.any(U):out[j]=U
    return out
def calc(d):
    Z={0:initialize(d)}
    for k in range(1,d+1):
        Z=step(Z,d-k)
        print(N,d,k,len(Z),round(time.monotonic()-now,2),flush=True)
    z=arr([int(Z[j][0,0]) if j in Z else 0 for j in range(len(R))])
    return T@(z*S%p)%p*inv(T[:,0])%p
def blocks(Y):
    Q={}
    for j,v in enumerate(Y):Q.setdefault(tuple(v),[]).append(j+1)
    return sorted(Q.values())
parts=sorted(json.loads(open(f'G{N}.out').read().replace('\\\n',''))[0][2])
Y=[S[1]*T[:,1]%p*inv(T[:,0])%p]
for d in map(int,sys.argv[2:]):
    Y.append(calc(d))
    Q=blocks(arr(Y).T)
    C=[v for v in Q if v not in parts]
    print(N,'moment',d,len(Q),len(parts),'missing',C[:12],flush=True)
    assert all(any(set(a)<=set(b) for b in Q) for a in parts)
    if Q==parts:
        print(N,'done',flush=True)
        np.savetxt(f'z{N}.txt',arr(Y).T,fmt='%d')
        break

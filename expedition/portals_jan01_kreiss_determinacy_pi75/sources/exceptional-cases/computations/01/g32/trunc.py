"""Central moments for G32 via equivariant evaluation. Run without -O."""
from functools import lru_cache
import numpy as np
import sys,time,json
now=time.monotonic()
p=65521
rng=np.random.default_rng(39013)
arr=lambda x:np.array(x,dtype=np.int64)
id4=np.eye(4,dtype=np.int64)
labels=[1,4]
def inv(x):
    assert np.all(x%p)
    a=np.ones_like(x)
    for b in bin(p-2)[2:]:
        a=a*a%p
        if b=='1':a=a*x%p
    return a
def matinv(A):
    n=len(A);X=np.hstack([A,np.eye(n,dtype=np.int64)])
    for j in range(n):
        i=next(i for i in range(j,n) if X[i,j])
        X[[i,j]]=X[[j,i]]
        X[j]=X[j]*pow(int(X[j,j]),-1,p)%p
        m=X[:,j].copy();m[j]=0
        X=(X-np.outer(m,X[j]))%p
    assert np.all(X[:,:n]==np.eye(n))
    return X[:,n:]
def key(a):return a.tobytes()
def setup(gs,reps):
    global ctable,ref
    igs=arr([matinv(g) for g in gs])
    ctable={};sizes=[]
    ref=[]
    for j,w in enumerate(reps):
        q=[(w,id4,id4)]
        assert key(w) not in ctable
        ctable[key(w)]=j,id4,id4
        for t,g,b in q:
            for a,u in zip(gs,igs):
                x=a@t@u%p
                if key(x) not in ctable:
                    h=a@g%p;d=b@u%p
                    ctable[key(x)]=j,h,d
                    q.append((x,h,d))
        sizes.append(len(q))
        if j in labels:
            for t,_,_ in q:
                H=(t-id4)%p
                row=next(a for a in H if np.any(a))
                i=next(i for i in range(4) if row[i])
                assert np.all((row[i]*H-H[:,i,None]*row)%p==0)
                ref.append((t,matinv(t),row,labels.index(j)))
    assert len(ctable)==sum(sizes)==155520 and len(ref)==80
    print("setup",time.monotonic()-now,len(ctable),sizes[:8],flush=True)
    return arr(sizes)
@lru_cache(None)
def exps(d):
    return arr([(a,b,c,d-a-b-c) for a in range(d+1) for b in range(d+1-a) for c in range(d+1-a-b)])
def evalm(X,d):
    P=[np.ones_like(X)]
    for j in range(d):P.append(P[-1]*X%p)
    e=exps(d);P=arr(P)
    a=P[e[:,0],:,0]
    for j in range(1,4):a=a*P[e[:,j],:,j]%p
    return a.T
@lru_cache(None)
def pts(d):
    P=exps(d) if d>0 else arr([[1,1,1,1]])
    return P,matinv(evalm(P,d))
def powers(x,d):
    a=np.ones_like(x)
    for i in range(d):a=a*x%p
    return a
def initialize(d):
    x,A=pts(d);S=0
    for t,_,r,l in ref:
        if l!=0:continue
        S=S+powers(x@(t-id4).T@x.T%p,d)
    return (A@(S%p)%p@A.T%p)[None,:,:]


@lru_cache(None)
def grid(d):
    while True:
        x=pts(d)[0]@rng.integers(p,size=(4,4))%p
        if np.all((x@arr([u for t,T,u,l in ref]).T)%p):return x,matinv(evalm(x,d))
def step(Z,k,d):
    x,A=grid(d); n=len(x)
    out={}
    for j,w in enumerate(reps):
        if not j:continue
        ind=next(i for i in range(4) if np.any((id4-w)[:,i]))
        terms=[]
        for s,b,r,l in ref:
            if not r[ind]:continue
            v,h,g=ctable[key(b@w%p)]
            if v in Z:terms.append((v,h,g,s,b,r,l))
        if not terms:continue
        while True:
            y=pts(d)[0]@rng.integers(p,size=(4,4))%p
            div=y@(id4-w)[:,ind]%p
            if np.all(div):break
        B=matinv(evalm(y,d))
        M=np.zeros((k+1,n,n),dtype=np.int64)
        for v,h,g,s,b,r,l in terms:
            # column x in V, row y in V^*; s^{-1}v etc.
            X=(evalm(x@g.T%p,d+1)-evalm(x@b.T@g.T%p,d+1))%p
            Y=evalm(y@s@h%p,d+1)
            N=(X@Z[v]%p@Y.T)%p
            M[l:l+k]-=N*(r[ind]*inv(x@r%p)%p)[:,None]
        N=A@(M%p*inv(div)%p)%p@B.T%p
        if np.any(N):out[j]=N
    return out
def calc(d):
    Z={0:initialize(d)}
    for k in range(1,d+1):
        Z=step(Z,k,d-k)
        print('step',k,len(Z),round(time.monotonic()-now,1),flush=True)
    S=np.zeros((len(reps),d+1),dtype=np.int64)
    for j,N in Z.items():S[j,:]=N[:,0,0]
    return T@(S*sizes[:,None]%p)%p*inv(T[:,0,None])%p
def load():
    global T,reps,sizes,z
    f=json.load(open('g32.json'))
    z=next(x for x in range(2,p) if (1+x+x*x)%p==0)
    def mod(X):return (arr(X)@arr([1,z]))%p
    gs=mod(f['V']);T=mod(f['T']);reps=[]
    for u in f['words']:
        x=id4
        for i in u:x=x@gs[i-1]%p
        reps.append(x)
    reps=arr(reps)
    assert np.all(T[8]==reps.trace(axis1=1,axis2=2)%p)
    sizes=setup(gs,reps)
    assert list(sizes)==f['sizes']
def check(D):
    for row in json.load(open('g32-test.json')):
        a,b,c=map(int,row['v'])
        u=(a+z*c+z*z*b)%p;v=(a+z*b+z*z*c)%p
        col=[(T[:,1]*u+T[:,4]*v)%p*inv(T[:,0])%p]
        for d,X in D.items():
            col.append(X@arr([pow(u,d-i,p)*pow(v,i,p)%p for i in range(d+1)])%p)
        blocks={}
        for part in row['parts']:
            t=arr(col).T[arr(part)-1]
            if not np.all(t==t[0]):print('SPLIT',row['v'],part,t);raise ValueError
            blocks.setdefault(tuple(t[0]),[]).append(part)
        if len(blocks)!=len(row['parts']):
            print('need',row['h'],len(blocks),len(row['parts']),[q for q in blocks.values() if len(q)>1][:2])
if __name__=='__main__':
    load()
    D={}
    for i in sys.argv[1:]:
        d=int(i)
        if not __import__('os').path.exists('Z'+i):np.savetxt('Z'+i,calc(d),fmt='%d')
        D[d]=np.loadtxt('Z'+i,dtype=np.int64)
    check(D)

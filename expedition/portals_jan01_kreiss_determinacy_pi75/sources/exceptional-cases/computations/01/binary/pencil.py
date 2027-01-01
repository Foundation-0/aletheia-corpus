"""Certify separation of the unlinked pairs at generic points of Euler hyperplanes."""
from binary import *
from math import comb
import random,sys
def cube(g):
    phi=cost(6*g)
    quat=[]
    for i in range(4):
        for sign in (1,-1):
            v=[0]*4; v[i]=sign;quat.append(v)
    for v in it.product((1,-1),repeat=4):quat.append([s*inv(2)%p for s in v])
    for perm in it.permutations(range(4)):
        if sum(a>b for a,b in it.combinations(perm,2))%2:continue
        for i,j,k in it.product((1,-1),repeat=3):
            arr=[0,i,j*phi,k*(phi-1)]
            quat.append([arr[l]*inv(2)%p for l in perm])
    I=z(15*g)
    out=np.array([[[a+b*I,c+d*I],[-c+d*I,a-b*I]] for a,b,c,d in quat],dtype=np.int64)%p
    assert len(set(map(tuple,out.reshape(120,4))))==120
    assert np.all((out[:,0,0]*out[:,1,1]-out[:,0,1]*out[:,1,0])%p==1)
    return out
def sym(M,r):
    a,b,c,d=map(int,M.flatten())
    R=np.zeros((r+1,r+1),dtype=np.int64)
    for j in range(r+1):
        for l in range(r-j+1):
            for k in range(j+1):
                R[l+k,j]+=comb(r-j,l)*comb(j,k)*a**(r-j-l)*b**(j-k)*c**l*d**k%p
    return R%p
K=cube(1);Kg=cube(7)
index={tuple(v.ravel()):i for i,v in enumerate(K)}
for x,y in it.product(range(120),repeat=2):
    xy=index[tuple((K[x]@K[y]%p).ravel())]
    assert np.all(Kg[x]@Kg[y]%p==Kg[xy])
def matrices(q):
    M,Mg=K[q],Kg[q]
    result=[sym(M,i) for i in range(6)]+[Mg,sym(Mg,2),np.kron(M,Mg)%p]
    return result
@lru_cache(None)
def linear(r,slope):
    t=30//r
    powers=[i for i,a in enumerate(K) if a.trace()%p==cost(t)]
    assert len(powers)==60//r
    # at z0=(1,slope), y=(0,1)
    D=[np.zeros((2*r,m,m),dtype=np.int64) for m in dims]
    for i in powers:
        a,b=next(row for row in (K[i]*z(t)-np.eye(2,dtype=np.int64))%p if np.any(row))
        co=int(b)*inv((a+slope*b)%p)%p
        for l,M in enumerate(matrices(i)):
            X=np.eye(dims[l],dtype=np.int64)
            for d in range(r):
                for h in range(2*r):
                    D[l][h]=(D[l][h]+(co*inv(r)*z(-t*h*d)%p)*X)%p
                X=X@M%p
            for h in range(2*r):
                if h%2==expo(l)[0]%2:
                    assert D[l][h].shape==(dims[l],dims[l])
            assert np.all(X==np.eye(len(X),dtype=np.int64)*z(t*r*expo(l)[0])%p)
    return D
def coeff(orders,A,slope):
    F={}
    for b,k in A:
        F[b,k]=np.array([linear(r,slope)[b][(2*j-k)%(2*r)] for r in orders for j in range(r)])
    return F
def rank(M):
    rows,cols=M.shape
    assert rows==cols
    for i in range(cols):
        a=next((j for j in range(i,rows) if M[j,i]),None)
        if a is None:return False
        if i!=a:M[[a,i]]=M[[i,a]]
        M[i]=(M[i]*inv(M[i,i]))%p
        M[i+1:]=(M[i+1:]-np.outer(M[i+1:,i],M[i]))%p
    return True
def disjoint(X,Y):
    return rank((np.kron(X,np.eye(len(Y),dtype=int))-np.kron(np.eye(len(X),dtype=int),Y))%p)
def test(j):
    L,orders,A,E,F,P=table(j)
    todo={h:components(L,F,B)[1] for h,B in P.items()}
    for slope in (19,48,351):
        DD=coeff(orders,A,slope)
        rng=random.Random(5+slope)
        for h,left in todo.items():
            if not left:continue
            co=np.array([rng.randrange(p) for _ in h])
            a=next(q for q,x in enumerate(h) if x%p)
            co[a]=(int(co[a])-int(co@np.array(h))*inv(h[a]))%p
            assert co@np.array(h)%p==0
            ev=lambda x: (DD[x]*co[:,None,None]).sum(axis=0)%p
            todo[h]=[(u,v) for u,v in left if not disjoint(ev(u),ev(v))]
        print('remaining',j,slope,sum(map(len,todo.values())),len([1 for k in todo if todo[k]]),flush=True)
    remaining=[(h,U) for h,U in todo.items() if U]
    if remaining:print(remaining[:3])
    return remaining
if __name__=='__main__':
 for j in range(16,23):assert not test(j)

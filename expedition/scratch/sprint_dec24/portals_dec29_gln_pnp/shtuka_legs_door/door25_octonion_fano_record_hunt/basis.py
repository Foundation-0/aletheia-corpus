"""Integer generator searches. NumPy is used only on small, bounded integer arrays."""
from itertools import product, combinations
import json
import numpy as np
from lifting import read, T

def zroots():
    t=T(read('Z220')).reshape(8,8,8)
    # All three modes now use the polar pairing for the same split norm.
    J=np.eye(8,dtype=int)[np.arange(8)^1]
    J[2:]*=-1
    t=t@J
    roots=[]
    for i,j in product(range(8),repeat=2):
        if i//2==j//2:continue
        A=np.zeros_like(J)
        A[i,j]=1
        A[j^1,i^1]=-J[i,i^1]*J[j,j^1]
        if all(not np.array_equal(A,B) for B in roots):roots.append(A)
    der=[]
    for k in range(3):
        der.append([np.moveaxis(np.moveaxis(t,k,2)@A,2,k) for A in roots])
    out=[]
    for i,j in product(range(len(roots)),repeat=2):
        w=der[0][i]+der[1][j]
        for k in range(len(roots)):
            if np.any(w+der[2][k]):continue
            a,b,c=[np.eye(8,dtype=int)+roots[u] for u in (i,j,k)]
            if not np.array_equal(np.einsum('ijk,il,jm,kn->lmn',t,a,b,c),t):raise ValueError('root')
            out.append([a,b,J@c@J])
    return np.array(out)

def optimize_z(seed,gens):
    best=seed
    q=[seed]
    seen=set()
    for it in range(9):
        pool=[]
        for v in q:
            for w in (v.transpose(1,0,2)@gens).transpose(0,2,1,3):
                h=np.abs(w).max()
                if h>2:continue
                key=w.tobytes()
                if key in seen:continue
                seen.add(key)
                n=np.count_nonzero(w)
                cost=n+5*np.sum(np.abs(w)>1)
                if h==1 and n<np.count_nonzero(best):best=w
                pool.append((cost,w))
        q=[w for c,w in sorted(pool,key=lambda z:z[0])[:160]]
    if np.any(T(seed)!=T(best)):raise ArithmeticError('search')
    print('Z roots',len(gens),'visited',len(seen),'weights',np.count_nonzero(seed),np.count_nonzero(best))
    return best

def matrices(group):
    t=T(read('O290')).reshape(8,8,8)
    I=np.eye(8,dtype=int)
    if group=='F':
        # Automorphisms fixing a quaternion subalgebra pointwise.
        def mul(a,b):return np.einsum('i,j,ijk->k',a,b,t)
        sign=np.array([1]+[-1]*7)
        for i,j,l in combinations(range(1,8),3):
            if i^j!=l:continue
            H=[0,i,j,l]
            L=next(k for k in range(1,8) if k not in H)
            for sig in product((1,-1),repeat=4):
                h=np.zeros(8,dtype=int)
                h[H]=sig
                M=2*I
                for k in range(8):
                    if k not in H:M[k]=mul(mul(h,mul(I[k],sign*I[L])),I[L])
                if not np.array_equal(np.einsum('ijk,il,jm,kn->lmn',t,M,M,M),8*t):raise ArithmeticError('G2')
                yield [M[1:,1:]]*3,8
    else:
        # (tx)(yt)=t(xy)t, conjugate output into trace form to rotate slots.
        J=I.copy()
        J[1:]*=-1
        for size in (2,4):
            for idx in combinations(range(8),size):
                if size==4 and idx[0]^idx[1]^idx[2]^idx[3]:continue
                for sig in product((1,-1),repeat=size-1):
                    h=np.zeros(8,dtype=int)
                    h[list(idx)]=(1,)+sig
                    A=(h@t.reshape(8,-1)).reshape(8,8).T
                    B=(t.transpose(1,0,2).reshape(8,-1).T@h).reshape(8,8).T
                    C=J@A@B@J
                    for a,b,c in ((A,B,C),(B,C,A),(C,A,B)):
                        yield [a,b,J@c@J],size**2

def compact_opt(L,group):
    # Row vectors multiplied on the right. Denominator divides GCD scaling as in normalize.
    G=list(matrices(group))
    def normalize(U,d):
        g=np.gcd.reduce(np.abs(U),axis=-1)
        U=U//g[...,None]
        u=g.prod(axis=-1)
        h=np.gcd(u,d)
        U[:,:,2,:]*=(u//h)[...,None]
        return U,d//h
    def score(U,d):
        return (np.count_nonzero(U,axis=(1,2,3))*3+np.abs(U).sum(axis=(1,2,3))
                +np.sum(np.minimum(d,200),axis=1))
    U=np.array([t[1:] for t in L])
    d=np.array([t[0] for t in L])
    value=score(U[None],d[None])[0]
    print(group,'start',value,'generators',len(G))
    for step in range(20):
        V=(U.transpose(1,0,2)@np.array([g for g,s in G])).transpose(0,2,1,3)
        V,e=normalize(V,d[None]*np.array([s for g,s in G])[:,None])
        scores=score(V,e)
        j=int(scores.argmin())
        if scores[j]>=value:break
        value=scores[j]
        print(group,step,j,value)
        U,d=V[j],e[j]
    print(group,'end',np.abs(U).max(),np.count_nonzero(U),d.max())
    return [[int(k),*v.tolist()] for v,k in zip(U,d)]

def write(path,A):
    with open(path,'w') as f:
        print(A.shape[2],len(A),file=f)
        for row in A:print(*row.ravel(),file=f)

if __name__=='__main__':
    G=zroots()
    for f in ['sZ22-2.21','sZ22-4.21','Z220']:
        write('small'+f,optimize_z(read(f),G))
    for group,file,L in [('F','G20',json.load(open('F20.json'))),('O','M24',json.load(open('D.json'))['O24'])]:
        json.dump(compact_opt(L,group),open(file+'.json','w'))

"""Optional search over products of two imaginary Clifford reflections."""
from itertools import combinations,product
from pathlib import Path
from math import lcm
import json
import numpy as np

def generators(T):
    # Multiplication with the basis vector in the first slot acts by T[j].T.
    I = np.eye(8,dtype=int)
    for size in (2,4):
        for support in combinations(range(1,8),size):
            for s in product((1,-1),repeat=size-1):
                z=np.zeros(8,dtype=int)
                z[list(support)]=(1,)+s
                A=size*I-2*np.outer(z,z)
                A[:,1]*=-1
                B=-(z@T.reshape(8,64)).reshape(8,8).T@T[1].T
                # B carries a scale sqrt(size) twice, A carries size.
                if not np.array_equal(np.einsum('il,jm,ijk->lmk',A,B,T),size*T@B.T):
                    raise ValueError('triality')
                yield np.array([A,B,B]),size*size

def scan(data,T,G):
    X=np.array([data[L] for L in 'UVW']).transpose(0,2,1)
    d=np.array(data['d'])
    def price(X,d):
        return (lcm(*map(int,d)),int(np.abs(X).max()),int(np.count_nonzero(X)))
    start=price(X,d)
    best=start
    for idx,(M,h) in enumerate(G):
        R=X@M
        g=np.gcd.reduce(abs(R),axis=2)
        R//=g[:,:,None]
        u=g.prod(axis=0)
        div=np.gcd(u,h*d)
        R[2]*=(u//div)[:,None]
        e=h*d//div
        if price(R,e)<best:
            best=price(R,e)
            win=R,idx
    print('spin',len(G),data['r'],start,best)
    if start!=best:
        R,idx=win
        print('winner index',idx)
        return R

def terse(B,T):
    data={k:B[i].T.tolist() for i,k in enumerate('UVW')}
    data['d']=[1]*B.shape[1]
    data['r']=B.shape[1]
    G=list(generators(T))
    for _ in range(30):
        X=scan(data,T,G)
        if X is None:return B
        B=X
        if np.abs(B).max()!=1 or not np.array_equal(np.einsum('si,sj,sk->ijk',*B),T):
            raise ValueError('ternary')
        data.update({k:B[i].T.tolist() for i,k in enumerate('UVW')})
    raise ValueError('descent')

if __name__=='__main__':
    S=json.loads(Path(__file__).with_name('schemes_door25.json').read_bytes())['schemes']
    t=S['O28T']
    T=np.einsum('is,js,ks->ijk',*(np.array(t[k]) for k in 'UVW'))
    G=list(generators(T))
    for name in ('O24source','O24'):scan(S[name],T,G)
    terse(np.array([t[k] for k in 'UVW']).transpose(0,2,1),T)

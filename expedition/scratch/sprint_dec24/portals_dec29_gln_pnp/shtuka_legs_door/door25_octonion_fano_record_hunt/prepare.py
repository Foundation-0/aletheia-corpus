"""Create search inputs from Door 18 and Chen's public L4 file. No downloads."""
import json
from fractions import Fraction as Q
from itertools import product
from math import lcm
from hashlib import sha256
from pathlib import Path
from sys import argv
from basis import write,read
from lifting import T
import numpy as np

def checked(path,digest):
    raw=Path(path).read_bytes()
    if sha256(raw).hexdigest()!=digest:raise ValueError('input digest '+path)
    return json.loads(raw)

def convert(t):
    P=(0,1,2,4,3,7,5,6)
    a,b,c=([Q(v[i]) for i in P] for v in t)
    d=lcm(*(v.denominator for v in c))
    return [d,list(map(int,a)),list(map(int,b)),[int(x*d) for x in c]]

def projection(L):
    # Triality projection. All three frames stored here at scale 4.
    d=lcm(*(r[0] for r in L))
    tensor=sum(np.einsum('i,j,k->ijk',a,b,c)*(d//s) for s,a,b,c in L)
    if np.any(tensor%d):raise ValueError('import')
    def mul(a,b):
        z=np.einsum('i,j,ijk->k',a,b,tensor//d)
        if np.any(z%4):raise ValueError('denominator')
        return z//4
    x,y=2*np.array(L[2][1]),2*np.array(L[21][2])
    bar=np.array([1]+[-1]*7)
    def f(t):return mul(t,bar*y)
    def g(t):return mul(bar*x,t)
    W=[mul(x,y)]
    for i in range(3):
        a=4*np.eye(8,dtype=int)[i]
        W.extend([mul(f(t),g(a)) for t in W[:]])
    W[7]*=-1
    V=[list(map(f,W)),list(map(g,W)),W]
    from rational import term,export
    P=[]
    for den,*t in L:
        v=term(Q(1,64*den),*[(np.array(M[1:])@u).tolist() for M,u in zip(V,t)])
        if v:P.append(v)
    return export(P)

def prepare(D):
    for name,L in D.items():
        if name[0]=='M' or name in ('O24','O26'):continue
        for p in (0,2,3):
            if name=='F21' and p!=3:continue
            X=np.array([[a,b,[x*(d if p==3 else 1) for x in c]] for d,a,b,c in L])
            write(name+str(p),(X+1)%3-1)
    for k in ('Z22','O29','F24'):
        B=read(k+'0')
        n=B.shape[2]
        E=np.eye(n,dtype=int)
        t=T(B).reshape(n,n,n)
        S=[[E[i],E[j],E[l]*t[i,j,l]] for i,j,l in zip(*np.nonzero(t))]
        if k=='O29':
            S=[]
            diag=np.array([t[i,i] for i in range(n)])
            for i in range(n):
                for j in range(i+1,n):
                    s=1 if i==0 else -1
                    S.append([E[i]+E[j],E[i]+s*E[j],s*t[i,j]])
                    diag[i]-=s*t[i,j]
                    diag[j]-=t[i,j]
            S.extend([[E[i],E[i],diag[i]] for i in range(n)])
        write('fresh'+k,np.array(S))
    Path('D.json').write_text(json.dumps(D))
    Path('F20.json').write_text(json.dumps(projection(D['O24'])))

if __name__=='__main__':
    D=checked(argv[1],'2c8497076bb6179f4bc237d2362ea42152c317290add8556a841e8af90bd1472')
    C=checked(argv[2],'496810094c413c31a84253426cce973b5e76385c487b58ef5951cac561cc21b1')
    D['O24']=[convert(t) for t in C['octonion']]
    prepare(D)

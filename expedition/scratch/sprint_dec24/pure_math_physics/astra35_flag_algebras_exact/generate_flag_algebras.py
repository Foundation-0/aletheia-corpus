"""CPU-only numerical search. No part is imported by the checker."""
import os
os.environ['CUDA_VISIBLE_DEVICES'] = ''
for name in ('OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','OMP_NUM_THREADS'):
    os.environ[name]='1'
from itertools import combinations, permutations, product
from fractions import Fraction
from pathlib import Path
import math, json
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la

def pairs(n):
    return [(i,j) for j in range(n) for i in range(j)]

def mask(n,win):
    return sum(int(win(i,j))<<b for b,(i,j) in enumerate(pairs(n)))

def edge(x,i,j):
    if i>j:
        return 1-edge(x,j,i)
    return x>>(j*(j-1)//2+i)&1

def relabel(x,order):
    return mask(len(order),lambda i,j:edge(x,order[i],order[j]))

def canon(x,n,root=0):
    return min(relabel(x,tuple(range(root))+tail) for tail in permutations(range(root,n)))

def degs(x,n):
    return sorted(sum(edge(x,i,j) for j in range(n) if i!=j) for i in range(n))

def tour(n,win):
    return canon(mask(n,win),n)

def g3(i,j):
    if i==0:
        return j%2
    return (j-i)%2==0

def tournaments():
    single={
        'sandwich':tour(5,lambda i,j: i==0 or j==4 or j-i==1),
        'twotop':tour(5,lambda i,j:i<2 or j-i==1),
        'cone':tour(5,lambda i,j:i==0 or j-i<=2),
        'G3':tour(7,g3),
        'R7':tour(7,lambda i,j:j-i<=3),
        'P7':tour(7,lambda i,j:j-i in (1,2,4))}
    return single

def representations(n):
    e=pairs(n)
    a=np.array(list(permutations(range(n))),dtype=np.int32)
    i,j=a[:,[x for x,y in e]],a[:,[y for x,y in e]]
    idx=np.maximum(i,j)
    idx=idx*(idx-1)//2+np.minimum(i,j)
    flips=(i>j)@(1<<np.arange(len(e),dtype=np.int32))
    powers=1<<np.arange(len(e),dtype=np.int32)
    # A row for every relabelling of an input tournament.
    seen=np.zeros(1<<len(e),dtype=bool)
    reps=[]
    for x in range(len(seen)):
        if not seen[x]:
            v=(((x>>idx)&1)@powers)^flips
            seen[v]=True
            reps.append(v)
    return np.stack(reps)

def restrict(v,subset):
    pos={e:t for t,e in enumerate(pairs(7))}
    out=np.zeros_like(v)
    for b,(i,j) in enumerate(pairs(len(subset))):
        out |= ((v>>pos[subset[i],subset[j]])&1)<<b
    return out

def prepare():
    v=representations(7)
    reps=v[:,0].tolist()
    blocks={}
    for t in (1,3,5):
        m=(7+t)//2
        k=math.comb(t,2)
        roots=v&((1<<k)-1)
        left=v&((1<<math.comb(m,2))-1)
        right=restrict(v,list(range(t))+list(range(m,7)))
        for r in sorted(set(roots[:,0].tolist())|set(np.unique(roots).tolist())):
            if canon(r,t)!=r:
                continue
            labels=[canon(r+(i<<k),m,t) for i in range(1<<(math.comb(m,2)-k))]
            flags=sorted(set(labels))
            d=len(flags)
            idx=np.array([flags.index(a) for a in labels])
            row,col=np.nonzero(roots==r)
            coord=(row*d+idx[left[row,col]>>k])*d+idx[right[row,col]>>k]
            cnt=np.bincount(coord,minlength=len(reps)*d*d).reshape(-1,d,d)
            if not np.array_equal(cnt,cnt.transpose(0,2,1)):
                raise ArithmeticError('asymmetric product')
            blocks[t,r]=cnt
    H=tournaments()
    subsets=sorted(set(canon(x,5) for x in range(1024)))
    E5=[x for x in subsets if len({i%2 for i in degs(x,5)})==1]
    objectives={}
    for name in ('E5','sandwich','twotop','cone'):
        members=E5 if name=='E5' else [H[name]]
        valid=np.array([int(canon(x,5) in members) for x in range(1024)])
        objectives[name]=valid[v&1023].sum(1)
    for name in ('G3','P7','R7','E7','Reg7','other7'):
        def good(x):
            if name=='E7':
                return all(k%2 for k in degs(x,7))
            if name in ('Reg7','other7'):
                if name=='other7' and x in (H['R7'],H['P7']):
                    return False
                return degs(x,7)==[3]*7
            return x==H[name]
        objectives[name]=np.array([5040*int(good(x)) for x in reps])
    return reps,blocks,objectives

def sym(x):
    return (x+x.T)*0.5

class NTBlock:
    """One cone of X=A p, Y positive semidefinite. T X T' = T^(-T) Y T^(-1)."""
    def __init__(self,counts):
        self.d=counts.shape[1]
        self.rows=np.flatnonzero(counts.sum((1,2)))
        self.factor=1./np.max(counts)
        self.B=counts[self.rows]*self.factor
        self.a=sp.csr_matrix(self.B.reshape(len(self.rows),-1))
        self.X=np.eye(self.d)*0.01
        self.Y=np.eye(self.d)*0.1

    def assemble(self,p,H):
        L=np.linalg.cholesky(sym(self.X))
        w,P=np.linalg.eigh(sym(L.T@self.Y@L))
        self.D=D=np.sqrt(np.maximum(w,1e-30))
        T=self.T=np.sqrt(D)[:,None]*(P.T@np.linalg.inv(L))
        G=T.T@T
        # Dually scaled Hessian. Reuse its factorization for the corrector.
        self.GB=G@self.B@G
        r=self.rows
        H[np.ix_(r,r)]+=self.a@self.GB.reshape(len(r),-1).T
        self.Ap=(self.a.T@p[r]).reshape(self.d,self.d)
        self.affine=-G@self.Ap@G
        self.mu=D@D

    def rhs(self,vec,center):
        if center is None:
            self.base=self.affine
        else:
            T,D=self.T,self.D
            Ti=np.linalg.inv(T)
            dx=T@self.dx@T.T
            dy=Ti.T@self.dy@Ti
            corr=np.diag(center/D)-2*sym(dx@dy)/(D[:,None]+D)
            self.base=self.affine+T.T@corr@T
        vec[self.rows]+=self.a@(self.Y+self.base).ravel()

    def direction(self,dp):
        r=self.rows
        self.dx=sym((self.a.T@dp[r]).reshape(self.d,self.d)+self.Ap-self.X)
        self.dy=sym(self.base-(dp[r]@self.GB.reshape(len(r),-1)).reshape(self.d,self.d))
        D=self.D
        U=self.T/np.sqrt(D)[:,None]
        V=np.linalg.inv(U)
        return (-np.linalg.eigvalsh(sym(U@self.dx@U.T))[0],
                -np.linalg.eigvalsh(sym(V.T@self.dy@V)/np.outer(D,D))[0])

def solve(blocks,objective,iterations=62,verbose=False):
    # Infeasible-start predictor-corrector with Nesterov-Todd scaling.
    b=objective/5040
    n=len(b)
    p=np.full(n,1./n)
    z=np.full(n,0.1)
    u=0.1
    cones=[NTBlock(a) for a in blocks.values()]
    for c in cones:
        c.X+=(c.a.T@p[c.rows]).reshape(c.d,c.d)
    dim=n+sum(c.d for c in cones)
    best=float('inf')
    for it in range(iterations):
        H=np.diag(z/p)
        for c in cones:
            c.assemble(p,H)
        mu=(p@z+sum(c.mu for c in cones))/dim
        scale=1/np.sqrt(H.diagonal())
        L=la.cho_factor(sym(H)*np.outer(scale,scale)+np.eye(n)*1e-13)
        def inverse(x):
            return scale*la.cho_solve(L,scale*x)
        e=inverse(np.ones(n))
        for center in (False,True):
            h=0 if not center else (target-dp*dz)/p
            rhs=b-u+h
            for c in cones:
                c.rhs(rhs,target if center else None)
            tmp=inverse(rhs)
            du=(tmp.sum()+p.sum()-1)/e.sum()
            dp=tmp-e*du
            dz=h-z-(z/p)*dp
            steps=[c.direction(dp) for c in cones]
            safety=.976 if center else 1.
            ap=min(1.,safety/max(1e-20,max(-dp/p),max(a for a,b0 in steps)))
            ad=min(1.,safety/max(1e-20,max(-dz/z),max(b0 for a,b0 in steps)))
            if not center:
                ma=(p+ap*dp)@(z+ad*dz)
                for c in cones:
                    ma+=np.sum((c.X+ap*c.dx)*(c.Y+ad*c.dy))
                target=mu*min(.6,max(.02,(ma/(dim*mu))**3))
        p+=ap*dp
        u+=ad*du
        z+=ad*dz
        val=b.copy()
        for c in cones:
            c.X+=ap*c.dx
            c.Y+=ad*c.dy
            val[c.rows]+=c.a@c.Y.ravel()
        if verbose:
            print('%2d %.12f %.12f %.12f %.2g %.2f %.2f'%(it,b@p,u,max(val),mu,ap,ad),flush=True)
        if max(val)<best:
            best=max(val)
            ans={k:sym(c.Y)*c.factor*5040 for k,c in zip(blocks,cones)}
        if mu*dim<1e-10 or min(ap,ad)<1e-6:
            break
    return ans

def echelon(a):
    a=[[Fraction(int(x)) for x in row] for row in a]
    piv=[]
    for i in range(len(a[0])):
        j=next((k for k in range(len(piv),len(a)) if a[k][i]),None)
        if j is None:
            continue
        p=len(piv)
        a[j],a[p]=a[p],a[j]
        a[p]=[x/a[p][i] for x in a[p]]
        for k,row in enumerate(a):
            if k!=p and row[i]:
                a[k]=[x-row[i]*y for x,y in zip(row,a[p])]
        piv.append(i)
        if len(piv)==len(a):
            break
    return piv,a

def circular_kernel(t,r):
    # Assign roots to signed, ordered positions modulo a half-turn.
    n=(7+t)//2
    h=math.comb(t,2)
    flags=sorted({canon(r+(i<<h),n,t) for i in range(1<<(math.comb(n,2)-h))})
    equations=[]
    for order in permutations(range(1,t)):
        signs=[0]+[1-edge(r,0,i) for i in range(1,t)]
        rank=[(0,*order).index(i) for i in range(t)]
        def wins(i,j):
            return int(rank[i]<rank[j])^signs[i]^signs[j]
        if mask(t,wins)!=r:
            continue
        for slots in combinations(range(1,n),n-t):
            positions=[k for k in range(n) if k not in slots]
            rank=[positions[(0,*order).index(i)] for i in range(t)]+list(slots)
            v=[0]*len(flags)
            for bits in product(range(2),repeat=n-t):
                signs[t:]=bits
                v[flags.index(canon(mask(n,wins),n,t))]+=1
            equations.append(v)
    if not equations:
        return np.eye(len(flags),dtype=np.int64)
    piv,a=echelon(equations)
    cols=[]
    for j in range(len(flags)):
        if j not in piv:
            col=[0]*len(flags)
            col[j]=1
            for i,k in enumerate(piv):
                col[k]=-a[i][j]
            d=math.lcm(*(x.denominator for x in col))
            cols.append([int(x*d) for x in col])
    return np.array(cols,dtype=np.int64).T

def sharp(blocks,q,obj,u):
    bases={k:circular_kernel(*k) for k in blocks}
    tight=np.flatnonzero(sum(a.sum((1,2)) for k,a in blocks.items()
                             if k[0]==5 and bases[k].shape[1]==32)==0)
    # Force equality on the circular support by correcting in reduced coordinates.
    if u==Fraction(1,64):
        scores=obj+sum((a@q[k]).trace(axis1=1,axis2=2) for k,a in blocks.items())
        tight=np.argsort(-scores)[:26]
    M={}
    C={}
    for k,B in bases.items():
        inv=np.linalg.pinv(B)
        M[k]=sym(inv@q[k]@inv.T)
        C[k]=B.T@blocks[k][tight]@B
    residual=float(5040*u)-obj[tight]-sum((M[k]@C[k]).trace(axis1=1,axis2=2) for k in M)
    gram=sum((M[k]@C[k]@M[k]).reshape(len(tight),-1)@C[k].reshape(len(tight),-1).T for k in M)
    coef=np.linalg.lstsq(gram,residual,rcond=1e-14)[0]
    for k,R in M.items():
        M[k]=R+sym(R@(coef@C[k].reshape(len(tight),-1)).reshape(R.shape)@R)

    D=10**10
    reduced={}
    cols=[]
    addr=[]
    for k,a in blocks.items():
        B=bases[k]
        R=M[k]
        reduced[k]=np.rint(R*D).astype(np.int64)
        c=B.T@a[tight]@B
        i,j=np.triu_indices(len(R))
        cols.append(c[:,i,j]*(1+(i!=j)))
        addr.extend((k,x,y) for x,y in zip(i,j))
    A=np.concatenate(cols,axis=1)
    residual=(int(5040*D*u)-D*obj[tight])-A@np.array([reduced[k][i,j] for k,i,j in addr])
    _,R,perm=la.qr(A.astype(float),pivoting=True,mode='economic')
    rank=np.linalg.matrix_rank(A)
    piv,rows=echelon(np.column_stack([A[:,perm[:rank]],residual]))
    if len(piv)!=rank:
        raise ArithmeticError('inconsistent equalities')
    mult=math.lcm(*(row[-1].denominator for row in rows))
    for k in blocks:
        reduced[k]=reduced[k].astype(object)*mult
    for j in range(rank):
        k,x,y=addr[perm[j]]
        reduced[k][x,y]+=int(mult*rows[j][-1])
        reduced[k][y,x]=reduced[k][x,y]
    print('projection',len(tight),rank,mult,'min eigenvalue',min(np.linalg.eigvalsh(x.astype(float)/float(D*mult))[0] for x in reduced.values()))
    return D*mult,{k:B@reduced[k]@B.T for k,B in bases.items()}

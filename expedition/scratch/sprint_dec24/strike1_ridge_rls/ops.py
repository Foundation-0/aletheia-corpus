"""Chunked updates. Leading dimensions denote independent streams (e.g. batch, head)."""
import torch as t

def T(x):
    return x.transpose(-1,-2)

def eye(x,n=None):
    return t.eye(n or x.size(-1),dtype=x.dtype,device=x.device)

def factor(a):
    return t.linalg.cholesky(a)

def solve(a,b):
    return t.cholesky_solve(b,factor(a))

def discounted(x,gamma):
    # Prefix along chunk axis. Doubling avoids inverse powers of gamma.
    if gamma==1:
        return x.cumsum(-3)
    s=1
    while s<x.size(-3):
        x=t.cat([x[...,:s,:,:],x[...,s:,:,:]+gamma**s*x[...,:-s,:,:]],-3)
        s*=2
    return x

def prior(x,gamma):
    return t.cat([t.zeros_like(x[...,:1,:,:]),discounted(x,gamma)[...,:-1,:,:]*gamma],-3)

def whiten_right(x,l):
    return T(t.linalg.solve_triangular(l,T(x),upper=False))

def innovations(q,k,v,l,w,leak=False):
    # l l' = A_prior. Each column j after the triangular solves uses only
    # observations through j. The top-left block of chol(G) is chol(G_prefix).
    u=whiten_right(k,l)
    h=factor(eye(k,k.size(-2))+u@T(u))
    r=t.linalg.solve_triangular(h,v-k@w,upper=False)
    z=whiten_right(whiten_right(q,l)@T(u),h)
    return q@w+(z if leak else z.tril())@r

def ridge(q,k,v,C=64,gamma=1.,lam=.01,leak=False):
    shape=(*q.shape[:-1],v.size(-1))
    q,k,v=[x.unflatten(-2,(-1,C)) for x in (q,k,v)]
    reg=lam*eye(k)
    a=prior(T(k)@k+reg,gamma)+reg
    b=prior(T(k)@v,gamma)
    l=factor(a)
    w=t.cholesky_solve(b,l)
    return innovations(q,k,v,l,w,leak).reshape(shape)

def qr_root(x):
    # R' R = X' X. Triangular factor with signed diagonal is sufficient.
    return t.linalg.qr(x,mode='r').R

def woodbury(q,k,v,C=64,gamma=1.,lam=.01,intra=False):
    """Serial square-root information filter with rank-C Woodbury gain.
    State R,W where A=R'R, B=A W. Add the ridge at EVERY chunk.
    q is (..., chunks, queries, d) at boundaries, (..., L, d) for intra.
    """
    ident=eye(k).expand(*k.shape[:-2],k.size(-1),-1)
    r=t.zeros_like(ident)
    w=k.new_zeros(*k.shape[:-2],k.size(-1),v.size(-1))
    out=[]
    for qc,x,y in zip(q.split(C,-2) if intra else q.unbind(-3),k.split(C,-2),v.split(C,-2),strict=True):
        p=qr_root(t.cat((gamma**.5*r,lam**.5*ident),-2))
        # Convert the old estimate to the new prior without forming A^{-1}.
        w=w-lam*t.cholesky_solve(w,p,upper=True)
        if intra:
            out.append(innovations(qc,x,y,T(p),w))
        u=whiten_right(x,T(p))
        h=factor(eye(x,C)+u@T(u))
        z=t.cholesky_solve(y-x@w,h)
        w=w+t.linalg.solve_triangular(p,T(u)@z,upper=True)
        r=qr_root(t.cat((p,x),-2))
        if not intra:
            out.append(qc@w)
    return t.cat(out,-2) if intra else t.stack(out,-3)

def delta_blocks(k,v,beta):
    # Solve for the writes e_i = beta*(v_i - k_i S_in - sum_{j<i} k_i k_j' e_j)
    c=k.size(-2)
    m=(beta*(k@T(k))).tril(-1)+eye(k,c)
    a,b=t.linalg.solve_triangular(m,beta*t.cat((k,v),-1),upper=False,unitriangular=True).split([k.size(-1),v.size(-1)],-1)
    return a,b

def delta(q,k,v,C=64,beta=1.):
    shape=(*q.shape[:-1],v.size(-1))
    q,k,v=[x.unflatten(-2,(-1,C)) for x in (q,k,v)]
    a,b=delta_blocks(k,v,beta)
    # Parallel prefix of affine maps S -> M S + D.
    m=eye(k)-T(k)@a
    d=T(k)@b
    s=1
    while s<k.size(-3):
        right=m[...,s:,:,:]
        d=t.cat((d[...,:s,:,:],d[...,s:,:,:]+right@d[...,:-s,:,:]),-3)
        m=t.cat((m[...,:s,:,:],right@m[...,:-s,:,:]),-3)
        s*=2
    state=t.cat((t.zeros_like(d[...,:1,:,:]),d[...,:-1,:,:]),-3)
    return (q@state+(q@T(k)).tril()@(b-a@state)).reshape(shape)

def linear(q,k,v,C=64,gamma=1.):
    shape=(*q.shape[:-1],v.size(-1))
    q,k,v=[x.unflatten(-2,(-1,C)) for x in (q,k,v)]
    return (q@prior(T(k)@v,gamma)+(q@T(k)).tril()@v).reshape(shape)

def cg8(a,b):
    w=t.zeros_like(b)
    r=p=b
    sq=lambda z:z.square().sum(-2,keepdim=True)
    n=sq(r)
    for _ in range(8):
        ap=a@p
        alpha=n/(p*ap).sum(-2,keepdim=True).clamp_min(1e-30)
        w=w+alpha*p
        r=r-alpha*ap
        nxt=sq(r)
        p=r+(nxt/n.clamp_min(1e-30))*p
        n=nxt
    return w

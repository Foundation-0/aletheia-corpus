"""Floating falsification test of the fermionic transfer step on M x 2 half-filled Hubbard tori (not part of the proof)."""
import numpy as np, itertools as it, sys
from scipy.sparse import csr_matrix
def energy(M,h,U,vert,eta,zeta=1):
    N=M*h; t=np.zeros((N,N)); ix=lambda x,y:x*h+y
    for x in range(M):
        for y in range(h):
            a,b=ix(x,y),ix(x,(y+1)%h); s=vert[x]*(zeta if y==h-1 else 1); t[a,b]+=s; t[b,a]+=s
            a,b=ix(x,y),ix((x+1)%M,y); s=eta if x==M-1 else 1; t[a,b]+=s; t[b,a]+=s
    st=[s for s in range(1<<N) if bin(s).count('1')==N//2]; pos={s:i for i,s in enumerate(st)}; D=len(st); T=np.zeros((D,D))
    for i,s in enumerate(st):
        for a in range(N):
            if s>>a&1:
                for b in range(N):
                    if t[a,b] and not s>>b&1:
                        lo,hi=min(a,b),max(a,b); T[pos[s^1<<a^1<<b],i]-=t[a,b]*(-1)**bin(s>>(lo+1)&((1<<(hi-lo-1))-1)).count('1')
    st=np.array(st); K=-U*(N/4-np.bitwise_count((st[:,None]^st[None])).astype(float)/2)
    T=csr_matrix(T); A=lambda W:(lambda X:X+X.T)(T@W)+K*W            # W stays symmetric
    W=np.eye(D)/D**.5; AW=A(W); P=None                       # locally optimal CG for the lowest eigenvalue
    for _ in range(120):
        e=(W*AW).sum(); R=AW-e*W; r=np.linalg.norm(R)
        if r<1e-5: break
        B=[W,R/r]+([P] if P is not None else []); AB=[AW,A(R/r)]+([A(P)] if P is not None else [])
        G=np.array([[(x*y).sum() for y in B] for x in B]); H=np.array([[(x*y).sum() for y in AB] for x in B])
        L=np.linalg.inv(np.linalg.cholesky(G)); w,q=np.linalg.eigh(L@(H+H.T)/2@L.T); q=L.T@q[:,0]
        P=sum(c*x for c,x in zip(q[1:],B[1:])); W,AW=q[0]*W+P,sum(c*x for c,x in zip(q,AB)); P=P/np.linalg.norm(P)
    return e
bad=0
for U in map(float,sys.argv[1:]):
    can={}
    for M in (2,4,6):
        eta=-1 if M%4==0 else 1; can[M]=energy(M,2,U,[(-1)**x for x in range(M)],eta)
        pats=[p for p in it.product((1,-1),repeat=M) if p[0]==1] if M<6 else [(1,)*6,(1,1,-1,1,1,-1),(1,-1,1,-1,1,-1)]
        low=min(energy(M,2,U,p,e) for p in pats for e in (1,-1)); ok=low>=can[M]-1e-6; bad+=not ok
        print('U',U,'M',M,'canonical %.7f lowest over patterns %.7f'%(can[M],low),ok)
    for M,m in ((4,2),(6,2)): ok=can[M]>=M/m*can[m]-1e-6; bad+=not ok; print('  E(%d)=%.6f >= %d E(%d)=%.6f'%(M,can[M],M//m,m,M/m*can[m]),ok)
print('violations',bad)

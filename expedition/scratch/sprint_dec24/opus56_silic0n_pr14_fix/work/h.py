import numpy as np
def tab(n,lam,pos,Kmax,maxw):
    m=n+1 if pos is not None else n
    pc=np.array([bin(i).count('1') for i in range(1<<m)],dtype=np.int64)
    N=1<<n; st=np.arange(N)
    ins=(lambda x,b:((x>>pos)<<(pos+1))|(x&((1<<pos)-1))|(b<<pos)) if pos is not None else (lambda x,b:x)
    masks=np.array([ins(d,1) for d in range(N) if bin(d).count('1')<=maxw])
    return m,pc,N,ins,masks
def bound(n,lam,pos,Kopp0,maxw,kap):
    m,pc,N,ins,masks=tab(n,lam,pos,4,maxw)
    best=None; res=[]
    for d in range(N):
        u=ins(d,0)
        P=masks&~u;Q=masks&u; same=pc[P&(P>>1)]+pc[Q&(Q>>1)];opp=pc[P&(Q>>1)]+pc[Q&(P>>1)]
        c=(pc[masks])+lam*(2*pc[masks]-2*same+2*opp)
        if Kopp0: c=np.where(opp>0,10**6,c)
        v=u^masks
        wl=lambda x: pc[(x^(x>>1))&((1<<(m-1))-1)]
        x=np.sort(c*8+kap*(wl(v)-wl(u)))[:256]
        res.append(x.sum())
    base=(1+2*lam) if pos is None else 0
    return max(res)/2048+base
import sys
for (n,pos,K,mw,tgt) in ((10,5,0,10,lambda l:4+8*l),(10,0,0,4,lambda l:4+8*l),(12,None,1,5,lambda l:941/256*(1+2*l)),(12,None,1,4,lambda l:941/256*(1+2*l))):
  for lam in (1,2,4,5):
    print(n,pos,K,mw,lam,'tgt',round(tgt(lam),3),[(k,round(float(bound(n,lam,pos,K,mw,k*lam)),3)) for k in (0,4,8,12)],flush=True)

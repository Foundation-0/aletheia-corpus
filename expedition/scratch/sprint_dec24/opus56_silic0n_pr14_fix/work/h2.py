import numpy as np,sys
def bound(n,pos,lam,kaps,full2,maxw):
    """energies *16; class<=2 filter (exact) ; pos None iso"""
    m=n+1 if pos is not None else n
    pc=np.array([bin(i).count('1') for i in range(1<<m)],dtype=np.int64)
    ins=(lambda x,b:((x>>pos)<<(pos+1))|(x&((1<<pos)-1))|(b<<pos)) if pos is not None else (lambda x,b:x)
    masks=np.array([ins(d,1) for d in range(1<<n) if bin(d).count('1')<=maxw])
    full=(1<<m)-1
    wl=pc[(np.arange(1<<m)^(np.arange(1<<m)>>1))&((1<<(m-1))-1)]
    worst={k:0 for k in kaps}; mincnt=10**9
    for d in range(1<<n):
        u=ins(d,0)
        if pos is None and d>=(1<<(n-1)): break
        P=masks&~u;Q=masks&u; same=pc[P&(P>>1)]+pc[Q&(Q>>1)]
        O=(P&(Q>>1))|(Q&(P>>1)); opp=pc[O]     # bit i: pair (i,i+1) opposite
        S=(P&(P>>1))|(Q&(Q>>1))
        lowO=O|(O<<1)  # wires with an opposing neighbour
        # wire i with opp nbr: other neighbour must be same-direction
        # nbr right opp (O bit i): need left same (S bit i-1); nbr left opp (O bit i-1): need right same (S bit i)
        bad=(O&~(S<<1))|((O<<1)&~S)
        ok=(bad==0) if full2 else (O==0)
        w=pc[masks]; c=(w+lam*(2*w-2*same+2*opp))[ok]; v=(u^masks)[ok]
        mincnt=min(mincnt,len(v))
        for k in kaps:
            x=np.partition(c*16+k*lam*(wl[v]-wl[u]),255)[:256]; worst[k]=max(worst[k],int(x.sum()))
    base=0 if pos is not None else 1+2*lam
    return {k:round(worst[k]/4096+base,3) for k in kaps},mincnt
for (n,pos,f,mw) in ((12,None,True,6),(13,6,True,5),(13,0,True,5)):
    for lam in (1,5):
        print(n,pos,f,mw,lam,round(941/256*(1+2*lam),3),bound(n,pos,lam,(4,6,8,10,12),f,mw),flush=True)

# per-state cheapest-256 state-dependent strobed codes: value iteration (numpy exploratory)
import numpy as np,sys
def cost(n,lam,sidx,shield):
    # n data wires, strobe at position sidx (adjacent) of n+1 wires or isolated
    N=1<<n; idx=np.arange(N)
    pcs=np.array([bin(i).count('1') for i in range(1<<(n+1))])
    return pcs
def run(n,lam,pos,Kmax,iters=60):
    """pos: strobe position 0..n in an (n+1)-wire bundle, or None for isolated"""
    N=1<<n; m=n+1 if pos is not None else n
    states=np.arange(N)
    pc=np.array([bin(i).count('1') for i in range(1<<m)],dtype=np.int32)
    ns=2 if pos is not None else 1
    C=np.empty((ns,N,N),np.float32)
    for s in range(ns):
        full=lambda x,b: x if pos is None else ((x>>pos)<<(pos+1))|(x&((1<<pos)-1))|(b<<pos)
        U=full(states,s)
        for i,u in enumerate(U):
            V=full(states,1-s)
            P=V&~u;Q=u&~V
            same=pc[P&(P>>1)]+pc[Q&(Q>>1)];opp=pc[P&(Q>>1)]+pc[Q&(P>>1)]
            w=pc[P]+pc[Q]
            c=w+lam*(2*w-2*same+2*opp)
            # class
            mm=P|Q;k=np.zeros(N,int)
            for b in range(m):
                sw=(mm>>b)&1; kk=np.zeros(N,int)
                for j in (b-1,b+1):
                    if j<0 or j>=m: kk+=1
                    else:
                        o=(mm>>j)&1; opp1=((P>>b)&(Q>>j)&1)|((Q>>b)&(P>>j)&1)
                        kk+=np.where(o==0,1,2*opp1)
                k=np.maximum(k,kk*sw)
            c=c.astype(np.float32); c[k>Kmax]=1e6
            C[s,i]=c
    if pos is None: C+=1+2*lam
    h=np.zeros((ns,N),np.float32)
    for t in range(iters):
        nh=np.empty_like(h)
        for s in range(ns):
            x=C[s]+h[(1-s)%ns][None,:]
            nh[s]=np.partition(x,255,axis=1)[:,:256].mean(axis=1)
        d=nh-h; lo,hi=d.min(),d.max(); h=nh-nh.min()
        if hi-lo<1e-3:break
    return lo,hi
if __name__=='__main__':
    import itertools
    n,pos,K=int(sys.argv[1]),(None if sys.argv[2]=='iso' else int(sys.argv[2])),int(sys.argv[3])
    for lam in (0,1,2,4,5): print(n,sys.argv[2],K,lam,run(n,lam,pos,K),'4of11',4+8*lam,'sp14',941/256*(1+2*lam),flush=True)

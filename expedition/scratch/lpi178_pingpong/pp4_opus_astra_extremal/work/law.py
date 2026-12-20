# Conjectured universal law for M_{2k}(n,t). Exact ints.
from math import comb
def law_profile(k,n):
    """value->count: conjectured majorization-minimal codegree profile (balanced columns)."""
    N=2*k*(2*k-1); K=k*(k-1); T=n*K
    q,s=divmod(T,N)
    P=4*k-2
    c=0; side=None
    if n%2==1:
        r=n%P
        if r%4==1:
            j=(r-1)//4
            if 1<=j<=k-2:
                jj=min(j,k-1-j)
                c=jj*k + (1 if (k%2==1 and j%2==1) else 0)
                side='def' if s<K else 'sur'
    if c==0:
        return ({q:N-s,q+1:s} if s else {q:N}), 0
    if side=='def':
        d=c; u=s+d
        return {q-1:d,q:N-u-d,q+1:u}, c
    w=c; dq=(N-s)+w
    return {q:dq,q+1:N-dq-w,q+2:w}, c
def law(k,n,t):
    N=2*k*(2*k-1); K=k*(k-1); q,s=divmod(n*K,N)
    prof,c=law_profile(k,n)
    base=N*comb(q,t)+s*comb(q,t-1)
    if c==0: return base
    if (q-1) in prof: return base+c*comb(q-1,t-2)
    return base+c*comb(q,t-2)
if __name__=="__main__":
    # self-consistency: closed form == sum over profile
    for k in range(2,9):
        for n in range(1,200):
            prof,c=law_profile(k,n)
            assert min(prof.values())>=0 and sum(prof.values())==2*k*(2*k-1)
            for t in range(2,8):
                v=sum(cnt*comb(x,t) for x,cnt in prof.items() if x>=0)
                if v!=law(k,n,t): print("MISMATCH",k,n,t,v,law(k,n,t))
    print("closed form consistent")

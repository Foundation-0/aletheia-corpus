# Relaxation lower-bound profile for M_{2k}(n,t): exact integers only.
from math import comb
def params(k,n):
    N=2*k*(2*k-1); K=k*(k-1); T=n*K
    q,s=divmod(T,N)
    return N,K,T,q,s
def profile(k,n):
    """Return dict value->count of the relaxation-optimal codegree profile."""
    N,K,T,q,s=params(k,n)
    if n%2==0 or (K<=s<=N-K):
        return {q:N-s, q+1:s} if s else {q:N}
    if s<K:
        d=-(-(K-s)//2); u=s+d
        return {q-1:d, q:N-u-d, q+1:u}
    # surplus: centre at q+1, deficit s-N relative
    e=(s-(N-K)); w=-(-e//2); dq=(N-s)+w
    return {q:dq, q+1:N-dq-w, q+2:w}
def cost(prof,t): return sum(c*comb(v,t) for v,c in prof.items() if v>=0)
if __name__=="__main__":
    for k in range(2,8):
        N,K,_,_,_=params(k,1)
        bad=[]
        P=2*(2*k-1)  # period of s in n (since n(k-1) mod 2(2k-1), gcd(k-1,2k-1)=1)
        for n in range(1,2*P+1,2):
            N,K,T,q,s=params(k,n)
            if not (K<=s<=N-K): bad.append((n%(2*P), s, profile(k,n)))
        print(k, "rows",2*k,"N",N,"K",K,"period",2*P, "bad odd residues:",sorted(set((b[0],b[1]) for b in bad)))

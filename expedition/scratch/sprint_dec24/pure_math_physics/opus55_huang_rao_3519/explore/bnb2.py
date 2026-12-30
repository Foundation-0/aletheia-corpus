# independent bitset B&B: exists intersecting F ⊆ C([n],k) with deg_i(F) >= t for i in {0..k+1}, F shifted on outside points
import sys
from math import comb
from itertools import combinations
def popcount(x): return bin(x).count('1')
def solve(k,n,t):
    Tn=k+2
    S=[frozenset(c) for c in combinations(range(n),k)]
    N=len(S); pos={s:i for i,s in enumerate(S)}
    bits=[1<<i for i in range(N)]
    DIS=[0]*N
    for i in range(N):
        m=0
        for j in range(N):
            if not (S[i]&S[j]): m|=bits[j]
        DIS[i]=m
    # left-shift closure on outside points: L[a] = all sets reachable by repeatedly replacing outside j by smaller outside i not in set
    outside=set(range(Tn,n))
    L=[0]*N
    order=sorted(range(N),key=lambda a:sum(x for x in S[a] if x in outside))
    for a in order:
        m=bits[a]
        A=S[a]
        for j in A:
            if j not in outside: continue
            for i in range(Tn,j):
                if i not in A:
                    m|=L[pos[(A-{j})|{i}]]
        L[a]=m
    R=[0]*N   # R[b] = all a with b in L[a]
    for a in range(N):
        x=L[a]
        while x:
            lb=x&-x; b=lb.bit_length()-1; R[b]|=bits[a]; x^=lb
    CONT=[0]*Tn
    for a in range(N):
        for i in S[a]:
            if i<Tn: CONT[i]|=bits[a]
    ALL=(1<<N)-1
    cnt=[0]
    def close(IN,OUT,newin,newout):
        while newin or newout:
            if newin:
                x=newin; newin=0; addin=0
                while x:
                    lb=x&-x; a=lb.bit_length()-1; x^=lb
                    addin|=L[a]
                addin&=~IN
                IN|=addin
                x=addin; addout=0
                while x:
                    lb=x&-x; a=lb.bit_length()-1; x^=lb
                    addout|=DIS[a]
                addout&=~OUT
                OUT|=addout; newout|=addout
                if IN&OUT: return None
            if newout:
                x=newout; newout=0; addout=0
                while x:
                    lb=x&-x; a=lb.bit_length()-1; x^=lb
                    addout|=R[a]
                addout&=~OUT
                OUT|=addout
                if IN&OUT: return None
                newout=0  # R is transitively closed: one application suffices
        return IN,OUT
    def rec(IN,OUT):
        cnt[0]+=1
        avail=ALL&~OUT
        worst=None
        for i in range(Tn):
            have=popcount(IN&CONT[i])
            if have>=t: continue
            cap=popcount(avail&CONT[i])
            if cap<t: return None
            if worst is None or cap-t<worst[0]: worst=(cap-t,i)
        if worst is None: return IN
        i=worst[1]
        und=avail&~IN&CONT[i]
        # branch on the undecided set through i with fewest disjoint undecided partners
        bestA=None
        x=und
        while x:
            lb=x&-x; a=lb.bit_length()-1; x^=lb
            sc=(-sum(1 for z in S[a] if z<Tn),popcount(DIS[a]&avail&~IN))
            if bestA is None or sc<bestA[0]: bestA=(sc,a)
        a=bestA[1]
        r=close(IN,OUT,bits[a],0)
        if r is not None:
            res=rec(*r)
            if res is not None: return res
        r=close(IN,OUT|bits[a],0,bits[a])
        if r is not None:
            res=rec(*r)
            if res is not None: return res
        return None
    res=rec(0,0)
    fam=None if res is None else [tuple(sorted(S[a])) for a in range(N) if res>>a&1]
    return fam,cnt[0]
if __name__=='__main__':
    k,n=int(sys.argv[1]),int(sys.argv[2]); D=comb(n-2,k-2)
    t=int(sys.argv[3]) if len(sys.argv)>3 else D+1
    fam,c=solve(k,n,t)
    print('k=%d n=%d t=%d D=%d feasible=%s nodes=%d'%(k,n,t,D,fam is not None,c))

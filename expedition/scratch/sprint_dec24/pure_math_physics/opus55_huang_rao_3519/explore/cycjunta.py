# exact max over Z_v (or D_v)-invariant juntas on S=[v] of the common S-degree, vs C(n-2,k-2)
import sys
from math import comb
from itertools import combinations
def orbits(v,k,n,dihedral=True):
    seen=set(); orbs=[]
    for t in range(1,min(k,v)+1):
        if k-t>n-v: continue
        for c in combinations(range(v),t):
            m=sum(1<<x for x in c)
            if m in seen: continue
            orb=set()
            for s in range(v):
                for refl in ([1,-1] if dihedral else [1]):
                    mm=sum(1<<((refl*x+s)%v) for x in c); orb.add(mm)
            seen|=orb; orbs.append((t,sorted(orb)))
    return orbs
def solve(v,k,n,dihedral=False):
    m_=n-2*k
    orbs=orbits(v,k,n,dihedral)
    W=comb
    data=[]
    for t,o in orbs:
        cnt0=sum(1 for x in o if x&1)
        w=cnt0*comb(n-v,k-t)
        data.append((t,o,w))
    r=len(data)
    # conflicts
    def conf(a,b):
        ta,oa,_=data[a]; tb,ob,_=data[b]
        if ta+tb< v-m_: return False
        return any((x&y)==0 for x in oa for y in ob)
    ok=[i for i in range(r) if not conf(i,i)]
    ok.sort(key=lambda i:-data[i][2])
    idx={i:j for j,i in enumerate(ok)}
    R=len(ok); w=[data[i][2] for i in ok]
    adj=[0]*R
    for a in range(R):
        for b in range(a+1,R):
            if conf(ok[a],ok[b]): adj[a]|=1<<b; adj[b]|=1<<a
    best=[0,0]
    def bound(cand):
        # greedy clique cover upper bound: color complement... use simple: sort by weight, assign to independent... 
        tot=0; c=cand
        while c:
            # build clique greedily starting from heaviest
            i=(c&-c).bit_length()-1
            cl=1<<i; mx=w[i]; rest=c&adj[i]
            while rest:
                j=(rest&-rest).bit_length()-1
                cl|=1<<j; rest&=adj[j]
            c&=~cl; tot+=mx
        return tot
    def rec(cand,cur,sel):
        if cur>best[0]: best[0]=cur; best[1]=sel
        if not cand: return
        if cur+bound(cand)<=best[0]: return
        i=(cand&-cand).bit_length()-1
        rec(cand&~adj[i]&~(1<<i),cur+w[i],sel|(1<<i))
        rec(cand&~(1<<i),cur,sel)
    rec((1<<R)-1,0,0)
    sel=[ok[j] for j in range(R) if best[1]>>j&1]
    return best[0],[(data[i][0],len(data[i][1])) for i in sel],R
if __name__=='__main__':
    for k in range(int(sys.argv[1]),int(sys.argv[2])+1):
        for m in [2,3,4]:
            n=2*k+m; D=comb(n-2,k-2)
            for v in range(k+2,min(n,k+int(sys.argv[3]))+1):
                d,sel,R=solve(v,k,n)
                print(k,m,v,'R=%d'%R,d,D,'%.4f'%(d/D),'<<<< m>=3 CE' if (d>D and m>=3) else ('ce' if d>D else ''),flush=True)

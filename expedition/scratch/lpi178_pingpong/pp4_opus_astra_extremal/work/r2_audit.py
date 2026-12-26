"""Independent exact tests. Only standard-library integer operations."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from math import comb
from pathlib import Path
import json

def check(test, where):
    if not test:
        raise ArithmeticError(where)

def target(k,n):
    """Möbius inversion of a lower envelope of hinge sums, no residue case split."""
    K=k*(k-1)
    N=2*k*(2*k-1)
    def hinge(m):
        d=n*K-N*m
        h=max(0,d)
        if n%2:
            h=max(h,(d+K)//2+(k&m&1))
        return h
    q=n*K//N
    return Counter({x:h for x in range(max(q-1,0),q+3)
                    if (h:=hinge(x-1)-2*hinge(x)+hinge(x+1))})

def cost(hist,t):
    return sum(f*comb(a,t) for a,f in hist.items())

def formula(k,n,t):
    N=2*k*(2*k-1)
    q,s=divmod(n*k*(k-1),N)
    r=n%(4*k-2)
    j=(r-1)//4
    c=0
    if r%4==1 and 0<j<k-1:
        c=2*((k*min(j,k-1-j)+1)//2)
    return N*comb(q,t)+s*comb(q,t-1)+(c*comb(q-(2*j<=k-1),t-2) if c else 0)

def hist(k,x):
    n=len(x)
    rows=[sum(((c>>i)&1)<<j for j,c in enumerate(x)) for i in range(2*k)]
    return Counter(z.bit_count() for i,j in combinations(rows,2)
                   for z in (i&j, ((1<<n)-1)^(i|j)))

def sweep():
    count=0
    for k in range(2,67):
        N=2*k*(2*k-1)
        for n in range(3*(4*k-2)):
            h=target(k,n)
            check(min(h.values())>0 and sum(h.values())==N and cost(h,1)==n*k*(k-1),(k,n,h))
            for t in {2,3,4,5,6,max(2,max(h)-1),max(2,max(h)),max(h)+2,n+2}:
                check(cost(h,t)==formula(k,n,t),(k,n,t,h))
                count+=1
    print('hinge inversion vs closed form',count,'including q=0 and t>n')

def all_small():
    total=0
    for k,nmax in [(2,7),(3,3),(4,2)]:
        for n in range(nmax+1):
            lower=target(k,n)
            best=None
            for x in combinations_with_replacement(range(1<<(2*k)),n):
                total+=1
                a=hist(k,x)
                for m in range(n+1):
                    z=sum(v*(i-m) for i,v in a.items() if i>m)
                    w=sum(v*(i-m) for i,v in lower.items() if i>m)
                    check(z>=w,(k,n,m,x,a,lower))
                score=cost(a,2)
                best=score if best is None else min(best,score)
            print('actual rectangle min and law',2*k,n,best,cost(lower,2))
    print('complete unlabelled-column grid count',total)

def audit_pairs():
    count=0
    for n in range(0,16):
        for u,v,w in combinations_with_replacement(range(n+1),3):
            R=u; B=v-u; a=w-v; b=n-w
            ri,rj=R+a,R+b
            g=abs(ri+rj-n)
            check(ri+rj+B==R+n,(R,B,a,b))
            same=(2*ri>n)==(2*rj>n)
            for m in range(n+2):
                d=R+B-2*m
                z=max(0,R-m)+max(0,B-m)
                check(z==max(0,d,(d+g)//2) and (d+g)%2==0,(n,m,R,B,ri,rj))
                if n%2:
                    check(2*z>=d+same,(n,m,ri,rj))
                    if 2*z==d+same and not same:
                        check(R==B==m,(n,m,ri,rj))
                count+=1
    print('pair checks',count)

def witnesses():
    for k in (5,6):
        seeds=json.loads(Path(__file__).with_name(f'r2_seeds{k}.json').read_text())
        P=4*k-2
        check(sorted(map(int,seeds))==list(range(2*k,2*k+P)),k)
        for n,cols in seeds.items():
            check(all(0<=c<1<<(2*k) and c.bit_count()==k for c in cols),n)
            for q in (0,1,3):
                x=cols+seeds[str(P)]*q
                check(len(x)==int(n)+P*q and hist(k,x)==target(k,len(x)),(k,n,q))
        print('verified complete profiles',2*k,'rows, seed widths',2*k,'..',2*k+P-1)
    # Dropping the bump loses 1 for both mirrors, and at the middle when j is odd.
    for k,n in [(5,23),(5,31),(7,39)]:
        K=k*(k-1); N=2*k*(2*k-1)
        q,s=divmod(n*K,N)
        j=(n%(4*k-2)-1)//4
        check(cost(target(k,n),2)==N*comb(q,2)+s*q+k*min(j,k-1-j)+1,(k,n))
    print('parity controls passed')
    for k in (5,6,7,8,9):
        n=2*k-1
        T=2*k*(comb(n//2,2)+comb(n-n//2,2))
        q,s=divmod(T,n*(n-1))
        trans=n*(n-1)*comb(q,2)+s*q
        lower=cost(target(k,n),2)
        check(trans>lower,(k,n))
        print('boundary obstruction',k,n,'law',lower,'transpose lower',trans)

if __name__=='__main__':
    audit_pairs()
    sweep()
    all_small()
    witnesses()

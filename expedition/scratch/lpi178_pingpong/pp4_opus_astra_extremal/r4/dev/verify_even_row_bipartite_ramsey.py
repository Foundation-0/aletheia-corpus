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


def run_standalone():
    import re
    source=Path(__file__).with_name('EvenRowBipartiteRamsey.lean').read_text()
    tables=re.findall(r'let data : List \(List Nat\) := (\[.*?\])\s+data\[',source,re.S)
    check(len(tables)==3,'expected three seed tables')
    ten,short,twelve=map(json.loads,tables)
    check((len(ten),len(short),len(twelve))==(18,10,22),'seed lengths')
    cases=0
    for k,seeds in ((5,ten),(6,twelve)):
        P=4*k-2
        block=seeds[P-2*k]
        check(hist(k,block)=={k-1:k*P},'uniformity')
        altered=block.copy()
        changed=altered[0]
        altered[0]=changed^(changed&-changed)^((changed+1)&~changed)
        check(hist(k,altered)!=hist(k,block),'swap was not detected')
        for n in range(0 if k==5 else 12,2*k+5*P):
            if n<10:
                x=short[n]
            else:
                cycles,res=divmod(n-2*k,P)
                x=seeds[res]+block*cycles
            check(len(x)==n and all(0<=c<1<<(2*k) and c.bit_count()==k for c in x),(k,n))
            freq=hist(k,x)
            if n>=10:
                check(freq==target(k,n),(k,n,'profile mismatch'))
            for t in range(2,n+3):
                if n<10:
                    rectangles=[0,0,0,4,8,20,30,54,72,104][n]
                    value=rectangles if t==2 else 12 if n==9 and t==3 else 0
                    mass=10*(comb(n//2,2)+comb(n-n//2,2))
                    M=n*(n-1)
                    dual=max(0,mass-M,2*mass-3*M)
                    lower=dual if t==2 else max(0,(dual+20-90+2)//3) if t==3 and n%2 else 0
                else:
                    value=formula(k,n,t)
                    lower=cost(target(k,n),t)
                check(cost(freq,t)==value==lower,(k,n,t,value,lower,freq))
                cases+=1
    check(formula(5,9,2)==100 and cost(hist(5,short[9]),2)==104,'short-width control')
    for n in (23,31):
        q,s=divmod(n*20,90)
        check(formula(5,n,2)==90*comb(q,2)+s*q+6,'parity control')
    print('OK',cases,'constructed cases over five periods with short widths and negative controls')

if __name__=='__main__':
    audit_pairs()
    sweep()
    run_standalone()

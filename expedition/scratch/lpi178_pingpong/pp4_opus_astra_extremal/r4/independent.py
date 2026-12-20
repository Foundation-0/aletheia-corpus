"""Independent scalar count and specialization audit, with no imports from the study."""
import os,re,json,hashlib
from itertools import combinations
from collections import Counter
from pathlib import Path
from math import comb
S=Path(os.environ['S'])
L=Path(os.environ['L']+'.lean')
src=(S/L).read_text()
tables=[json.loads(t.strip()) for t in re.findall(r'let data : List \(List Nat\) := (.*?)\n  data\[',src,re.S)]
def verify(b,s):
    if not b: raise RuntimeError(s)
def loads(k,seq):
    vals=[]
    for i,j in combinations(range(2*k),2):
        bits=(1<<i)+(1<<j)
        vals.extend(sum(1 for c in seq if c&bits==t) for t in (0,bits))
    return vals
def explicit(k,n,t):
    N=2*k*(2*k-1)
    p=4*k-2
    q,s=divmod(n*k*(k-1),N)
    # Each row records the closed-form correction from the handoffs or table.
    coeff={3:{5:(4,-1)},4:{5:(4,-1),9:(4,0)},5:{5:(6,-1),9:(10,-1),13:(6,0)},
           6:{5:(6,-1),9:(12,-1),13:(12,0),17:(6,0)},
           7:{5:(8,-1),9:(14,-1),13:(22,-1),17:(14,0),21:(8,0)}}
    c,offset=coeff[k].get(n%p,(0,0))
    return s*comb(q+1,t)+(N-s)*comb(q,t)+c*comb(q+offset,t-2)
def anchor(k,n,t):
    mass=k*(k-1)
    slots=2*k*(2*k-1)
    q,s=divmod(n*mass,slots)
    a=q-int(n%2 and s<mass)
    verify(a>=0,'negative anchor')
    num=n*mass+mass-slots*(a+1)+2*int(k%2==1 and a%2==0)
    e=max(0,num//2) if n%2 else 0
    return (n*mass-a*slots)*comb(a,t-1)+slots*comb(a,t)+e*comb(a,t-2)
count=0
for k in range(3,8):
    for n in list(range(1200))+[10**18+i for i in range(4*k-2)]:
        for t in range(2,17):
            verify(anchor(k,n,t)==explicit(k,n,t),(k,n,t))
            count+=1
print(count,'table vs anchor checks')
for k,tab in [(5,tables[0]),(6,tables[2]),(7,tables[3])]:
    p=4*k-2
    block=tab[p-2*k]
    verify(set(loads(k,block))=={k-1},k)
    verify(len(tab)==p,k)
    count=0
    for n in range(2*k,2*k+6*p):
        if k==7 and n==17:continue
        i=(n-2*k)%p
        b=tab[i]
        verify(len(b)==(43 if k==7 and i==3 else 2*k+i),(n,i,len(b)))
        seq=b+block*((n-len(b))//p)
        verify(len(seq)==n,(n,k))
        raw=Counter(loads(k,seq))
        for t in range(2,n+4):
            observed=sum(f*comb(r,t) for r,f in raw.items())
            verify(observed==explicit(k,n,t),(k,n,t,raw))
            count+=1
        if k==7 and n==39:
            print('14 by 39',raw,'rectangles',explicit(k,n,2))
    print(2*k,'rows',count,'direct checks')
for n,cols in enumerate(tables[1]):
    for t in range(2,n+4):
        # Direct subset enumeration with no histogram or binomial counting.
        found=0
        for J in combinations(cols,t):
            for i,j in combinations(range(10),2):
                mask=(1<<i)|(1<<j)
                if all(v&mask==0 for v in J) or all(v&mask==mask for v in J): found+=1
        expected=([0,0,0,4,8,20,30,54,72,104][n] if t==2 else 12 if n==9 and t==3 else 0)
        verify(found==expected,(n,t,expected,found))
print('all short seeds checked by explicit subset enumeration')

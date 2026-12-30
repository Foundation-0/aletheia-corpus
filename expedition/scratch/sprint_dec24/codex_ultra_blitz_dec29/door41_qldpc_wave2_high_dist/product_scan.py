"""Classical kernels and HGP parameters for explicit full-row-rank check pairs."""
from itertools import combinations,combinations_with_replacement
import json,csv
from pathlib import Path

def basis(words):
    piv={}
    keep=[]
    for x in words:
        y=x
        while y:
            i=y.bit_length()-1
            if i not in piv:
                piv[i]=y
                keep.append(x)
                break
            y^=piv[i]
    return keep

def seed(name,columns):
    n=len(columns)
    k=max(columns).bit_length()
    d=min(sum((u&x).bit_count()%2 for x in columns) for u in range(1,1<<k))
    if d < 4 or n<=k: return None
    pool=[]
    for w in range(2,5):
        for sites in combinations(range(n),w):
            v=0
            for j in sites:v^=columns[j]
            if v==0:pool.append(sum(1<<j for j in sites))
    rows=[];cols=[0]*n
    while len(rows)<n-k:
        options=[v for v in pool if len(basis(rows+[v]))>len(rows)]
        if not options:return None
        i=min(options,key=lambda r:(r.bit_count(),sum((2*c+1) for j,c in enumerate(cols) if (r>>j)&1),r))
        for j in range(n):cols[j]+=(i>>j)&1
        rows.append(i)
    return (name,n,k,d,max(map(int.bit_count,rows)),max(cols),rows)
seeds=[]
for n in range(4,19):seeds.append(seed('rep'+str(n),[1]*n))
for k in (2,3,4):
    for count in range(1,6):
        c=list(range(1,1<<k))*count
        if len(c)>19:break
        for i in range(min(len(c)-1,4)):
            s=seed(f'simplex{k}x{count}-{i}',c[:len(c)-i])
            if s and s[3]>=4:seeds.append(s)
seeds.append(seed('extended-Hamming',[8+j for j in range(8)]))
def product(A,B):
    label,a,k,d,r,c,H=A
    name,b,l,e,t,u,G=B
    N=a*b+len(H)*len(G)
    if N>144 or max(r+u,t+c)>7:return
    x=[sum(1<<(i*b+j)for i in range(a)if h>>i&1)+sum(1<<(a*b+p*len(G)+q)for q,g in enumerate(G)if g>>j&1)for p,h in enumerate(H)for j in range(b)]
    z=[sum(1<<(i*b+j)for j in range(b)if g>>j&1)+sum(1<<(a*b+p*len(G)+q)for p,h in enumerate(H)if h>>i&1)for i in range(a)for q,g in enumerate(G)]
    if any((v&w).bit_count()%2 for v in x for w in z) or N-len(basis(x))-len(basis(z))!=k*l:
        raise ValueError('invalid product')
    return [label,name,N,k*l,min(d,e),max(map(int.bit_count,x+z))]
xs=[p for A,B in combinations_with_replacement(seeds,2)if (p:=product(A,B))]
board=[r for r in csv.DictReader(open('audit/initial/board.csv')) if r['type']=='CSS']
for v in xs:
    s,t,n,k,d,w=v
    peers=[r for r in board if int(r['d'])>=d and int(r['k'])>=k and int(r['n'])<=n and int(r['w'])<=w]
    v.append(min(peers,key=lambda r:int(r['n']))['slug'] if peers else '')
with open('products.csv','w') as f:
    out=csv.writer(f)
    out.writerow('first second n k d w blocking_slug'.split());out.writerows(xs)
print(len(seeds),len(xs),sum(not r[-1]for r in xs))

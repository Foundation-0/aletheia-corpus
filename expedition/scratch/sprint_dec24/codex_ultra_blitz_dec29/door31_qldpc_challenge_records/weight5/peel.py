from itertools import combinations
import json
from collections import Counter
from pathlib import Path
U = Path('../upstream_qldpc_challenge/codes')
def basis(rows):
    b={}
    for w in sorted(rows,reverse=True):
        if not isinstance(w,int):
            w=sum(1<<i for i in w)
        while w and w.bit_length() in b:
            w ^= b[w.bit_length()]
        if w:b[w.bit_length()]=w
    return b
def reduced(b,x):
    for i in sorted(b,reverse=True):
        if x>>(i-1)&1:x^=b[i]
    return x
def logicals(own,opp,n,d):
    b=basis(own)
    cols = [sum(1<<j for j,row in enumerate(opp) if i in row) for i in range(n)]
    def combos(t):
        for ids in combinations(range(n),t):
            w=s=0
            for i in ids:w|=1<<i;s^=cols[i]
            yield w,s
    lookup={}
    for w,s in combos(d//2):
        lookup.setdefault(s,[]).append(w)
    found=set()
    for w,s in combos(d-d//2):
        for z in lookup.get(s,[]):
            if w&z or w^z in found:continue
            if reduced(b,w^z):found.add(w^z)
    return found
if __name__=='__main__':
 for slug in ['40-10-4','50-12-4','60-14-4','70-16-4','80-18-5','77-14-5','150-32-6']:
    a=json.loads((U/(slug+'.json')).read_text())
    n=a['n'];d=a['distance']['d']
    for own,opp in [('X','Z'),('Z','X')]:
        x=a['checks'][own];z=a['checks'][opp]
        l=logicals(x,z,n,d)
        print(slug,own,len(l),Counter(len(basis([reduced(basis(x),w) for w in l if w>>i&1])) for i in range(n)),flush=True)

def children(doc,side='X',verbose=False):
    x=doc['checks'][side];z=doc['checks']['Z' if side=='X' else 'X']
    n=doc['n'];d=doc['distance']['d'];k=doc['k']
    rx,rz=len(basis(x)),len(basis(z))
    l=logicals(x,z,n,d)
    for i in range(n):
        z1=[r for r in z if i not in r]
        if len(basis(z1))!=rz-1:continue
        x1=[[j for j in r if j!=i] for r in x]
        x1.extend([j for j in range(n) if j!=i and w>>j&1] for w in sorted(l) if w>>i&1)
        k1=n-1-len(basis(x1))-len(basis(z1))
        if verbose:print(i,k1,flush=True)
        if k1+1<k:continue
        renum=lambda rows:[[j-int(j>i)for j in r] for r in rows]
        a,b=renum(x1),renum(z1)
        if side=='Z':a,b=b,a
        yield i,{'n':n-1,'k':k1,'checks':{'X':a,'Z':b},'distance':{'d':d}}

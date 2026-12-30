"""Pack witnesses and schedules after discovery. The verifier imports none of this."""
from collections import Counter
from itertools import combinations
from math import lcm,prod
from pathlib import Path
from random import Random
import json
from rational import raw,export,quaternion,unit_change
from lifting import read,hensel

BASIS={
    'Z':['a','b','u1','v1','u2','v2','u3','v3'],
    'S':['1','i','j','k','l','il','jl','-kl'],
    'O':['1','i','j','k','l','il','jl','-kl'],
    'F':['i','j','k','l','il','jl','-kl'],
    'H':['1','i','j','k']
}
def cse(M,seed):
    rng=Random(seed)
    cols=len(M[0])
    rows=[{i:x for i,x in enumerate(r) if x} for r in M]
    moves=[]
    while True:
        count=Counter()
        for row in rows:
            for i,j in combinations(row,2):
                if abs(row[i])==abs(row[j]):
                    count[i,j,1 if row[i]==row[j] else -1]+=1
        if not count or max(count.values())<=1:break
        hi=max(count.values())
        i,j,s=rng.choice([p for p,v in count.items() if v==hi])
        for row in rows:
            if i in row and j in row and row[i]==s*row[j]:
                row[cols+len(moves)]=row.pop(i)
                del row[j]
        moves.append([i,j,s])
    return len(moves)+sum(len(row)-1 for row in rows),moves

def encode(name,L):
    d,u,v,w=zip(*L)
    U,V,W=([list(r) for r in zip(*m)] for m in [u,v,w])
    layers=[u,v,W]
    naive=[sum(sum(x!=0 for x in r)-1 for r in m) for m in layers]
    counts,moves=zip(*(min(cse(m,s) for s in range(32)) for m in layers))
    kind='Q' if max(d)>1 else 'ZT' if max(abs(x) for m in layers for v in m for x in v)==1 else 'Z'
    return dict(basis=name[0],domain=kind,r=len(d),U=U,V=V,W=W,d=list(d),
                additions=dict(naive=naive,cse=list(counts),naive_total=sum(naive),cse_total=sum(counts)),
                signed_pairs=list(moves))

def flat(path):return [[1,*t] for t in read(path).tolist()]

def lifted(key,p,path):
    B=read(path)
    if p==2:B%=2
    status,e,L=hensel(read(key+'0'),B,p,1 if p==2 else 2)
    print(path,status,e)
    out=[]
    for row in L:
        den=[lcm(*(x.denominator for x in v)) for v in row]
        out.append([prod(den),*[[int(x*d) for x in v] for d,v in zip(den,row)]])
    return out,dict(prime=p,seed=(B%p).tolist(),precision=e)

def load(f):return json.loads(Path(f).read_text())

def main():
    D=load('D.json')
    O=D['O24']
    H,_=quaternion(raw(O))
    z,zm=lifted('Z22',2,'bin/Z22_1151.21')
    o,om=lifted('O29',3,'mO293.28')
    cases={'Z21':flat('smallsZ22-2.21'),'Z21lift':z,
           'F20':load('G20bc.json'),'F20projection':load('F20.json'),
           'F21T':flat('sF24-5.21'),'F22T':flat('sF24-3.22'),'F23T':flat('sF24-3.23'),
           'O24':load('M24bc.json'),'O24source':O,'O28lift':o,'H8':export(H)}
    cases['S21']=export(unit_change(raw(cases['Z21'])))
    options=[f'sO29-{s}.28' for s in (1,2,3,5,6)]+['O29-1.28','O29-2.28']
    def rank(f):
        a=encode('O28T',flat(f))['additions']
        return a['cse_total'],a['naive_total'],f
    f=min((path for path in options if Path(path).exists()),key=rank)
    print('O28T selection',f)
    cases['O28T']=flat(f)
    from orbit_scan import terse
    from lifting import T
    B=read(f)
    small=terse(B.transpose(1,0,2),T(B).reshape(8,8,8))
    cases['O28spin']=[[1,*row] for row in small.transpose(1,0,2).tolist()]
    obj=dict(format='n by r columns U,V,W. Term s is (U_s dot x)(V_s dot y) W_s / d_s.',
             basis=BASIS,lines=[[1,2,3],[1,4,5],[1,6,7],[2,4,6],[2,7,5],[3,7,4],[3,6,5]],
             doubling='(a,b)(c,d)=(ac+t*bar(d)b,da+b*bar(c)), t=1 for S and -1 for O. F is imaginary projection of O.',
             zorn='(ac+u.y,bd+v.x,a*x+d*u-v cross y,c*v+b*y+u cross x), interleaved.',
             cse='Left rows U^t, right rows V^t, output rows W on pre-scaled products. Zero-based [i,j,s] appends wire i+s*j, replacing every matching pair.',
             lifts={'Z21lift':zm,'O28lift':om},schemes={})
    for name,L in cases.items():
        s=encode(name,L)
        obj['schemes'][name]=s
        print(name,s['domain'],lcm(*s['d']),s['additions'])
    # One matrix row per line for hand inspection.
    import re
    text=json.dumps(obj,indent=2)
    text=re.sub(r'\[\s*(-?\d+(?:,\s*-?\d+)*)\s*\]',lambda m:'['+re.sub(r'\s+',' ',m[1])+']',text)
    Path('schemes_door25.json').write_text(text+'\n')

if __name__=='__main__':main()

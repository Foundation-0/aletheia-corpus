"""Independent E8 calculation. Python 3.10+, no external module dependencies.
Usage: python3 audit_e8.py weyle8.jl
All vectors below are twice their standard Euclidean coordinates.
"""
import ast
from collections import Counter
from itertools import combinations, product
from pathlib import Path
from sys import argv

if not __debug__:
    raise SystemExit("Run without -O.")

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def refl(a,z):
    d=dot(a,z)
    assert d%4==0
    return tuple(t-d//4*u for u,t in zip(a,z))

def pair(i,j,x,y):
    z=[0]*8
    z[i],z[j]=x,y
    return tuple(z)

v=pair(6,7,2,2)
R=[pair(i,j,x,y) for i,j in combinations(range(8),2) for x,y in product((2,-2),repeat=2)]
R += [a for a in product((1,-1),repeat=8) if sum(a)%4==0]
assert len(R)==240
ind={a:i for i,a in enumerate(R)}
perm={a:tuple(ind[refl(a,z)] for z in R) for a in R}
e=tuple(range(240))
def mul(g,h):
    return tuple(g[j] for j in h)
def negate(a):
    return tuple(-x for x in a)
def sig(g):
    seen=set()
    cycles=[]
    for i in e:
        if i in seen:
            continue
        m=ind[negate(R[i])]
        j=i
        l=0
        while j not in seen:
            seen.add(j)
            seen.add(ind[negate(R[j])])
            j=g[j]
            l+=1
        assert j==i or j==m
        cycles.append(l if j==i else -l)
    return tuple(sorted(cycles))

src=Path(argv[1]).read_text()
def arr(tag):
    z=src.split(tag,1)[1]
    i=z.index('[')
    k=0
    for j,ch in enumerate(z[i:],start=i):
        if ch=='[': k+=1
        if ch==']': k-=1
        if not k:
            return ast.literal_eval(z[i:j+1].replace('Int[]','[]').replace('nothing','None'))
words=arr('=>[1,2,3,4,5,6,7,8])')
names=arr(':classnames,')
chars=arr(':vpolheckeirreducibles,')
params=arr(':charparams,')
assert len(words)==len(names)==len(chars)==len(params)==112
simp=[(1,-1,-1,-1,-1,-1,-1,1),pair(0,1,2,2)]
simp += [pair(i,i+1,-2,2) for i in range(6)]
lookup={}
for name,word in zip(names,words):
    g=e
    for h in word:
        for j in ([h] if h else range(1,9)):
            g=mul(g,perm[simp[j-1]])
    key=sig(g)
    assert key not in lookup,(name,lookup.get(key))
    lookup[key]=name
print('Distinct signed cycle decompositions:',len(lookup))
rows=[]
for db in ([70,32],[2100,20]):
    j=params.index(db)
    row={name:sum(x) for name,(x,_) in zip(names,chars[j])}
    assert row['A_0']==db[0]
    rows.append(row)

q=tuple(4<<j for j in range(8))
def series(roots,z):
    # Return T(t,z)/(1-(v,z)t) through t^4, where T is after
    # the last divided difference. Multiplication by the extra
    # geometric series has no effect on degree 4 after four steps.
    if not roots:
        t=[1,0,0,0,0]
    else:
        a=roots[-1]
        d=dot(a,z)//4
        b=dot(a,v)//4
        x=series(roots[:-1],z)
        y=series(roots[:-1],refl(a,z))
        t=[]
        for u,w in zip(x,y):
            assert (u-w)%d==0
            t.append(b*((u-w)//d))
    r=dot(v,z)//4
    for i in range(1,5):
        t[i]+=r*t[i-1]
    return t

A={a for a in R if dot(a,v)>0}
G={a for a in R if dot(a,v)==0 and a>negate(a) and 2 in a}
assert len(A)==57
tot=Counter()
num=mass=0
def visit(roots,group,g,mult):
    global num,mass
    if len(roots)==4:
        num+=1
        mass+=mult
        t=series(roots,q)
        assert t[:4]==[0]*4
        tot[lookup[sig(g)]]+=mult*t[4]
        return
    left=A.copy()
    while left:
        a=min(left)
        left.remove(a)
        orbit=[a]
        for b in orbit:
            for s in group:
                c=refl(s,b)
                if c in left:
                    left.remove(c)
                    orbit.append(c)
        visit(roots+[a],{s for s in group if dot(s,a)==0},mul(perm[a],g),mult*len(orbit))
visit([],G,e,1)
assert mass==57**4
print('Tuples evaluated:',num,'weighted count:',mass)
for k in names:
    if tot[k]:
        print(k,tot[k],*(row[k] for row in rows))
for row in rows:
    x=sum(row[k]*c for k,c in tot.items())
    print('Degree, trace, scalar:',row['A_0'],x,x//row['A_0'])
    assert x%row['A_0']==0

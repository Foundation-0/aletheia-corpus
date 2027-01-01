"""Check the sign, truncated induction and family calculations in type F4.
Use the local F4 reader, Python 3.10+ with no external modules.
"""
from verify_f4 import read_f4
from itertools import product,combinations
from pathlib import Path
from collections import Counter
from sys import argv
from ast import literal_eval

if not __debug__:
    raise SystemExit("Run without -O.")

path=Path(argv[1])
X,sizes,names=read_f4(path)
rows=dict(zip(names,X))
S=path.read_text().split('=>[1,2,3,4]),',1)[1].split('))',1)[0]
words=literal_eval(S.strip().replace('Int[]','[]'))
def pair(i,j,x,y):
    z=[0]*4
    z[i],z[j]=x,y
    return tuple(z)
L=[pair(i,j,x,y) for i,j in combinations(range(4),2) for x,y in product((2,-2),repeat=2)]
U=[pair(i,i,0,x) for i in range(4) for x in (2,-2)]+list(product((-1,1),repeat=4))
Z=L+U
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def refl(a,z):
    d=2*dot(a,z)//dot(a,a)
    return tuple(t-d*u for t,u in zip(z,a))
def mul(g,h): return tuple(g[j] for j in h)
def vmap(g,v): return Z[g[Z.index(v)]]
def times(g,w):
    for i in w: g=mul(g,s[i])
    return g
def sig(g):
    ans=[]
    for B in (L,U):
        seen=set()
        cyc=[]
        for a in B:
            if a in seen: continue
            b=a
            l=0
            while b not in seen:
                seen.add(b)
                seen.add(tuple(-x for x in b))
                b=vmap(g,b)
                l+=1
            cyc.append(l if b==a else -l)
        ans.append(tuple(sorted(cyc)))
    return tuple(ans)
e=tuple(range(48))
a=[None,(0,2,-2,0),(0,0,2,-2),(0,0,0,2),(1,-1,-1,-1)]
s=[e]+[tuple(Z.index(refl(b,z)) for z in Z) for b in a[1:]]
s[0]=times(e,[1,2,3,4])
def group(I):
    rep={e:()}
    q=[e]
    for g in q:
        for i in I:
            h=mul(g,s[i])
            if h not in rep:
                rep[h]=rep[g]+(i,)
                q.append(h)
    return rep
lut={sig(times(e,w)):j for j,w in enumerate(words)}
assert len(lut)==25
W=group([1,2,3,4])
col={g:lut[sig(g)] for g in W}
assert [Counter(col.values())[j] for j in range(25)]==sizes

def elementary(I):
    if not I: return [('',lambda w:1)]
    def row(inv):
        def value(w):
            return (-1)**sum(i in inv for i in w)
        return value
    if len(I)==1 or len(I)==2 and I[1]>I[0]+1:
        return [(''.join('s' if x else 't' for x in eps),row({i for i,x in zip(I,eps) if x})) for eps in product([0,1],repeat=len(I))]
    if I in ((1,2),(3,4),(1,2,4),(1,3,4)):
        A=(1,2) if 2 in I else (3,4)
        B=set(I)-set(A)
        def value(l,m):
            def f(w):
                p=[0,1,2]
                for i in w:
                    if i in A:
                        j=A.index(i)
                        p[j],p[j+1]=p[j+1],p[j]
                return specht(l,p,[0,1,2])*row(B if m=='s' else set())(w)
            return f
        return [(l+m,value(l,m)) for l in ('3','21','111') for m in (('t','s') if B else ('',))]
    assert I in ((2,3),(1,2,3),(2,3,4))
    n=len(I)
    order=I if I==(2,3,4) else I[::-1]
    def value(l,m):
        def f(w):
            p=list(range(n))
            eps=[1]*n
            for i in w:
                j=order.index(i)
                if not j: eps[0]*=-1
                else:
                    p[j-1],p[j]=p[j],p[j-1]
                    eps[j-1],eps[j]=eps[j],eps[j-1]
            ans=0
            for M in combinations(range(n),sum(map(int,m))):
                if all(p[j] in M for j in M):
                    L=[j for j in range(n) if j not in M]
                    ans+=(-1)**sum(eps[j]<0 for j in M)*specht(l,p,L)*specht(m,p,M)
            return ans
        return f
    parts=[[''],['1'],['2','11'],['3','21','111']]
    return [(l+'.'+m,value(l,m)) for k in range(n,-1,-1) for l in parts[k] for m in parts[n-k]]
def specht(l,p,A):
    if l=='21':
        return sum(p[j]==j for j in A)-1
    if len(l)<=1:
        return 1
    assert set(l)=={'1'}
    return (-1)**sum(p[i]>p[j] for i,j in combinations(A,2))
allI=[I for n in range(5) for I in combinations((1,2,3,4),n)]
top=allI[-1]
groups={I:group(I) for I in allI}
char={}
ind={}
sgn={}
for I in allI:
    P=groups[I]
    if I==top:
        T={l:{g:r[col[g]] for g in P} for l,r in rows.items()}
    else:
        T={l:{g:f(w) for g,w in P.items()} for l,f in elementary(I)}
    assert sum(r[e]**2 for r in T.values())==len(P)
    for x,r in T.items():
        for y,t in T.items():
            assert sum(r[g]*t[g] for g in P)==(x==y)*len(P)
    char[I]=T
    sgn[I]={x:next(y for y,t in T.items() if all(r[g]*(-1)**len(w)==t[g] for g,w in P.items())) for x,r in T.items()}
    for J in allI:
        if not set(J)<set(I): continue
        Q=groups[J]
        ind[J,I]={}
        for x,r in char[J].items():
            m=Counter()
            for y,t in T.items():
                z=sum(r[g]*t[g] for g in Q)
                assert z>=0 and z%len(Q)==0
                if z: m[y]=z//len(Q)
            ind[J,I][x]=m
print('All parabolic characters and restrictions checked')

from fractions import Fraction
def wsum(I,x):
    r=char[I][x]
    p=[sum(r[g] for g in groups[I] if col[g]==j) for j in (11,16)]
    assert all(z%r[e]==0 for z in p)
    return tuple(z//r[e] for z in p)

# Each a_x is a maximum of linear forms. Remove componentwise-dominated forms.
forms={}
def keep(T):
    return {(i,j) for i,j in T if not any(k>=i and l>=j and (k,l)!=(i,j) for k,l in T)}
for I in allI:
    base={z:{(0,0)} for z in char[I]}
    for J,K in ind:
        if K!=I or len(J)+1!=len(I): continue
        for x,m in ind[J,K].items():
            for z in m: base[z].update(forms[J][x])
    forms[I]={}
    for z in char[I]:
        l,s0=wsum(I,z)
        forms[I][z]=keep(base[z]|{(h-l,k-s0) for h,k in base[sgn[I][z]]})
breaks={Fraction(1)}
def cuts(T):
    for (i,j),(k,l) in combinations(T,2):
        if j==l: continue
        r=Fraction(k-i,j-l)
        if r>=1: breaks.add(r)
for T in forms.values():
    for v0 in T.values(): cuts(v0)
for (J,I),d in ind.items():
    for x,m in d.items():
        for z in m: cuts(forms[J][x]|forms[I][z])
print('b/a breakpoints incl. inactive ones:',*sorted(breaks))
def part(T,B):
    clusters=[{z} for z in T]
    for E in B:
        merged=set(E)
        other=[]
        for c in clusters:
            if c&merged: merged.update(c)
            else: other.append(c)
        clusters=other+[merged]
    return sorted(tuple(sorted(x)) for x in clusters)
def test(a,b):
    av={I:{x:max(i*a+j*b for i,j in A) for x,A in T.items()} for I,T in forms.items()}
    families={}
    images={}
    for I in allI:
        edges=[{x} for x in char[I]]
        for J,K in ind:
            if K!=I: continue
            trunc={}
            for x,d in ind[J,K].items():
                assert all(av[J][x]<=av[I][y] for y in d)
                trunc[x]=[y for y in d if av[J][x]==av[I][y] for _ in range(d[y])]
                assert trunc[x]
            images[J,I]=trunc
            for family in families[J]:
                support={y for x in family for y in trunc[x]}
                edges.append(support)
                edges.append({sgn[I][y] for y in support})
        families[I]=part(char[I],edges)
    nons=set()
    for J in allI[:-1]:
        D=images[J,top]
        for F in families[J]:
            if not all(len(D[x])==1 for x in F): continue
            target=tuple(sorted(D[x][0] for x in F))
            if target in families[top]:
                nons.add(target)
                nons.add(tuple(sorted(sgn[top][x] for x in target)))
    zeros=tuple(sorted(x for x in names if a*rows[x][11]+b*rows[x][16]==0))
    assert set(families[top])-nons=={zeros},(a,b,families[top],nons,zeros)
    if (a,b) in ((0,1),(1,1),(1,2),(1,3)):
        print((a,b),'cuspidal family',zeros)
        for J in ((1,2,3),(1,2,4)):
            for F in families[J]:
                if len(F)>1:
                    print(J,F,[images[J,top][x] for x in F])
samples=sorted(breaks)
samples+= [(u+v)/2 for u,v in zip(samples,samples[1:])] + [samples[-1]+1]
for r in samples: test(r.denominator,r.numerator)
test(0,1)
print('Cuspidal equality checked on',len(samples)+1,'pieces')

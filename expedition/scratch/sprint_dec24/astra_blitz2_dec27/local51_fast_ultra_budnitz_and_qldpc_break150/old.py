"""Reconstruct the CLOUD37 checks and audit the certificates. Python 3.10+."""

import argparse, json, subprocess, pathlib

if not __debug__: raise RuntimeError("Keep assertions enabled")

SPECS=[[6,55,44,1,8,30],[6,84,47,1,69,56],[6,85,74,1,61,39],[6,86,38,1,74,64],[6,87,17,1,24,58],[6,88,64,1,38,78],[8,189,60,131,54,72,68,179],[8,193,112,22,140,55,142,168],[8,194,80,152,100,82,31,161],[8,196,178,171,52,128,116,157],[8,197,6,99,87,176,49,48],[8,198,21,166,22,126,38,23],[8,200,23,131,83,199,126,161]]

def cap(b,c,d,e):
    return [(0,-2*b-e),(0,-2*b+2*d),(0,-2*b+2*d-e),(0,-2*b+d-e),(1,-b-e),(1,-2*b+d-e),(1,-b+d-e),(4,-2*b-e),(4,-b+d-e),(7,-2*b-e),(7,-2*b+2*d-e),(7,-b+2*d-e),(9,-b),(9,-2*b),(9,-b+d),(9,2*d),(17,-2*b-d-e),(17,-b-e),(13,-b+3*d),(13,-2*b+d),(8,-2*b+2*d),(15,-b+2*d),(16,-b+2*d)]

def six(b,c,d,e):
    return [[[0,0],[6,0],[7,0],[8,0],[10,0],[17,-2*d]],[[4,0],[8,0],[9,-2*d],[13,-b-d],[16,-d],[17,-d]],[[2,0],[5,0],[6,0],[10,e],[11,c-2*d],[14,-b+c-3*d]],[[2,0],[4,b],[5,b+d],[7,0],[9,b+e],[16,b+e]],[[3,0],[6,0],[8,2*d],[13,d],[14,0],[15,0]],[[0,0],[1,b],[2,b-c+2*d],[4,b-d],[11,b+e],[15,b]],[[3,0],[10,2*d],[11,c],[12,c],[15,c],[16,c]],[[1,0],[3,d],[7,d],[12,2*d],[14,e],[17,0]]]

def symbolic():
    from collections import Counter
    draws=[(int(i==j) for j in range(4)) for i in range(4)]
    draws=list(map(tuple,draws))
    terms=[cap(*a) for a in draws]
    mats=[six(*a) for a in draws]
    for r in range(8):
        C=Counter(tuple(T[t][1]-M[r][h][1] for T,M in zip(terms,mats))
                  for t,(j,_) in enumerate(terms[0])
                  for h,(l,_) in enumerate(mats[0][r]) if j==l)
        assert all(v%2==0 for v in C.values())
        assert sum((j+9)%18 in (1,2,9) for j,_ in mats[0][r])%2==0
    assert sum(j in (1,2,9) for j,_ in terms[0])%2
symbolic()

def bits(row):
    return sum(1<<j for j in row)
def reduce2(a,B):
    while a and (i:=a.bit_length()) in B:a^=B[i]
    return a
def basis(rows):
    B={}
    for row in rows:
        a=reduce2(bits(row),B)
        if a:B[a.bit_length()]=a
    return B

def eight(F,G,H,J,K,L):
    u=[0,G-K,-F+G-K,G-H+J-L,J-L,G-H+J-K-L,-F+G+J-K-L,G]
    v=[0,-F+G+J-K,-F+G,-H+J,-H+J-L,-F+G-H+J-K,-F+G-H+J-L,J]
    x,y=F-G+K,H-J+L
    return [[(i,-a) for i,a in enumerate(row)] for row in [[0]*8,u,v]], [7,2,1,4,3,6,5,0],[0,x,x,y,y,x+y,x+y,0]

def matrices(w,p,*args):
    if w==6:pat,pi,h=six(*args),[(i+9)%18 for i in range(18)],[0]*18
    else:pat,pi,h=eight(*args)
    n=p*len(pi)
    dual=[pi[i]*p+(h[i]-t)%p for i in range(len(pi)) for t in range(p)]
    assert all(dual[dual[i]]==i for i in range(n))
    X=[sorted(j*p+(t+s)%p for j,s in r) for r in pat for t in range(p)]
    Z=[sorted(dual[j] for j in row) for row in X]
    return X,Z,dual

def permanent(p,args,B):
    from itertools import combinations, permutations
    pat,*_=eight(*args)
    E=[dict(r) for r in pat]
    for C in combinations(range(8),4):
        q=set()
        for a,b,c,d in permutations(C):
            q^={a*p+(-E[0][b]-E[1][c]-E[2][d])%p}
        if reduce2(bits(q),B):yield sorted(q)


def record(spec,author):
    w,p,*a=spec
    X,Z,D=matrices(*spec)
    n=len(D)
    bz=basis(Z)
    bx=basis(X)
    k=n-len(bx)-len(bz)
    if spec==[6,55,44,1,8,30]:
        q=[0,13,46,60,90,127,208,272,275,280,330,335,398,445,517,527,531,723,766,775,869,965]
        assert k==110
    elif w==6:
        q=set()
        for j,r in cap(*a):q^={j*p+r%p}
        assert len(q)==23 and k==2*p
    else:
        q=min(permanent(p,a,bz),key=len)
        assert len(q)==24
    z=sorted(q)
    x=sorted(D[i] for i in q)
    d=len(z)
    for H in (X,Z):
        assert all(len(set(r))==len(r)==w and 0<=min(r)<=max(r)<n for r in H)
        assert all(sorted((j//p)*p+(j+1)%p for j in r)==H[(i//p)*p+(i+(1 if H is X else -1))%p]
                   for i,r in enumerate(H))
    assert len(bz)==len(bx)
    assert all((u&v).bit_count()%2==0 for u in list(map(bits,X))+[bits(x)]
               for v in map(bits,Z))
    assert all((u&bits(z)).bit_count()%2==0 for u in map(bits,X))
    assert reduce2(bits(z),bz) and reduce2(bits(x),bx)
    dist=dict(d=d)
    for side,r in [('X',x),('Z',z)]:
        dist[side]=dict(value=d,witness=r,confidence='upper_bound')
    seed='972-108-23' if w==6 else '912-234-22'
    return dict(schema_version="0.8",name=f"CLOUD37 [[{n},{k},{d}]]",code_type="CSS",
        n=n,k=k,family="pair-partition-cpm",checks=dict(X=X,Z=Z),distance=dist,
        provenance=dict(authors=[author],model="GPT-6",harness="Codex",
            origin="submission",novelty="unknown",
            construction=f"Cyclic pair-partition lift, based on {seed}, P={p}, coordinates {a}. See CLOUD37 matrices and exhaustive replay."))



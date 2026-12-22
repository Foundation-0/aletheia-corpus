"""Exact data for the order-5 coloured flag computation. colours 0=O,1=E,2=A."""
from itertools import permutations, product, combinations
from fractions import Fraction as Q
P5=list(permutations(range(5)))
def is_bad(c5, a,b,c):
    t=tuple(sorted((a,b,c)))
    return t==(1,1,1) or t==(0,1,1) or (c5 and t==(1,2,2))
def structures(c5=True):
    """canonical reps of all permitted colourings of K5, code order: pairs (i<j) lexicographic by j"""
    lev=[((),)]
    cur={():1}; n=1
    reps=[()]  # tuple of colours in order (0,1),(0,2),(1,2),(0,3)...
    for n in range(1,5):
        out=set()
        for g in reps:
            a=mat(g,n)
            for row in product(range(3),repeat=n):
                if any(is_bad(c5,a[i][j],row[i],row[j]) for j in range(n) for i in range(j)): continue
                out.add(canon(g+row,n+1))
        reps=sorted(out)
    return reps
def mat(g,n):
    a=[[0]*n for _ in range(n)];k=0
    for j in range(n):
        for i in range(j): a[i][j]=a[j][i]=g[k];k+=1
    return a
def lab(a,p): return tuple(a[p[i]][p[j]] for j in range(len(p)) for i in range(j))
def canon(g,n):
    a=mat(g,n)
    return max(lab(a,p) for p in permutations(range(n)))
TYPES3=[(0,0,0),(1,0,0),(2,0,0),(2,2,2),(0,2,2),(1,2,1),(1,2,0)]
def rep_types(c5=True):
    # canonical labelled representatives of three vertex types (first labelled triple in code order)
    d={}
    for g in product(range(3),repeat=3):
        if is_bad(c5,*g): continue
        d.setdefault(canon(g,3),g)
    return sorted(d.values())
def patterns(ty,c5=True):
    a=mat(ty,3);r=[]
    for c in range(27):
        q=(c%3,c//3%3,c//9)
        if not any(is_bad(c5,a[i][j],q[i],q[j]) for j in range(3) for i in range(j)): r.append(q)
    return r

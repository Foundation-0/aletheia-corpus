"""Independent rational diagnostics for row/column survival, Ulam margins, matroid selection."""
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from math import prod
from collections import Counter
def require(ok,why):
    if not ok: raise ArithmeticError(why)

# Three 2 by 2 boards with complete conflicts across parts in each fixed row.
# A degree-two per-part K4-free stress instance outside the matching hypothesis.
cells=list(product(range(3),range(2),range(2)))
i=(0,0,0)
j=(1,0,1)
def adj(x):
    return {y for y in cells if y[0]!=x[0] and y[1]==x[1]}
S=adj(i)
T=adj(j)
row={x for x in cells if x[0]==j[0] and x[1]==j[1]}
col={x for x in cells if x[0]==j[0] and x[2]==j[2]}
for q in (101,1009,10007):
    a={x: (1+x[0] if x[1]==x[2] else 4-x[0]) for x in cells}
    mass=Counter()
    for mask in product([False,True],repeat=12):
        flags={x for x,on in zip(cells,mask) if on}
        if flags&(S|T):continue
        w=prod(a[x] if x in flags else q-a[x] for x in cells)
        mass[0]+=w
        if flags&(row|col):continue
        for t in (1,2):
            if all(x[0]!=0 or x[t]!=i[t] for x in flags):mass[t]+=w
    den=prod(Q(q-a[x],q) for u in (S,T) for x in u)
    common=prod(Q(q,q-a[x]) for x in S&T)
    require(Q(mass[0],q**12)==den*common,'common')
    for t in (1,2):
        R=[x for x in cells if x[0]==0 and x[t]==i[t]]
        total=Q(mass[t],q**12)/den/(1-Q(5,q))**3
        forced=sum(a[x] for x in R if x in T)+sum(a[x] for x in row if x in S)+sum(a[x] for x in col if x in S)
        linear=sum(a[x] for x in S&T)+forced
        require(abs(total-1-Q(linear,q))<Q(1000,q*q),('drift',t))
        print('local degree two',q,'orientation',t,'linear numerator',linear,'joint ratio',total)
# Integer quarter grid for the coupled maximum-weight projections.
checked=0
for u in range(12,33):
    for v in range(u,37):
        for x in range(33):
            for z in range(min(32,32+u-v-x)+1):
                if u+min(x,z)>32 or v>32 and u+max(x,z)>32:continue
                X=min(x,36-x)
                Z=min(z,36-z)
                checked+=1
                require(2*v+2*Z+x<116,'two heavy triples')
                require(u+x<44 or v+Z<40,'both restrictions')
                if min(v+X,v+Z)>=40:
                    require(v+u>=48,'both inputs')
                    require(min(36-u,36+u-v)<22,'light pair')
print('Ulam quarter-grid',checked)
cost=[[6,0,0],[1,0,3],[Q(9,2),3,0]]
# Q,P,R table for row plus one column, then both.
for a in (cost,[[9,1,8],[1,6,8],[9,6,1]]):
    print('link slack', [str((16 if a is cost else 24)-sum(row)) for row in a])
    require(all((16 if a is cost else 24)-sum(row)>5 for row in a),'link')
require(2*Q(1,1000)<Q(1,8)-Q(12,100000),'switch')
# Compare all four matching matroids on five labels against the rank-2 obstruction.
def test(P):
    e=list(combinations(range(P),2))
    mm=[frozenset((u,v)) for u,v in combinations(e,2) if len(set(u+v))==4]
    hist=Counter()
    for M in combinations_with_replacement(mm,4 if P==5 else 3):
        linked=set().union(*M)
        left=[u for u in e if u not in linked]
        hist[len(left)]+=1
        if P==5:
            require(left,'no common pair')
            for t in range(5):
                if any(t in edge for edge in M[0]):continue
                used={t}
                for graph in M[1:]:
                    for edge in graph:
                        if t in edge:used.update(edge)
                require(any((min(t,y),max(t,y)) in left for y in set(range(5))-used),'selection')
    print('matching matroids, n',P,'common pair histogram',sorted(hist.items()))
    return hist
require(not test(5)[0] and test(4)[0]==1,'odd obstruction')
# Saturated hypergraph example, enumerate extensions of the original constraints.
ground=set('xyabc')
base=[set(e) for e in ('xya','xyb','xyc','xabc','yabc')]
extra=[set(u) for n in range(2,6) for u in combinations(sorted(ground),n)
    if set(u) not in base and all(len(set(u)&e)!=1 for e in base)]
for mode in product([False,True],repeat=len(extra)):
    H=base+[e for e,on in zip(extra,mode) if on]
    if any(len(a&b)==1 for a,b in combinations(H,2)):continue
    if any(e not in H and all(len(e&f)!=1 for f in H) for e in extra):continue
    def proper(A):return not any(e<=set(A) for e in H)
    require(proper('yab') and not proper('xyab'),'partial')
    require([x for x in 'yab' if proper(set('xyab')-{x})]==['y'],'partner')
    print('saturated type',sorted(''.join(sorted(e)) for e in H),'partner y')

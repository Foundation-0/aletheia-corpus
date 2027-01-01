"""Optional cross-checks for the symplectic resolution classification.
Python standard library. No numerical approximations or external tables.
"""
from collections import Counter
from itertools import permutations, product
import sys

if not __debug__:
    raise SystemExit("Run with assertions enabled.")
print(sys.version)
cases = [(12,[6,12]), (24,[8,12,16,24,48,72,96]),
         (60,[6,10,12,20,24,30,36,40,48,60,72,80,84,90,96,100,108,120,132,140,144,150,180,240])]
axes = [(2,3,3),(2,3,4),(2,3,5)]
totals = Counter()
for (L,values),ms in zip(cases,axes):
    for d in values:
        assert all(d % (2*m)==0 for m in ms) == (d % L == 0)
        totals["axis" if d%L else ("scalar" if d>L else "terminal")] += 1
for d,m in [(4,2),(6,4),(12,2)]:
    assert (d//2 + m//2) % m != 0
    totals["axis"] += 1
assert totals=={"axis":27,"scalar":6,"terminal":3}
print("Extensions E(-):",dict(totals),"+ 6 primitive =",sum(totals.values())+6)

# Binary groups. A trace is a list of exponents of a primitive 120th
# root of unity, counted with multiplicity. Compare in Q[X]/Phi_120.
def vanishes(terms):
    c = [0]*120
    for coefficient, exponents in terms:
        for e in exponents:
            c[e%120] += coefficient
    for i in range(119,31,-1):
        for j,sgn in ((0,1),(4,1),(12,-1),(16,-1),(20,-1),(28,1),(32,1)):
            c[i-32+j] -= sgn*c[i]
    return not any(c)

def sym(t,n):
    return [t*(n-2*i) for i in range(n+1)]

def translate(row,t):
    return [i+t for i in row]

def tensor(x,y):
    return [i+j for i in x for j in y]

def labels(K,n,t):
    # t is the angle of a lift, in turns divided by 120.
    x=sym(t,1)
    if K=="T":
        # Order 2, followed by the two classes of order 3 in A4.
        for k in range(3):
            z=40*n*k
            yield "lin"+str(k),0,1,[z]
            yield "nat"+str(k),1,2,translate(x,z)
        yield "sym2",0,3,sym(t,2)
    if K=="O":
        # Transposition, double transposition, 3-cycle, 4-cycle in S4.
        s=60 if n in (0,3) else 0
        yield "lin",0,1,[0]
        yield "sgn",0,1,[s]
        yield "ordinary2",0,2,[[0,60],[0,0],[40,80],[0,60]][n]
        yield "rotation",0,3,sym(t,2)
        yield "rotation-sign",0,3,translate(sym(t,2),s)
        yield "nat",1,2,x
        yield "nat-sign",1,2,translate(x,s)
        yield "sym3",1,4,sym(t,3)
    if K=="I":
        # Order 2, order 3 and the two classes of order 5 in A5.
        for m in range(6):
            yield "sym"+str(m),m%2,m+1,sym(t,m)
        for m in (1,2):
            yield "conj"+str(m),m%2,m+1,sym(7*t,m)
        yield "product",0,4,tensor(x,sym(7*t,1))

for K,L,angles,target in [
        ("T",12,[30,20,20],{("nat0",11),("nat0",5)}),
        ("O",24,[30,30,20,15],{("nat",23),("nat-sign",11)}),
        ("I",60,[30,20,12,24],{("sym1",59),("sym1",29)})]:
    restricted=full=None
    for n,t in enumerate(angles):
        possible=set()
        unrestricted=set()
        x=sym(t,1)
        for name,parity,dim,row in labels(K,n,t):
            assert len(row)==dim
            for k in range(parity,L,2):
                # Compare to the natural binary character at exponent -1.
                def difference(sign):
                    return [(2,translate(row,sign*k*t)),(-dim,translate(x,-sign*t))]
                left,right=difference(1),difference(-1)
                if vanishes(left) and vanishes(right):
                    unrestricted.add((name,k))
                # After multiplying by (1-z^2), the inverse term has factor -z^2.
                if vanishes(left+[(-a,translate(b,2*t)) for a,b in right]):
                    possible.add((name,k))
        restricted=possible if restricted is None else restricted & possible
        full=unrestricted if full is None else full & unrestricted
    assert restricted==full==target
    print(K,"restricted and full Euler coincidences:",sorted(full))

# Recompute h_1,h_2,h_3 directly, averaging over the orthogonal images.
# Both spin lifts have the same traces on even symmetric powers.
def spin_even(tr1,tr2):
    a=1+tr1
    assert (tr1**2-tr2)%2==0
    x2=a+(tr1**2-tr2)//2
    # Recurrence for the reciprocal characteristic polynomial.
    # Odd coefficients are stored after removing a formal factor x.
    h=[1,1]
    for j in range(2,7):
        f=x2 if j%2==0 else 1
        h.append(f*h[-1]-a*h[-2]+(f*h[-3] if j>=3 else 0)-(h[-4] if j>=4 else 0))
    return h[2::2]

def parity(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])

def compose(p,q):
    return tuple(p[i] for i in q)

def projective():
    out=set()
    for a,b,c,d in product(range(5),repeat=4):
        if (a*d-b*c)%5 != 1:
            continue
        w=[]
        for x,y in [(i,1) for i in range(5)]+[(1,0)]:
            u,v=a*x+b*y,(c*x+d*y)%5
            w.append(u*pow(v,-1,5)%5 if v else 5)
        out.add(tuple(w))
    assert len(out)==60 and all(parity(p)==1 for p in out)
    return sorted(out)
def ordinary(P):
    for p in P:
        p2=compose(p,p)
        yield (parity(p)*(sum(i==x for i,x in enumerate(p))-1),
               sum(i==x for i,x in enumerate(p2))-1)

def signed(P):
    for p in P:
        for e in product((-1,1),repeat=5):
            if (-1)**e.count(-1) != parity(p):
                continue
            yield (sum(e[i] for i in range(5) if p[i]==i),
                   sum(e[i]*e[p[i]] for i in range(5) if p[p[i]]==i))

def report(order,pairs):
    traces=Counter(pairs)
    assert sum(traces.values())*2==order
    values=[sum(m*spin_even(a,b)[j] for (a,b),m in traces.items()) for j in range(3)]
    assert all(2*v%order==0 for v in values)
    result=tuple(2*v//order for v in values)
    assert result[0]==0
    if order in (1440,320): assert result[1]<=1
    if order in (1920,3840): assert result[1]==0
    if order==3840: assert result[2]==0
    print("order",order,"h1,h2,h3",result)

report(120,ordinary(projective()))
report(720,ordinary(p for p in permutations(range(6)) if parity(p)==1))
report(1440,ordinary(permutations(range(6))))
D5={tuple((s*i+b)%5 for i in range(5)) for s in (1,-1) for b in range(5)}
report(320,signed(D5))
report(1920,signed(p for p in permutations(range(5)) if parity(p)==1))
report(3840,signed(permutations(range(5))))
print("All optional checks passed.")

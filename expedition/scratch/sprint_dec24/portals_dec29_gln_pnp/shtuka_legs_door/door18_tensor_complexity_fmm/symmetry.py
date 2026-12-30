"""Exact C7 x C3 lower certificates in cyclic Fano order."""
from itertools import product


def require(cond, label):
    if not cond:
        raise ArithmeticError(label)


def orbits():
    plus={(1,3),(2,6),(4,5)}
    minus={(b,a) for a,b in plus}
    for i,j in product(range(7), repeat=2):
        z=(i,j)
        orbit=[z,((j-i)%7,-i%7),(-j%7,(i-j)%7)]
        if z==min(orbit):
            yield orbit,int(z in plus)-int(z in minus)

ORB=list(orbits())
TARGET=sum(t<<(8*j) for j,(_,t) in enumerate(ORB))


def column(a,b):
    # A rotation of the factors can equivalently rotate the query.
    return [sum(sum(a[(k-y)%7]*b[(k-y+x)%7] for x,y in orb)<<(8*j)
                for j,(orb,_) in enumerate(ORB)) for k in range(7)]


def signs(n,lock=False):
    for bits in product((1,-1),repeat=n.bit_count()-lock):
        it=iter((1,)*lock+bits)
        yield tuple(next(it) if n>>k&1 else 0 for k in range(7))


def cube(d):
    return sum(u*v for u,v in zip(column(d,d),d))//3


def shift(a,i):
    return ((a<<i)|(a>>(7-i)))&127


def key(a,b,c):
    return min(tuple(shift(v,i) for v in row) for i in range(7)
               for row in ((a,b,c),(b,c,a),(c,a,b)))


def verify():
    require(len(ORB)==17,"orbit count")
    masks=[n for n in range(1,128) if n==max(shift(n,i) for i in range(7))]
    require(len(masks)==19,"binary necklaces")
    bits={n:next(signs(n)) for n in range(1,128)}
    ones=sum(1<<(8*j) for j in range(17))
    sym={cube(bits[a]) & ones:a for a in masks}
    require(len(sym)==19,"cube collision")
    # These sums have nonnegative digits <= 21. The bit mask retains parity.
    # TARGET has negative digits, so take its parity coordinate by coordinate.
    goal=sum((t&1)<<(8*j) for j,(_,t) in enumerate(ORB))
    totals=set()
    ways=set()
    count=0
    for a in masks:
        for b in bits:
            values=[0]
            for w in column(bits[a],bits[b]):
                values.extend([v^(w&ones) for v in values])
            totals.update(values)
            for c,v in enumerate(values):
                d=sym.get(goal^v)
                if d is not None:
                    require(c>0,"degenerate orbit")
                    ways.add((key(a,b,c),d))
                    count+=1
    require(goal not in totals and goal^ones not in totals,"single orbit survivor")
    require((len(totals),count,len(ways))==(40066,384,72),"binary enumeration")
    lifts=0
    for (aa,bb,cc),dd in sorted(ways):
        target={TARGET-cube(d) for d in signs(dd)}
        for a in signs(aa,True):
            for b in signs(bb,True):
                vals=[0]
                for i,v in enumerate(column(a,b)):
                    if cc>>i&1:
                        vals=[x+v for x in vals]+[x-v for x in vals]
                require(target.isdisjoint(vals),"ternary survivor")
                lifts+=len(vals)*(1<<dd.bit_count())
    print("orbit lower bounds",len(totals),count,len(ways),lifts,"Q=21 ZT=29")

"""Independent support-line replay over Z[X]/Phi_N. No finite fields."""
from collections import Counter
from functools import lru_cache
from itertools import combinations
from math import gcd
from pathlib import Path
import json
import sys

ONE = (1,)


def trim(p):
    while p and not p[-1]:
        p.pop()
    return tuple(p)


@lru_cache(None)
def cyclotomic(n):
    f = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d:
            continue
        p = cyclotomic(d)
        q = [0]*(len(f)-len(p)+1)
        for j in reversed(range(len(q))):
            q[j] = f[len(p)-1+j]
            for k,c in enumerate(p):
                f[j+k] -= q[j]*c
        assert not any(f) and q[-1] == 1
        f = q
    return tuple(f)


@lru_cache(65536)
def add(a,b):
    n = min(len(a),len(b))
    return trim([a[i]+b[i] for i in range(n)]+list(a[n:]+b[n:]))


def neg(a):
    return tuple(-r for r in a)


@lru_cache(65536)
def mul(f,a,b):
    if not a or not b:
        return ()
    if len(a)==1:
        return tuple(a[0]*v for v in b)
    if len(b)==1:
        return tuple(b[0]*v for v in a)
    p = [0]*(len(a)+len(b)-1)
    for i,t in enumerate(a):
        if t:
            for j,u in enumerate(b):
                p[i+j] += t*u
    for j in range(len(p)-len(f),-1,-1):
        t = p[j+len(f)-1]
        if t:
            for i,u in enumerate(f):
                p[i+j] -= t*u
    return trim(p)


@lru_cache(None)
def roots(n):
    f = cyclotomic(n)
    powers = [ONE]
    for _ in range(n):
        powers.append(mul(f,powers[-1],(0,1)))
    assert len(set(powers))==n and powers[-1]==ONE
    return powers[:-1]


def put(row,j,v):
    t = add(row.get(j,()),v)
    if t:
        row[j] = t
    elif j in row:
        del row[j]


class Equations:
    def __init__(self,n):
        self.f = cyclotomic(n)
        self.pivots = {}

    def reduce(self,row):
        while row:
            j = min(row)
            if j not in self.pivots:
                break
            b = self.pivots[j]
            u,v = row[j],b[j]
            row = {k:mul(self.f,v,t) for k,t in row.items() if k!=j}
            for k,t in b.items():
                if k!=j:
                    put(row,k,neg(mul(self.f,u,t)))
            if row:
                d = gcd(*(r for t in row.values() for r in t))
                if d>1:
                    row = {k:tuple(r//d for r in t) for k,t in row.items()}
        return row

    def insert(self,row):
        r = self.reduce(row)
        if r:
            self.pivots[min(r)] = r


def test(record,allow_pair=False):
    m,kind,h,b,c,ns,nt = record[:7]
    dirs = record[7:7+nt]
    order = 10*m
    assert len(record)==7+nt+4*ns
    assert sorted(dirs)==dirs and 0<=dirs[0]<=dirs[-1]<order//2
    all_images = record[7+nt:]
    slots = [all_images[i*ns:(i+1)*ns] for i in range(4)]
    signs = ((1,1,1,-1),(1,1,-1,-1),(1,-1,1,1),(1,-1,1,-1))[kind]
    powers = roots(order)
    eqs = Equations(order)
    # Use one variable for each whole line, then h, real(b)/2, imag(b)/2i,
    # real(c)/2, imag(c)/2i. Keep the entire matrix during elimination.
    def exponent(j):
        return j+order//2 if j%m==0 and j//m%2 else j
    for i in range(5):
        d = i*m
        index = max(j for j,t in enumerate(dirs) if t==d)
        eqs.insert({index:ONE,nt:(-1,)})
    for i,phase in enumerate((0,h,b,c)):
        for a,e in zip(slots[0],slots[i]):
            u,v = exponent(dirs[a]),exponent(dirs[e])
            turns = (phase+signs[i]*u-v)%order
            assert turns in (0,order//2)
            row = {e:ONE}
            put(row,a,(-1,) if not turns else ONE)
            if i>=2:
                pos,inv = powers[v],powers[-v]
                put(row,nt+2*i-3,add(pos,inv))
                put(row,nt+2*i-2,add(pos,neg(inv)))
            eqs.insert(row)
    if not eqs.reduce({nt:ONE}):
        return 'zero apothem'
    for j,k in combinations(range(nt),2):
        if dirs[j]==dirs[k] and not eqs.reduce({j:ONE,k:(-1,)}):
            return 'coincident lines'
    for i,phase in enumerate((b,c)):
        if phase%(2*m)==0 and all(not eqs.reduce({nt+2*i+j:ONE}) for j in (1,2)):
            return 'class A'+('B' if i==0 else 'C')
    s = signs[2]*signs[3]
    d = (c-s*b)%order
    if not allow_pair and d%(2*m)==0:
        cos2 = add(powers[d],powers[-d])
        sin2i = add(powers[d],neg(powers[-d]))
        real = {nt+3:(2,)}
        imag = {nt+4:(2,)}
        put(real,nt+1,neg(cos2))
        put(real,nt+2,sin2i if s==1 else neg(sin2i))
        put(imag,nt+1,sin2i)
        put(imag,nt+2,neg(cos2) if s==1 else cos2)
        if not eqs.reduce(real) and not eqs.reduce(imag):
            return 'class BC'
    return 'survives'


def control(filename):
    """Construct the support incidences of a genuine order-five tiling."""
    sys.path.insert(0,str(filename.resolve().parent))
    from verify import K, ONE as one, O, T, point, sides, rotate, mirror, add as plus, sub
    data = json.loads(filename.read_text())
    p = point(data['center'])
    k = data['rotation_steps']

    def label(a,b):
        for j in range(5):
            u,v = rotate(a,-j)
            w,t = rotate(b,-j)
            if v==t:
                r = 5+4*j
                return r%10, v if r//10%2 else -v
            if u+T*v/K(2*one.a)==w+T*t/K(2*one.a):
                return 4*j%10,-u-T*v/K(2*one.a)
        return None

    def turn(z):
        return plus(p,rotate(sub(z,p),k))

    def copies(z):
        return z,mirror(z),turn(z),mirror(turn(z))

    orders = {}
    for cell in data['convex_cells']:
        for a,b in sides([point(v) for v in cell]):
            lines = tuple(label(x,y) for x,y in zip(copies(a),copies(b)))
            if lines[0] is not None:
                assert all(x is not None for x in lines)
                assert orders.setdefault(lines[0],lines)==lines
    all_lines = sorted({l for t in orders.values() for l in t})
    pent = [rotate((one,O),i) for i in range(5)]
    assert all(label(a,b) in all_lines for a,b in sides(pent))
    lookup = {q:i for i,q in enumerate(all_lines)}
    slots = [lookup[x] for t in zip(*orders.values()) for x in t]
    record = [2,3,0,4*k,20-4*k,len(orders),len(all_lines)]+[d for d,_ in all_lines]+slots
    assert test(record,allow_pair=True)=='survives'
    assert test(record)=='class BC'
    print('control',filename,len(orders),len(all_lines),'accepted with the correct two-pair class')


if __name__=='__main__':
    for name in sys.argv[1:]:
        path = Path(name)
        if path.suffix=='.json':
            control(path)
        else:
            results = Counter(test(list(map(int,row.split()))) for row in path.read_text().splitlines())
            print(path,sum(results.values()),sorted(results.items()))
            if results['survives'] or not results:
                raise SystemExit(1)

#!/usr/bin/env python3
"""CPU exact replay. The accompanying proof supplies the universal quantifiers."""
from fractions import Fraction as Q
from itertools import combinations as choose, product, permutations
from collections import Counter
from math import comb, gcd


class Rejected(Exception):
    pass


checks = 0


def check(ok, tag):
    global checks
    if not ok:
        raise Rejected(tag)
    checks += 1


def vertices(n):
    # After n steps every orbit is periodic. Test f^2 on that image.
    for f in product(range(n), repeat=n):
        a = set(f)
        for _ in range(n - 1):
            a = {f[i] for i in a}
        if all(f[f[i]] == i for i in a):
            yield f


def subsets(n, low=2):
    return (u for k in range(low, n + 1) for u in choose(range(n), k))


def tournament(u, bits):
    return tuple((b, a) if bits >> j & 1 else (a, b)
                 for j, (a, b) in enumerate(choose(u, 2)))


def strong(u, edges):
    return all(any(i in v and j not in v for i, j in edges)
               for k in range(1, len(u)) for v in choose(u, k))


def as_matrix(f):
    return tuple(tuple(int(j == a) for j in range(len(f))) for a in f)


def normalize(s):
    n = len(s)
    check(all(len(row) == n and min(row) >= 0 and sum(row) > 0 for row in s)
          and all(s[i][j] == s[j][i] for i, j in choose(range(n), 2)), 'affinity')
    return tuple(tuple(Q(a, sum(row)) for a in row) for row in s)


def in_t(p, strict=False):
    if any(min(row) < 0 or sum(row) != 1 or len(row) != len(p) for row in p):
        return False
    for u in subsets(len(p)):
        slack = len(u) - 1 - sum(max(p[i][j], p[j][i]) for i, j in choose(u, 2))
        if slack < 0 or (strict and slack == 0):
            return False
    return True


def approx(f, k):
    n = len(f)
    s = [[1] * n for _ in f]
    for i, j in enumerate(f):
        v = i
        h = 0
        while f[f[v]] != v:
            v = f[v]
            h += 1
            check(h < n, 'height')
        s[i][j] = s[j][i] = k ** (n + 1 - h)
    p = normalize(s)
    check(in_t(p, True) and all(k * (1 - p[i][j]) <= n - 1 for i, j in enumerate(f)),
          'positive approximation')


def cycles(n, k):
    for u in choose(range(n), k):
        for tail in permutations(u[1:]):
            v = u[:1] + tail
            yield tuple(zip(v, v[1:] + v[:1]))


def score(p, es):
    return sum(p[i][j] for i, j in es)


STAR = ((0, 3, 1, 0), (0, 0, 2, 2), (0, 0, 0, 4), (3, 1, 0, 0))
X = tuple(tuple(Q(x, 4) for x in row) for row in STAR)
TOUR = ((0, 1), (0, 2), (1, 2), (1, 3), (2, 3), (3, 0))


def audit():
    check(score(X, TOUR) == Q(15, 4) and not in_t(X), 'separation')
    for n in range(4, 8):
        p = [[X[i][j] if max(i, j) < 4 else int(i == j) for j in range(n)]
             for i in range(n)]
        check(all(sum(r) == 1 and min(r) >= 0 for r in p) and not in_t(p), 'padding')
        for k in range(3, n + 1):
            vals = [score(p, e) for e in cycles(n, k)]
            check((max(vals) == k-1 if k <=4 else max(vals) < k-1), 'cycles including padded vertices')
    m = ((1, 0, 5, 1, 2, 0), (2, 4, 0, 1, 2, 0), (3, 2, 1, 1, 2, 0))
    p = [[Q(sum(f[i] == j for f in m), 3) for j in range(6)] for i in range(6)]
    check(in_t(p) and all(in_t(as_matrix(f)) for f in m) and
          [[int(x * 3) for x in r] for r in p] ==
          [[0,1,1,1,0,0],[1,0,1,0,1,0],[1,1,0,0,0,1],
           [0,3,0,0,0,0],[0,0,3,0,0,0],[3,0,0,0,0,0]], 'six')
    # Exhaust all binary symmetric affinities at N=4, including sparse ties.
    count = 0
    for bits in product(range(2), repeat=10):
        a = [[0]*4 for _ in range(4)]
        for (i, j), x in zip(((i, j) for i in range(4) for j in range(i, 4)), bits):
            a[i][j] = a[j][i] = x
        if all(map(any, a)):
            p = normalize(a)
            check(in_t(p), 'binary barrier')
            check(all(score(p, e) < k - 1 for k in (3, 4) for e in cycles(4, k)),
                  'strict directed cycle')
            count += 1
    hub = normalize([[0,1,1,1],[1,0,0,0],[1,0,0,0],[1,0,0,0]])
    check(in_t(hub) and not in_t(hub, True), 'sparse tightness')
    for n in range(3, 8):
        heads = [normalize([[1 + ((i+j+h)**2 + i*j) % 13 for j in range(n)]
                            for i in range(n)]) for h in range(4)]
        mix = [[sum((h+1)*heads[h][i][j] for h in range(4))/10
                for j in range(n)] for i in range(n)]
        check(in_t(mix, True) and not in_t(as_matrix(tuple(range(1,n))+(0,))),
              'positive blend vs shift')
    print('Barrier and padding PASS, binary N4 affinities', count)


def rank(rows):
    basis = {}
    for row in rows:
        a = list(row)
        for k in range(len(a)):
            if a[k]:
                if k not in basis:
                    basis[k] = a
                    break
                b = basis[k]
                d = gcd(a[k], b[k])
                p, q = b[k] // d, a[k] // d
                a = [p*x - q*y for x, y in zip(a, b)]
    return len(basis)


def orbit(f):
    return min(tuple(p[f[p.index(i)]] for i in range(len(f))) for p in permutations(range(len(f))))


def census(n):
    fs = list(vertices(n))
    check(len(fs) == {2:4,3:25,4:218,5:2451}[n], 'functional count')
    for f in fs:
        approx(f, 19)
    check(set(fs) == {f for f in product(range(n), repeat=n) if in_t(as_matrix(f))},
          'integer hull')
    arcs = tuple(permutations(range(n), 2))
    d = len(arcs)
    pts = [tuple(int(f[i]==j) for i,j in arcs)+(1,) for f in fs]
    check(rank(pts) == d+1, 'dimension')
    faces = []
    for i,j in arcs:
        faces.append((tuple(-int(e==(i,j)) for e in arcs),0))
    for i in range(n):
        faces.append((tuple(int(a==i) for a,b in arcs),1))
    tours = []
    for u in subsets(n, 3):
        for mask in range(1 << comb(len(u),2)):
            es = tournament(u, mask)
            if strong(u, es):
                tours.append(es)
                faces.append((tuple(int(e in es) for e in arcs),len(u)-1))
    check(len(set(faces)) == len(faces) == {2:4,3:11,4:48,5:709}[n], 'faces')
    # Integer masks for exact tight incidence. For N5 check dimension once per orbit.
    tight = [0]*len(fs)
    types = {}
    perms = list(permutations(range(n)))
    for h,(a,b) in enumerate(faces):
        ids = [i for i,v in enumerate(pts) if sum(x*y for x,y in zip(a,v)) == b]
        for i in ids:
            tight[i] |= 1 << h
        if a not in types:
            check(rank(pts[i] for i in ids)==d, 'facet rank')
            for p in perms:
                types[tuple(a[arcs.index((p[i],p[j]))] for i,j in arcs)] = len(ids)
        check(types[a] == len(ids), 'incidence size')
    if n==4:
        for c in cycles(4,4):
            vs = [p for f,p in zip(fs,pts) if sum(f[i]==j for i,j in c)==3]
            check(len(vs)==8 and rank(vs)==8, 'C4 face')
        # Two vertices are neighbors iff their common tight face contains only them.
        reps = {orbit(f) for f in fs}
        total = 0
        for f in sorted(reps):
            i = fs.index(f)
            for j in range(len(fs)):
                if j==i:
                    continue
                both = tight[i] & tight[j]
                if sum((v & both)==both for v in tight)==2:
                    check(rank(a for h,(a,b) in enumerate(faces) if both>>h & 1)==11,
                          'neighbor rank')
                    total += 1
        check((len(reps),total)==(16,296), 'orbit degree sum')
        print('N4 independent common-face count PASS', total)
    print('N', n, 'vertices', len(fs), 'facets', len(faces), 'dimension', d)
    return arcs, faces, tours, pts


def extreme(obj, faces):
    """Primal simplex in nonbasic slacks, Bland order. No vertex list used."""
    d = len(obj)
    x = [0]*d
    directions = {j:[int(i==j) for i in range(d)] for j in range(d)}
    sparse = [[(i,c) for i,c in enumerate(a) if c] for a,_ in faces]
    visited = set()
    while True:
        key = tuple(sorted(directions))
        check(key not in visited, 'repeated basis')
        visited.add(key)
        entering = next((i for i in key if sum(a*b for a,b in zip(obj,directions[i]))>0), None)
        if entering is None:
            check(rank(faces[i][0] for i in key)==d, 'LP active rank')
            check(all(sum(a*y for a,y in zip(row,x)) == b for row,b in
                      (faces[i] for i in key)), 'LP tight basis')
            check(all(sum(a*y for a,y in zip(row,x)) <= b for row,b in faces), 'LP feasibility')
            return tuple(x), len(visited)-1
        v = directions.pop(entering)
        steps = []
        for i,s in enumerate(sparse):
            slope = sum(a*v[j] for j,a in s)
            if slope > 0:
                steps.append((Q(faces[i][1]-sum(a*x[j] for j,a in s),slope),i,slope))
        t,h,pivot = min(steps)
        check(t>=0 and h not in directions, 'simplex pivot')
        if t:
            x = [a+t*b for a,b in zip(x,v)]
            x = [int(a) if a.denominator==1 else a for a in x]
        u = v if pivot==1 else [Q(a,pivot) for a in v]
        for i,w in directions.items():
            dot = sum(a*w[j] for j,a in sparse[h])
            if dot:
                directions[i] = [a-dot*b for a,b in zip(w,u)]
        directions[h] = [-a for a in u]


def hunt(data):
    arcs, faces, tours, pts = data
    # Two independent cyclic edge orbits, including reverse directions.
    for weights,valid in [((2,2,1,0),True),((3,1,1,0),True),
                          ((2,2,1,1),False),((3,2,0,0),False)]:
        p = [[Q(weights[(j-i)%5-1],5) if i!=j else 1-Q(sum(weights),5)
              for j in range(5)] for i in range(5)]
        check(in_t(p)==valid, 'cyclic test')
        if valid:
            check(sum(max(p[i][j],p[j][i]) for i,j in choose(range(5),2))==4,
                  'regular tournament tight')
    # Fixed-face candidates with every row supported on two tied neighbors.
    odd = [[Q(int((i-j)%5 in (1,4)),2) for j in range(5)] for i in range(5)]
    check(in_t(odd), 'odd matching obstruction')
    reps = {}
    for es in tours:
        if len(es)==10:
            key = min(tuple(sorted((p[i],p[j]) for i,j in es))
                      for p in permutations(range(5)))
            reps[key] = es
    check(len(reps)==6, 'strong 5-types')
    objs = set()
    for es in sorted(reps):
        for i,j in arcs:
            # Force the tournament face first, then favor two opposing arcs.
            objs.add(tuple(32*int(e in es)+3*int(e==(i,j))+2*int(e==(j,i))
                           +int((e[1]-e[0])%5==2) for e in arcs))
    for a,b in product(range(-1,3),repeat=2):
        objs.add(tuple(a*int((i-j)%5 in (1,4))+b*int((i-j)%5 in (2,3))
                       for i,j in arcs))
    found = set()
    pivots = 0
    for c in sorted(objs):
        v,k = extreme(c,faces)
        found.add(v)
        pivots += k
        check(v+(1,) in pts and sum(a*b for a,b in zip(c,v)) ==
              max(sum(a*b for a,b in zip(c,x)) for x in pts), 'fractional vertex or LP gap')
    print('T5 exact objectives',len(objs),'pivots',pivots,'distinct optima',len(found))


# Sparse Z-polynomials, monomials represented by sorted strings of variables.
class Poly(dict):
    def __init__(self, value):
        if isinstance(value, int):
            value = {'':value}
        if isinstance(value, str):
            value = {value:1}
        super().__init__((m,c) for m,c in value.items() if c)

    def __add__(self,b):
        t = Counter(self)
        t.update(Poly(b))
        return Poly(t)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m:-c for m,c in self.items()})

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return b + (-self)

    def __mul__(self,b):
        t = Counter()
        for m,c in self.items():
            for n,d in Poly(b).items():
                t[''.join(sorted(m+n))] += c*d
        return Poly(t)

    __rmul__ = __mul__

    def __pow__(self,n):
        return prod([self]*n,Poly(1))

    def diff(self,v):
        return Poly({m.replace(v,'',1):m.count(v)*c for m,c in self.items() if v in m})

    def val(self, **kw):
        return sum(c*prod(kw[v] for v in m) for m,c in self.items())


def prod(seq,init=1):
    for x in seq:
        init = init*x
    return init


def identity(a,b):
    check(Poly(a)==Poly(b),'polynomial identity')


def algebra():
    a,w,s = map(Poly,'aws')
    d = 1-a
    b = a*(a-w)**2-(d-w)*d**2
    identity(4*a*b,(2*a*(a-w)-d**2)**2+d**2*(7*a*a-2*a-1))
    # Direct homogeneous expansion in undirected weights. Valid at zero too.
    e = list(map(Poly,'xyz'))
    h = prod((a-w)*x+a*e[i-1] for i,x in enumerate(e))
    h -= prod(d*x+(d-w)*e[i-1] for i,x in enumerate(e))
    c = a*a*(a-w)-(d-w)**2*d
    E = prod(e)
    U = sum(e[i-1]**2*e[(i+1)%3] for i in range(3))
    V = sum(e[i]**2*e[(i+1)%3] for i in range(3))
    identity(h,((2*a-w)**3-(2*d-w)**3)*E+b*(U-3*E)+c*(V-3*E))
    x,y,z = e
    identity(4*((x+y+z)**3-27*x*y*z),
             (x+y-2*z)**2*(4*x+4*y+z)+27*z*(x-y)**2)
    # Cubic quotient and discriminant on the old corner line.
    A,B,C = 2*a*d*d,(a-1)*(4*a*a-3*a+1),(2*a-1)*(a*a-a+1)
    identity(a*(1+s)*(a-d*s)**2-(d-a*s)*(d+d*s)**2,(s+1)*(A*s*s+B*s+C))
    identity(B*B-4*A*C,-d*d*(7*a*a-2*a-1))
    for k in range(3,6):
        coeff = [a**j*(a-w)**(k-j)-(d-w)**j*d**(k-j) for j in range(k+1)]
        identity(sum(comb(k,j)*v for j,v in enumerate(coeff)),(2*a-w)**k-(2*d-w)**k)
        for j in range(k):
            identity((a-w)*(coeff[j+1]-coeff[j]),
                     w*(a**j*(a-w)**(k-j)+(a-w)*(d-w)**j*d**(k-j-1)))
        # Normalize B by delta^k; S=2+g, t=(a-w)/delta.
        n = k-1
        N,D = s-s**n,1+s**n
        der = 1-n*s**(n-1)-(n-1)*s**n
        identity(N.diff('s')*D-N*D.diff('s'),der)
        identity(n*N-(n-1)*s*D,s*der)
        identity((1+x)*s**n-(s-x),x*D-N)
    N,D = s*s-2*s**3-s**5,1+s**3
    identity(N.diff('s')*D-N*D.diff('s'),2*s*(1-3*s-3*s**3-s**6))
    identity(s*s*D-2*(1+s*s)*s**3,N)
    identity(3*(4*(2*a-1))**4+4*(4*(2*a-1))**3*(3*d)-(3*d)**4,
             3*(2021*a**4-2964*a**3+1374*a**2-148*a-27))
    identity((s+1)**4-4*(s+1)-3,s**4+4*s**3+6*s*s-6)
    # Stationary point derivative obtained by implicit differentiation after clearing products.
    for k in range(3,6):
        us = list(map(Poly,'ijklm'[:k]))
        vs = [1-u for u in us]
        # E_1-E_(n-1) sign from the mean at product equality, n=3,4.
        if k<=4:
            m = [sum(prod(us[i] if i in sub else vs[i] for i in range(k))
                     for sub in choose(range(k),j)) for j in range(k+1)]
            identity(2*sum(us)-k,k*(m[k]-m[0])+(k-2)*(m[k-1]-m[1]))
        F = prod(a-u for u in us)-prod(us)
        for i,u in enumerate(us):
            identity(-u*(a-u)*F.diff('ijklm'[i]),u*F+a*prod(us))
        identity(sum(u*F.diff('ijklm'[i]) for i,u in enumerate(us))+a*F.diff('a'),k*F)
    print('Formal coefficient, discriminant, derivative and elimination identities PASS')


def realize(u):
    # Backward probabilities on the cycle. Construct symmetric affinities.
    k = len(u)
    check(all(0<x<1 for x in u) and prod(u)==prod(1-x for x in u), 'odds')
    s = [[0]*k for _ in u]
    e = Q(1)
    for i,x in enumerate(u):
        e *= (1-x)/x
        s[i][(i+1)%k] = s[(i+1)%k][i] = e
    p = normalize(s)
    check(e==1 and all(p[i][i-1]==x for i,x in enumerate(u)), 'realization')
    return p


def near(k,r,s,K):
    n = k-r
    t = s**r
    b = (1+t)*s**n/(1+s**n)
    eps = Q(1,K+1)
    M = 1-Q(1,1+K**(k-1))
    c = (1-b)/(M-eps)
    heads = [(c,realize([M if j==i else eps for j in range(k)])) for i in range(r)]
    heads.append((1+t,realize([b/(1+t)]*r+[1/(1+t)]*n)))
    total = 1+t+r*c
    alpha = 1-(1+r*c*eps)/total
    check(all(sum(w*p[i][j] for w,p in heads) ==
              total*(alpha*int(j==(i+1)%k)+(1-alpha)*int(j==(i-1)%k))
              for i in range(k) for j in range(k)), 'full balanced mixture')
    return alpha


def roots():
    # Q[sqrt(2)] reduction by the relation z^2=2.
    z = Poly('z')
    def zero(t):
        check(all(sum(c*2**(len(m)//2) for m,c in t.items() if len(m)%2==r)==0
                  for r in (0,1)), 'quadratic reduction')
    A,W,X4,Y4 = 1+2*z,11-6*z,2+z,4-2*z
    zero(7*A*A-14*A-49)
    zero((7-W)*X4-4*A)
    zero(4*W+(7-W)*Y4-4*A)
    zero(X4*Y4**2-(4-X4)*(4-Y4)**2)
    zero(2*A*(A-W)-(7-A)**2)
    zero((7-A)*(2*2+z-1)-14)
    x,y = Q(144,169),Q(5,17)
    w = (x-y)/(1+x-y)
    a = (1-w)*x
    check(w+(1-w)*y==a==Q(204,373) and 7*a*a-2*a-1==-Q(1,373**2),'Pell limit')
    hi = Q(205,374)
    check(7*hi*hi-2*hi-1==Q(959,374**2),'upper probe')
    check(near(3,1,Q(408,985),10**8)>a,'genuine pair above Pell')
    # Counterexample to a single fixed global plane: forward x=y=10/11, z=1/101.
    p = realize([Q(1,11),Q(1,11),Q(100,101)])
    check((4*Q(7,5)-4)*p[0][1]+p[1][2]+p[2][0]>2,'fixed plane')
    for k in (3,4,5):
        for m in range(2,k):
            r,n = m-1,k-m+1
            if r>=n:
                lo = hi = Q(0)
                s = Q(1,10**5)
            else:
                def deriv(v):
                    if r==1:
                        return 1-n*v**(n-1)-(n-1)*v**n
                    return 1-3*v-3*v**3-v**6
                lo,hi = Q(0),Q(1)
                for _ in range(65):
                    mid = (lo+hi)/2
                    if deriv(mid)>0:
                        lo = mid
                    else:
                        hi = mid
                check(deriv(lo)>0>=deriv(hi), 'isolating interval')
                s = hi
            lower = 1-Q(1,m+lo**r-r*(1+hi**r)*hi**n/(1+lo**n))
            upper = 1-Q(1,m+hi**r-r*(1+lo**r)*lo**n/(1+hi**n))
            target = near(k,r,s,10**14)
            check(upper-Q(1,10**8)<target<lower<=upper,'certified bracket')
            if (k,m)==(4,2):
                check(hi==Q(1,2) and lower<=Q(4,7)<=upper,'four-cycle root')
            print('k,m',k,m,'sup times 10^10 between',lower*10**10//1,-((-upper)*10**10//1))
        K = 1000
        p = realize([1-Q(1,1+K**(k-1))]+[Q(1,K+1)]*(k-1))
        a = sum(p[i][(i+1)%k] for i in range(k))/k
        check(1-Q(1,k)-Q(1,K)<a<1-Q(1,k),'rotations')
        if k==3:
            check(a==Q(666667667,1001001001),'old rotations')
    print('Quadratic field, isolation and genuine rational balanced mixtures PASS')


# A decorated item is (endpoints, occupied vertices, mass), indexed by a label.
# Singletons are loop tokens. Repeated endpoints across labels are intentional.
def inner(D,U):
    return {h:(E&U,A&U,w) for h,(E,A,w) in D.items() if A&U}


def glue_parts(left,right,shared):
    def group(parts):
        groups = {}
        for f,w in parts:
            key = f&shared
            groups.setdefault(key,[]).append((f,w))
        return groups
    l,r = group(left),group(right)
    check(l.keys()==r.keys(),'matching ports')
    for key,rows in l.items():
        check(len(key)==1,'single shared label')
        total = sum(w for f,w in rows)
        check(total==sum(w for f,w in r[key]),'port mass')
        for f,w in rows:
            for g,v in r[key]:
                yield f|g,w*v/total


def span(V,D):
    check(all(sum(w for E,A,w in D.values() if i in A)==1 for i in V),'occupied')
    check(all(A and A<=E<=V and 1<=len(E)<=2 and w>0 for E,A,w in D.values()),'labels')
    cuts = [(frozenset(u),k-1) for k in range(2,len(V)+1) for u in choose(sorted(V),k)]
    slacks = [(U,b,b-sum(w for E,A,w in D.values() if len(E)==2 and E<=U))
              for U,b in cuts]
    check(all(t>=0 and (U!=V or t==0) for U,b,t in slacks),'tight spanning instance')
    for U,_,t in slacks:
        if U==V or t:
            continue
        z = min(U)
        project = lambda E: (E-U)|({z} if E&U else set())
        outside = {h:(project(E),project(A),w) for h,(E,A,w) in D.items()
                   if not E<=U or E==A}
        inside = inner(D,U)
        common = inside.keys() & outside.keys()
        return list(glue_parts(span(U,inside),span(project(V),outside),common))
    # Only the full set is tight. Choose one root and arbitrary remaining singles.
    check(sum(w for E,A,w in D.values() if E==A)==1,'one root')
    h = min(i for i,(E,A,w) in D.items() if E==A)
    atom = frozenset([h]+[min(i for i,(E,A,w) in D.items() if E!=A and v in A)
                           for v in sorted(V-D[h][1])])
    if atom==D.keys():
        return [(atom,Q(1))]
    # Move both ways along atom-D until a support loss or a new tight set.
    low,high = None,None
    constraints = [(w,int(i in atom)-w) for i,(E,A,w) in D.items()]
    for U,b,t in slacks:
        constraints.append((t,b-sum(len(D[i][0])==2 and D[i][0]<=U for i in atom)-t))
    for t,slope in constraints:
        if slope>0:
            low = max(low or Q(-t,slope),Q(-t,slope))
        if slope<0:
            high = min(high or Q(-t,slope),Q(-t,slope))
    check(low<0<high,'line split')
    ans = []
    for u,c in [(low,high/(high-low)),(high,-low/(high-low))]:
        DD = {i:(E,A,w+u*(int(i in atom)-w)) for i,(E,A,w) in D.items()
              if w+u*(int(i in atom)-w)}
        ans.extend((f,c*w) for f,w in span(V,DD))
    return ans


def decompose(p):
    n = len(p)
    check(in_t(p),'decomposition input')
    p = [list(map(Q,row)) for row in p]
    blocks = [frozenset(u) for u in subsets(n,1)
              if sum(max(p[i][j],p[j][i]) for i,j in choose(u,2))==len(u)-1]
    blocks = [u for u in blocks if not any(u<v for v in blocks)]
    choices = []
    for u in blocks:
        q = {}
        for i in sorted(u):
            for j in range(n):
                if j not in u or i==j:
                    if p[i][j]:
                        q[i,j,0] = ({i},{i},p[i][j])
                else:
                    v = min(p[i][j],p[j][i])
                    if i<j and v:
                        q[i,j,1] = ({i,j},{i,j},v)
                    if p[i][j]>v:
                        q[i,j,0] = ({i,j},{i},p[i][j]-v)
        choices.append(span(u,q))
    atoms = [(frozenset().union(*(f for f,w in a)),prod(w for f,w in a))
             for a in product(*choices)]
    def func(a):
        f = {}
        for i,j,b in a:
            f[i] = j
            if b:
                f[j] = i
        return tuple(f[i] for i in range(n))
    terms = [(func(a),w) for a,w in atoms]
    for i,j in product(range(n),repeat=2):
        check(sum(w for f,w in terms if f[i]==j)==p[i][j],'local marginal')
    # Independent block products can create cycles. Strip along a face direction.
    if len(blocks)>1 and any(x not in (0,1) for row in p for x in row):
        f = terms[0][0]
        limits = [p[i][j] for i,j in enumerate(f)]
        for u in subsets(n):
            for mask in range(1<<comb(len(u),2)):
                es = tournament(u,mask)
                slack = len(u)-1-score(p,es)
                d = len(u)-1-sum(f[i]==j for i,j in es)
                if d:
                    check(slack>0,'tight orientation preserved')
                    limits.append(Q(slack,d))
        b = min(x for x in limits if x>0)
        check(b<1,'nonconstant split')
        if min(limits)>0:
            terms = [(f,b)]
            splits = [(b,1-b)]
        else:
            a = max(x for x in limits if x<0)
            terms = []
            splits = [(a,(1-a)*b/(b-a)),(b,(1-b)*(-a)/(b-a))]
        for t,c in splits:
            pp = [[(p[i][j]-t*int(f[i]==j))/(1-t) for j in range(n)] for i in range(n)]
            terms.extend((g,w*c) for g,w in decompose(pp))
    check(all(w>0 and in_t(as_matrix(f)) for f,w in terms),'deterministic leaves')
    check(all(sum(w for f,w in terms if f[i]==j)==p[i][j]
              for i,j in product(range(n),repeat=2)),'recombined marginals')
    return terms

def constructive():
    cases = [
        [[Q(x,2) for x in r] for r in [[0,1,1,0],[0,0,1,1],[1,0,0,1],[0,0,0,2]]],
        [[Q(int((i-j)%5 in (1,4)),2) for j in range(5)] for i in range(5)],
        [[Q((0,2,2,1,0)[(j-i)%5],5) for j in range(5)] for i in range(5)],
        [[Q((0,3,1,1,0)[(j-i)%5],5) for j in range(5)] for i in range(5)],
        [[Q(x,3) for x in r] for r in
         [[0,1,1,1,0,0],[1,0,1,0,1,0],[1,1,0,0,0,1],
          [0,3,0,0,0,0],[0,0,3,0,0,0],[3,0,0,0,0,0]]],
        [[Q(x,2) for x in r] for r in [[0,1,1],[1,0,1],[1,1,0]]],
        [[Q(x,2) for x in r] for r in [[0,2,0,0],[1,0,1,0],[0,1,0,1],[0,0,2,0]]]]
    print('Contraction and recombination PASS, term counts',
          [len(decompose(p)) for p in cases])


def faults():
    tests = [
        ('affinity',lambda:normalize([[0,0],[0,1]])),
        ('affinity',lambda:normalize([[1,0],[1,1]])),
        ('odds',lambda:realize([Q(1),Q(0),Q(0)])),
        ('odds',lambda:realize([Q(1,3)]*4)),
        ('polynomial identity',lambda:identity(Poly('x')**2,Poly('x')**2+1)),
        ('star',lambda:check(in_t(X),'star')),
        ('triangle',lambda:check((1,2,0) in set(vertices(3)),'triangle')),
        ('gap',lambda:check(7*55**2-2*55*100-100**2<=0,'gap')),
        ('rank',lambda:check(rank([[1,2],[2,4]])==2,'rank'))]
    for label,trial in tests:
        try:
            trial()
        except Rejected as err:
            check(str(err)==label,'wrong rejection')
        else:
            raise Rejected('missed '+label)
    print('PLANTED_FAULTS_CAUGHT',len(tests),'of',len(tests))


if __name__ == '__main__':
    algebra()
    roots()
    audit()
    constructive()
    for size in range(2,6):
        data = census(size)
    hunt(data)
    faults()
    print('STRIKE12_ROUND2_PASS CHECKS', checks)

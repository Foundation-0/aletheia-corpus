#!/usr/bin/env python3
"""Strike 17 independent CPU audit. Run with Python 3.10+ and no dependencies.
Only the problem data, published witness entries and expected counts are inputs.
All numeric checks use integers or fractions, including signs in Q(sqrt(3)).
Fault injections run by default. No companion files or Round 1 imports.
"""
from fractions import Fraction as Q
from itertools import product, combinations
from math import lcm


class Rejected(Exception):
    pass


def need(condition, label):
    if not condition:
        raise Rejected(label)


faults = []


def mutate(label, check, good, bad):
    check(good)
    try:
        check(bad)
    except Rejected as err:
        need(str(err) == label, ('wrong rejection', label, str(err)))
        faults.append(label)
        return
    raise RuntimeError(('undetected mutation', label))


def matrix(rows):
    return tuple(tuple(map(Q, row)) for row in rows)


def grid(m, n, f):
    return matrix([f(i, j) for j in range(n)] for i in range(m))


def eye(n):
    return grid(n, n, lambda i, j: i == j)


def tr(a):
    return tuple(zip(*a, strict=True))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def ip(a, b):
    return sum(dot(x, y) for x, y in zip(a, b, strict=True))


def mul(a, *rest):
    for b in rest:
        cols = tr(b)
        a = tuple(tuple(dot(row, c) for c in cols) for row in a)
    return a


def combine(a, b, coeff=-1):
    return tuple(tuple(x+coeff*y for x, y in zip(r, s, strict=True))
                 for r, s in zip(a, b, strict=True))


def scale(a, k):
    return tuple(tuple(k*x for x in row) for row in a)


def gram(a):
    return mul(tr(a), a)


def det2(a):
    (x, y), (z, w) = a
    return x*w-y*z


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def positive(a, strict=True):
    need(a == tr(a), 'symmetric input')
    if len(a) == 2:
        if strict:
            return trace(a) > 0 and det2(a) > 0
        return trace(a) >= 0 and det2(a) >= 0
    while a:
        d = a[0][0]
        if d < 0 or (not d and (strict or any(a[0]))):
            return False
        a = tuple(tuple(x-(row[0]*y/d if d else 0)
                        for x, y in zip(row[1:], a[0][1:], strict=True))
                  for row in a[1:])
    return True


def norm2_exact(w, s, label='norm'):
    slack = combine(scale(eye(len(w[0])), s), gram(w))
    need(positive(slack, False) and not positive(slack), label)


def solve(a, b):
    """Stream equations, storing only independent normalized rows. Free vars zero."""
    n = len(a[0])
    piv = {}
    for left, right in zip(a, b, strict=True):
        eq = tuple(map(Q, left+right))
        for j, row in piv.items():
            if eq[j]:
                eq = tuple(x-eq[j]*y for x, y in zip(eq, row, strict=True))
        j = next((i for i in range(n) if eq[i]), None)
        if j is None:
            need(not any(eq[n:]), 'consistent linear system')
        else:
            piv[j] = tuple(x/eq[j] for x in eq)
    ans = [(Q(0),)*len(b[0]) for _ in range(n)]
    for j, row in reversed(piv.items()):
        ans[j] = tuple(t-dot(row[:n], c) for t, c in zip(row[n:], tr(ans)))
    need(mul(a, tuple(ans)) == b, 'linear residual')
    return tuple(ans), len(piv)


def inv(a):
    b, rank = solve(a, eye(len(a)))
    need(rank == len(a), 'invertible')
    return b


def subsets(n):
    for k in range(1, n):
        yield from combinations(range(n), k)


def indices(bits):
    while bits:
        bit = bits & -bits
        bits -= bit
        yield bit.bit_length()-1


def components(rows, n):
    # Bipartite transitive closure, keeping isolated vertices.
    out = []
    remaining = (1 << (len(rows)+n))-1
    edges = [(1 << i) | (r << len(rows)) for i, r in enumerate(rows)]
    while remaining:
        part = remaining & -remaining
        before = 0
        while before != part:
            before = part
            for e in edges:
                if part & e:
                    part |= e
        remaining ^= part
        out.append(part)
    return out


def transport(rows, a, b):
    """Integral augmenting paths in a bipartite network with unbounded edge capacities."""
    m, n = len(a), len(b)
    spare = list(b)
    f = [[0]*n for _ in rows]
    for source, demand in enumerate(a):
        while demand:
            parents = {source: None}
            queue = [source]
            for v in queue:
                if v >= m and spare[v-m]:
                    break
                adj = (m+j for j in indices(rows[v])) if v < m else (
                    i for i in range(m) if f[i][v-m])
                for w in adj:
                    if w not in parents:
                        parents[w] = v
                        queue.append(w)
            else:
                return None
            end = v-m
            amount = min(demand, spare[end])
            updates = []
            while v != source:
                w = parents[v]
                if w < m:
                    updates.append((w, v-m, 1))
                else:
                    amount = min(amount, f[v][w-m])
                    updates.append((v, w-m, -1))
                v = w
            demand -= amount
            spare[end] -= amount
            for i, j, sign in updates:
                f[i][j] += sign*amount
    return f


def face(rows, a, b, f):
    need(f is not None and tuple(map(sum, f)) == a and tuple(map(sum, zip(*f))) == b,
         'transport margins')
    hot = []
    for r, line in zip(rows, f, strict=True):
        bits = sum(1 << j for j, x in enumerate(line) if x)
        need(min(line) >= 0 and not bits & ~r, 'transport support')
        hot.append(bits)
    # Equalities from positive flow edges. Each class becomes a unit vector.
    m, n = len(a), len(b)
    classes = components(hot, n)
    need(all(c & ((1 << m)-1) and c >> m for c in classes), 'unit factors')
    # Every observed edge now forces equality between two unit vectors.
    links = [0]*len(classes)
    owner = {v: k for k, c in enumerate(classes) for v in indices(c)}
    for i, row in enumerate(rows):
        for j in indices(row):
            links[owner[i]] |= 1 << owner[m+j]
    return len(components(links, len(classes)))


def masses(a):
    return [sum(a[i] for i in indices(s)) for s in range(1 << len(a))]


def descent(a, b):
    x, y = a*(1-b), b*(1-a)
    t = (x-y)/(2*x)
    need(0 < t < 1 and y < (1-t)**2*x and 4*y < (2-t)**2*x, 'rational step')


def census():
    profiles = {
        3: [((1,)*3, (1,)*3, (34,162,9,51)), ((1,4,4), (1,4,4), (54,90,61,23)),
            ((3,)*3, (1,4,4), (91,0,114,0))],
        4: [((1,)*4, (1,)*4, (6785,27068,2464,3970)),
            ((1,2,3,4), (1,2,3,4), (8795,8500,19022,608)),
            ((5,)*4, (2,4,6,8), (14325,1620,20372,54))]}
    for n, cases in profiles.items():
        full = (1 << n)-1
        tables = [(masses(a), masses(b)) for a, b, _ in cases]
        counts = [[0]*4 for _ in cases]
        total = covered = conn = 0
        strict_shapes = [0]*4
        for rows in product(range(full+1), repeat=n):
            total += 1
            if 0 in rows:
                continue
            neigh = [0]
            for r in rows:
                neigh.extend([r | t for t in neigh])
            if neigh[-1] != full:
                continue
            covered += 1
            nc = len(components(rows, n))
            conn += nc == 1
            for k, (am, bm) in enumerate(tables):
                a, b, _ = cases[k]
                tight = set()
                for s, t in enumerate(neigh):
                    if am[s] > bm[t]:
                        if nc == 1:
                            counts[k][2] += 1
                            descent(Q(am[s], am[-1]), Q(bm[t], bm[-1]))
                        break
                    if am[s] == bm[t]:
                        tight.add(s)
                else:
                    for x, y in combinations(tight, 2):
                        need(x & y in tight and x | y in tight and
                             neigh[x & y] == neigh[x] & neigh[y], 'lattice')
                    group = 3 if nc > 1 else int(len(tight) > 2)
                    counts[k][group] += 1
                    if group != 0:
                        need(face(rows, a, b, transport(rows, a, b)) == nc, 'face dimension test')
                    elif n == 3 and k == 0:
                        holes = [full ^ r for r in rows]
                        need(all(r.bit_count() <= 1 for r in holes) and
                             len(set(holes)-{0}) == sum(map(bool, holes)), 'missing matching')
                        strict_shapes[sum(map(bool, holes))] += 1
        need(total == 2**(n*n) and (covered, conn) == {3:(265,205),4:(41503,36317)}[n], 'mask totals')
        need([tuple(row) for row in counts] == [exp for _, _, exp in cases], 'census counts')
        if n == 3:
            need(strict_shapes == [1,9,18,6], 'uniform strict orbits')
        print('HO1-2', n, total, covered, conn, counts)


def bridge_trials():
    # Rational unit vectors generated by splitting coordinates with Pythagorean pairs.
    def split(size, offset):
        a = [Q(1)]
        for j in range(size-1):
            c, s, h = ((3,4,5),(5,12,13),(8,15,17))[(j+offset) % 3]
            t = a.pop(0)
            a.extend([t*c/h, t*s/h])
        return a
    runs = 0
    for m, n in ((5,5),(6,6),(5,6),(6,5),(3,3)):
        for x, y in product(range(1,m), range(1,n)):
            u = [Q(3,5)*t for t in split(x,0)]+[Q(4,5)*t for t in split(m-x,1)]
            v = [Q(3,5)*t for t in split(y,2)]+[Q(4,5)*t for t in split(n-y,0)]
            need(dot(u,u) == dot(v,v) == 1, 'unit profiles')
            den = lcm(*((t*t).denominator for t in u+v))
            a, b = [tuple(int(t*t*den) for t in w) for w in (u,v)]
            for i, j in product(range(x,m), range(y)):
                rows = [(1 << y)-1]*x + [(1 << n)-(1 << y)]*(m-x)
                rows[i] |= 1 << j
                flow = transport(rows,a,b)
                need(flow[i][j] == 0 and face(rows,a,b,flow) == 1, 'one bridge')
                rows[i] ^= 1 << j
                need(face(rows,a,b,flow) == 2, 'bridge deleted')
                runs += 1
    print('HO1 unbalanced rational bridge/deletion pairs', runs)


def quadratic():
    # Cauchy-Binet on actual matrices including the negative half-line.
    for u, v in [((Q(3,5),Q(4,5)), (Q(4,5),Q(3,5))),
                 ((Q(1,3),Q(2,3),Q(2,3)),)*2]:
        for s, t, step in product(subsets(len(u)), subsets(len(v)), map(Q, ['-1','1/2','2'])):
            a, b = sum(u[i]**2 for i in s), sum(v[j]**2 for j in t)
            z = grid(len(u),len(v),lambda i,j: u[i]*v[j]*(1-step*(i in s and j not in t)))
            minors = sum((z[i][j]*z[h][l]-z[h][j]*z[i][l])**2
                         for i,h in combinations(range(len(u)),2)
                         for j,l in combinations(range(len(v)),2))
            need(ip(z,z) == 1+step*(step-2)*a*(1-b) and
                 minors == step**2*a*(1-a)*b*(1-b), 'two singular values')
    descent(Q(2,3),Q(1,3))
    need(1-Q(4,9)*Q(3,4)+Q(2,9) == Q(8,9), 'Hellinger example')
    mutate('negative t', lambda x: need(x == 1+5*Q(1,4), 'negative t'), Q(9,4), Q(5,4))


def crossing():
    def test(e):
        y = matrix([[Q(1,2),Q(1,2),0,0]]*2+[[e,-e,Q(1,2),Q(1,2)],[-e,e,Q(1,2),Q(1,2)]])
        need(all(sum(r) == 1 for r in y+tr(y)), 'crossing equations')
        norm2_exact(y,1,'crossing norm')
        norm2_exact(combine(y,grid(4,4,lambda i,j:Q(1,4))),1)
    mutate('crossing norm', test, Q(1,2), Q(51,100))
    # Weighted 3 by 3, S={0}, T={0,1}. Two orthogonal block isometries + rotation.
    u, v = matrix([[15,12,16]]), matrix([[9,12,20]])
    y = scale(matrix([[15,20,0],[16,-12,15],[-12,9,20]]),Q(1,25))
    need(mul(y,tr(v)) == tr(u) and mul(u,y) == v and gram(y) == eye(3), 'weighted crossing')
    norm2_exact(combine(y,scale(mul(tr(u),v),Q(1,625))),1)
    print('HO2 crossing witnesses 4x4 uniform and 3x3 rational')


def odds2(mask, a, b):
    best = Q(0)
    for s in subsets(len(a)):
        x = sum(a[i] for i in s)
        y = sum(z for j,z in enumerate(b) if any(mask[i][j] for i in s))
        best = max(best, x*(1-y)/((1-x)*y))
    return best


def diag(a):
    return grid(len(a),len(a),lambda i,j: a[i] if i == j else 0)


def star(d,p,q,t):
    n = d+1
    a = (p,)+((1-p)/d,)*d
    b = (q,)+((1-q)/d,)*d
    z = grid(n,n,lambda i,j: t if i == j == 0 else
             (p-t)/d if i == 0 else (q-t)/d if j == 0 else
             (1-p-q+t)/d if i == j else 0)
    need(tuple(map(sum,z)) == a and tuple(map(sum,tr(z))) == b, 'star margins')
    # Congruence by diag(sqrt(b)) avoids every radical in W*W.
    res = combine(z,grid(n,n,lambda i,j:a[i]*b[j]))
    g = mul(tr(res),diag(tuple(1/x for x in a)),res)
    leaf = grid(n,n,lambda i,j: b[-1]*(int(i == j)-Q(1,d)) if i*j else 0)
    hub = combine(combine(diag(b),mul(tr((b,)),(b,))),leaf)
    l2 = (1-p-q+t)**2/((1-p)*(1-q))
    h2 = (t-p*q)**2/(p*q*(1-p)*(1-q))
    need(g == combine(scale(leaf,l2),scale(hub,h2),1), 'two modes')
    slack = combine(scale(diag(b),max(l2,h2)),g)
    need(positive(slack,False) and not positive(slack), 'attained star norm')
    # On the full affine space, test the two dual linear forms on all d-1
    # nonsymmetric variations. A variation alters two leaf masses oppositely.
    for k in range(1,d):
        delta = grid(n,n,lambda i,j: (int(i==k)-int(i==0))*(int(j==k)-int(j==0))
                     -(int(i==d)-int(i==0))*(int(j==d)-int(j==0)))
        alt = combine(z,delta)
        vals = [alt[i][i]+alt[j][j]-alt[i][j]-alt[j][i]
                for i,j in combinations(range(1,n),2)]
        f = (1-p,)+(-p,)*d
        h = (1-q,)+(-q,)*d
        need(sum(vals)/(d-1) == 1-p-q+t and
             mul((f,),alt,tr((h,)))[0][0] == t-p*q, 'affine lower forms')
    mask = grid(n,n,lambda i,j: i*j == 0 or i == j)
    return z,max(l2,h2),odds2(mask,a,b)


def radical_sign(pair):
    x,y = pair
    if x*y >= 0:
        return (x+y > 0)-(x+y < 0)
    return ((x > 0)-(x < 0))*((x*x > 3*y*y)-(x*x < 3*y*y))


def stars():
    for p in map(Q, ('1/101','1/9','1/5','1/4','1/3','1/2','9/10')):
        t = p*(3*p-1)/(1+p)
        z,s,r = star(2,p,p,t)
        zp,sp,_ = star(2,p,p,max(Q(0),t))
        need(s == r == ((1-p)/(1+p))**2 and (t < 0) == (3*p < 1) == (s < sp)
             and min(map(min,zp)) >= 0, 'phase')
        if p == Q(1,9):
            need(t == -Q(1,15) and sp == Q(49,64) and s == Q(16,25), 'weighted star')
            mutate('hub sign',lambda k: need(k == z[0][0]/p,'hub sign'),-Q(3,5),Q(3,5))
    p,q = Q(1,3),Q(1,9)
    for t in (Q(0),-Q(1,17),Q(1,9)):
        z,s,r = star(2,p,q,t)
        need(r == Q(2,5) and s == max((5+9*t)**2/48,(1-27*t)**2/16), 'asym modes')
        if not t:
            need(s == Q(25,48) and min(map(min,z)) == 0, 'asym positive')
        if t < 0:
            mutate('asym norm', lambda x:need(x == s,'asym norm'),Q(121,289),Q(3969,9488))
    # Coefficient pairs in Q[s]/(s^2-3), certifying both active affine forms.
    def intersection(t):
        x,y = t
        val = (-Q(2,13),Q(6,13))
        need(radical_sign(t)<0 and ((1-27*x)/4,-27*y/4) == val
             and (9*y/4,(5+9*x)/12) == val, 'asym intersection')
        a,b = val
        for bound,sign in [(r,1),(Q(121,289),-1),(Q(25,48),-1)]:
            need(radical_sign((a*a+3*b*b-bound,2*a*b)) == sign, 'asym separation')
    mutate('asym intersection',intersection,(Q(7,117),-Q(8,117)),(Q(7,117),Q(8,117)))
    for d in range(2,10):
        p = Q(1,d+1)
        z,s,r = star(d,p,p,p*Q(2-d,d+2))
        zp,sp,_ = star(d,p,p,Q(0))
        need(s == Q(d,d+2)**2 and sp == Q(d-1,d)**2 and min(map(min,zp)) >= 0
             and (s < sp) == (d > 2) and r == (Q(d-1,d+3) if d%2 else s)
             and (r < s) == bool(d%2), 'uniform parity')
    print('HO3 weighted, asymmetric, uniform d=2..9, exact primal and dual modes')


def designs():
    for n,k,lam,points in [(i,i-1,i-2,range(1,i)) for i in range(3,7)]+[
            (7,3,1,(0,1,3)), (13,4,1,(0,1,3,9))]:
        def check(diff):
            a = grid(n,n,lambda i,j:(j-i)%n in diff)
            need(gram(a) == grid(n,n,lambda i,j:k if i == j else lam),'design')
            w = grid(n,n,lambda i,j:a[i][j]/k-Q(1,n))
            s = Q(n-k,(n-1)*k)
            need(s == Q(k-lam,k*k), 'design identity')
            norm2_exact(w,s)
        if n == 7:
            mutate('design',check,points,(0,1,2))
        else:
            check(points)
    counts = []
    for n in range(2,6):
        for k in range(1,n+1):
            choices = tuple(sum(1 << j for j in r) for r in combinations(range(n),k))
            # Fix row one by column relabeling. Test saturation via row Gram vs intersections.
            num = sat = 0
            for tail in product(choices,repeat=n-1):
                rows = (choices[0],)+tail
                if any(sum((r >> j)&1 for r in rows) != k for j in range(n)):
                    continue
                num += 1
                # Scale W by nk. At the wall the residual Gram has trace zero.
                z = [[n*((r >> j)&1)-k for j in range(n)] for r in rows]
                flat = all((n-1)*dot(z[i],z[j]) == n*k*(n-k)*(n*(i==j)-1)
                           for i,j in product(range(n),repeat=2))
                bibd = all((x&y).bit_count()*(n-1) == k*(k-1)
                           for x,y in combinations(rows,2))
                need(flat == bibd,'converse')
                sat += flat
            counts.append((num*len(choices),sat*len(choices)))
    print('HO4 regular masks orders 2..5 total/saturating',tuple(map(sum,zip(*counts))))
    for m in range(3,11):
        a = grid(m,m,lambda i,j: (j-i)%m in (0,1))
        r = odds2(a,(Q(1,m),)*m,(Q(1,m),)*m)
        need(r == (Q(m-1,m+1)**2 if m%2 else Q(m-2,m+2)), 'cycle cuts')
        w = grid(m,m,lambda i,j:a[i][j]/2-Q(1,m))
        if m in (3,4,6):
            norm2_exact(w,{3:Q(1,4),4:Q(1,2),6:Q(3,4)}[m])
        need(positive(combine(scale(eye(m),r),gram(w)),False) == (m==3),'cycle gap')


def restrict(a,s):
    return grid(len(a),len(a[0]),lambda i,j:a[i][j] if i in s else 0)


def holes(m,n,pairs):
    return grid(m,n,lambda i,j:(i,j) not in pairs)


def circ(d):
    return grid(6,6,lambda i,j:(j-i)%6 in d)


def validate(u,v,mask,y):
    need(all(not x or bit for r,s in zip(mask,y,strict=True)
             for bit,x in zip(r,s,strict=True)), 'Y support')
    need(mul(y,v) == u and mul(tr(y),u) == v,'both tangent equations')


def tangent(u,v,mask):
    # Solve for the normal correction directly in the span of projected holes.
    p = combine(eye(len(u)),mul(u,tr(u)))
    q = combine(eye(len(v)),mul(v,tr(v)))
    polar = mul(u,tr(v))
    pairs = [(i,j) for i,row in enumerate(mask) for j,x in enumerate(row) if not x]
    g = matrix([p[i][h]*q[j][l] for h,l in pairs] for i,j in pairs)
    c,rank = solve(g,matrix([-polar[i][j]] for i,j in pairs))
    need(rank == len(pairs),'tangent injectivity')
    sparse = dict(zip(pairs,tr(c)[0]))
    y = combine(polar,mul(p,grid(len(u),len(v),lambda i,j:sparse.get((i,j),0)),q),1)
    validate(u,v,mask,y)
    return y


def frame6():
    u = scale(matrix([(1,3),(2,-3),(2,3),(3,2),(3,-2),(3,-1)]),Q(1,6))
    v = mul(tuple(u[j] for j in (3,0,5,1,4,2)),scale(matrix([(3,-4),(4,3)]),Q(1,5)))
    return u,v


def single_cells(u,v):
    for i,j in product(range(len(u)), range(len(v))):
        y = tangent(u,v,holes(len(u),len(v),[(i,j)]))
        w = combine(y,mul(u,tr(v)))
        s = dot(u[i],v[j])**2/((1-dot(u[i],u[i]))*(1-dot(v[j],v[j])))
        norm2_exact(w,s)
        need(ip(w,w) == s,'single cell')


def cuts(u,v,mask,y):
    ident = eye(2)
    need(gram(u) == gram(v) == ident, 'unit frames')
    w = combine(y,mul(u,tr(v)))
    walls, margins, full = [],[],[]
    nc = resolv = 0
    for l,r,obs,normal in [(u,v,mask,w),(v,u,tr(mask),tr(w))]:
        for s in subsets(len(l)):
            t = tuple(j for j,col in enumerate(tr(obs)) if any(col[i] for i in s))
            x,z = restrict(l,s),restrict(r,t)
            a,b = gram(x),gram(z)
            h,k = combine(ident,a),combine(ident,b)
            margin = combine(b,a)
            if len(t) == len(r):
                need(positive(margin,False),'full neighborhood PSD')
                full.append(positive(margin))
                continue
            need(positive(margin),('strict matrix cut',s,t,margin))
            margins.append(det2(margin))
            xp,yp = combine(x,mul(l,a)),combine(z,mul(r,b))
            need(gram(xp) == mul(a,h) and gram(yp) == mul(b,k)
                 and mul(tr(xp),normal,yp) == mul(a,k),'compressed identity')
            nc += mul(a,b) != mul(b,a)
            oa,ib = combine(inv(h),ident),combine(inv(b),ident)
            if det2(k):
                resolv += 1
                need(combine(combine(inv(k),ident),oa) == mul(inv(k),margin,inv(h)),
                     'resolvent order')
            wall = mul(oa,ib)
            need(det2(wall) == 0 and 0 <= trace(wall) < 1, 'rank one squared wall')
            walls.append(trace(wall))
    return len(walls),len(full),sum(full),nc,resolv,min(margins),max(walls)


def change(a,i,j,delta):
    return grid(len(a),len(a[0]),lambda h,k:a[h][k]+delta*((h,k)==(i,j)))


def step_test(u,v,d,cost):
    # Explicit upper bound for ||UV*+tD||_* using the factor product and
    # the Frobenius-to-nuclear AM-GM estimate on the second-order remainder.
    g = mul(d,v)
    h = mul(tr(d),u)
    h = combine(h,mul(v,tr(v),h))
    normal = combine(combine(d,mul(g,tr(v))),mul(u,tr(h)))
    need(normal == mul(combine(eye(len(u)),mul(u,tr(u))),d,
                       combine(eye(len(v)),mul(v,tr(v)))),'normal decomposition')
    beta = -(ip(u,g)+ip(v,h)+cost)
    quad = ip(g,g)+ip(h,h)
    need(beta > 0 and quad > 0,'strict descent')
    t = beta/(2*quad)
    left,right = combine(u,g,t),combine(v,h,t)
    target = combine(mul(u,tr(v)),d,t)
    need(target == combine(combine(mul(left,tr(right)),normal,t),mul(g,tr(h)),-t*t)
         and (ip(left,left)+ip(right,right)+t*t*quad)/2+t*cost < len(u[0]), 'finite step')


def variational(u,v,mask,y):
    # Only D entries and the four published mixing columns are witness data.
    # Recover R by solving L R^T = normal on ALL rows, independently of Round 1.
    d = scale(matrix([[0,0,0,0,49,64],[-135,0,0,0,0,-166],
                      [-44,-199,0,0,0,0],[0,-216,49,0,0,0],
                      [0,0,53,-59,0,0],[0,0,0,-105,-72,0]]),Q(1,200))
    p,q = (combine(eye(6),mul(a,tr(a))) for a in (u,v))
    normal = mul(p,d,q)
    mixing = scale(matrix([[59,160,11,-2],[37,-97,-7,-1],[-16,194,7,-3],[-42,152,12,-3]]),Q(1,100))
    l = mul(tuple(row[:4] for row in p),mixing)
    rt,rank = solve(l,normal)
    need(rank == 4 and normal != d,'normal part')
    mutate('D support',lambda a:need(all(not x*z for r,s in zip(a,mask) for x,z in zip(r,s)),
                                    'D support'),d,change(d,0,0,Q(1,100)))
    mutate('L factor',lambda a:need(mul(a,rt) == normal,'L factor'),l,change(l,0,0,1))
    mutate('R factor',lambda a:need(mul(l,a) == normal,'R factor'),rt,change(rt,2,3,1))
    polar = mul(u,tr(v))
    gain = -ip(d,polar)
    cost = (ip(l,l)+ip(rt,rt))/2
    need(ip(y,d) == 0 and gain == ip(combine(y,polar),normal) == Q(3999,4000),'pairing')
    mutate('variational threshold',lambda x:need(gain > x*cost,'variational threshold'),
           Q(5,4),Q(63,50))
    step_test(u,v,d,cost)
    print('HO6 cost, ratio, floor(10^9 ratio)',cost,gain/cost,(10**9*gain)//cost)
    return d


def violation(u,v):
    mask = circ((0,1,3))
    results = []
    for s in subsets(6):
        t = tuple(j for j,col in enumerate(tr(mask)) if any(col[i] for i in s))
        x = restrict(u,s)
        y = combine(v,restrict(v,t))
        diff = combine(gram(x),combine(eye(2),gram(y)))
        if positive(scale(diff,-1),False):
            continue
        a,b,c = diff[0]+(diff[1][1],)
        if max(a,c)>0:
            z = (1,0) if a>0 else (0,1)
        elif a:
            z = (-b/a,1)
        else:
            z = ((1-c)/(2*b),1)
        need(mul((z,),diff,tr((z,)))[0][0] > 0,'violation')
        left,right = (mul(tall,tr((z,))) for tall in (x,y))
        d = scale(mul(left,tr(right)),-1)
        need(all(not d[i][j] for i,j in product(range(6),repeat=2) if mask[i][j]),'rank one support')
        cost = sum(ip(e,e)-ip(mul(tr(f),e),mul(tr(f),e))
                   for e,f in [(left,u),(right,v)])/2
        step_test(u,v,d,cost)
        results.append((s,t,z))
    need([s for s,t,z in results] == [(1,4),(1,2,4),(2,3,5)],'violating mask')
    print('HO5 violating row cuts, first, specified S present',len(results),results[0],
          any(s==(0,3,4) for s,t,z in results))


def wrong_direction():
    # A,B with strictly interior spectra. The Round 1 choice fails even when diagonal.
    a,b = diag((Q(1,10),Q(9,10))),diag((Q(1,2),Q(7,8)))
    x,y = (combine(inv(combine(eye(2),w)),eye(2)) for w in (a,b))
    z = ((Q(1),Q(1)),)
    def test(c,d):
        inner = mul(c,a,combine(eye(2),b),tr(d))[0][0]
        nx,ny = [mul(f,g,combine(eye(2),g),tr(f))[0][0] for f,g in ((c,a),(d,b))]
        need(inner>0 and inner**2 > nx*ny,'rank one direction')
    need(mul(z,combine(x,y),tr(z))[0][0]>0,'positive odds difference')
    c = mul(z,inv(combine(eye(2),a)))
    mutate('rank one direction',lambda d:test(c,d),mul(z,inv(combine(eye(2),b))),mul(z,inv(b)))
    test(((0,1),),((0,1),))


def perron(u,v):
    def check(a):
        need(min(x for x,y in a)>0 and len({y/x for x,y in a})==6,'PF ratios')
    mutate('PF ratios',check,u,(u[0],)+u[:-1])
    need(min(x for x,y in v)<0,'negative mapped coordinate')
    # Extreme rows give opposite strict bounds on c2/c1.
    need(u[0] == (Q(1,6),Q(1,2)) and v[3] == (-Q(1,5),-Q(17,30))
         and -Q(1,3) > -Q(6,17), 'PF common direction obstruction')
    # A separate genuine common positive pair. The six distinct ratios
    # force every off-diagonal transport entry to vanish.
    need(gram(u)==eye(2) and all((a*d-b*c)**2 > 0
         for (a,b),(c,d) in combinations(u,2)), 'PF common positive example')


def six():
    u,v = frame6()
    mask = circ((0,1,2,3))
    need(all(3*max(dot(row,row) for row in a) == Q(13,12) for a in (u,v)),'coherence')
    single_cells(u,v)
    y = tangent(u,v,mask)
    short = matrix([[-110,159,-3,0,0,0],[0,30,110,0,0,0],[0,0,0,-156,64,0],
                    [120,0,0,64,-156,0],[0,260,0,0,120,-140],[30,-233,-39,0,0,260]])
    validate(u,v,mask,scale(short,Q(1,100)))
    mutate('both tangent equations',lambda z:validate(u,v,mask,z),y,change(y,0,0,1))
    mutate('Y support',lambda z:validate(u,v,mask,z),y,change(y,0,4,1))
    counts = cuts(u,v,mask,y)
    print('HO5-6 six cuts (holes, full, full PD, noncommuting, resolvents, min det, max squared)',counts)
    mutate('cut count',lambda n:need(n == counts[0],'cut count'),24,112)
    need(counts[1:] == (100,88,18,12,Q(83,1296),Q(3511,5005)), "directed cuts")
    variational(u,v,mask,y)
    violation(u,v)
    wrong_direction()
    perron(u,v)


def small():
    # Search rational rotations of two orthogonal pairs over a unit-leverage frame.
    u = scale(matrix([(1,1),(-1,1)]*2),Q(1,2))
    def rotate(c,s,h):
        return mul(scale(matrix([(c,s),(-s,c)]),Q(1,h)),u[:2])
    found = []
    for par,other in product(((3,4,5),(4,3,5),(5,12,13),(12,5,13)), repeat=2):
        x,z = rotate(*par),rotate(*other)
        v = x[0],z[0],x[1],z[1]
        mask = holes(4,4,[(i,i) for i in range(4)])
        y = tangent(u,v,mask)
        counts = cuts(u,v,mask,y)
        w = combine(y,mul(u,tr(v)))
        if not positive(combine(eye(4),gram(w)),False):
            found.append((par,other))
            if (par,other) == ((3,4,5),(4,3,5)):
                need(counts[:2] == (8,20) and counts[-1] == Q(16,25)
                     and all(dot(row,row)==Q(1,2) for row in u+v),'small cuts')
                norm2_exact(w,Q(31,25)**2)
                d = diag((-1,-1,7,-7))
                normal = mul(combine(eye(4),mul(u,tr(u))),d,combine(eye(4),mul(v,tr(v))))
                need(-ip(d,mul(u,tr(v))) == Q(31,5) and ip(normal,normal)==25,'small pairing')
                norm2_exact(normal,25)
                step_test(u,v,d,5)
                need(scale(y,125) == matrix([[0,72,-100,21],[72,0,-21,100],
                                              [75,28,0,-96],[28,75,96,0]]),'4x4 Y')
                need(scale(normal,4) == mul(tr(matrix([[1,1,-1,-1]])),
                                            matrix([[-1,-1,-7,7]])), '4x4 normal')
    need(((3,4,5),(4,3,5)) in found,'small search')
    print('HO6 regular 4x4 failures among 16 rotation pairs',len(found))
    # Two independent holes on 3x4 and its row-split 4x4 lift.
    u = scale(matrix([(1,-2),(-2,1),(2,2)]),Q(1,3))
    v = scale(matrix([(0,3),(3,0),(0,4),(4,0)]),Q(1,5))
    for m in (3,4):
        if m==4:
            u = u[:2]+scale(matrix([(6,6),(8,8)]),Q(1,15))
        mask = holes(m,4,[(0,0),(1,1)])
        y = tangent(u,v,mask)
        counts = cuts(u,v,mask,y)
        need(counts[0] == 4 and counts[-1] == Q(9,16),'two holes')
        if m==3:
            need(scale(y,60) == matrix([[0,36,-50,-2],[36,0,-2,-50],[36,36,23,23]]),
                 'rectangular Y')
        d = grid(m,4,lambda i,j:i==j<2)
        normal = mul(combine(eye(m),mul(u,tr(u))),d,combine(eye(4),mul(v,tr(v))))
        need(-ip(d,mul(u,tr(v))) == Q(4,5) and ip(normal,normal)==Q(128,225),
             'two-hole cost')
        norm2_exact(normal,Q(128,225))
        norm2_exact(combine(y,mul(u,tr(v))),Q(9,8))
        step_test(u,v,d,Q(34,45))
        if m == 3:
            # A complete rational primal refutation with no square roots or SVD.
            h = tr(scale(matrix([[2,2,1]]),Q(1,3)))
            k = tr(scale(matrix([[32,32,-24,-24]]),Q(1,75)))
            l0 = mul(h,matrix([[Q(2,5),Q(4,5)]]))
            r0 = mul(k,matrix([[Q(1,2),1]]))
            need(mul(l0,tr(r0)) == normal and (ip(l0,l0)+ip(r0,r0))/2 == Q(34,45),
                 'normal rational factors')
            g = mul(d,v)
            f = mul(combine(eye(4),mul(v,tr(v))),tr(d),u)
            def join(a,b,c,sign):
                return tr(tr(combine(a,b,Q(1,64)))+tr(scale(c,Q(1,8)))+tr(scale(b,Q(sign,64))))
            left,right = join(u,g,l0,1),join(v,f,r0,-1)
            need(mul(left,tr(right)) == combine(mul(u,tr(v)),d,Q(1,64)) and
                 (ip(left,left)+ip(right,right))/2 == Q(307147,153600) < 2,
                 'explicit rectangular completion')
    print('HO6 two-hole 3x4, 4x4 strict cuts and exact optimum squared 9/8')


def higher_rank():
    # Rational partial isometries in dimension 2r. On a single missing r by r
    # rectangle, the unique normal extension can be computed in two ways.
    trials = 0
    for r in (2,3,4,5):
        ident = eye(r)
        def rotation(offset):
            z = tuple(Q(i+offset) for i in range(r))
            return combine(ident,scale(mul(tr((z,)),(z,)),Q(2)/dot(z,z)))
        def frame(seq,rot):
            angles = [seq[i%len(seq)] for i in range(r)]
            return mul(diag([Q(a,c) for a,b,c in angles])+
                       diag([Q(b,c) for a,b,c in angles]),rot)
        u = frame([(3,4,5),(5,12,13)],rotation(1))
        for choices in ([(4,3,5),(12,5,13)],[(3,4,5),(5,12,13)],[(5,12,13),(8,15,17)]):
            v = frame(choices,rotation(3))
            mask = grid(2*r,2*r,lambda i,j:i>=r or j<r)
            y = tangent(u,v,mask)
            w = combine(y,mul(u,tr(v)))
            a,b = gram(u[:r]),gram(v[:r])
            oa,ob = (combine(inv(combine(ident,g)),ident) for g in (a,b))
            need(mul(a,b)!=mul(b,a) and combine(ob,oa)==mul(inv(combine(ident,b)),
                 combine(b,a),inv(combine(ident,a))),'noncommuting')
            x,z = restrict(u,range(r)),restrict(v,range(r))
            xp,yp = combine(x,mul(u,a)),combine(z,mul(v,b))
            need(mul(tr(xp),w,yp)==mul(a,combine(ident,b)),'rank r sign')
            spec = mul(oa,inv(ob))
            big = gram(w)
            left,right = ident,eye(2*r)
            for _ in range(2*r):
                left,right = mul(left,spec),mul(right,big)
                need(trace(left)==trace(right),'power sums')
            for strict in (False,True):
                need(positive(combine(b,a),strict)==positive(combine(ob,oa),strict)
                     ==positive(combine(eye(2*r),big),strict),'order')
            trials += 1
    # Compatible endpoint directions and strict empty-block certificate
    # although A=B. Removing compatibility gives an impossible tangent equation.
    a = matrix([(1,0),(0,1)])
    validate(a,a,holes(2,2,[(0,1)]),a)
    need(not positive(combine(gram(a[:1]),gram(a[:1]))),'endpoint equality')
    mutate('endpoint obstruction',lambda j:need(a[0][j]==0,'endpoint obstruction'),1,0)
    print('HO5 noncommuting full rectangle tests r=2..5',trials)


def main():
    census()
    bridge_trials()
    quadratic()
    crossing()
    stars()
    designs()
    higher_rank()
    six()
    small()
    need(len(set(faults)) == len(faults) >= 8,'mutation count')
    print('CAUGHT',len(faults),'of',len(faults),', '.join(faults))
    print('PASS independent corrected statements')


if __name__ == '__main__':
    main()

#!/usr/bin/env python3
"""Independent Round 2 oracle. Integer counts, exact fractions and certified
dyadic enclosures. All graph edges carry their original ID through products.
No imports from the audit target. Run with python3 -I -B (also -O, -W error).
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import lcm, prod
from random import Random


def require(ok, *context):
    if not ok:
        raise ArithmeticError(context)


def plus(a, b):
    if isinstance(a, tuple):
        return a[0] + b[0], a[1] + b[1]
    return a + b


def closure(n, arcs, zero=0):
    """Min-plus Floyd elimination. None on a negative diagonal."""
    dist = [[None] * n for _ in range(n)]
    for i in range(n):
        dist[i][i] = zero
    for i, j, w in arcs:
        if dist[i][j] is None or w < dist[i][j]:
            dist[i][j] = w
    for k, row in enumerate(dist):
        if row[k] < zero:
            return None
        for a in dist:
            b = a[k]
            if b is None:
                continue
            for j, c in enumerate(row):
                if c is not None:
                    z = plus(b, c)
                    if a[j] is None or z < a[j]:
                        a[j] = z
        if any(dist[i][i] < zero for i in range(n)):
            return None
    return dist


def column_min(d):
    return [min(x for x in col if x is not None) for col in zip(*d)]


def gated(arcs, cap, labels=None):
    """Integer encoding of (vertex,run). cap=None denotes ordinary costs."""
    for k, (a, b, cost) in enumerate(arcs):
        if cap is None:
            yield a, b, cost, k
            continue
        inc = (cost if labels is None else labels[k]) < 0
        width = cap + 1
        for i in range(width - int(inc)):
            yield a * width + i, b * width + (i + 1 if inc else 0), cost, k


def solve(n, arcs, cap=None, labels=None):
    size = n if cap is None else n * (cap + 1)
    return closure(size, ((a, b, c) for a, b, c, _ in gated(arcs, cap, labels)))


def grade_tests():
    # All signed subgraphs of 2 nodes with at most one edge per triple.
    universe = list(product(range(2), range(2), (-2, 0, 1)))
    failures = [0] * 4
    successes = 0
    for bits in range(1 << len(universe)):
        graph = [e for i, e in enumerate(universe) if bits >> i & 1]
        costs = [w for _, _, w in graph]
        for cap in range(4):
            d = solve(2, graph, cap)
            # One vertex and two cost classes. An independent closed formula.
            neg = min(costs + [0])
            resets = [w for w in costs if w >= 0]
            refute = bool(resets) and min(resets) + neg * cap < 0
            classes = ([neg] if neg else []) + ([min(resets)] if resets else [])
            pm = solve(1, [(0, 0, x) for x in classes], cap)
            require((pm is None) == refute, graph, cap)
            if not refute:
                pulled = column_min(pm) * 2
                require(d is not None and all(pulled[j] <= pulled[i] + w
                        for i, j, w, _ in gated(graph, cap)), bits, cap)
                successes += 1
            one = solve(1, [(0, 0, min(costs))] if costs else [], cap)
            if d is None and one is not None:
                failures[cap] += 1
    require(not failures[0] and min(failures[1:]) > 0, failures)
    pair = [(0, 0, -1), (0, 0, 0)]
    require(solve(1, pair, 1) is None and solve(1, pair[:1], 1) is not None, pair)
    require(solve(1, pair[:1] * 2, 1) is not None, 'weak sign definition')
    neon = [(0, 1, -1), (1, 2, 0), (2, 3, -1), (3, 0, 0),
            (4, 2, -10), (5, 0, -10)]
    require(solve(6, neon, 1) is None and solve(4, [(i, (i+1) % 4, w)
            for i, w in enumerate((-1, -10, -1, -10))], 1) is not None, neon)
    rng = Random(321)
    for trial in range(500):
        pi = (0,1,0,1,2)
        arcs = [(rng.randrange(5),rng.randrange(5),rng.randrange(-2,3)) for _ in range(12)]
        bins = defaultdict(list)
        for i,j,w in arcs:
            bins[pi[i],pi[j],w<0].append(w)
        reduced = [(i,j,min(ws)) for (i,j,_),ws in bins.items()]
        L = trial%4
        d = solve(3,reduced,L)
        if d is not None:
            y = column_min(d)
            x = [y[q*(L+1)+k] for q in pi for k in range(L+1)]
            require(all(x[j]<=x[i]+w for i,j,w,_ in gated(arcs,L)), trial)
    print('1A 500 multigraph quotients 5 to 3')
    print('1A 16384 graph/cap pairs | pullbacks', successes, '| naive misses L=0..3', failures)


def cover_tests():
    rng = Random(67013)
    outcomes = Counter()
    for trial in range(200):
        n, width = rng.randrange(1, 5), rng.randrange(2, 5)
        q = [(rng.randrange(n), rng.randrange(n), rng.randrange(-3, 4))
             for _ in range(rng.randrange(1, 10))]
        h = [rng.randrange(-7, 8) for _ in range(width*n)]
        concrete, labels = [], []
        for a, b, w in q:
            for k in range(width):
                i = a*width + k
                for extra in (0, rng.randrange(1, 5)):
                    j = b*width + rng.randrange(width)
                    concrete.append((i, j, w + h[j] - h[i] + extra))
                    labels.append(w)
        for cap in (None, 0, 1, 2):
            d = solve(n, q, cap)
            s = solve(n*width, concrete, cap, labels)
            require((s is None) == (d is None), trial, cap)
            outcomes[s is not None] += 1
            if s is not None:
                z = column_min(s)
                stride = 1 if cap is None else cap+1
                lifts = lambda i: [(i//stride*width+k)*stride+i%stride for k in range(width)]
                y = [min(z[x] - h[x//stride] for x in lifts(i)) for i in range(n*stride)]
                require(all(y[b] <= y[a]+w for a,b,w,_ in gated(q, cap)), trial)
    original = [(0, 1, -1), (1, 0, 0)]
    changed = [(0, 1, -2), (1, 0, 1)]  # signs still agree
    require(solve(2, changed, 1) is None, 'compatible')
    changed = [(0, 1, -1), (1, 0, -1)]
    require(solve(2, changed, 1) is not None and
            solve(2, changed, 1, [-2, 0]) is None, 'sign relabelling')
    require(solve(2, original, 1) is None and solve(2, [(0,1,-1),(1,0,1)],1)
            is not None, 'lax reflection')
    require(solve(2, [(1,1,-1)]) is None and solve(1, []) is not None, 'empty fibre')
    for i in range(500):
        require((0, -i-1) == plus((0,-i),(0,-1)) > (-1,0), 'lex ray')
    print('1B gauged covers with slack | feasible', outcomes[True], 'infeasible', outcomes[False],
          '| 500 lex ray steps')


def cooldown_tests():
    zero = (0, 0)
    def mul(n, x):
        return n*x[0], n*x[1]
    rates = [(0,1), (0,3), (1,-7), (1,0), (1,8), (2,-1)]
    counts = Counter()
    for L, R, r, d in product(range(1,6), range(1,6), rates, rates):
        # Ring ordered starting from ready, with chords ending a run early.
        n = L+R
        links = [(i,(i+1)%n,mul(-1,r) if i<L else d) for i in range(n)]
        links.extend((j,(L+1)%n,d) for j in range(1,L))
        links.append((0,0,d))
        links.extend((j,j,zero) for j in range(n))
        dist = closure(n, links, zero)
        limit = mul(L,r) <= mul(R,d)
        counts[limit] += 1
        require((dist is not None) == limit, L,R,r,d)
        if limit:
            phi = [plus(mul(-min(k,L),r), mul(max(0,k-L),d)) for k in range(n)]
            require(dist[0] == phi and all(plus(phi[i],dist[i][0]) == zero
                    for i in range(1,n)) == (mul(L,r) == mul(R,d)), L,R,r,d)
            require(closure(n, links+[(L,0,zero)], zero) is None, 'idle shortcut')
    require(solve(2, [(0,0,-1),(0,1,0),(1,1,1)],1) is not None, 'open word')
    require(solve(4, [(0,1,-3),(1,2,3),(2,3,-1),(3,0,1)],1) is not None, 'mixed')
    print('1C lex cooldown | feasible', counts[True], 'infeasible', counts[False],
          '| greatest potential and zero resets')


def obstruction_masks(n, moves):
    """Edge-ID supports by elementary circuits via subset dynamic programming.
    For fixed visited vertices and ID set retain the smallest cost."""
    adj = defaultdict(list)
    for a,b,w,k in moves:
        adj[a].append((b,w,1<<k))
    found = set()
    for root in range(n):
        states = {(root,1<<root,0): 0}
        while states:
            new = {}
            for (i,seen,used), val in states.items():
                for j,w,key in adj[i]:
                    if j == root and val+w < 0:
                        found.add(used|key)
                    if j > root and not seen >> j & 1:
                        target = j, seen|1<<j, used|key
                        new[target] = min(val+w, new.get(target,val+w))
            states = new
    return found


def interventions():
    rng = Random(1509)
    sample = [(0,1,-2),(1,0,1),(1,2,-3),(2,1,4),(2,3,-1),(3,0,-1),
              (3,1,2),(2,0,1)]
    cases = [(4,sample), (3,[(0,0,0),(1,2,1),(2,1,-1),(2,2,-1),(2,2,-1)])]
    for _ in range(100):
        n = rng.randrange(1,5)
        cases.append((n,[(rng.randrange(n),rng.randrange(n),rng.randrange(-2,3))
                         for _ in range(rng.randrange(2,7))]))
    total = wrong = 0
    for index,(n,edges) in enumerate(cases):
        for L in (None,0,1,2):
            bad = obstruction_masks(n*(1 if L is None else L+1),gated(edges,L))
            for bits in range(1<<len(edges)):
                live = [e for k,e in enumerate(edges) if not bits >> k & 1]
                ok = solve(n,live,L) is not None
                require(ok == all(bits & mask for mask in bad), index,L,bits,bad)
                total += 1
                if index == 0 and L is None:
                    erased = [(a,b,0 if bits >> k & 1 else w)
                              for k,(a,b,w) in enumerate(edges)]
                    wrong += (solve(n,erased) is not None) != ok
    require(wrong == 138, wrong)
    for a in (-1,2):
        require(solve(2,[(0,1,0),(1,0,-1)]) is None and
                (solve(2,[(0,1,a),(1,0,-1)]) is None) == (a < 0), a)
    for L in range(1,8):
        for price in (L-1,L):
            g = [(0,0,-1),(0,0,price)]
            require((solve(1,g,L) is None) == (price < L), 'length',L)
            require(solve(1,g[:1],L) is not None, 'base simple')
    for n,L in product(range(2,6),range(1,5)):
        ring = [(i,i,-1) for i in range(n)]
        ring += [(i,(i+1)%n,n*L-1 if i==0 else 0) for i in range(n)]
        full = (1<<len(ring))-1
        require(obstruction_masks(n*(L+1),gated(ring,L))=={full}, n,L)
    # Clamp with prefix -2, M=-2, m=1. Threshold from Round 1 is 0.
    gain = lambda x, y: (x-y)/2 if x>0 else min(0,(x-y)/2)
    require(gain(F(-1),F(-2)) == 0, 'negative maximum')
    for x,y,w in product(range(-4,5),range(-4,5),range(1,5)):
        m = max(0,(max(0,y)-x)//w+1)
        require(gain(F(x+m*w),F(y)) > 0, x,y,w)
    require(min(F(1,2),2)-1<0, 'edge clip')
    print('3 deletion vs lifted supports', total, '| zeroing mismatches', wrong,
          '/256 | clamp thresholds 324')


def subsets(n):
    for k in range(n+1):
        yield from map(frozenset, combinations(range(n), k))


def integer_tables(rows, cols):
    """All table supports before any mask is imposed. Integrality of transport."""
    p, q = len(rows), len(cols)
    def distribute(i, remaining, used):
        if i == p:
            yield used
            return
        for line in product(*(range(min(rows[i],b)+1) for b in remaining)):
            if sum(line) == rows[i]:
                yield from distribute(i+1, tuple(b-x for b,x in zip(remaining,line)),
                    used | frozenset((i,j) for j,x in enumerate(line) if x))
    return set(distribute(0, cols, frozenset()))


def components(n, pairs):
    labels = list(range(n))
    for i,j in pairs:
        x,y = labels[i], labels[j]
        labels = [x if v == y else v for v in labels]
    return labels


def mask_tests():
    total = feasible = disconnected_full = 0
    for a,b in [((1,1,1),(1,1,1)), ((1,4,4), (1,4,4)), ((2,3),(1,2,2)),
                ((1,1,2),(1,3)), ((1,2,3),(2,1,2,1)), ((1,1),(1,1))]:
        p,q = len(a),len(b)
        tables = integer_tables(a,b)
        cells = list(product(range(p),range(q)))
        counts = Counter()
        parts = list(subsets(p))
        for choice in subsets(len(cells)):
            total += 1
            mask = {cells[k] for k in choice}
            active = set().union(*(t for t in tables if t <= mask))
            cuts = {}
            for s in parts:
                near = {j for i,j in mask if i in s}
                slack = sum(b[j] for j in near)-sum(a[i] for i in s)
                if slack < 0:
                    break
                if slack == 0:
                    cuts[s] = near
            else:
                require(active, a,b,mask)
                feasible += 1
                labels = components(p+q, ((i,p+j) for i,j in active))
                blocks = set(labels)
                m = len(blocks)
                require(active == {(i,j) for i,j in mask if labels[i]==labels[p+j]}, mask)
                for c in blocks:
                    require(sum(a[i] for i in range(p) if labels[i]==c) ==
                            sum(b[j] for j in range(q) if labels[p+j]==c), c)
                # Compare *all* successor-closed unions to Hall-tight cuts.
                arcs = {(labels[i],labels[p+j]) for i,j in mask-active}
                closed = []
                for indices in subsets(m):
                    subset = {sorted(blocks)[k] for k in indices}
                    if all(x not in subset or y in subset for x,y in arcs):
                        closed.append(subset)
                require(len({tuple(i in s for s in closed) for i in blocks}) == m, 'cycle')
                ideals = {frozenset(i for i in range(p) if labels[i] in s):
                          {j for j in range(q) if labels[p+j] in s} for s in closed}
                require(ideals == cuts, mask)
                connected = len(set(components(p+q, ((i,p+j) for i,j in mask))))==1
                require((m==1) == (connected and mask==active), mask)
                if connected:
                    counts[m] += 1
                elif mask == active:
                    disconnected_full += 1
                continue
            require(not active, 'Hall necessity', mask)
        if a == b == (1,1,1):
            require(counts == {1:34, 2:54, 3:108}, counts)
        if a == b == (1,4,4):
            require(counts == {1:54, 2:54, 3:36}, counts)
    require(disconnected_full, 'Gibbs counterexample missing')
    print('2A/B table union vs tight sets', total, '| feasible', feasible,
          '| disconnected full support', disconnected_full)


def inner(a,b):
    return sum(x*y for x,y in zip(a,b))


def gram(rows):
    return [[inner(x,y) for y in rows] for x in rows]


def charpoly(A):
    """Newton identities, descending integer coefficients."""
    n = len(A)
    B = A
    traces, poly = [], [1]
    for k in range(1,n+1):
        traces.insert(0,sum(B[i][i] for i in range(n)))
        z,rem = divmod(-inner(traces,poly),k)
        require(rem==0, 'Newton')
        poly.append(z)
        if k<n:
            B = [[inner(row,col) for col in A] for row in B]  # A symmetric
    return poly


def above(poly, x):
    # Shift p(t) -> p(t+x) by synthetic division. For real roots only,
    # sign changes count positive roots exactly, ignoring zeros.
    c = list(poly)
    for end in reversed(range(1,len(c))):
        for i in range(1,end+1):
            c[i] += x*c[i-1]
    signs = [a>0 for a in c if a]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def trace_interval(X):
    """Rigorous enclosure for sum of singular values. No numerical SVD."""
    scale = lcm(*(x.denominator for row in X for x in row)) * (1<<32)
    A = gram([[int(x*scale) for x in row] for row in X])
    poly = charpoly(A)
    rank = above(poly,0)
    top = 1 << ((-poly[1]).bit_length()//2+1)
    lower = 0
    for k in range(1,rank+1):
        lo,hi = 0,top
        while hi-lo>1:
            mid = (lo+hi)//2
            if above(poly,mid*mid) >= k:
                lo = mid
            else:
                hi = mid
        lower += lo
        top = hi
    return F(lower,scale),F(lower+rank,scale),rank


def split(x, seed):
    a,b = [(3,4),(5,12),(8,15),(7,24)][seed%4]
    c = [5,13,17,25][seed%4]
    return x*F(a,c), x*F(b,c)


def chain(m, seed):
    # Each diagonal block has one row. Split a column in one block.
    u = [F(1)]
    for i in range(m-1):
        u.extend(split(u.pop(), i+seed))
    v, idx = [], []
    for i,x in enumerate(u):
        parts = split(x,seed+1) if i==seed%m else (x,)
        v.extend(parts)
        idx.extend([i]*len(parts))
    obs = {(i,j) for i in range(m) for j,k in enumerate(idx) if i-k in (0,1)}
    require(inner(u,u)==inner(v,v)==1, seed)
    return u,v,idx,obs


def weighted_error(C,a,b):
    return sum(x*y*(C[i][j]-1)**2 for i,x in enumerate(a) for j,y in enumerate(b))


def chain_tests():
    rng = Random(43461)
    stats = Counter()
    ranks = Counter()
    for m,seed in product((3,4,5),range(12)):
        u,v,idx,obs = chain(m,seed)
        a,b = [x*x for x in u],[y*y for y in v]
        p,q = len(a),len(b)
        flow = {(k,j): b[j] for j,k in enumerate(idx)}
        require(all(sum(t for (k,_),t in flow.items() if k==i)==a[i] for i in range(p)), a)
        f = min(flow.values())
        # Rank of the first exposing form by rational weighted Laplacian,
        # and of the second compressed form by the block Laplacian.
        for n,arcs,dim in [(p+q,[(i,p+j,w) for (i,j),w in flow.items()],m),
                           (m,[(i,idx[j],F(1)) for i,j in obs-flow.keys()],1)]:
            mat = [[0]*n for _ in range(n)]
            scale = lcm(*(w.denominator for _,_,w in arcs))
            for i,j,w in arcs:
                for x,y in ((i,j),(j,i)):
                    mat[x][x] += int(scale*w)
                    mat[x][y] -= int(scale*w)
            require(n-above(charpoly(mat),0)==dim, 'compression', m)
        for k in range(1,m):
            mass = sum(a[:k])
            near = {j for i,j in obs if i<k}
            require(mass==sum(b[j] for j in near), k)
            for t in (F(1,1000), F(2,3), F(5), F(-1,2)):
                # Full rectangular matrix. e2 of Gram = sum squared 2-minors.
                X = [[x*y*(1-t if i<k and j not in near else 1)
                      for j,y in enumerate(v)] for i,x in enumerate(u)]
                A = gram(X)
                e2 = sum(A[i][i]*A[j][j]-A[i][j]**2 for i,j in combinations(range(p),2))
                h = mass*(1-mass)
                tr = sum(A[i][i] for i in range(p))
                square = 1+t*t*h+4*max(0,-t)*h
                require(e2==(t*h)**2 and tr+2*abs(t)*h==square, m,k,t)
                lo,hi,rk = trace_interval(X)
                require(rk==2 and lo*lo<=square<=hi*hi, m,k,t,lo,hi)
                stats['rays'] += 1
        for t in (F(1,100000), F(1,7), F(3), F(-2)):
            C = [[1 if (i,j) in obs else 1+t*rng.randrange(-6,7)
                  for j in range(q)] for i in range(p)]
            X = [[x*y*C[i][j] for j,y in enumerate(v)] for i,x in enumerate(u)]
            lo,hi,rk = trace_interval(X)
            ranks[rk] += 1
            delta = max(0,lo-1)
            error = weighted_error(C,a,b)
            require(hi>=1 and error<=4*(1+(2*m-1)**2)**2*(delta/f+(delta/f)**2),
                    'spectral lower certificate', m,seed,t,rk)
            stats['asymmetric'] += 1
        for t in (F(1,200),F(1,5),F(2)):
            # Rational unbalanced factors. Solve the one or two linear
            # equations per column for exact observed inner products.
            P = [[F(1),i*t,t*rng.randrange(-3,4)] for i in range(p)]
            Q = []
            for k in idx:
                z = t*rng.randrange(-4,5)
                y = (P[k][2]-P[k+1][2])*z/t if k+1<p else t
                Q.append([1-P[k][1]*y-P[k][2]*z,y,z])
            C = [[inner(x,y) for y in Q] for x in P]
            s = [inner(x,x)-1 for x in P]
            r = [inner(y,y)-1 for y in Q]
            gap = (inner(a,s)+inner(b,r))/2
            require(gap>=0 and 2*gap==sum(w*(s[i]+r[j]) for (i,j),w in flow.items()),
                    'energy')
            B = max(map(abs,s+r))
            z = 2*gap/min(a+b)  # stronger margin bound
            require(B**2 <= z*z+2*z,'pinch')
            graph = [(i,p+j,1) for i,j in obs]+[(p+j,i,1) for i,j in obs]
            dist = closure(p+q,graph)
            for i,j in product(range(p),range(q)):
                length = dist[i][p+j]
                sq = s[i]+r[j]+2*(1-C[i][j])
                require(((i,j) not in obs or C[i][j]==1) and 0<=sq<=2*length**2*B
                        and abs(C[i][j]-1)<=(1+length**2)*B, i,j)
            require(weighted_error(C,a,b) <= (1+(2*m-1)**2)**2*(z*z+2*z), 'Frobenius')
            stats['factors'] += 1
    require(set(ranks)>={3,4,5}, ranks)
    print('2C m=3,4,5 rectangular |', sorted(stats.items()), '| competitor ranks', sorted(ranks.items()))


def boundary_tests():
    def sq(a,b,c,d):
        return a*a+b*b+c*c+d*d+2*abs(a*d-b*c)
    for j in range(2,102):
        require(sq(1,j,1,1)>sq(1,1,1,1), 'rank two failure')
        require(sq(j,1,1,j)<sq(j,0,1,j), 'SPD control')
    M = [[F(2),F(3),F(1)],[F(3),F(6),F(3)],[F(1),F(3),F(2)]]
    lo,hi,rk = trace_interval(M)
    require(lo<=10<=hi and rk==2, 'uniform leverage')
    M[0][0] -= F(1,10)
    require(trace_interval(M)[1]<10, 'strict transport still fails')
    # Zero coordinate connects two components without imposing a direction.
    alt = [[F(1,2),F(0)], [F(0),F(1,2)], [F(0),F(0)]]
    require(trace_interval(alt)[0]<=1<=trace_interval(alt)[1], 'zero row')
    # Disconnected component elliptope: correlations leave trace unchanged.
    for k in range(-10,11):
        X = [[F(1,2),F(k,20)],[F(k,20),F(1,2)]]
        lo,hi,_ = trace_interval(X)
        require(lo<=1<=hi, 'disconnected',k)
    # A path with 2n vertices in one block, plus an attached pair.
    # Rational cosines. A single missing corner suffices via averaging over
    # the heavy singleton row and the first half of the columns.
    n = 320
    c = F(4*n*n-1,4*n*n+1)
    cosines = [F(1),c]
    for _ in range(2*n):
        cosines.append(2*c*cosines[-1]-cosines[-2])
    gap = (1/c**2-1)/2
    z = gap*(4*n-2)
    # All terms are nonnegative. Truncate downwards only after squaring.
    corner = sum(((cosines[2*n-2*j-1]/c-1)**2 * 10000)//1
                  for j in range(n//2))
    lower = F(corner,10000*(4*n-2))  # half times column mass 2/(4n-2)
    require(lower>16*(z+z*z), 'quotient diameter', lower)
    for m in range(3,13):
        c = F(20000-1,20000+1)
        T = [F(1),c]
        for _ in range(m-2):
            T.append(2*c*T[-1]-T[-2])
        powers = [2*i-(m-1) for i in range(m)]
        gap = sum(c**k+c**(-k)-2 for k in powers)/(2*m)
        X = [[c**(j-i)*T[abs(i-j)] for j in range(m)] for i in range(m)]
        err = weighted_error(X,[F(1,m)]*m,[F(1,m)]*m)
        require(all(X[i][j]==1 for i,j in product(range(m),repeat=2) if i-j in (0,1))
                and 0<err<1 and gap*m*m<=10*err, 'chain scaling', m)
    print('2 boundaries | rank-two pairs 100 + strict 3x3 | quotient diameter FAIL witness',
          lower, '| directed chains m=3..12')


def law(k, mode, weights):
    """Count integer path multiplicities with k previous observations,
    using an explicit stationary start. No phase side channel."""
    hist = defaultdict(Counter)
    for s in product(range(4), repeat=k+2):
        count = prod(weights[(y-x)%4] for x,y in zip(s,s[1:]))
        if mode == 'split':
            stream = [(a%2,b//2) for a,b in zip(s,s[1:])]
        elif mode == 'aligned':
            stream = list(s)
        else:
            stream = [v for a in s for v in ((a,4,4,4,4,4,4,4) if mode=='pad'
                                               else (4,4,4,4,a,4,4,4))]
            blocks = list(zip(*([iter(stream)]*4)))
            for stop in (-2,-1):
                hist[tuple(blocks[stop-k:stop])][blocks[stop]] += count
            continue
        hist[tuple(stream[-k-1:-1])][stream[-1]] += count
    return hist


def entropy_test(hist, target):
    # Test H versus a rational number by comparing two integers.
    count = sum(row.total() for row in hist.values())
    powers = Counter()
    for row in hist.values():
        powers[row.total()] += row.total()
        for c in row.values():
            powers[c] -= c
    require(count%target.denominator==0, count,target)
    powers[2] -= count*target.numerator//target.denominator
    left = prod(a**k for a,k in powers.items() if k>0)
    right = prod(a**(-k) for a,k in powers.items() if k<0)
    return (left>right)-(left<right)


def markov_tests():
    weights = (4,2,1,1)
    for k in range(1,4):
        for pad in ('pad','offset'):
            require(entropy_test(law(k,pad,weights), F(1) if k==1 else F(7,8))==0,
                    'A18', k,pad)
        for mode in ('aligned','split'):
            check = int(k==1 and mode=='split')
            require(entropy_test(law(k,mode,weights), F(7,4))==check, mode,k)
            require(entropy_test(law(k,mode,(1,1,1,1)),F(2))==0, 'iid',k)
    mis = law(1,'split',weights)
    probs = {F(n,row.total()) for row in mis.values() for n in row.values()}
    require({F(3,32),F(9,64),F(5,32),F(15,64)}<=probs and
            all(x.denominator & (x.denominator-1)==0 for x in probs), probs)
    two = law(2,'split',weights)
    three = law(3,'split',weights)
    def normalized(row):
        return {z:F(w,row.total()) for z,w in row.items()}
    require(all(normalized(row)==normalized(two[key[1:]]) for key,row in three.items()),
            'order 3')
    pair = [(0,0),(1,0)]
    rows = [normalized(two[x,(0,0)]) for x in pair]
    forecast = [sum(p for (low,_),p in row.items() if low==0) for row in rows]
    # Pair above changes the oldest trailing low bit only. Change its high
    # bit of the middle symbol instead to expose order-one failure.
    require(forecast[0]==forecast[1], 'irrelevant oldest bit')
    other = normalized(two[(0,1),(0,0)])
    forecast[1] = sum(p for (low,_),p in other.items() if low==0)
    require(forecast==[F(2,3),F(1,2)],forecast)
    # Constant quotient of a fair two-state chain is strongly lumpable
    # and loses one bit. A three-state diamond loses its branch at return.
    fair = {(i,):Counter({0:1,1:1}) for i in range(2)}
    singleton = {():Counter({0:4})}
    require(entropy_test(fair,F(1))==entropy_test(singleton,F(0))==0, 'lump')
    for k in range(1,100):
        branch = Counter({1:k,2:100-k})
        require(entropy_test({():branch},F(0))>0 and
                Counter({0:branch.total()})==Counter({0:100}), 'deterministic merge')
    # A stochastic skipped phase with two return sites can retain a bit.
    # Count independent rows before and after contraction with known support.
    def metrics(graph, section):
        free = sum(len(out)-1 for out in graph.values())
        reduced = {}
        for i in section:
            row = Counter()
            for j in graph[i]:
                require(j not in section and set(graph[j])<=section, graph)
                for k in graph[j]:
                    row[k] += F(1,len(graph[i])*len(graph[j]))
            reduced[i] = row
        return free, sum(len(out)-1 for out in reduced.values()), reduced
    keep = metrics({0:[1],1:[0,2],2:[1]}, {0,2})
    lose = metrics({0:[1,2],1:[0],2:[0]}, {0})
    require(keep[:2]==(1,2) and keep[2][0]==keep[2][2] and lose[:2]==(1,0), 'free counts')
    for k in range(1,100):
        # Stationary 3-state weak lump: two hidden states re-sampled in
        # equal proportions on every entry, distinct exit probabilities.
        p = F(k,200)
        kernel = [[x/2,x/2,1-x] for x in (p,1-p,F(1,2))]
        group = [inner(row,(1,1,0)) for row in kernel]
        require(group[0]!=group[1] and (group[0]+group[1])/2==group[2] and
                all(row[0]==row[1] for row in kernel), 'weak lump')
    print('4 A18 per 8 symbols k=1,2,3: 2,7/4,7/4 | split: >7/4,7/4,7/4')
    print('4 dyadic rows', ' '.join(map(str,sorted(probs))), '| order-2 forecasts',
          *forecast, '| branch mergers 99')


if __name__ == '__main__':
    grade_tests()
    cover_tests()
    cooldown_tests()
    mask_tests()
    chain_tests()
    boundary_tests()
    interventions()
    markov_tests()
    print('PASS independent exact Round 2 oracle')

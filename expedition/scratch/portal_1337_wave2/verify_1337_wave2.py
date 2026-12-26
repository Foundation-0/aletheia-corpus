#!/usr/bin/env python3
"""Clean-room finite checks. No network, third-party packages or upstream code.
Print canonical JSON to stdout. Analytic deductions are in the accompanying notes.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, permutations, product
import json
from math import comb, factorial, gcd, prod
from pathlib import Path


def check(ok, what):
    if not ok:
        raise ArithmeticError(what)


def sign(word):
    return (-1)**sum(a > b for a, b in combinations(word, 2))


def edge(s, u, t):
    a, b = set(s), set(u)
    if len(a-b) == 1:
        return (-1)**(s.index(next(iter(a-b))) + u.index(next(iter(b-a))))
    if not a & b:
        return sign(s + u + tuple(sorted(set(range(t))-a-b)))
    return 0


def det(a):
    a = [list(map(Q, r)) for r in a]
    ans = Q(1)
    for i, row in enumerate(a):
        r = next((j for j in range(i, len(a)) if a[j][i]), None)
        if r is None:
            return Q(0)
        if i != r:
            a[i], a[r] = a[r], a[i]
            ans = -ans
        p = a[i][i]
        ans *= p
        for j in range(i+1, len(a)):
            f = a[j][i] / p
            a[j] = [x - f*y for x, y in zip(a[j], a[i])]
    return ans


def cover(t, shortcut=False):
    h = t//2
    full = (1 << t)-1
    masks = [sum(1 << i for i in s) for s in combinations(range(t), h)]
    root = masks[0]
    def adjacent(s):
        e = [(s ^ a ^ b, 0) for a in (1 << i for i in range(t) if s >> i & 1)
             for b in (1 << i for i in range(t) if not s >> i & 1)]
        c = [(full ^ s, 1)] if t == 2*h else [
            (full ^ s ^ (1 << i), 1) for i in range(t) if not s >> i & 1]
        if shortcut and t == 2*h:
            c += [(full ^ v, 1) for v, _ in e]
        return e + c
    goal = (root, 1)
    todo = deque([goal])
    cost, ways = {goal: 0}, Counter({goal: 1})
    while todo:
        s, p = z = todo.popleft()
        for v, q in adjacent(s):
            w = (v, p ^ q)
            if w not in cost:
                cost[w] = cost[z]+1
                todo.append(w)
            if cost[w] == cost[z]+1:
                ways[w] += ways[z]
    check(len(cost) == 2*len(masks), "disconnected cover")
    for (s, p), r in cost.items():
        d = (s & ~root).bit_count()
        if not shortcut:
            check(r == (d if p else 1+h-d), "closed distance")
        nearby = [cost[v, p ^ q] for v, q in adjacent(s)]
        check((r == 0) == ((s, p) == goal), "zero boundary")
        check(r <= 1+min(nearby) and (not r or r == 1+min(nearby)), "Bellman")
    g, w = cost[root, 0], ways[root, 0]
    check(g == h + int(not shortcut or t % 2 != 0), "girth")
    if not shortcut:
        check(w == g*comb(t-h, h)*factorial(h)**2, "rooted shortest count")
    return dict(supports=len(masks), g=g, rooted=w, histogram=sorted(Counter(cost.values()).items()))


def graph(t, loads, padding):
    """Full simple host. Vertices labelled by load coordinates, odd host uses relabelled wedges."""
    h = t//2
    sets = list(combinations(range(t), h))
    n = 8*len(sets)+6*t+8
    def build(perm):
        # Work in the coordinate wedge basis pushed forward by perm.
        def moved(s):
            return tuple(perm[i] for i in s)
        rows = [0]*(n+sum(loads)+padding)
        groups = {}
        def clique(name, size):
            i = sum(map(len, groups.values()))
            g = range(i, i+size)
            groups[name] = g
            for a in g:
                rows[a] = ((1 << size)-1) << i ^ (1 << a)
        def link(a, b):
            v = ((1 << len(b))-1) << b.start
            for i in a:
                rows[i] |= v
            v = ((1 << len(a))-1) << a.start
            for i in b:
                rows[i] |= v
        for i in range(t):
            clique(i, 6)
        for s in sets:
            for e in (1, -1):
                clique((s, e), 4)
                for i in s:
                    link(groups[s, e], groups[i])
        for s, u in combinations(sets, 2):
            a, b = moved(s), moved(u)
            v = edge(tuple(sorted(a)), tuple(sorted(b)), t)*sign(a)*sign(b)
            check(v == edge(s, u, t)* (sign(perm) if set(s).isdisjoint(u) else 1), "wedge")
            if v:
                for e in (1, -1):
                    link(groups[s, e], groups[u, v*e])
        clique(t, 8)
        link(groups[t], range(n-8))
        j = n
        for i, count in enumerate(loads+[padding]):
            link(groups[i][:1], range(j, j+count))
            j += count
        return rows, groups
    odd = (1, 0, *range(2, t))
    hosts = [build(p) for p in (tuple(range(t)), odd)]
    d = 13+8*comb(t-1, h-1)
    r = 11+6*h+4*(h*(t-h)+comb(t-h, h))
    check(len(set(loads)) == t and r < d and d+loads[-2] == n-1
          and d+loads[-1] == n-1+padding, "collision test setup")
    signatures = []
    # Intersect actual adjacency bitsets. Joint round two is a multiset of round-one pairs.
    def profiles(rows, ids):
        deg = [x.bit_count() for x in rows]
        tags = {}
        for s in sets:
            a = ids[s, 1][0]
            tag = Counter(deg[i] for i in range(len(rows)) if rows[a] >> i & 1)
            check(deg[a] == r, "state degree")
            tag.subtract(Counter(deg[i] for i in ids[t]))
            tag[r] -= r-6*h-8
            tag[d] -= 5*h
            check(+tag == Counter(d+loads[i] for i in s) and not -tag, "neighbor degree subtraction")
            # Newton product of shifted values over Q.
            vals = list((+tag).elements())
            c = [Q(1)]
            for j in range(1, h+1):
                c.append(-sum(c[j-i]*sum(x**i for x in vals) for i in range(1, j+1))/j)
            recovered = tuple(i for i, x in enumerate(loads)
                              if sum(w*(d+x)**(h-j) for j, w in enumerate(c)) == 0)
            check(recovered == s, "Newton support")
            for target in sets:
                # Product of factors vanishing off the target via Newton transforms.
                def poly(z):
                    return prod(z-d-loads[i] for i in range(t) if i not in target)
                powers = [sum(v**j for v in map(poly, vals)) for j in range(1,h+1)]
                coeff = [1]
                for j in range(1,h+1):
                    a = -sum(coeff[j-i]*powers[i-1] for i in range(1,j+1))
                    check(a % j == 0, "nonintegral product")
                    coeff.append(a//j)
                check(Q((-1)**h*coeff[h],prod(poly(d+loads[i]) for i in target)) == int(s == target),
                      "depth-two filter")
            tags[s] = tuple(sorted(tag.items()))
        check(len(set(tags.values())) == len(sets), "round two support")
        def c1(i, j):
            return (i == j, (rows[i] >> j) & 1, deg[i], deg[j], (rows[i] & rows[j]).bit_count())
        s = sets[0]
        a = ids[s, 1][0]
        left = [c1(a, z) for z in range(len(rows))]
        def c2(b):
            return left[b], Counter((x, c1(z, b)) for z, x in enumerate(left))
        pairs = []
        for dist in range(h+1):
            u = tuple(range(dist, dist+h))
            pairs.append([c2(ids[u, e][int(dist == 0)]) for e in (1, -1)])
        return tags, pairs
    (tags, A), (other, B) = [profiles(*host) for host in hosts]
    check(tags == other, "profiles across odd placement")
    for j, (a, b) in enumerate(zip(A, B)):
        if a[0] == a[1]:
            check(a == b, "blind pair")
            signatures.append(0)
        elif a == b:
            signatures.append(1)
        else:
            check(a == b[::-1], "pair parity")
            signatures.append(-1)
    expected = [1, 1]+[0]*(h-3)+[0 if t % 2 else -1, -1]
    check(signatures == expected, "round two signed relations")
    path = [tuple(range(i, i+h)) for i in range(h+1)]
    traces = []
    for rows, ids in hosts:
        def fiber(s):
            return [*ids[s, 1], *ids[s, -1]]
        count = 0
        for start in fiber(path[0]):
            w = {start: 1}
            for s in path[1:]:
                w = {b: sum(m for a, m in w.items() if rows[a] >> b & 1) for b in fiber(s)}
            count += sum(m for a, m in w.items() if rows[a] >> start & 1)
        traces.append(count)
    check(sorted(traces) == [0, 2*4**(h+1)], "support-constrained trace")
    def motif(x):
        return abs(det([[comb(a, j) for a in x] for j in range(t)]))
    test = motif(loads)
    check(test == Q(prod(b-a for a, b in combinations(loads, 2)), prod(map(factorial, range(t)))), "alternant")
    check(motif(range(t)) == 1 and motif([0]+list(range(t-1))) == 0, "duplicate control")
    return dict(order=n, full_order=len(hosts[0][0]), filter_tests=2*len(sets)**2,
                state=r, port=d, loads=loads, marker=padding, round2=signatures,
                trace=traces, motif_gap=int(test)*max(traces))


def selectors():
    rows = {}
    for t in (8, 9, 12, 13, 16, 17):
        base = cover(t)
        aug = cover(t, True) if not t % 2 else base
        row = dict(base=base, augmented=aug, enriched=(base['g']-1).bit_length()-1,
                   ordinary=(aug['g']-1).bit_length()+1)
        if t <= 9:
            h = t//2
            gap = 8*comb(t, h)+6*t+7-13-8*comb(t-1, h-1)
            row['collision'] = graph(t, [*range(t-2), gap, gap+1], 1)
        rows[str(t)] = row
    check(edge((0, 1, 2), (3, 4, 5), 6) == -edge((3, 4, 5), (0, 1, 2), 6), "odd wedge")
    return rows


MOVES = [(1, 0), (0, 1), (-1, 0), (0, -1)]


def walks(n):
    path = [(0, 0)]
    def visit(left):
        if not left:
            yield tuple(path)
            return
        x, y = path[-1]
        for dx, dy in MOVES:
            v = x+dx, y+dy
            if v not in path:
                path.append(v)
                yield from visit(left-1)
                path.pop()
    return visit(n)


def line(a, b):
    i, j = a[1]-b[1], b[0]-a[0]
    d = gcd(i, j)*(1 if (i, j) > (0, 0) else -1)
    i, j = i//d, j//d
    return i, j, i*a[0]+j*a[1]


def histogram():
    # Chronological DFS. Fix first edge east and first turn north.
    # On the last block, continue perfect walks only, along their forced line.
    points = {0, 64}
    xy = {64*i+j: (i, j) for i in range(-20, 21) for j in range(-20, 21)}
    extra = defaultdict(list)
    for w in walks(4):
        extra[line((0, 0), w[-1])[:2]].append(tuple(64*x+y for x, y in w[1:]))
    hist = [0]*6
    slopes = Counter()
    def visit(z, n, turn, a=None, b=None, c=None):
        if n == 16:
            d = xy[z]
            m = 8 if turn else 4
            ax, ay = a
            bx, by = b
            cx, cy = c
            dx, dy = d
            if (bx-ax)*(cy-ay) == (cx-ax)*(by-ay):
                if (bx-ax)*(dy-ay) == (dx-ax)*(by-ay):
                    hist[5] += m
                    u = line(a, b)[:2]
                    slopes[tuple(sorted(map(abs, u)))] += m
                    for p, q, r, s in extra[u]:
                        if (z+p not in points and z+q not in points and
                                z+r not in points and z+s not in points):
                            slopes['five'] += m
                else:
                    hist[1] += m
            elif (bx-ax)*(dy-ay) == (dx-ax)*(by-ay):
                hist[2] += m
            elif (cx-ax)*(dy-ay) == (dx-ax)*(cy-ay):
                hist[3] += m
            elif (cx-bx)*(dy-by) == (dx-bx)*(cy-by):
                hist[4] += m
            else:
                hist[0] += m
            return
        if n == 4:
            a = xy[z]
        if n == 8:
            b = xy[z]
        if n == 12:
            c = xy[z]
        for step in ((64, -64, 1, -1) if turn else (64, 1)):
            v = z+step
            if v not in points:
                points.add(v)
                visit(v, n+1, turn or step == 1, a, b, c)
                points.remove(v)
    visit(64, 1, False)
    check(hist == [11671472, 1784000, 922528, 921336, 1705496, 240500], "exclusive triples")
    mean = Q(2*hist[0]+3*sum(hist[1:5])+4*hist[5], sum(hist))
    check(mean == Q(1119584, 479037) and sum(hist) == 17245332, "illustration")
    check(slopes == {(0, 1): 2*25798, (1, 1): 2*77940, (1, 3): 4*516*16, 'five': 1690452},
          "spacing 4 directions or continuation")
    return dict(exclusive=hist, total=sum(hist), mean=str(mean), five=slopes['five'])


def rational_terms(p, q, length):
    seq = []
    for i in range(length):
        seq.append((p[i] if i < len(p) else 0) -
                   sum(q[j]*seq[i-j] for j in range(1, min(len(q), i+1))))
    return seq


def series_and_bridges():
    pol = [1, -10, 16, -2, -11, 8, -2]
    lo = 8066306486245609470
    vals = [sum(a*x**(6-j)*10**(18*j) for j, a in enumerate(pol)) for x in (lo, lo+1)]
    check(vals[0] < 0 < vals[1], "fourth algebraic rate")
    check(all(sum(a*comb(6-i, j)*8**(6-i-j) for i, a in enumerate(pol) if i+j <= 6) > 0
              for j in range(1, 7)), "strict increase past eight")
    d4 = rational_terms([1152, -1944, 612, 328, -68, -112, 56], pol, 12)
    c4 = rational_terms([774, -218, 16], [1, -6, 1], 12)
    check(d4[:7] == [1152, 9576, 77940, 628816, 5072876, 40919592, 330070628], "D4 offset")
    check(all(y >= 7*x for x, y in zip(d4, d4[1:])), "D4 growth")
    h4 = [2*(d+c)+4*516*4**i for i, (c, d) in enumerate(zip(c4, d4))]
    check(h4[:4] == [5916, 36260, 240500, 1690452], "combined series")
    a3 = rational_terms([114, 42], [1, -2, -1], 6)
    counts, rays, partitions = [1], [], Counter()
    for mask in range(1 << 8):
        partitions[sum(j+1 for j in range(8) if mask >> j & 1)] += 1
    pairs = [sum(partitions[i]*partitions[h-i] for i in range(h)) for h in range(9)]
    tallies, excess, prefix = {}, 0, 0
    for n in range(1, 11):
        endpoints = Counter()
        perfect = Counter()
        total = 0
        for w in walks(n):
            total += 1
            if all(0 < y <= w[-1][1] for _, y in w[1:]):
                endpoints[w[-1]] += 1
            for N in range(1, 5):
                if n % N or n < 2*N:
                    continue
                marks = w[N::N]
                lines = Counter(line(a,b) for a, b in combinations(marks, 2))
                k = len(marks)
                if max(lines.values()) == comb(k, 2):
                    perfect[N] += 1
                if k >= 3:
                    flags = sum(v >= comb(k-1, 2) for v in lines.values())
                    if k >= 4:
                        check(flags <= 1, "nonunique near line")
                        excess += flags
                    elif flags == 3:
                        prefix += 1
        counts.append(total)
        for N in range(1, 5):
            if n % N or n < 2*N:
                continue
            k = n//N
            expected = {1: lambda: 12, 2: lambda: 36+16*2**k,
                        3: lambda: 2*a3[k-2]+552*3**(k-2), 4: lambda: h4[k-2]}[N]()
            check(perfect[N] == expected, "perfect count")
            tallies[f"{N},{k}"] = perfect[N]
        supp = {(x, y) for x in range(-n, n+1) for y in range(1, n+1)
                if (y == 1 and abs(x) == n-1) or
                (y >= 2 and n >= abs(x)+y and (n-abs(x)-y) % 2 == 0)}
        check(set(endpoints) == supp, "bridge endpoint support")
        groups = Counter()
        for (x, y), m in endpoints.items():
            g = gcd(x, y)
            groups[x//g, y//g] += m
        B, D = sum(groups.values()), len(groups)
        check(D <= n*(n+1)//2, "ray count")
        if n <= 8:
            check(counts[n-1] <= sum(m*pairs[y] for (_, y), m in endpoints.items()), "two span sets")
        for k in range(2, 9):
            check(B*sum(m**(k-1) for m in groups.values())*D**(k-2) >= B**k, "weighted rays")
        rays.append([n, B, len(supp), D])
    check(counts == [1, 4, 12, 36, 100, 284, 780, 2172, 5916, 16268, 44100], "walk counts")
    check(prefix and excess and pairs == sorted(pairs), "prefix ambiguity")
    check(all((n+3)**2 <= 28*n for n in range(1,16)) and 63 <= 4*16, "small lengths")
    check(Q(65,24)**4/81 > Q(5,8) and 1+Q(4,3)+Q(24,9)+Q(96,81) > 6 and 7 < Q(64,9), "cost")
    return dict(counts=counts, H=tallies, H4=h4, scaled_sextic=vals, bridge_rays=rays,
                paired_partitions=pairs, unique_hit_count=excess, ambiguous_prefix=prefix)


def simple(a):
    return len(a) == len(set(a)) and all(abs(x-u)+abs(y-v) == 1
                                        for (x,y),(u,v) in zip(a,a[1:]))


def slots():
    # The two vertex words are input data, written as coordinate digits.
    words = [tuple((int(s[0]), int(s[1])) for s in row.split()) for row in (
        "41 31 30 20 10 00 01 11 12 02 03 13 23 33 32 42",
        "41 31 30 20 21 11 10 00 01 02 03 13 12 22 23 33 32 42")]
    check(all(map(simple, words)), "slot legality")
    overlaps = 0
    for a, b in product(words, repeat=2):
        for i in range(len(a)):
            if not i and a == b:
                continue
            x,y = a[i]
            z = tuple((u+x-4, v+y-1) for u,v in b)
            n = min(len(z), len(a)-i)
            check(a[i:i+n] != z[:n] or not simple(a+z[n:]), "touching slots")
            overlaps += 1
    short, long = words
    # Independent enumeration of local replacements with the given endpoints.
    def extend(w, size):
        x, y = w[-1]
        if w[-1] == long[-1]:
            if len(w) == size:
                yield w
            return
        if len(w)+abs(x-4)+abs(y-2) > size:
            return
        for i,j in MOVES:
            v = x+i,y+j
            if v in long and v not in w:
                yield from extend(w+(v,), size)
    swaps = list(extend((short[0],), 16))
    masks = {tuple(range(a,16,n)) for n in range(2,18) for a in range(n)}
    sizes = {mask:sum(all(w[i] == short[i] for i in mask) for w in swaps) for mask in masks}
    full = list(extend((long[0],), 18))
    check(min(sizes.values()) == sizes[tuple(range(0,16,2))] == 2 and len(full) >= 2, "local choices")
    check(all(10*((q+17)//16) <= q for q in range(20,36)), "ceiling")
    check(Q(1,500) <= Q(9,200)**2 and Q(1,100)+Q(9,800) == Q(17,800), "switch constant")
    return dict(excluded_overlaps=overlaps, masks=len(masks), short=len(swaps), long=len(full),
                least=min(sizes.values()), switch="17/800")


def replaceable():
    """Three translated, reversible local edits, including the two-column climb case."""
    trials = 0
    families = defaultdict(list)
    for n in range(3, 9):
        for w in walks(n):
            x, H = w[-1]
            if x == 0 and H >= 2 and all(0 < y < H for _, y in w[1:-1]):
                families[n,H].append(w)
    def piece(kind, b, W):
        H = b[-1][1]
        # x=0 is the inward column. x=1 is straight. Landings are clear.
        core = [(-i, 1) for i in range(W)] + [(x-W,y+1) for x,y in b]
        core += [(-i,H+1) for i in reversed(range(W))]
        if kind == "stair":
            core += [(0, H+2)]
        core += [(1, y) for y in range(core[-1][1], 1 if kind == "wrap" else int(kind=="stair")-1, -1)]
        if kind == "wrap":
            return [(2,1),(2,2)], [(2,1),(1,1)]+core+[(2,2)]
        old = [(0,0),(1,0)]+([(1,1)] if kind == "stair" else [])
        return old, [(0,0)]+core
    for (n,H), blocks in families.items():
        W = max(abs(x) for b in blocks for x,_ in b)+1
        for kind in ('flat','stair','wrap'):
            seen = set()
            for b, d, rev in product(blocks, (-1,1), (False,True)):
                old, new = piece(kind,b,W)
                check(simple(old) and simple(new) and new[::len(new)-1] == old[::len(old)-1], "splice")
                check(len(new)-len(old) == n+H+2*W+2, "equal length tax")
                check(all(-2*W <= x <= 1 and y > int(kind=="stair" and x==1)
                          for x,y in new[1:-1]), "freshness")
                pts = [(8+d*x, y-7) for x,y in new[::(-1 if rev else 1)]]
                tag = (d, rev, tuple(pts))
                check(tag not in seen, "noninjective")
                seen.add(tag)
                top = max(y for x, y in pts if x == 8+d)
                base = top-H-1-int(kind=="stair")
                check(base == -7, "height recovery")
                check(all((8+d, base+i) in pts for i in range(2,H+2)), "straight tower")
                trials += 1
    check(any(len(b)>1 for b in families.values()), "singleton family")
    # Three consecutive interior blocks of a single path. The only precondition
    # used by the decoder is absence of a vertical run of four vertices.
    base = [(0,0)]
    for x in range(1,50):
        y = base[-1][1]
        base.append((x,y))
        rise = {17:1,27:1,28:1,29:1,37:1,38:1,39:2}.get(x,0)
        base.extend((x,y+j) for j in range(1,rise+1))
    kinds = {1:('flat',17),2:('stair',28),3:('wrap',37)}
    def translate(seg,x,y):
        return [(x+i,y+j) for i,j in seg]
    def exchange(w,old,new):
        left,right = w.index(old[0]),w.index(old[-1])+1
        check(w[left:right] == old, "bad slice")
        return w[:left]+new+w[right:]
    def tall(w):
        return {w[i][0]//10 for i in range(len(w)-3) if len({x for x,y in w[i:i+4]}) == 1}
    check(simple(base) and not tall(base), "old run")
    menu = families[6,4]
    seen = set()
    for choices in product([None]+menu,repeat=3):
        w = base
        selected = {i for i,b in enumerate(choices,1) if b}
        for i in sorted(selected):
            kind,x = kinds[i]
            y = max(v for u,v in base if u == x+int(kind == 'wrap'))
            old,new = piece(kind,choices[i-1],1)
            w = exchange(w,translate(old,x,y),translate(new,x,y))
        check(simple(w) and len(w) == len(base)+14*len(selected), "batch edit")
        check(tall(w) == selected and tuple(w) not in seen, "batch detection")
        seen.add(tuple(w))
        for i in sorted(tall(w),reverse=True):
            kind,x = kinds[i]
            y = max(v for u,v in w if u == x+1)-5-int(kind == 'stair')
            possibles = []
            for b in menu:
                old,new = piece(kind,b,1)
                a,z = translate(old,x,y),translate(new,x,y)
                if w[w.index(a[0]):w.index(a[-1])+1] == z:
                    possibles.append((b,exchange(w,z,a)))
            check(len(possibles)==1 and possibles[0][0] == choices[i-1], "batch inverse")
            w = possibles[0][1]
        check(w == base, "batch recovery")
    check(len(seen) == 343, "batch count")
    # The reflected return construction uses independent choices of two bridges.
    groups = defaultdict(list)
    for w in walks(6):
        x,H = w[-1]
        if all(0 < y <= H for _,y in w[1:]):
            groups[x,H].append(w)
    stitched = set()
    for (x,H), group in groups.items():
        for p,q in product(group, repeat=2):
            b = p+tuple((x-i,H+j) for i,j in q[1:])+((0,2*H+1),)
            check(simple(b) and all(0 < j < 2*H+1 for _,j in b[1:-1]), "mirror")
            stitched.add(b)
    check(len(stitched) == sum(len(v)**2 for v in groups.values()), "mirror injectivity")
    # Tall runs must also work when they start at the unmarked origin.
    for N in range(1, 8):
        for m in range(1, 9):
            for offset in range(N+1):
                check(sum(i > 0 and i % N == 0 for i in range(offset, offset+N*m+1)) >= m,
                      "phase guarantee")
    check(sum(i > 0 and i % 3 == 0 for i in range(6)) == 1, "origin control")
    return dict(splices=trials, batch_inverses=len(seen), mirror_pairs=len(stitched),
                family_sizes=[[n,h,len(g)] for (n,h),g in sorted(families.items())])


def detour_bound():
    # A full non-vacuous example, with exact c_10. No rounded exponential.
    t, c, k = 2, 44100, 100000000
    x = Q(k-10*t, 24*t*c)
    s = x.numerator//x.denominator
    p = lambda i: factorial(i)/x**i
    check(p(s-1) > p(s) < p(s+1), "optimal raw factorial bound")
    check(p(s) < Q(1,10**18), "tail gain")
    # Original bound > 2 exp(-B/(12c)) > 2/3^19 at this input.
    B = k//(5*t)-3
    check(B < 19*12*c and p(s)*3**19 < 2, "old comparison")
    check(all(factorial(i)*comb(B,i) <= B**i and
              5*t*B <= k-10*t and 24*t*c <= 6*c*5*t for i in range(64)), "raw to binomial")
    risks = 0
    for b in range(41):
        for c0 in (1,2,12,36):
            L = min([Q((6*c0)**i,comb(b,i)) for i in range(b+1)])
            check(L*(1+Q(1,12*c0))**b <= 2, "tilt implication")
            risks += 1
    return dict(N=1, k=k, t=t, c10=c, X=str(x), s=s, optimum=str(p(s)), tilts=risks)


def moment_lp():
    # X in [2,m], E choose(X,3) <= T. Match primal and dual, including endpoints.
    cases = 0
    for m in range(2, 24):
        for j in range(2, m):
            u, v = comb(j,3), comb(j,2)
            for x in range(2,m+1):
                check(v*(x-j) <= comb(x,3)-u, "majorant")
            for a in (Q(0), Q(1,3), Q(1,2), Q(1)):
                T = u+a*v
                opt = min([Q(m)]+[i+(T-comb(i,3))/comb(i,2) for i in range(2,m)])
                check(opt == j+a and (1-a)*u+a*comb(j+1,3) == T, "primal dual")
                cases += 1
    for k in range(2, 46):
        for s in range(1,k+1):
            sizes = [len(range(i,k,s)) for i in range(s)]
            check(sum(sizes) == k and max(sizes)-min(sizes) <= 1, "residue sizes")
            for m in sizes:
                check(max(m-2,0)**3 <= 6*comb(m,3), "cubic moment")
    # scale choices in units of c/sqrt(2). D has weight 1, h loses two units.
    check(2*(1-2)+Q(1,3) < 0 and 32**2 > 3**2*2, "scale slack")
    check(min(Q(i)+Q(2-comb(i,3),comb(i,2)) for i in range(2,5)) == Q(10,3), "LP example")
    return dict(dual_cases=cases, budget="binom(m,3)*p", interior_example="m=5, T=2, opt=10/3")


def deep_positions(t):
    """Antisymmetric subspace, on clone-constant vectors. Check every ordered pair."""
    h = t//2
    S = list(combinations(range(t), h))
    n = len(S)
    X, C = [], []
    for s in S:
        X.append({j: edge(s,u,t) for j,u in enumerate(S) if len(set(s)-set(u)) == 1})
        C.append({j: edge(s,u,t) for j,u in enumerate(S) if set(s).isdisjoint(u)})
    def entry(a,b,i,j):
        return sum(z*b[j].get(k,0) for k,z in a[i].items())
    for i,j in product(range(n), repeat=2):
        x, c, u = X[i].get(j,0), C[i].get(j,0), int(i==j)
        check(entry(X,X,i,j) == (t-2*h)*x+h*(t-h)*u, "exchange square")
        if t == 2*h:
            check(entry(C,C,i,j) == u and entry(X,C,i,j) == -entry(C,X,i,j), "Hodge")
        else:
            check(entry(C,C,i,j) == (h+1)*u-x and entry(X,C,i,j) == -h*c, "odd contraction")
    def powers(sg):
        p = [[int(i == j) for j in range(n)] for i in range(n)]
        for _ in range(2*h+4):
            p = [[3*row[j]+4*sum(v*p[k][j] for k,v in X[i].items())+
                  4*sg*sum(v*p[k][j] for k,v in C[i].items()) for j in range(n)]
                 for i,row in enumerate(p)]
            yield p
    diagonals = []
    for a,b in zip(powers(1),powers(-1)):
        for i, row in enumerate(a):
            for j, v in enumerate(row):
                check(b[i][j] == (-v if j in C[i] else v), "collapsed path")
                if i != j and j not in X[i] and j not in C[i]:
                    check(not v, "support leak")
        diagonals.append(a[0][0])
    return dict(ordered_pairs=n*n, powers=len(diagonals), diagonal=diagonals)


def rooted():
    # Enumerate unordered rooted trees as sorted tuples of child subtrees.
    def size(t):
        return sum(1+size(a) for a in t)
    def prunes(t):
        for i, child in enumerate(t):
            left = t[:i]+t[i+1:]
            yield left
            for v in prunes(child):
                yield tuple(sorted(left+(v,)))
    T = [()]
    for n in range(1,6):
        batch = set()
        for w in range(1,n+1):
            for t in combinations_with_replacement(T,w):
                if size(t) == n:
                    batch.add(t)
        T.extend(sorted(batch))
    def broom(t):
        return not any(t) or (len(t)==1 and broom(t[0]))
    T.sort(key=size)
    values = [size(t) for t in T]
    masks = [[T.index(p) for p in prunes(t)] for t in T]
    cases, equality = 0, Counter()
    for k in (2,3,4):
        for idx in combinations(range(len(T)), k):
            U = sum(z not in idx for i in idx for z in masks[i])
            W = sum(values[i] for i in idx)
            slack = k*U+comb(k,2)-W
            check(slack >= 0, "pruning capacity")
            check(all(z not in idx or values[z] < values[i] for i in idx for z in masks[i]), "order")
            if not slack:
                check([values[i] for i in idx] == list(range(U,U+k)), "staircase")
                check(all(not any(T[i]) if U else broom(T[i]) for i in idx), "extremizer")
                equality[k,U] += 1
            cases += 1
    for k in (2,3,4):
        check(equality[k,0] == k-1 and all(equality[k,u]==1 for u in range(1,7-k)), "all extrema")
    return dict(tree_count=len(T), lists=cases, sharp=sorted(equality.items()))


def majority():
    six = [sum(1 << i for i in u) for u in combinations(range(16),6)]
    table = {}
    costs = set()
    for a,b in product(range(2), repeat=2):
        for c in range(6-max(a,b)):
            U = 2*a+sum(1 << i for i in range(2,7-a))
            V = b+sum(1 << i for i in range(2,2+c))+sum(1 << i for i in range(8,13-b-c))
            check(U.bit_count() == V.bit_count() == 5 and (U & V).bit_count()==c, "local arcs")
            H = P = J = 0
            for w in six:
                x,y = (w & U).bit_count(), (w & V).bit_count()
                f = w & 3
                H += f == 3 and min(x,y) >= 3
                P += f == 0 and max(x,y) == 0
                J += (f,x,y) in ((1,2,5),(2,5,2))
            val = 3*(H-P)-J
            check(table.setdefault((a+b,c),val)==val, "swap")
            j = a+b+c-1
            costs.add((j,4*val-33*j))
    rows = [[v for (i,c),v in sorted(table.items()) if i == j] for j in range(3)]
    check(rows == [[0,0,22,48,57,33],[0,47,97,129,33],[105,243,317,357,303]], "scores")
    check(all(d>=0 for j,d in costs) and (4,0) in costs, "support line")
    states = {(0,0,0,0)}
    for _ in range(15):
        states = {(i+j,d+e,u+int(j==-1),v+int(j==4)) for i,d,u,v in states
                  for j,e in costs if d+e<=121}
    levels = sorted((d,u,v) for i,d,u,v in states if i == 15)
    check(levels == [(33,1,4),(121,2,4)] and 3*4 < 15, "row minima")
    slack = (10*33+6*121)//2
    upper = 9*(8016-len(six))-(33*120+slack)//4
    check(upper == -1050 and -(upper//9)==117, "block sum")
    symbols = range(3)
    bij = list(permutations(symbols))
    for p in bij:
        for x,y in product(bij,repeat=2):
            if p[x[1]] == y[1] and p[x[2]] == y[2]:
                check(p[x[0]]==y[0], "omitted match")
        for q in bij:
            reciprocal = all((p[x]==y)==(q[y]==x) for x,y in product(symbols,repeat=2))
            check(reciprocal == all(q[p[x]]==x for x in symbols), "opposite control")
    for n in range(1,41):
        check(Q(comb(76,3)-comb(76-n,3),comb(76,3))*76/n >= Q(1579,925), "rescue price")
    # Scalar replay using the exact residual independently derived in MAJORITY_PR.md.
    eps = Q(42830403170454543624989910928887936369226127572515229,
            38268837311599306391872905734658906830929920000000000000000)
    m0,m3,m4,m11 = [Q(m,10**12) for m in (3244342683347,7323474333217,2771782061090,5049349753166)]
    upper_prices = {}
    for z,cap in ((10263,2294283941812),(10264,2296174966058),(10268,2303743113843)):
        R, gap = Q(z,10000), Q(10268-z,10000)
        B = m3+R*m4
        check(m3 >= gap*m4 and m0 >= gap*B*Q(1579,925), "dual signs")
        a = Q(575867561842169,250000000000000)
        price = a-gap*(m0+m11+B*(1+Q(1579,925)*(R-1)))+eps*Q(43,40)**76
        check(cap-1 < price*10**12 <= cap, "paired cap")
        upper_prices[str(R)] = cap
    return dict(paired_ceiling_in_trillionths=upper_prices,scores=rows, row_minima=levels, upper=upper, negative_at_least=117,
                permutations=len(bij)**3, rescue="1579/925")


def main():
    results = dict(research="46e23f648c7490c3a3cc8195a608437a1a4421e0",
                   PR2490="6bd2d3e4b0725217198f046975dbc5c631ce8cfb",
                   verifier_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                   scope="finite checks only, see proofs and conditions in report",
                   selectors=selectors(), antisymmetric=[deep_positions(t) for t in (8,9)],
                   rooted=rooted(), illustration=histogram(), series=series_and_bridges(),
                   slots=slots(), splices=replaceable(), raw_bound=detour_bound(),
                   moment=moment_lp(), regular=majority())
    print(json.dumps(results, sort_keys=True, indent=2, allow_nan=False))


if __name__ == "__main__":
    main()

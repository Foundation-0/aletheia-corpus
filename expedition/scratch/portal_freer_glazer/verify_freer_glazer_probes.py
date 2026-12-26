"""Offline exact checks for the Freer and Glazer portal report. No Lean replay."""
from collections import Counter, deque
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, combinations_with_replacement, product
from math import comb, isqrt
from pathlib import Path
import json


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def singles(k):
    # Build the cycle and tails independently of the arithmetic predicates.
    q = k - 3
    return {tuple(sorted((j, (j + 1) % q))) for j in range(q)} | {
        (0, q), (1, q + 1), (q + 1, q + 2)}


def source_single(k, u, v):
    def pendant(i, j):
        return (i == 0 and j + 3 == k) or (i == 1 and j + 2 == k) or (
            i + 2 == k and j + 1 == k)
    cycle = (u + 3 < k and v + 3 < k and
             (abs(u - v) == 1 or (u == 0 and v + 4 == k) or (v == 0 and u + 4 == k)))
    return cycle or pendant(u, v) or pendant(v, u)


def demands(k, i):
    """Enumerate actual 2 by 2 legal incidence tables, then convolve slot costs."""
    states = {(0, 0, 0)}
    for j in range(k):
        if j == i:
            continue
        alternatives = set()
        for x, y, z, w in product(range(2), repeat=4):
            if source_single(k, i, j):
                ok = x+y+z+w == 1
            else:
                ok = x+y == z+w == x+z == y+w == 1
            if ok:
                alternatives.add((x+y, z+w, 2-x-y-z-w))
        states = {tuple(a+b for a, b in zip(u, v)) for u in states for v in alternatives}
    return states


def deficit(r, s, abc):
    a, b, c = abc
    return max(0, s-c) + max(max(0, r-s-a)+max(0, r-s-b), 2*r-s-a-b)


def witness(k, i, x):
    """Saturate the mask inequalities. Validate from the uncoloured edge relation."""
    rows = [set(), set()]
    centers = set(range(k))
    adj = [set() for _ in range(5*k)]

    def edge(a, b):
        require(a != b, 'loop')
        adj[a].add(b)
        adj[b].add(a)

    def pair(j):
        return (k+4*j, k+4*j+1)

    old = centers - {i}
    for j in centers:
        a, b = pair(j)
        for u, v in ((a, b), (a+2, b+2)):
            edge(j, u)
            edge(j, v)
            edge(u, v)
    for j, l in combinations(sorted(old), 2):
        edge(pair(j)[0], pair(l)[1])
        if (j, l) not in singles(k):
            edge(pair(j)[1], pair(l)[0])
    remaining = x
    for j in sorted(old):
        a, b = pair(j)
        if tuple(sorted((i, j))) not in singles(k):
            rows[0].add(a)
            rows[1].add(b)
        elif remaining:
            rows[0].add(a)
            remaining -= 1
        else:
            rows[1].add(b)
    require(remaining == 0, 'bad split')
    triangles = [{tuple(sorted((a, b))) for a, b in combinations(adj[v], 2) if b in adj[a]}
                 for v in range(5*k)]
    owners = {v for v, ts in enumerate(triangles) if len(ts) >= 2}
    require(owners == centers and all(triangles), 'owners or coverage')
    for v, ts in enumerate(triangles):
        for a, b in ts:
            require(len({v, a, b} & owners) == 1, 'nonunique center')
        if v in owners:
            require(all(adj[v] & adj[u] for u in adj[v]), 'incident edge')
    domain = {u for j in old for u in pair(j)}
    require(len(domain) == 2*(k-1) and rows[0].isdisjoint(rows[1]), 'list or row')
    require(all(not adj[u] & row for row in rows for u in row), 'row not independent')
    require(not adj[i] & domain and all(row <= domain for row in rows), 'foreign')
    for j in old:
        require(pair(j) in triangles[j] and set(pair(j)) <= domain, 'partner closure')
        for l in centers - {j}:
            rel = rows if l == i else [adj[u] for u in pair(l)]
            m = [int(v in row) for row in rel for v in pair(j)]
            require(sum(m) == 1 if source_single(k, l, j) else
                    m in ([0, 1, 1, 0], [1, 0, 0, 1]), 'wrong link')
    return len(rows[0]), len(rows[1]), len(domain - rows[0] - rows[1])


def neighbors(v):
    for i, j in ((a, b) for a in range(3) for b in range(3) if a != b):
        if v[i]:
            w = list(v)
            w[i] -= 1
            w[j] += 1
            yield tuple(w)


def row_oracle():
    graphs = comparisons = transitions = bfs = 0
    tables = {}
    for k in range(6, 25):
        E = singles(k)
        require(all(source_single(k, i, j) == (tuple(sorted((i, j))) in E)
                    for i in range(k) for j in range(k)), 'Single')
        for i in range(k):
            s = sum(i in e for e in E)
            r = k-1
            require(1 <= s <= 3 and r-s >= 2, 'degree')
            req = demands(k, i)
            require(req == {(r-s+j, r-j, s) for j in range(s+1)}, 'demand frontier')
            if k <= 14:
                found = {witness(k, i, j) for j in range(s+1)}
                graphs += len(found)
                require(found == req, 'missing witness')
            tables[k, s] = req
    # Multisource BFS uses only the incidence tables to form the target set.
    for (k, s), req in tables.items():
        r = k-1
        for n in range(0, 33):
            states = {(a, b, n-a-b) for a in range(n+1) for b in range(n-a+1)}
            goals = {v for v in states if any(all(a >= b for a, b in zip(v, q)) for q in req)}
            expected = {v for v in states if deficit(r, s, v) == 0}
            comparisons += len(states)
            require(goals == expected, 'capacity mismatch')
            if n < 2*r:
                require(not goals, 'undersized diagram')
                continue
            distance = dict.fromkeys(goals, 0)
            queue = deque(sorted(goals))
            while queue:
                v = queue.popleft()
                for w in neighbors(v):
                    if w not in distance:
                        distance[w] = distance[v]+1
                        queue.append(w)
            require(len(distance) == len(states), 'unreachable')
            for v in states:
                h = deficit(r, s, v)
                require(h == distance[v], 'edit distance')
                for w in neighbors(v):
                    require(h <= 1+deficit(r, s, w), 'inconsistent edge')
                    transitions += 1
            bfs += len(states)
    # Separate full labelled word graph at the first legal size.
    words = list(product(range(3), repeat=10))
    for s in (1, 2, 3):
        def counts(v):
            return tuple(v.count(j) for j in range(3))
        dist = {v: 0 for v in words if counts(v) in tables[6, s]}
        q = deque(dist)
        while q:
            v = q.popleft()
            for j, c in enumerate(v):
                for a in ((c+1) % 3, (c+2) % 3):
                    w = v[:j]+(a,)+v[j+1:]
                    if w not in dist:
                        dist[w] = dist[v]+1
                        q.append(w)
        require(all(dist[v] == deficit(5, s, counts(v)) for v in words), 'word quotient')
    savings = {}
    for n in (9, 10, 12, 16, 20, 24, 32):
        raw = sum(range(6, n+2))
        tight = sum(range(6, n//2+2))
        survivors = 0
        for k in range(6, n//2+2):
            for s, mult in Counter(sum(i in e for e in singles(k)) for i in range(k)).items():
                for a in range(n+1):
                    for b in range(n-a+1):
                        if not deficit(k-1, s, (a, b, n-a-b)):
                            survivors += mult*comb(n, a)*comb(n-a, b)
        require(survivors <= tight*3**n <= raw*3**n, 'count order')
        savings[str(n)] = dict(all_disjoint=raw*3**n, length_only=tight*3**n,
                               exact=survivors, raw_positions=raw, tight_positions=tight)
    require(deficit(5, 3, (5, 5, 0)) > 0 and deficit(5, 3, (2, 5, 3)) == 0,
            'neutral slots matter')
    return dict(graphs=graphs, capacity_comparisons=comparisons, quotient_states=bfs,
                directed_edges=transitions, labelled_word_states=3*len(words), counts=savings)


def syntax():
    # Even tokens stand for typed variables. The actual numeric pairing of the
    # variables is immaterial to this scan. No semantic consequence oracle here.
    def matrix(v, n):
        slots = [2*j+2 for j in range(n)]
        def parse(i):
            if i >= len(v):
                return -1
            if v[i] == 4*n+11:
                return i+1
            if v[i] == 3:
                j = parse(i+1)
                return parse(j) if j >= 0 else -1
            if v[i] == 1:
                if v[i:i+2] != (1, 4*n+3):
                    return -1
                i += 2
            return i+2 if i+1 < len(v) and v[i] in slots and v[i+1] in slots else -1
        return parse(0) == len(v)

    def wrap(v, n):
        return (3, 7, 3)+v+(4*(n+1)+11, 4*n+11)

    def recognize(v, scan):
        k = 0
        while k < len(v) and v[k] == 7:
            k += 1
        t = v[k:]
        if scan:
            m = sum(a == 7 and (not j or t[j-1] != 1) for j, a in enumerate(t))
            body = t[3*m:len(t)-2*m] if len(t) >= 5*m else ()
            if not matrix(body, k+m):
                return False
            for n in reversed(range(k, k+m)):
                body = wrap(body, n)
            return body == t
        while t[:3] == (3, 7, 3):
            if t[-2:] != (4*k+15, 4*k+11):
                return False
            t = t[3:-2]
            k += 1
        return matrix(t, k)

    cases = set()
    for k in range(4):
        for m in range(4):
            n = k+m
            atoms = [(4*n+11,)]
            for i, j in product(range(n), repeat=2):
                v = (2*i+2, 2*j+2)
                atoms.extend([v, (1, 4*n+3)+v])
            for a in atoms:
                for v in (a, (3,)+a+atoms[0]):
                    for h in reversed(range(k, k+m)):
                        v = wrap(v, h)
                    v = (7,)*k+v
                    require(recognize(v, True), 'valid prefix')
                    cases.add(v)
                    for j in range(len(v)):
                        for repl in ((), (1,), (3,), (7,), (11,)):
                            cases.add(v[:j]+repl+v[j+1:])
    require(all(recognize(v, False) == recognize(v, True) for v in cases), 'token scan')
    require(recognize((7, 1, 7, 2, 2), True) and not recognize((3, 7, 3, 15, 11, 11), True),
            'arity and bad trailing falsum')
    return dict(streams=len(cases), accepted=sum(recognize(v, True) for v in cases),
                scope='typed even variable surrogates, zero ambient arity')


def flag_orbits():
    # Build the action by elementary generators instead of choosing pivot columns.
    answers = {}
    for levels in ((), (0,), (0, 0, 1), (0, 1, 2), (0, 1, 1, 2)):
        n = len(levels)
        unseen = set(product(range(7), repeat=n))
        orbits = {}
        while unseen:
            v = min(unseen)
            key = tuple(t for t in sorted(set(levels))
                        if any(a and h <= t for h, a in zip(levels, v)))
            require(key not in orbits, 'split cut orbit')
            todo = [v]
            unseen.remove(v)
            size = 0
            while todo:
                w = todo.pop()
                size += 1
                cut = tuple(t for t in sorted(set(levels))
                            if any(a and h <= t for h, a in zip(levels, w)))
                require(key == cut, 'merged cuts')
                for i, j in product(range(n), repeat=2):
                    if levels[i] > levels[j]:
                        continue
                    a = (3*w[j] if i == j else w[j]+w[i]) % 7
                    new = w[:j]+(a,)+w[j+1:]
                    if new in unseen:
                        unseen.remove(new)
                        todo.append(new)
            orbits[key] = size
        require(len(orbits) == len(set(levels))+1, 'cut count')
        if n:
            m = levels.count(0)
            require(Q(orbits[tuple(sorted(set(levels)))], 7**n) == 1-Q(1, 7**m), 'root law')
        answers[str(levels)] = {str(k): v for k, v in sorted(orbits.items())}
    return answers


def lattices():
    # The eight lines have bases (1,t) and (0,1). The corresponding integral
    # lattices have bases ((1,t),(0,7)) and ((0,1),(7,0)).
    def coords(line, x, y):
        return (Q(y), Q(x, 7)) if line == 7 else (Q(x), Q(y-line*x, 7))

    def basis(line):
        return ((0, 1), (7, 0)) if line == 7 else ((1, line), (0, 7))

    group = coordinate = unimod = matches = 0
    for a, b, c, d in product(range(7), repeat=4):
        det = a*d-b*c
        if det % 7 == 0:
            continue
        group += 1
        for src in range(8):
            v, w = basis(src)
            x, y = a*v[0]+b*v[1], c*v[0]+d*v[1]
            target = 7 if not x % 7 else (y*pow(x, -1, 7)) % 7
            for dst in range(8):
                u1, u2 = coords(dst, x, y)
                ok = u2.denominator == 1
                require(ok == (target == dst), 'line mismatch')
                if not ok:
                    continue
                matches += 1
                if {src, dst} <= {0, 7}:
                    coordinate += 1
                    unimod += abs(det) == 1
                w1, w2 = coords(dst, a*w[0]+b*w[1], c*w[0]+d*w[1])
                require(w2.denominator == 1 and abs(u1*w2-u2*w1) == abs(det),
                        'wrong index in lattice')
                for e, f in basis(dst):
                    coef = coords(src, d*e-b*f, a*f-c*e)
                    require(all(z.denominator == 1 for z in coef), 'adjugate')
    require((group, coordinate, unimod, matches) == (2016, 1008, 28, 16128), 'GL2')
    # Diagonal units and the characteristic-class coefficient.
    for t in range(1, 7):
        inv = pow(t, -1, 7)
        require((t*inv) % 7 == 1 and (6*t) % 7, 'unit')
    return dict(group=group, coordinate_matches=coordinate, coordinate_misses=4*group-coordinate,
                coordinate_unimodular=unimod, all_line_matches=matches,
                all_line_misses=64*group-matches)


def squared(v, w):
    return sum((x-y)**2 for x, y in zip(v, w, strict=True))


def geometry():
    # Projection onto conv(e_1,...,e_m), which lies in sum x_i=1.
    # Compare support enumeration to the sorted threshold method.
    def project(u):
        ordered = sorted(u, reverse=True)
        threshold = max((sum(ordered[:k])-1)/k for k in range(1, len(u)+1))
        return tuple(max(Q(0), x-threshold) for x in u)

    def certify(u, p):
        if min(p) < 0 or sum(p) != 1:
            return False
        normal = tuple(x-y for x, y in zip(u, p))
        return max(normal) <= sum(x*y for x, y in zip(normal, p))

    checks = tangencies = rejected = naive = early = 0
    for n in range(1, 6):
        for grid in product((-2, 0, 1, 3), repeat=n):
            u = tuple(Q(a, 2) for a in grid)
            p = project(u)
            require(certify(u, p), 'threshold')
            all_valid = []
            first = None
            for m in range(n, 0, -1):
                for active in combinations(range(n), m):
                    naive += 1
                    if first is None:
                        early += 1
                    shift = (sum(u[i] for i in active)-1)/m
                    candidate = tuple(x-shift if i in active else Q(0) for i, x in enumerate(u))
                    if min(candidate) >= 0:
                        all_valid.append((squared(u, candidate), candidate))
                        if first is None and certify(u, candidate):
                            first = candidate
                        if candidate != p:
                            require(not certify(u, candidate), 'bad certificate')
                            rejected += 1
            d, closest = min(all_valid)
            require(closest == p == first, 'early termination')
            for radius in (Q(1, 2), Q(1), Q(3, 2)):
                op, closed = d >= radius**2, d > radius**2
                require((op != closed) == (d == radius**2), 'boundary')
                tangencies += op != closed
            checks += 1
    # Full-support witnesses in projected dimension 11 and an extra stress dimension.
    for n in (11, 21):
        u = (Q(0),)*n
        p = project(u)
        require(certify(u, p) and squared(u, p) == Q(1, n), 'equal weights')
        v = (Q(1), Q(1))+(Q(0),)*(n-2)
        require(squared(v, project(v)) == Q(1, 2), 'two vertices')
    # A tie over two separate faces. Per-face termination must not stop the union scan.
    origin = (Q(0), Q(0))
    candidates = [(Q(3), Q(4)), (Q(-3), Q(4)), (Q(0), Q(6))]
    require(min((squared(origin, p), p) for p in candidates) == (25, candidates[1]), 'tie')
    # S89 h03 rational orthogonal change of frame and tangency controls.
    rotations = 0
    for a, b in product(range(-4, 5), repeat=2):
        den = a*a+b*b
        if not den:
            continue
        c, s = Q(a*a-b*b, den), Q(2*a*b, den)
        require(c*c+s*s == 1, 'norm identity')
        for u, v, r in [((Q(2, 3), Q(1, 7)), (Q(2, 3), 0), Q(1, 7)),
                        ((2, 0), (1, 0), 1), ((3, 4), (0, 0), 5)]:
            def transform(p):
                x, y = p
                return c*x-s*y+3, s*x+c*y-2
            require(squared(transform(u), transform(v)) == r*r, 'rigid frame')
            rotations += 1
    return dict(centers=checks, all_subfaces=naive, until_certificate=early,
                rejected_nonoptimal=rejected, tangencies=tangencies, rotated_tangencies=rotations)


def gaps():
    shifts = (0, 2, 6, 8, 12, 18, 20, 26, 30, 32, 36, 42, 48, 50, 56, 62, 68, 72,
              78, 86, 90, 96, 98, 102, 110, 116, 120, 128, 132, 138, 140, 146, 152, 156, 158)
    require(len(set(shifts)) == 35 and max(shifts)-min(shifts) == 158, 'shifts')
    primes = [n for n in range(2, 36) if all(n % i for i in range(2, isqrt(n)+1))]
    missing = [1, 1, 4, 3, 5, 1, 7, 9, 11, 5, 7]
    for p, m in zip(primes, missing, strict=True):
        require(all((a-m) % p for a in shifts), 'sieve')
    margin = Q(9600)-8867-Q('487.386')
    require(margin == Q('245.614') > 0, 'conditional margin')
    return dict(primes=primes, missing_witnesses=missing, conditional_ppm=str(margin))


def brown():
    count = 0
    for k in range(1, 6):
        for bases in combinations_with_replacement(range(2, 10), k):
            if sum(Q(1, b-1) for b in bases) < 1:
                continue
            terms = []
            for base in bases:
                v = 1
                while v <= 255:
                    terms.append(v)
                    v *= base
            sums = 1
            end = 0
            for x in sorted(terms):
                require(x <= end+1, 'Brown gap')
                end += x
                sums |= sums << x
                require(sums == (1 << (end+1))-1, 'hole')
            require(end >= 255, 'short capacity')
            count += 1
    # Three indexed base-four copies need three independent unit choices.
    require(3*Q(1, 4-1) == 1 and all(a+b+c != 1 for a, b, c in product((0, 4), repeat=3)),
            'positive exponents control')
    return dict(multisets=count, n_max=255, witnesses_per_multiset=256)


def lp_instance(n, k, i):
    """One unit of supply per labelled word. Greedily route it along tight edges."""
    s = sum(i in e for e in singles(k))
    V = [(a, b, n-a-b) for a in range(n+1) for b in range(n-a+1)]
    idx = {v: j for j, v in enumerate(V)}
    mu = [comb(n, a)*comb(n-a, b) for a, b, _ in V]
    require(sum(mu) == 3**n, 'word mass')
    heights = [deficit(k-1, s, v) for v in V]
    goals = [j for j, h in enumerate(heights) if h == 0]
    flow = Counter()
    supply = mu.copy()
    for u in sorted(idx.values(), key=lambda t: -heights[t]):
        if heights[u]:
            options = [idx[w] for w in neighbors(V[u]) if heights[idx[w]]+1 == heights[u]]
            require(options, 'no tight edge')
            v = min(options)
            flow[u, v] += supply[u]
            supply[v] += supply[u]
    edges = [[u, idx[w], 1] for u, v in enumerate(V) for w in neighbors(v)]
    balance = [0]*len(V)
    dual = []
    for u, v, weight in edges:
        amount = flow[u, v]
        require(amount >= 0 and heights[u]-heights[v] <= weight, 'LP feasibility')
        balance[u] += amount
        balance[v] -= amount
        dual.append(amount)
    require(all(balance[u] == mu[u] for u in idx.values() if heights[u]), 'conservation')
    objective = sum(a*b for a, b in zip(mu, heights))
    require(objective == sum(dual), 'duality')
    return dict(name=f'T3_n{n}_k{k}_i{i}', num_vertices=len(V), goals=goals,
                weights_mu=mu, primal_h=heights, edges=edges, dual_edge_y=dual,
                primal_objective=objective, dual_objective=sum(dual), states=V)


def bundle():
    instances = [lp_instance(n, k, i) for n, k in ((10, 6), (12, 7), (16, 8))
                 for i in (0, k-2, k-1)]
    raw = (json.dumps(dict(instances=instances), sort_keys=True, separators=(',', ':'))+'\n').encode()
    Path(__file__).with_name('T3_QUOTIENT_LP.json').write_bytes(raw)
    return dict(sha256=sha256(raw).hexdigest(),
                objectives={z['name']: z['primal_objective'] for z in instances})



def frames():
    """Universal listings with repetition. Check disjoint row supports up to row swap."""
    # 0=unselected, 1=first, 2=second. A row cannot take both partners.
    pairs = [(a, b) for a, b in product(range(3), repeat=2) if not a or a != b]
    require(len(pairs) == 7, 'pair alphabet')
    for values in product((0, 1), repeat=4):
        def link(v):
            return (sum(v) == 1, v in ((1, 0, 0, 1), (0, 1, 1, 0)))
        require(link(values) == link(values[2:]+values[:2]), 'row swap')
    def capacity(m, j):
        return j*m + 2*m-j
    def frame(m, j):
        return (m if j else 0, m if j == 2 else 0, 2*m-j)
    def pad(xs, size, fallback):
        require(len(xs) <= size, 'insufficient slots')
        return xs + (xs or fallback)[:1]*(size-len(xs))
    def possible(cap, v):
        a, b, c = cap
        x, y, z = v
        return ((a > 0) == (x > 0) and (b > 0) == (y > 0)
                and a >= x and b >= y and c >= z)
    tests = swaps = aliases = 0
    demands_by_kind = [set() for _ in range(3)]
    minima = {}
    # Every induced graph has a perfect matching. Discard all its other edges
    # to cover the largest family of row assignments, realized by disjoint pairs.
    for m in range(1, 6):
        for pair_labels in product(pairs, repeat=m):
            vals = sum(pair_labels, ())
            A, B, C = [[i for i, label in enumerate(vals) if label == j] for j in (1, 2, 0)]
            if B and not A:
                A, B = B, A
                swaps += 1
            j = int(bool(A))+int(bool(B))
            demands_by_kind[j].add((len(A), len(B), len(C)))
            for scale in {m, 1 << max(1, (m-1).bit_length())}:
                a, b, c = frame(scale, j)
                d = pad(A, a, []) + pad(B, b, []) + pad(C, c, [0])
                require(len(d) == capacity(scale, j) and set(d) == set(range(2*m)), 'D')
                require(set(d[:a]) == set(A) and set(d[a:a+b]) == set(B), 'images')
                aliases += int(bool(c) and not C)
            tests += 1
        sizes = []
        for j in range(3):
            candidates = [cap for cap in product(range(2*m+1), repeat=3)
                          if all(possible(cap, v) or possible(cap, (v[1], v[0], v[2]))
                                 for v in demands_by_kind[j])]
            minimal = min(map(sum, candidates))
            require(minimal == capacity(m, j) and frame(m, j) in candidates, 'optimal length')
            sizes.append(minimal)
        minima[str(m)] = sizes
    require(tests == sum(7**m for m in range(1, 6)) and swaps and aliases, 'coverage')
    lengths = [capacity(2**j, k) for j in range(1, 65) for k in range(3)]
    require(len(set(lengths)) == len(lengths), 'dyadic collision')
    counts = {}
    for bound in (2, 6, 10, 12, 16, 32, 128):
        counts[str(bound)] = dict(through_length=sum(t <= bound for t in lengths)+1,
                                  normalized_at_length=4**bound,
                                  matching_at_length=(bound//2+1)*(bound//2+2)//2)
    return dict(nonempty_assignments=tests, swapped=swaps, padded_neutral_with_selected=aliases,
                minimum_lengths=minima, enumeration=counts, empty_request=True)


def binary_actions():
    """Finite controls for the two algebra supplements. Arithmetic modulo two."""
    bad = 0
    def change(a, d, e, k):
        return (a*d + (a+e)*(d+k)) % 2
    def translated(t, a, e, k, u):
        return (u + t*k*(a+e)) % 2
    for t, a, d, e, k, u in product(range(2), repeat=6):
        require(change(a, d, e, k) == (d*e+k*(a+e)) % 2, 'top')
        bad += int(change(a, d, e, k) != (d*e+k*a) % 2)
        require(sum(change(a, i, e, k) for i in range(2)) % 2 == e, 'sum')
        require((t*change(a, d, e, k)+u+t*e*d) % 2 == translated(t, a, e, k, u), 'mask')
    require(bad == 16, 'omitted cross term')
    for t, a, d, e, k, u, f, h, v in product(range(2), repeat=9):
        c = change(a, d, e, k) + change(a+e, d+k, f, h)
        require(c % 2 == change(a, d, e+f, k+h), 'action')
        y = translated(t, a, e, k, u) + translated(t, a+e, f, h, v)
        require(y % 2 == translated(t, a, e+f, k+h, u+v+t*f*k), 'action mask')
    for t, a, b, c in product(range(2), repeat=4):
        allowed = (b+c) % 2 == t*a
        require(allowed == (((c+t*a) % 2, (b+t*a) % 2) == (b, c))
                == ((b == c) if not t else (b+a+c) % 2 == 0)
                == ((b+c+a) % 2 == (1-t)*a), 'swap and transfer')
    # Model the two orders of elementary shear as actions on actual bit vectors.
    checks = 0
    for order in range(2):
        def apply(x, op, bit):
            a, b, c = x
            if op == 'z':
                return (a ^ (bit*c), b, c)
            if (op == 'g') != bool(order):
                return (a ^ (bit*b), b, c)
            return (a, b ^ (bit*c), c)
        def act(x, operations):
            for op, bit in reversed(operations):
                x = apply(x, op, bit)
            return x
        for w, u, v, W, U, V in product(range(2), repeat=6):
            d = (w+W+(u+U)*V) % 2
            ops = tuple(zip('TgzzgT', (v, u, w, W, U, V)))
            inv = ops[::-1]
            normal = tuple(zip('Tgz', (v ^ V, u ^ U, d)))
            for x in product(range(2), repeat=3):
                y = act(x, ops)
                require(y == act(x, normal) and act(y, inv) == x, 'shear')
                if order:
                    require(act((0, 0, 1), inv) == (d, u ^ U, 1), 'column')
                else:
                    require(y[0] == (x[0] ^ ((u ^ U)*x[1]) ^ (d*x[2])), 'row')
                checks += 1
    # On the shared output h the difference of two triangular maps has
    # a contribution from the private input p passing through the middle.
    missing = 0
    for a, b, p, shift, M, h, j, private in product(range(2), repeat=8):
        mid = M ^ (a*j) ^ (p*private)
        output = h ^ (b*M) ^ shift
        undone = output ^ (b*(mid ^ (a*j))) ^ shift
        require(undone == h ^ (b*p*private), 'cross term')
        missing += int(undone != h)
    require(missing == 32, 'gluing mutant')
    return dict(rank_local=64, rank_composition=512, rank_swap=16, rank_mutant_failures=bad,
                shear_actions=checks, deletion_cases=256, deletion_mutant_failures=missing)


def main():
    cert = dict(version=2, mask_frames=frames(), binary_actions=binary_actions(),
                source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                quotient_lp=bundle(), graph_masks=row_oracle(), prenex=syntax(), flags=flag_orbits(),
                lattice=lattices(), projections=geometry(), shifts=gaps(), digit_sums=brown())
    raw = (json.dumps(cert, sort_keys=True, indent=2)+'\n').encode('ascii')
    target = Path(__file__).with_name('FREER_GLAZER_PROBES_CERT.json')
    target.write_bytes(raw)
    require(target.read_bytes() == raw, 'certificate readback')
    digest = sha256(raw).hexdigest()
    target.with_suffix('.json.sha256').write_text(digest+'  '+target.name+'\n', encoding='ascii')
    print('PASS CERT_SHA256='+digest)


if __name__ == '__main__':
    main()

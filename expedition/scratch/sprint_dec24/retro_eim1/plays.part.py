
def check_plays():
    from collections import Counter, defaultdict
    from fractions import Fraction
    from itertools import combinations, permutations, product
    from math import comb, prod
    from random import Random

    def test(ok, msg):
        if not ok:
            raise ArithmeticError('plays: ' + msg)

    # Q3. Exact source fibers by direct evaluation of every point.
    maps = fibers = 0
    for flat in product((None, -1, 0, 1), repeat=4):
        rows = (flat[:2], flat[2:])
        if any(r == (None, None) for r in rows):
            continue
        maps += 1
        actual = Counter(tuple(max(t + a for t, a in zip(x, row) if a is not None)
                               for row in rows) for x in product(range(3), repeat=2))
        for y in product(range(-1, 4), repeat=2):
            col = [min((y[j] - rows[j][i] for j in range(2) if rows[j][i] is not None),
                       default=99) for i in range(2)]
            tight = [{j for j in range(2) if rows[j][i] is not None
                      and col[i] + rows[j][i] == y[j]} for i in range(2)]
            sizes = [sum(t <= u for t in range(3)) for u in col]
            count = sum((-1)**len(J) * prod(sizes[i] - int(col[i] in range(3)
                        and not tight[i].isdisjoint(J)) for i in range(2))
                        for r in range(3) for J in combinations(range(2), r))
            test(count == actual[y], 'residual inclusion-exclusion')
            usable = {i for i in range(2) if col[i] in range(3)}
            covered = [set(i for i in usable if j in tight[i]) for j in range(2)]
            unique = (min(sizes) > 0 and all(covered) and
                      all(sizes[i] == 1 or {i} in covered for i in range(2)))
            test(unique == (actual[y] == 1), 'private cap uniqueness')
            fibers += 1
        private = all(any(r[i] is not None and (r[1-i] is None or
                      r[i] + 1 > r[1-i] + 2) for r in rows) for i in range(2))
        test(private == (len(actual) == 9), 'box injectivity')
    test(0 + 0 > -1 - 1 and {(max(0, z-1), max(-1, z)) for z in (-3, -2)}
         == {(0, -1)}, 'tropical rank witness')

    # Rooted tie policies on tight networks, allowing cycles. Independent
    # explicit parent maps versus an integer determinant and viable edges.
    candidates = [(i, j) for j in range(1, 4) for i in range(4) if i != j]
    graphs = 0
    for bit in product((0, 1), repeat=len(candidates)):
        edges = [e for e, keep in zip(candidates, bit) if keep]
        def reach(avoid):
            hit = {0}
            for _ in range(3):
                hit |= {j for i,j in edges if i in hit and j != avoid}
            return hit
        if len(reach(None)) < 4:
            continue
        graphs += 1
        incoming = [[i for i, j in edges if j == v] for v in range(1, 4)]
        rooted = []
        for picked in product(*incoming):
            parent = (0, *picked)
            if all(parent[parent[parent[v]]] == 0 for v in (1, 2, 3)):
                rooted.append(picked)
        L = [[len(q) if i == j else -int(j+1 in q) for j in range(3)]
             for i, q in enumerate(incoming)]
        det = sum((-1)**sum(pi[i] > pi[j] for i, j in combinations(range(3), 2))
                  * prod(L[i][pi[i]] for i in range(3)) for pi in permutations(range(3)))
        viable = [(i, j) for i, j in edges if i in reach(j)]
        test(len(rooted) == det and (det == 1) == (len(viable) == 3)
             and set(viable) == {(i, j) for p in rooted for j, i in enumerate(p, 1)},
             'rooted tight policies')

    # Hidden gates p=max(x,y+1), q=max(p,z). All winner sets, selected
    # witnesses and unsigned beat masks, with sources in [0,2].
    policies = defaultdict(set)
    data = defaultdict(set)
    for x, y, z in product(range(3), repeat=3):
        p = max(x, y+1)
        q = max(p, z)
        times = (x, y, z, p, q)
        opts = [tuple(i for i, a in enumerate(pair) if max(pair) == a)
                for pair in ((x, y+1), (p, z))]
        policies[times].update(product(*opts))
        for b in (None, abs(x-y-1)):
            for c in (None, abs(p-z)):
                data[q,b,c].add(tuple(sum(1 << i for i in S) for S in opts))
    for (x, y, z, p, q), hist in policies.items():
        test(len(hist) == (1 + int(x == y+1)) * (1 + int(p == z)), 'winner log')

    def possible(q, b, c, branch):
        # Integral lower difference inequalities. Vertex 5 is the origin.
        edges = [(5, 4, q), (4, 5, -q)]
        for i in range(3):
            edges.extend(((5, i, 0), (i, 5, -2)))
        for v, parents, beat, typ in ((3, ((0, 0), (1, 1)), b, branch[0]),
                                       (4, ((3, 0), (2, 0)), c, branch[1])):
            if beat is not None and (beat == 0) != (typ == 3):
                return False
            for i, (u, w) in enumerate(parents):
                if typ & (1 << i):
                    edges.extend(((u, v, w), (v, u, -w)))
                elif beat is None:
                    edges.append((u, v, w+1))
                else:
                    edges.extend(((u, v, w+beat), (v, u, -w-beat)))
        d = [0]*6
        for _ in range(6):
            old = d[:]
            for u, v, w in edges:
                d[v] = max(d[v], d[u] + w)
            if d == old:
                return True
        return False

    for key in product(range(4), (None, 0, 1, 2, 3), (None, 0, 1, 2, 3)):
        test({s for s in product((1, 2, 3), repeat=2) if possible(*key, s)} == data[key],
             'partial graph cycle condition')

    # Shared sources at binary meetings. Enumerate signs independently of
    # the pinned-component count. Times here may be any integers.
    def sign_count(meetings):
        d = defaultdict(list)
        adj = defaultdict(list)
        for i, (a, b) in enumerate(meetings):
            for k, (j, pair) in enumerate((a, b)):
                d[j].append((i, k, pair))
        pins = defaultdict(set)
        for records in d.values():
            for (i, k, v), (j, l, w) in combinations(records, 2):
                if v == w and v[0] != v[1]:
                    adj[i].append((j, k ^ l))
                    adj[j].append((i, k ^ l))
                else:
                    common = set(v) & set(w)
                    if not common:
                        return 0
                    t = min(common)
                    for h, side, pair in ((i, k, v), (j, l, w)):
                        if pair[0] != pair[1]:
                            pins[h].add(side ^ pair.index(t))
        ans = 1
        seen = {}
        for i, (a, b) in enumerate(meetings):
            if a[1][0] == a[1][1] or i in seen:
                continue
            stack = [i]
            seen[i] = 0
            vals = set()
            while stack:
                u = stack.pop()
                vals.update(v ^ seen[u] for v in pins[u])
                for j, bit in adj[u]:
                    if j not in seen:
                        seen[j] = seen[u] ^ bit
                        stack.append(j)
                    elif seen[j] != (seen[u] ^ bit):
                        return 0
            ans *= 2 - len(vals)
        return ans

    counts = Counter()
    for pairs in (((0, 1), (1, 2), (2, 0)), ((0, 1), (1, 2), (2, 3), (3, 0)),
                  ((0, 1), (2, 3))):
        for spec in product(((1, 1), (1, 0), (2, 1), (2, 2)), repeat=len(pairs)):
            for shifted in (0, 1):
                meetings = [((i, (m-b, m)), (j, (m-b-shifted, m-shifted)))
                            for (i, j), (m, b) in zip(pairs, spec)]
                good = 0
                for signs in product(*(range(1 + int(b > 0)) for _, b in spec)):
                    events = [(j, pair[s ^ k]) for e, s in zip(meetings, signs)
                              for k, (j, pair) in enumerate(e)]
                    good += len(set(events)) == len({j for j, _ in events})
                test(sign_count(meetings) == good, 'beat component count')
                counts[good] += 1
    test(set(counts) == {0, 1, 2, 4}, 'beat witnesses')
    print('PASS Q3', graphs, 'rooted graphs', maps, 'maps', fibers, 'outputs', len(data),
          'partial logs', sum(counts.values()), 'shared beat graphs')

    # Q4. Brute force displaced schedules, not a relaxation algorithm.
    tested = 0
    for costs in product((None, 0, 1, 2), repeat=3):
        graph = [(i, j, s) for (i, j), s in zip(((0, 1), (0, 2), (1, 2)), costs)
                 if s is not None]
        tight = [(j, i, 0) for i, j, s in graph if s == 0]
        for mask in product((0, 1), repeat=len(tight)):
            arcs = graph + [e for e, f in zip(tight, mask) if f]
            for desc in (False, True):
                directed = [(j, i, s) if desc else (i, j, s) for i, j, s in arcs]
                dist = [[0 if i == j else 99 for j in range(3)] for i in range(3)]
                for i, j, s in directed:
                    dist[i][j] = s
                for k, i, j in product(range(3), repeat=3):
                    dist[i][j] = min(dist[i][j], dist[i][k]+dist[k][j])
                for h in range(1, 5):
                    feasible = [z for z in product(range(h+1), repeat=3)
                                if all(z[j] >= z[i]-s for i, j, s in directed)]
                    for src in range(3):
                        want = tuple(max(0, h-d) for d in dist[src])
                        best = tuple(map(min, zip(*(z for z in feasible if z[src] == h))))
                        test(want in feasible and want == best, 'slack distances')
                        for i, j, s in directed:
                            test((want[i]-want[j] == s) ==
                                 ((s == 0 and h <= dist[src][j]) or
                                  (dist[src][j] == dist[src][i] + s and h >= dist[src][j])),
                                 'active sets')
                        tested += 1
    # A trajectory through simultaneous contacts omits individual faces.
    visit = set()
    faces = set()
    for h in range(4):
        feasible = [(a, b) for a, b in product(range(5), repeat=2)
                    if min(a, b) >= h-1]
        visit.add(tuple(v == h-1 for v in min(feasible)))
        faces.update(tuple(v == h-1 for v in pair) for pair in feasible)
    test(len(visit) == 2 and len(faces) == 4 and (True, False) in faces - visit,
         'two leaves')
    print('PASS Q4', tested, 'signed lifts, least schedules and active edges')

    # Q9. Direct schedules from the score, no fit via a threshold equation.
    def start(tab, h):
        x, y, z, u, v, w = tab
        b1 = max(1, 2+h)
        b2 = max(4, b1+1)
        b3 = max(4+x, b2+y)
        c1 = max(w, b1+1)
        c2 = max(c1+u, b2+y)
        c3 = max(c2+v, b3+z)
        return b1, b2, b3, c1, c2, c3

    small = set()
    broad = 0
    for costs in product(range(1, 7), repeat=5):
        x, y, z, u, v = costs
        for w in range(9):
            tab = (*costs, w)
            m = [start(tab, i) for i in range(6)]
            ok = (m[1][1:] == m[0][1:] and m[2][1] > m[0][1] and
                  m[2][4] == m[0][4] < m[3][4] and m[4][5] == m[0][5] < m[5][5])
            test(ok == (w+u == 5+max(u,y) and x+z == 3+max(y+z, max(u,y)+v)),
                 'unrestricted score characterization')
            broad += ok
            if ok and max(costs) <= 4:
                small.add(tab)
    test(broad == 306, 'wider score census')
    test(small == {(4, 1, z, u, v, 5) for z, u, v in product(range(1, 5), repeat=3)
                   if u+v <= z+1}, 'bounded simplex')
    wide = (5, 2, 1, 1, 1, 6)
    test(start(wide, 3)[3] == start(wide, 3)[0]+1 and
         start(wide, 2)[3] > start(wide, 2)[0]+1, 'extra bell')

    def rank(rows):
        a = [list(map(Fraction, r)) for r in rows]
        i = 0
        for j in range(6):
            pivot = next((p for p in range(i, len(a)) if a[p][j]), None)
            if pivot is not None:
                a[i], a[pivot] = a[pivot], a[i]
                for p in range(i+1, len(a)):
                    ratio = a[p][j]/a[i][j]
                    a[p] = [s-ratio*t for s, t in zip(a[p], a[i])]
                i += 1
        return i

    literal = set()
    strong = set()
    signatures = set()
    for tab in sorted(small):
        x, y, z, u, v, w = tab
        a = start(tab, 2)
        b = start(tab, 4)
        if a[1]+y == a[3]+u:
            literal.add(tab)
            if b[2]+z == b[4]+v:
                strong.add(tab)
        base = start(tab, 0)
        arms = [(0, 1, 0), (1, 2, 1), (2, 3, 3), (4, 5, 0), (5, 6, 1),
                (6, 7, y), (8, 9, 0), (9, 10, u), (10, 11, v),
                (1, 5, 1), (2, 6, 3), (3, 7, x), (5, 9, 1), (6, 10, y), (7, 11, z)]
        rest = (0, 0, 1, 4, 2, *base[:3], w, *base[3:])
        equality = [(j, i, -c) for i, j, c in arms if rest[j] == rest[i]+c]
        sig = []
        for h in range(-2, 7):
            act = start(tab, h)
            free = (0, 0, 1, 4, 2+h, *act[:3], w, *act[3:])
            test(tuple(a-b for a, b in zip(act, base)) ==
                 (max(-1,h), max(0,h-1), max(0,h-4), max(0,h-2), max(0,h-2), max(0,h-4)),
                 'all free moves')
            now = list(rest)
            now[4] += h
            for _ in range(12):
                for i, j, c in arms+equality:
                    if h >= 0:
                        now[j] = max(now[j], now[i]+c)
                    else:
                        now[i] = min(now[i], now[j]-c)
            f = (max(h-1, 0) if h >= 0 else min(0, h+1))
            frozen = tuple(a-b for a, b in zip(now, rest))
            test(frozen == (f,)*4 + (h, h, f, f) + (max(0,h-2),)*3 + (f,),
                 'frozen moves')
            sig.append((tuple(a-b for a,b in zip(free, rest)), frozen,
                        tuple(tuple(row[j] == row[i]+c for i, j, c in arms)
                              for row in (free, now))))
        if tab in strong:
            signatures.add(tuple(sig))
    for family, n, dim in ((small, 20, 3), (literal, 10, 2), (strong, 4, 1)):
        test(len(family) == n and rank([tuple(x-y for x, y in zip(t, min(family)))
                                        for t in family]) == dim, 'affine dimension')
    test(len(signatures) == 1 and strong == {(4, 1, z, 1, z, 5) for z in range(1, 5)},
         'joint score ambiguity')
    print('PASS Q9', broad, 'of 69984 wide, 20/10/4 tables, ranks 3/4/5, 1 strong signature')

    # Dials. Full prefix languages, directly minimized by right quotients.
    def rhythms(word):
        n = len(word)
        for mask in range(1 << (n-1)):
            ends = [0] + [i for i in range(1,n) if mask & (1 << (i-1))] + [n]
            if all(len(set(word[a:b])) == b-a for a, b in zip(ends, ends[1:])):
                yield tuple(ends[1:])

    def check_word(word):
        n = len(word)
        b = len(set(word))
        cuts = list(rhythms(word))
        hist = Counter(map(len, cuts))
        right = defaultdict(set)
        for r in cuts:
            s = 't'.join('o'*(j-i) for i, j in zip((0,)+r, r))
            for i in range(len(s)+1):
                right[s[:i]].add(s[i:])
        size = len(set(map(frozenset, right.values())))
        predicted = 2*n + sum(j-i-1 for i, j in combinations(range(n), 2)
                  if word[i] == word[j] and len(set(word[i:j])) == j-i)
        test(size == predicted, 'minimal partial DFA')
        test((size == 2*n + (b-1)*(n-b)) == all(word[i] == word[i%b] for i in range(n)),
             'DFA equality')
        test(size <= 2*n + (b-1)*(n-b), 'DFA bound')
        seq = [1]
        for _ in range(n):
            seq.append(sum(seq[-b:]))
        test((len(cuts) == seq[-1]) == (size == 2*n + (b-1)*(n-b)),
             'round robin maximum rhythms')
        def greedy(w):
            r = []
            used = set()
            for i, ch in enumerate(w):
                if ch in used:
                    r.append(i)
                    used = set()
                used.add(ch)
            return tuple(r+[len(w)])
        L = greedy(word)
        R = tuple(n-i for i in reversed(greedy(word[::-1])[:-1]))+(n,)
        test(len(L) == len(R) == min(hist) and (L == R) == (hist[min(hist)] == 1)
             and all(all(a <= v <= b for a,v,b in zip(R, r, L))
                     for r in cuts if len(r) == len(L)), 'extremal cuts')
        return hist, size

    for n in range(1, 7):
        for w in product(range(3), repeat=n):
            check_word(w)
    for n in range(1, 13):
        for b in range(1, n+2):
            hist = Counter(map(len, rhythms(tuple(i % b for i in range(n)))))
            for k in range(1,n+1):
                test(hist[k] == sum((-1)**j * comb(k,j) * comb(n-b*j-1,k-1)
                                    for j in range((n-k)//b+1)), 'bivariate GF')
            k = (n+b-1)//b
            r = b*k-n
            test(min(hist) == k and hist[k] == comb(k+r-1,r)
                 and (hist[k] == 1) == (n < b or r == 0), 'fastest GF')
            if b > 1:
                lock = Counter(map(len, rhythms(tuple(i//2 % b for i in range(n)))))
                m = (n-1)//2
                test(lock == Counter({n-j: comb(m,j) for j in range(m+1)}), 'paired cuts')
    programs = ('AAAAAAAA','AABBAABB','AABBCCDD','ABABABAB','ABCDABCD')
    totals, states, pages = [], [], []
    for w in programs:
        hist, cnt = check_word(w)
        totals.append(sum(hist.values()))
        states.append(cnt)
        pages.append(1 + 2*sum(sum(1 for _ in rhythms(w[:i])) for i in range(1, 9)))
    test((totals, states, pages) == ([1,8,8,34,108], [16,16,16,22,28], [17,61,61,175,447])
         and sum(pages)+sum(totals)+6 == 926, 'archive census')
    # Uniform multiset permutations, exact population plus fixed-seed replay.
    rng = Random(34491)
    for w, high, size, nperm, lo, hi in (('AABBAABB',34,22,70,8,2),('AABBCCDD',108,28,2520,24,24)):
        population = {}
        for t in sorted(set(permutations(w))):
            ways = [1]
            for j in range(1,9):
                ways.append(sum(ways[i] for i in range(j) if len(set(t[i:j])) == j-i))
            population[t] = ways[-1]
        test(len(population) == nperm and sum(v == 8 for v in population.values()) == lo
             and max(population.values()) == high and sum(v == high for v in population.values()) == hi,
             'matched buffer permutation')
        for _ in range(32):
            t = tuple(rng.sample(w,len(w)))
            hist, cnt = check_word(t)
            test(sum(hist.values()) == population[t] and (cnt == size) == (population[t] == high),
                 'matched shuffled schedules')
    print('PASS dials 1092 ternary words, n<=12 all beat layers, 159/926, permutations 70+2520 and 64 draws')


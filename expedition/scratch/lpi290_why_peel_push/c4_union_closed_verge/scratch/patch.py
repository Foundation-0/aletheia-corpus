s=open('bridge5_fibre_pricing.py').read()
s=s.replace("            K |= C.orw(I, 0)\n","")
s=s.replace("""        stack = [(top, 0, {}, self.sp)]
""","""        stack = [(top, 0, {}, self.sp)]; self.leaves = []
""")
s=s.replace("""            if (lb > 0) if collect else (lb >= best[0]): continue
            if collect:
                self._collect(I, S, free, exc, reach, nf, H, stack, total, best)
                continue
""","""            if (lb > 0) if collect else (lb >= best[0]): continue
            if collect and not free:
                if lb == 0: self.zero.add(I)
                continue
""")
s=s.replace("""            offer(C.span(G) if pick is not None else G)
""","""            if collect and pick is None:      # keep splitting until every set is decided
                pick = mem(S & neg or S or free)[0]
            offer(C.span(G))
""")
s=s.replace("""            if pick is None: continue
            orb""","""            if pick is None: continue         # relaxation optimum is a fibre: node solved exactly
            orb""")
s+='''
    def tight_face(self, w, v):
        """Every fibre with sum w(A) = v|G|, assuming the minimum is 0 (checked)."""
        m, _ = self.solve(w, v, collect=True)
        assert m == 0, "not a valid lower bound"
        return sorted({self.act(s, G) for G in self.zero for s in self.sp})


def solve_square(M, b):
    """Exact solution of M x = b (M nonsingular, rows of Fractions)."""
    k = len(M); T = [list(r) + [y] for r, y in zip(M, b)]
    for c in range(k):
        p = next(r for r in range(c, k) if T[r][c]); T[c], T[p] = T[p], T[c]
        d = T[c][c]; T[c] = [x / d for x in T[c]]
        for r in range(k):
            if r != c and T[r][c]:
                f = T[r][c]; T[r] = [x - f * y for x, y in zip(T[r], T[c])]
    return [r[k] for r in T]


def game(cols):
    """min t with sum(lam)=1, lam>=0, sum lam_j cols[j][i] <= t for all i. Exact primal simplex,
    Bland's rule. Returns t, optimal row weights w (sum 1, >= 0), lam as {j: value}."""
    k = len(cols[0]); m = len(cols)
    one = Fr(1); zero = Fr(0)
    def column(j):                                  # 0..m-1 lam, m..m+k-1 slack, m+k = t
        if j < m: return [Fr(x) for x in cols[j]] + [one]
        if j < m + k: return [one if i == j - m else zero for i in range(k)] + [zero]
        return [-one] * k + [zero]
    r = max(range(k), key=lambda i: cols[0][i])
    basis = [0, m + k] + [m + i for i in range(k) if i != r]
    rhs = [zero] * k + [one]
    while True:
        B = [column(j) for j in basis]              # rows here are columns of the basis matrix
        x = solve_square([list(c) for c in zip(*B)], rhs)
        y = solve_square(B, [one if j == m + k else zero for j in basis])
        ent = None
        for j in range(m + k):
            if j not in basis and -sum(a * b for a, b in zip(y, column(j))) < 0: ent = j; break
        if ent is None:
            w = [-y[i] for i in range(k)]
            assert min(w) >= 0 and sum(w) == 1
            t = x[basis.index(m + k)]
            assert all(sum(a * b for a, b in zip(w, c)) >= t for c in cols)
            return t, w, {j: q for j, q in zip(basis, x) if j < m and q}
        d = solve_square([list(c) for c in zip(*B)], column(ent))
        # t is free: it never leaves the basis (its value is positive, frequencies are >= 0)
        rat = [(x[i] / d[i], basis[i], i) for i in range(k + 1) if d[i] > 0 and basis[i] != m + k]
        basis[min(rat)[2]] = ent


def solve_lp(L, n, retain="tight", log=None):
    """Column generation. Returns the exact value, weights, optimal dual and statistics."""
    O = Oracle(L, n); C = O.C; orb = O.orbits
    def col(G):
        f = C.freqs(G); g = G.bit_count()
        return [Fr(sum(f[i] for i in o), g * len(o)) for o in orb]
    pool = [C.full]                                 # the full cube: every frequency is 1/2
    gen = {C.full}; rounds = nodes = maxpool = 0; last = None
    while True:
        v, wo, lam = game([col(G) for G in pool])
        w = [None] * n
        for o, x in zip(orb, wo):
            for i in o: w[i] = x / len(o)
        if last is not None and v < last and retain == "tight":
            # solved-block retention: tight fibres stay, slack ones go. v strictly fell, so no cycling
            sup = [pool[j] for j in lam]
            pool = [G for G in pool if sum(a * b for a, b in zip(w, C.freqs(G))) == v * G.bit_count()]
            lam = {pool.index(G): q for G, q in zip(sup, lam.values())}
        last = v; maxpool = max(maxpool, len(pool))
        mn, G = O.solve(w, v); rounds += 1; nodes += O.nodes
        if log: log("  round %d v=%s violation=%s nodes=%d pool=%d" % (rounds, v, Fr(mn, O.D), O.nodes, len(pool)))
        if G is None: break
        assert G not in gen and is_fibre(G, L, n)
        gen.add(G); pool.append(G)
    return dict(L=tuple(L), n=n, v=v, w=w, dual={pool[j]: q for j, q in lam.items()}, orbits=orb,
                generated=len(gen), rounds=rounds, nodes=nodes, final_nodes=O.nodes, maxpool=maxpool, oracle=O)


def period(res):
    """Integer multiplicities c(G) of fibres with every base frequency <= v * total (balanced up to
    symmetry): the recipe for F_m. Returns [(G, copies)], total."""
    O = res["oracle"]; r = {}
    for G, q in res["dual"].items():
        im = sorted({O.act(s, G) for s in O.sp})
        for H in im: r[H] = r.get(H, 0) + q / (G.bit_count() * len(im))
    D = lcm(*[x.denominator for x in r.values()]); g = gcd(*[int(x * D) for x in r.values()])
    P = [(G, int(x * D) // g) for G, x in sorted(r.items())]
    return P, sum(G.bit_count() * c for G, c in P)


def build_family(L, n, P, m):
    """F_m: exterior U with q = m * (number of fibres in the period) points; fibre P_j over U - {j};
    the full cube over U; the span of L and the empty set over the empty trace. As a set of ints."""
    seq = [G for G, c in P for _ in range(c)] * m; q = len(seq); U = (1 << q) - 1
    C = Cube(n); F = {A | U << n for A in range(1 << n)}
    for j, G in enumerate(seq): F |= {A | (U ^ 1 << j) << n for A in mem(G)}
    return F | set(mem(C.span(sum(1 << l for l in L) | 1)))


def strictness(res, tight=None):
    """True if no family can attain equality: for each tight W taken as the fibre over the full
    exterior, the tight fibres G with G + W inside W have restricted game value > v."""
    O = res["oracle"]; C = O.C; v = res["v"]
    T = O.tight_face(res["w"], v) if tight is None else tight
    seen = set(); worst = None
    for W in T:
        if W in seen: continue
        seen |= {O.act(s, W) for s in O.sp}
        sub = [G for G in T if all(C.orw(W, A) & ~W == 0 for A in mem(G))]
        t = game([[Fr(f, G.bit_count()) for f in C.freqs(G)] for G in sub])[0]
        worst = t if worst is None else min(worst, t)
        if t <= v: return False, T, worst
    return True, T, worst


def canon(L, n):
    return min(tuple(sorted(sum(1 << p[i] for i in range(n) if l >> i & 1) for l in L)) for p in permutations(range(n)))


def all_systems(k, r=3):
    """Every system of k distinct r-sets up to isomorphism, with its union as ground set."""
    cur = {((1 << r) - 1,)}
    for _ in range(k - 1):
        nxt = {}
        for L in cur:
            u = 0
            for l in L: u |= l
            n = u.bit_length()
            for new in range(r + 1):
                fresh = ((1 << new) - 1) << n
                for c in combinations(range(n), r - new):
                    X = fresh | sum(1 << i for i in c)
                    if X not in L: nxt[invariant(L + (X,))] = L + (X,)
        cur = {tuple(sorted(L)) for L in nxt.values()}
    return sorted(cur, key=lambda L: (max(L).bit_length(), L))


def invariant(L):
    """Complete isomorphism invariant: sizes of all Venn regions, minimised over member order."""
    n = max(L).bit_length(); best = None
    for p in permutations(range(len(L))):
        t = tuple(sorted(sum(1 << j for j, k in enumerate(p) if L[k] >> i & 1) for i in range(n)))
        if best is None or t < best: best = t
    return best


def show(L):
    return "{" + ",".join("".join(str(i + 1) for i in range(12) if l >> i & 1) for l in L) + "}"


def parse(text):
    return [sum(1 << int(c) - 1 for c in s) for s in text.split(",")]
'''
open('bridge5_fibre_pricing.py','w').write(s)

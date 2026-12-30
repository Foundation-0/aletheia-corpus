"""Exact certificates for the projected two-row wire problem. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, lcm

Z, U, H, B = Q(0), Q(1), Q(1, 2), Q(1, 4)
SIZES = (2, 3, 4, 5, 6, 8)
GAPS = (B, H, 3*B, U)


def check(ok, why):
    if not ok:
        raise ArithmeticError(why)


def cells(n):
    return product(range(n), repeat=2)


def orbit(n, i, j):
    return min((i, j), (j, i), (n-1-i, n-1-j), (n-1-j, n-1-i))


def orbits(n):
    groups = {}
    for i, j in cells(n):
        groups.setdefault(orbit(n, i, j), []).append((i, j))
    return groups


def dot(x, y):
    return sum((a*b for a, b in zip(x, y, strict=True)), Z)


def simplex(rows, cost):
    """Primal slack basis, Bland rule. Recheck the dual outside the tableau."""
    m, n = len(rows), len(cost)
    mat = [list(a)+[Q(i == k) for k in range(m)]+[b] for i, (a, b, _) in enumerate(rows)]
    mat.append([-x for x in cost]+[Z]*(m+1))
    basis = list(range(n, n+m))
    check(all(row[-1] >= 0 for row in mat), "initial slack")
    while True:
        j = next((j for j, a in enumerate(mat[-1][:-1]) if a < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1]/row[j], basis[i], i)
                      for i, row in enumerate(mat[:-1]) if row[j] > 0)
        basis[i] = j
        mat[i] = [x/mat[i][j] for x in mat[i]]
        for k, row in enumerate(mat):
            if k != i and row[j]:
                mat[k] = [x-row[j]*y for x, y in zip(row, mat[i])]
    x = [Z]*(n+m)
    for i, b in enumerate(basis):
        x[b] = mat[i][-1]
    y = mat[-1][n:-1]
    check(min(x+y) >= 0, "LP sign")
    check(all(dot(a, x[:n]) <= b for a, b, _ in rows), "primal rows")
    check(all(dot(y, list(col)) >= c for col, c in zip(zip(*(a for a, _, _ in rows)), cost)), "dual columns")
    check(dot(cost, x[:n]) == dot(y, [b for _, b, _ in rows]) == mat[-1][-1], "objective")
    return x[:n], y, mat[-1][-1]


def mass_lp(n):
    # In the invariant subspace a_i = distance along A from 0 to i.
    # Each H is bounded by either diagonal vertex via either vertical.
    groups = orbits(n)
    cost = [Z]*n + [Q(len(g)) for g in groups.values()]
    rows = []

    def add(terms, rhs, name):
        row = [Z]*len(cost)
        for k, coeff in terms:
            if k:
                row[k-1] += coeff
        rows.append((row, rhs, name))

    for i in range(n//2+1):
        add([(i, U), (n-i, U)], H, f"pair{i}")
    for i in range(n):
        for s in (1, -1):
            add([(i+1, Q(s)), (i, Q(-s))], U/n, f"step{i}/{s}")
    for k, (i, j) in enumerate(groups, n+1):
        for r, v in product(range(2), repeat=2):
            u, w = (i+r, j+r) if not v else (n-i-r, n-j-r)
            add([(k, U), (u, -U), (w, -U)], H, f"h{i},{j}/{r}/{v}")
    x, y, value = simplex(rows, cost)
    return value, [Z]+x[:n], {name: b for (_, _, name), b in zip(rows, y) if b}


# Polynomial arithmetic in ascending powers of the trial tariff t.
def trim(p):
    a = list(p)
    while len(a) > 1 and not a[-1]:
        a.pop()
    return tuple(a)


def lin(*terms):
    p = [Z]*max(len(v) for _, v in terms)
    for s, v in terms:
        if s:
            for k, b in enumerate(v):
                p[k] += s*b
    return trim(p)


def plus(p, q):
    return lin((1, p), (1, q))


def minus(p, q):
    return lin((1, p), (-1, q))


def times_t(p):
    return trim((Z,)+p)


def primitive(p):
    den = lcm(*(a.denominator for a in p))
    a = [int(v*den) for v in p]
    g = gcd(*a)
    return tuple(x//g for x in a)


def evaluate(p, t):
    z = Z
    for a in reversed(p):
        z = z*t+a
    return z


def divmod_poly(p, q):
    r = list(p)
    u = [Z]*max(1, len(p)-len(q)+1)
    while len(r) >= len(q) and any(r):
        k = len(r)-len(q)
        u[k] = r[-1]/q[-1]
        for j, a in enumerate(q):
            r[k+j] -= u[k]*a
        r = list(trim(r))
    return tuple(u), tuple(r)


def interval_sign(p, lo, hi):
    low = high = Z
    for a in reversed(p):
        low = a + low*(lo if low >= 0 else hi)
        high = a + high*(hi if high >= 0 else lo)
    return 1 if low > 0 else -1 if high < 0 else 0


class Root:
    def __init__(self, p, n):
        self.p = tuple(map(Q, primitive(p)))
        lo, hi = Z, Q(2, n*n)
        check(evaluate(p, lo) < 0 < evaluate(p, hi), "root bracket")
        for _ in range(64):
            mid = (lo+hi)*H
            if evaluate(p, mid) < 0:
                lo = mid
            else:
                hi = mid
        der = tuple(i*a for i, a in enumerate(self.p) if i)
        check(interval_sign(der, lo, hi) == 1, "isolation by strict derivative")
        self.lo, self.hi, self.cache = lo, hi, {}
        if len(self.p) == 2:
            self.lo = self.hi = -self.p[0]/self.p[1]

    def sign(self, p):
        if p not in self.cache:
            r = divmod_poly(p, self.p)[1] if len(p) >= len(self.p) else p
            s = interval_sign(r, self.lo, self.hi)
            check(s or not any(r), ("uncertified sign", r, self.p))
            self.cache[p] = s
        return self.cache[p]


def mv(mat, v):
    return [dot(row, v) for row in mat]


def adjugates(L, b, w):
    """det(I-tL) and two adjugate products by the trace recurrence."""
    m = len(b)
    adj = [[Q(i == j) for j in range(m)] for i in range(m)]
    det, right, left = [U], [], []
    for k in range(1, m+1):
        right.append(mv(adj, b))
        left.append(mv(list(zip(*adj)), w))
        adj = [mv(list(zip(*adj)), row) for row in L]
        z = -sum(adj[i][i] for i in range(m))/k
        det.append(z)
        for i in range(m):
            adj[i][i] += z
    check(not any(any(row) for row in adj), "adjugate recurrence")
    return trim(det), [times_t(trim(v)) for v in zip(*right)], [trim(v) for v in zip(*left)]


def envelope(n, groups, q, one):
    """Affine upper bounds using a single common denominator 'one'."""
    def mass(i, j):
        return lin(*[(sum(a < i and b < j for a, b in g), qi)
                     for g, qi in zip(groups.values(), q)])

    G = mass(n, n)
    ss = [mass(i, n) for i in range(n+1)]
    branches = [[lin((Q(i, n), one)), lin((B, one), (-B, G), (H, s)),
                 lin((Q(n-i, n), one), (-H, G), (U, s))] for i, s in enumerate(ss)]
    def price(i, j, f):
        return lin((H, one), (U, f[i]), (U, f[j]), (-U, mass(i, j)))
    return G, branches, price


def solve(n, gamma):
    groups = orbits(n)
    w = [Q(len(g)) for g in groups.values()]
    m = len(w)
    unit = (U,)+(Z,)*m
    variables = [(Z,)*(k+1)+(U,)+(Z,)*(m-k-1) for k in range(m)]
    _, branches, price = envelope(n, groups, variables, unit)
    # Policy iteration only chooses rows. All optimality checks are exact.
    v = [U]+[gamma/(n*n)]*m
    def val(p):
        return dot(p, v[:len(p)])
    for _ in range(10):
        f = [min(r, key=val) for r in branches]
        offsets = [int(val(price(i+1, j+1, f)) < val(price(i, j, f))) for i, j in groups]
        affine = [price(i+r, j+r, f)+(Z,)*(m+1-len(price(i+r, j+r, f)))
                  for (i, j), r in zip(groups, offsets)]
        b = [p[0] for p in affine]
        L = [p[1:] for p in affine]
        det, q, y = adjugates(L, b, w)
        equation = lin((-gamma, det), *zip(w, q))
        root = Root(equation, n)
        sign = root.sign
        check(sign(det) > 0 and all(sign(p) > 0 for p in q+y), "sign of Cramer multipliers")
        def subst(p):
            return lin(*zip(p, [det]+q))
        bad = any(sign(subst(minus(u, a))) < 0 for a, choices in zip(f, branches) for u in choices)
        bad |= any(sign(subst(minus(price(i+1-r, j+1-r, f), p))) < 0
                   for (i, j), r, p in zip(groups, offsets, affine))
        if not bad:
            break
        v = [U]+[evaluate(p, root.lo)/evaluate(det, root.lo) for p in q]
    else:
        raise ArithmeticError("policy did not stabilize")
    for qi, p in zip(q, affine):
        check(qi == times_t(subst(p)), "primal resolvent")
    for j, col in enumerate(zip(*L)):
        check(minus(y[j], times_t(lin(*zip(col, y)))) == lin((w[j], det)), "dual resolvent")
    check(sign(minus(times_t(lin(*zip(b, y))), lin((gamma, det)))) == 0, "Farkas bound")
    ff = [subst(p) for p in f]
    _, _, real_price = envelope(n, groups, q, det)
    d = [[real_price(i, j, ff) for j in range(n+1)] for i in range(n+1)]
    rational_bracket(n, gamma, root, det, q, y, L, b, w)
    return root, det, q, y, d, [r.index(a) for a, r in zip(f, branches)], offsets


# Distances are polynomial numerators over a common, positive denominator.
# For an algebraic tariff, order in the selected real embedding is certified
# exclusively by polynomial division and rational interval bounds.
def validate(n, gamma, d, one, sign, q=None, line=None, invariant=True):
    idx, nodes = range(n+1), range(2*n+2)
    off = n+1
    def largest(seq):
        a = (Z,)
        for b in seq:
            if sign(minus(b, a)) > 0:
                a = b
        return a

    def along(i, j):
        if line is not None:
            return (abs(line[i]-line[j]),)
        return largest(minus(d[u][k], d[v][k])
                       for k in idx for u, v in ((i, j), (j, i)))

    A = [[along(i, j) for j in idx] for i in idx]
    matrix = [a+r for a, r in zip(A, d)]+[r+a for a, r in zip(A, d)]
    def le(p, r, msg):
        check(sign(minus(r, p)) >= 0, msg)
    for i, j in product(nodes, repeat=2):
        a = matrix[i][j]
        check(not sign(minus(a, matrix[j][i])) and sign(a) >= 0 and (i != j or not sign(a)), "pseudometric")
        for k in nodes:
            le(a, plus(matrix[i][k], matrix[k][j]), "triangle")
    le(lin((1+gamma, one)), plus(d[0][n], d[n][0]), "premium")
    le(plus(d[0][0], d[n][n]), one, "vertical")
    for i, j in product(idx, repeat=2):
        le(plus(plus(A[0][i], A[i][n]), plus(A[0][j], A[j][n])), one, "broken paths")
        le(lin((gamma*H, one)), d[i][j], "lower")
        le(d[i][j], one, "upper")
        if invariant:
            check(d[i][j] == d[j][i] and not sign(minus(d[i][j], d[n-i][n-j])), "invariance")
    for start, i in product((0, off), range(n)):
        le(matrix[start+i][start+i+1], lin((U/n, one)), "step")
    total, sum_h = (Z,), (Z,)
    qm = dict(zip(orbits(n), q)) if q is not None else {}
    for i, j in cells(n):
        a, b = d[i][j], d[i+1][j+1]
        h = a if sign(minus(a, b)) <= 0 else b
        m = minus(plus(d[i+1][j], d[i][j+1]), plus(a, b))
        sum_h, total = plus(sum_h, h), plus(total, m)
        if q is not None:
            check(not sign(minus(m, qm[orbit(n, i, j)])), "curvature")
            check(not sign(minus(m, times_t(h))), "active minimax row")
            budget = lin((6/(gamma*n), h))
            le(plus(A[i][i+1], largest([minus(a, b), minus(b, a)])), budget, "swap A")
            le(A[j][j+1], budget, "swap B")
    check(total == minus(plus(d[0][n], d[n][0]), plus(d[0][0], d[n][n])), "Stokes")
    if q is not None:
        # Quotient-LP paths with the final vertex grounded. One unit of
        # demand at vertex 0 per j. Edge costs are t H, all tight here.
        for j in range(n):
            z = minus(d[n][j+1], d[n][j])
            potentials = [minus(minus(row[j+1], row[j]), z) for row in d]
            check(not sign(potentials[n]), "ground")
            costs = (Z,)
            for i in range(n):
                u, v = d[i][j], d[i+1][j+1]
                price = times_t(u if sign(minus(u, v)) <= 0 else v)
                check(sign(potentials[i]) >= 0 and sign(price) > 0, "nonnegative flow LP")
                check(not sign(minus(minus(potentials[i], potentials[i+1]), price)), "edge")
                costs = plus(costs, price)
            check(not sign(minus(costs, potentials[0])), "path dual")
    return A, sum_h


def add(row, k, x):
    row[k] = row.get(k, Z)+x
    if not row[k]:
        del row[k]


def routes(n):
    """Unreduced Farkas identities for every individual upper and lower bound."""
    off = n+1
    def wire(v, i, j, x):
        if i != j:
            add(v, tuple(sorted((i, j))), x)
    for i, j in product(range(n+1), repeat=2):
        a, b = i, j+off
        for high in (True, False):
            v = {}
            for end in (0, n):
                c, e = end, off+end
                wire(v, a, c, H)
                wire(v, b, e, H)
                if high:
                    wire(v, c, e, H)
                    paths = ((a, c, b), (c, e, b))
                else:
                    e = off+n-end
                    wire(v, c, e, -H)
                    paths = ((c, a, e), (a, b, e))
                for x, y, z in paths:
                    wire(v, x, z, H)
                    wire(v, x, y, -H)
                    wire(v, y, z, -H)
            check(v == {(a, b): H*2 if high else -U}, "two-route dual identity")


def stokes(n):
    # Horizontal 1-cochain, vertical component zero. Its curl is M.
    # Pair a 2-chain with M, then push the weights back onto edges and vertices.
    for weighted in (False, True):
        edges, vertices, direct = {}, {}, {}
        for i, j in cells(n):
            w = Q(1+i+2*j, n+1) if weighted else U
            add(edges, (i, j), w)
            add(edges, (i+1, j), -w)
            for k, v in (((i, j+1), w), ((i+1, j), w), ((i, j), -w), ((i+1, j+1), -w)):
                add(direct, k, v)
        for (i, j), w in edges.items():
            add(vertices, (i, j+1), w)
            add(vertices, (i, j), -w)
        check(vertices == direct, "weighted Stokes")
        if not weighted:
            check(vertices == {(0, n): U, (n, 0): U, (0, 0): -U, (n, n): -U}, "boundary")


def strings(seq):
    return " ".join(map(str, seq))


def poly(p):
    return "["+strings(p)+"]"


def table(name, rows):
    print(name)
    for row in rows:
        print(" ".join(map(poly, row)))


def grid(n):
    routes(n)
    stokes(n)
    bound, line, weights = mass_lp(n)
    line[n] = H
    d = [[(H+min(a+b, 1-a-b),) for b in line] for a in line]
    print(f"\nn={n} routes={2*(n+1)**2} weighted and unit Stokes PASS")
    print("max sum H", bound, "all four margins, coordinates", strings(line))
    print("mass dual", " ".join(f"{name}={v}" for name, v in weights.items()))
    print("cell representatives", " ".join(f"{a},{b}" for a, b in orbits(n)))
    for g in GAPS:
        _, mass = validate(n, g, d, (U,), lambda p: (p[0] > 0)-(p[0] < 0), line=line)
        check(mass == (bound,), "mass primal extension")
        # Opposite quantifier: maximize over metrics as well as cells.
        # Two adjacent triangle inequalities bound M by 2/n and H >= g/2.
        points = [min(Q(i, n), H) for i in range(n+1)]
        peak = [[(g*H+abs(x-z),) for z in points] for x in points]
        validate(n, g, peak, (U,), lambda p: (p[0] > 0)-(p[0] < 0), line=points, invariant=False)
        m00 = peak[1][0][0]+peak[0][1][0]-peak[0][0][0]-peak[1][1][0]
        check(m00 == 2*U/n and peak[0][0] == peak[1][1] == (g*H,), "peak dual tight")
        print(f"gamma={g} maximum over grids and cells={4/(g*n)}")
        r, det, q, y, dstar, policy, endpoints = solve(n, g)
        a, h = validate(n, g, dstar, det, r.sign, q=q)
        check(r.sign(minus(times_t(h), lin((g, det)))) == 0, "minimax primal")
        check(r.lo*n*n > 8*g/7, "uniform bound")
        check(r.lo*bound >= g and (n == 2 or r.lo*bound > g), "mass vs joint")
        if n == 2:
            check(r.lo == r.hi == 2*g/5 and bound == 5*H, "Door 8A")
        else:
            # Rational root theorem: any rational root has denominator <= |leading|.
            # Exclude all rational roots in the isolating interval by Farey spacing.
            k = abs(int(r.p[-1]))
            near = ((r.lo+r.hi)*H).limit_denominator(k)
            check((r.hi-r.lo)*k*k < 1 and not r.lo <= near <= r.hi, "irrationality")
        print(f"gamma={g} p={poly(r.p)} root=[{r.lo},{r.hi}]")
        print("normalized n^2 t/gamma times 10^7, floor", (r.lo*n*n*10**7)//g)
        check((r.lo*n*n*10**7)//g == (r.hi*n*n*10**7)//g, "display digits")
        print("boundary branches", strings(policy), "diagonal choices", strings(endpoints))
        print("common denominator", poly(det))
        table("primal cross d", dstar)
        table("primal A=B", a)
        table("primal M and dual y by orbit", [q, y])
        print("sum H at joint optimum", poly(h), "/denominator; all signs and dual gap PASS")


def rational_bracket(n, g, r, det, q, y, L, b, w):
    # In addition to the root certificate, certify the rational lower endpoint
    # by a fixed-t LP and build a rational feasible upper endpoint.
    t = r.lo
    den = evaluate(det, t)
    Y = [evaluate(a, t)/den for a in y]
    check(min(Y) > 0 and all(v-t*dot(Y, col) == weight
          for v, col, weight in zip(Y, zip(*L), w)), "fixed-t dual coefficients")
    cap = t*dot(Y, b)
    check(cap < g or cap == g and r.lo == r.hi, "fixed-t dual RHS")
    z = [(evaluate(a, t)*g/(den*cap),) for a in q]
    groups = orbits(n)
    G, branches, price = envelope(n, groups, z, (U,))
    f = [min(row) for row in branches]
    d = [[price(i, j, f) for j in range(n+1)] for i in range(n+1)]
    check(G == (g,), "normalized curvature")
    validate(n, g, d, (U,), lambda p: (p[0] > 0)-(p[0] < 0))
    ratios = []
    for i, j in cells(n):
        m = d[i][j+1][0]+d[i+1][j][0]-d[i][j][0]-d[i+1][j+1][0]
        ratios.append(m/min(d[i][j][0], d[i+1][j+1][0]))
    top = max(ratios)
    check(t <= top and (top-t)*10**16 < 1, "rational LP enclosure")
    print("rational LP lower", t, "dual RHS", cap, "primal upper", top)


def continuum(g, n=192):
    """Midpoint iteration, then certify the continuous operator by a residual.
    Entries represent a density constant on each square. All common
    denominators are cleared before the O(n^2) loop.
    """
    a, b = g.numerator, g.denominator
    p = [[1]*n for _ in range(n)]
    for step in range(12):
        sums = list(map(sum, p))
        total = sum(sums)
        check(min(map(min, p)) > 0 and max(map(max, p))*n*n <= 2*total, "density range")
        check(all(p[i][j] == p[j][i] == p[n-1-i][n-1-j] for i, j in cells(n)), "density symmetry")
        # den = 4 n b total. At x=(2i+1)/(2n), S = g*(2*prefix+row)/(2*total).
        den = 4*n*b*total
        prefix = 0
        f = []
        for i, row in enumerate(sums):
            twice = 2*prefix+row
            f.append(min(2*(2*i+1)*b*total, n*((b-a)*total+a*twice),
                         2*(2*n-2*i-1)*b*total+2*n*a*(twice-total)))
            prefix += row
        col = [0]*n
        result = []
        for i, row in enumerate(p):
            # four times the SW prefix, with the last row and column half included
            acc, out = 0, []
            for j, value in enumerate(row):
                chunk = 2*col[j]+value
                out.append(den//2+f[i]+f[j]-n*a*(2*acc+chunk))
                acc += chunk
                col[j] += value
            result.append(out)
        check(min(map(min, result))*2 >= den and max(map(max, result)) <= den, "D range")
        if step != 11:
            p = [[(v*10**10)//den for v in row] for row in result]
    mass = sum(map(sum, result))
    r = Q(mass, n*n*den)
    err = Q(max(abs(result[i][j]*total-mass*p[i][j]) for i, j in cells(n)), den*total)
    # A prefix rectangle cuts <= 2n cells. Two switch lines per axis
    # affect <= 4n more. Integral midpoint error there <= h^3 / 2 each.
    radius = 10*(err+Q(3, n*n))
    check(radius < Q(1, 1000) and r-radius > H, "continuum residual")
    lo, hi = g/(r+radius), g/(r-radius)
    scale = 10**6
    def floor(x):
        return (scale*x.numerator)//x.denominator
    print(f"continuum g={g} n={n} r={r} midpoint-error={err}")
    print(f"10^6 n^2 t limit in [{floor(lo)},{-floor(-hi)}]"
          f" normalized by g in [{floor(lo/g)},{-floor(-hi/g)}]")


def saturation():
    # All vertices of the bounded cone section: singleton ranks a,b, total u.
    # Equalities among the five nontrivial bounding planes in R^3.
    planes = [(1, 0, 0, 0), (0, 1, 0, 0), (-1, 0, 1, 0), (0, -1, 1, 0),
              (0, 0, -1, -1), (1, 1, -1, 0)]
    def det(x, y, z):
        return (x[0]*(y[1]*z[2]-y[2]*z[1])-x[1]*(y[0]*z[2]-y[2]*z[0])
                +x[2]*(y[0]*z[1]-y[1]*z[0]))
    vertices = set()
    for active in combinations(planes, 3):
        x, y, z, rhs = zip(*active)
        d = det(x, y, z)
        if d:
            v = Q(det(rhs, y, z), d), Q(det(x, rhs, z), d), Q(det(x, y, rhs), d)
            if all(dot(row[:3], v) >= row[-1] for row in planes):
                vertices.add(v)
    check(vertices == {(0, 0, 0), (1, 0, 1), (0, 1, 1), (1, 1, 1)}, "all vertices")
    rank = (0, 1, 1, 1)
    check(rank[3] == max(v[2] for v in vertices) and rank[1]+rank[2] > rank[3], "extreme total")
    check(all(rank[i | j]+rank[i & j] <= rank[i]+rank[j] for i, j in cells(4)), "submodular")
    print("B2 polytope vertices (0,0,0) (1,0,1) (0,1,1) (1,1,1); last extreme nonmodular maximum")

    # Exhaust all half-integral B3 functions between zero and cardinality,
    # allowing any total. No monotonicity or submodularity filter.
    sets = range(8)
    cap = tuple(2*z.bit_count() for z in sets)
    tested = valid = tight = 0
    for mu in product(*(range(c+1) for c in cap)):
        tested += 1
        if any(mu[i | j] > mu[i]+mu[j] for i, j in cells(8)):
            continue
        valid += 1
        if mu[7] == cap[7]:
            tight += 1
            check(mu == cap and all(mu[i]+mu[7-i] == mu[7] for i in sets), "squeeze")
            check(all(mu[i | j]+mu[i & j] == mu[i]+mu[j] for i, j in cells(8)), "modular")
    check(tight == 1 and valid > tight, "unique tight table")
    print(f"B3 half-step tables={tested} subadditive={valid} tight={tight}")
    # Arbitrary signed complement coordinates in quarters.
    count = 0
    for i, j, a, b in product(range(-5, 8), repeat=4):
        if i <= a and j <= b and a+b <= i+j:
            check((i, j) == (a, b), "signed squeeze")
            count += 1
    check(count == 13**2, "signed cases")
    print(f"complement tests={13**4} signed feasible={count}")
    for masks, goal in (((1, 2, 4, 8), 4), ((3, 4, 8), 2)):
        delta = [sum((i & m).bit_count() % 2 for m in masks) for i in range(16)]
        check(all(delta[1 << j] == 1 for j in range(4)) and delta[-1] == goal, "parity")
        for i, j in cells(16):
            check(delta[i ^ j] <= delta[i]+delta[j], "xor subadditivity")
            if goal == 4:
                check(delta[i]+delta[j] == delta[i | j]+delta[i & j], "B4")
    print("B4 independent/shared parity totals 4/2; all 256 modular pairs in tight case")


def displacement():
    # 2*atanh(z) = log(m), with positive terms and a geometric tail.
    cases = {Q(a, b) for b in range(1, 25) for a in range(b+1, b+25)}
    cases.update(1+Q(1, 2**k) for k in (8, 16, 32, 64))
    for m in sorted(cases):
        z = (m-1)/(m+1)
        lower = (m-1)**2/(2*m)
        check(0 < z < 1 and m-1-2*z/(1-z*z) == lower > 0, "geometric bound")
        partial, power, previous = Z, 2*z, 2*z/(1-z*z)
        for k in range(12):
            partial += power/(2*k+1)
            power *= z*z
            upper = partial+power/((2*k+3)*(1-z*z))
            check(partial < upper <= previous, "nested log enclosure")
            check(lower <= m-1-upper < m-1-partial <= lower*(2*m/(m+1)), "squeeze")
            previous = upper
    print(f"displacement cases={len(cases)} 12 log brackets each; 1+2^-64 included")
    print("Delta/lower in [1,2m/(m+1)], excess at m=1+2^-64 <= 1/(2^65+1)")


def main():
    print("Exact projected certificates. Polynomial coefficients in ascending order.")
    print("A and B are within-row tables. M and y use orbit order. All gaps checked.")
    for n in SIZES:
        grid(n)
    print()
    for g in GAPS:
        continuum(g)
    saturation()
    displacement()
    print("PASS 24 minimax pairs, 24 mass pairs, 4 continuum enclosures, saturation, displacement")


if __name__ == "__main__":
    main()

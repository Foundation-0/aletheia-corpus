"""Independent finite tests. Only the Python standard library and exact numbers.

No Lean data or other scripts are read. LPs concern projected necessary
inequalities for wire prices, not the full monoid of array constructions.
"""
from fractions import Fraction as Q
from itertools import combinations, product


def check(condition, label):
    if not condition:
        raise ArithmeticError(label)


def rank(rows):
    rows = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[r] = rows[r], rows[pivot]
        d = rows[r][j]
        rows[r] = [a / d for a in rows[r]]
        for i in range(r + 1, len(rows)):
            t = rows[i][j]
            if t:
                rows[i] = [x - t * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


def tensor_test():
    # Crossing and SWAP differ by an output index convention. Test all entries.
    for k in (1, 2, 3):
        n = 2 ** k
        pairs = list(product(range(n), repeat=2))
        matrix = [[int((a, b) == (d, c)) for a, b in pairs] for c, d in pairs]
        for a, b, c, d in product(range(n), repeat=4):
            cross = int(a == c and b == d)
            check(cross == matrix[d * n + c][a * n + b], "swap rotation")
        check(rank(matrix) == n * n, "swap invertibility")
        print(f"k={k} swap rank={n*n}")

    # k=1, delta=1/4, C=5. Diagonals and family cardinality are <=1.
    # ab or cd >=2 requires theta>=3/4, bc or da >=2 requires theta<=1/4.
    # The largest perimeter dimension is floor(2^(5/4))=2.
    check(2**5 < 3**4 and 2 < 2**4, "bond bounds")
    # Zero padding covers every smaller bond, including 0. Each nonzero
    # network is H(a,b)K(c,d) or H(b,c)K(d,a) with Boolean inner factors.
    bits = list(product((0, 1), repeat=4))
    factors = {tuple(sum(a[2*i+t] * b[2*j+t] for t in (0, 1))
                     for i, j in product((0, 1), repeat=2)) for a, b in product(bits, repeat=2)}
    target = tuple(int(a == c and b == d) for a, b, c, d in bits)
    families = set()
    for h, g in product(factors, repeat=2):
        for shift in (0, 1):
            families.add(tuple(h[2*x[shift]+x[shift+1]] * g[2*x[shift+2]+x[(shift+3) % 4]]
                               for x in bits))
    eps = Q(1, 32)
    for f in families:
        # For ANY integer Z with ||Z-t f||_inf<=eps, every integer minor
        # Z_i f_j - Z_j f_i is bounded by eps*(|f_i|+|f_j|)<1. Thus
        # nearSpan_Q({f})=Q f, with no bound on t or recombination weights.
        if not any(f):
            check(eps < 1 and any(target), "empty family or zero generator")
            continue
        check(2 * max(map(abs, f)) * eps < 1, "integer-minor bound")
        check(rank([target, f]) == 2, "thin family contains crossing")
    check((1,)*16 in families, "constant square")
    check(all(abs(Q(x)-Q(1, 2)) <= Q(1, 2) for x in target), "large-error control")
    # NearSpan need not be ordinary span. At this threshold the added
    # integer vector and (2,1) generate the entire two-dimensional space.
    check(rank([(2, 1), (1, 0)]) == 2 and
          max(abs(Q(t, 3)-v) for t, v in zip((2, 1), (1, 0))) == Q(1, 3),
          "rounding enlarges span")
    print(f"thin k=1 delta=1/4 C=5 factors={len(factors)} distinct squares={len(families)}"
          " plus empty family: all excluded; epsilon=1/2 admits crossing")


# Sparse rational vectors and an exact weak-duality certificate, Ax<=b.
def combine(*terms):
    result = {}
    for weight, row in terms:
        for key, value in row.items():
            result[key] = result.get(key, Q(0)) + weight * value
    return {k: v for k, v in result.items() if v}


def dot(row, point):
    return sum((v * point[k] for k, v in row.items()), Q(0))


def upper_bound(rows, objective, dual):
    check(all(y >= 0 for y in dual.values()), "dual signs")
    total = combine(*[(y, rows[i][0]) for i, y in dual.items()])
    check(total == objective, "dual coefficient identity")
    return sum(y * rows[i][1] for i, y in dual.items())


def certify(rows, point, objective, dual, expected):
    check(all(dot(a, point) <= b for a, b in rows), "primal feasibility")
    bound = upper_bound(rows, objective, dual)
    check(dot(objective, point) == bound == expected, "zero duality gap")


def cycle_lp():
    # One bit per opposite pair on a cycle. Four variables split the two
    # demands along their two simple paths. Opposite edges share a budget.
    paths = [(0, 1), (2, 3), (1, 2), (3, 0)]
    rows = []
    for edge in range(4):
        row = {i: 1 for i, path in enumerate(paths) if edge in path}
        row[("u", "v")[edge % 2]] = -1
        rows.append((row, 0))
    for i in (0, 2):
        rows.append(({i: -1, i+1: -1}, -1))
    point = {i: Q(1, 2) for i in range(4)}
    point.update(u=1, v=1)
    rows.extend(({k: -1}, 0) for k in point)
    dual = {i: Q(1, 2) if i < 4 else 1 for i in range(6)}
    certify(rows, point, {"u": -1, "v": -1}, dual, -2)
    print("C4 fractional routing min u+v=2 vs budget 1; dual gap=0")


def wire_lp(n):
    # Vertices 0..n on row A and offset..offset+n on B. Continuous LP,
    # unrestricted variables, explicit nonnegative prices and triangles.
    offset = n + 1
    nodes = range(2 * offset)
    point, rows = {}, []

    def wire(i, j):
        return {} if i == j else {tuple(sorted((i, j))): Q(1)}

    def add(row, b=0):
        rows.append((row, Q(b)))
        return len(rows)-1

    def cross(i, j):
        return wire(i, offset+j)

    for i, j in combinations(nodes, 2):
        if i // offset == j // offset:
            d = Q(j-i, 2*n)
        else:
            # Half plus half the mismatch probability of two Bernoulli bits.
            u, v = Q(i, n), Q(j-offset, n)
            d = (1+u+v-2*u*v)/2
        point[i, j] = d
        add(combine((-1, wire(i, j))))
    tri = {}
    for i, j, k in product(nodes, repeat=3):
        tri[i, j, k] = add(combine((1, wire(i, k)), (-1, wire(i, j)), (-1, wire(j, k))))
    vertical = add(combine((1, cross(0, 0)), (1, cross(n, n))), 1)
    paths = {}
    for i, j in product(range(offset), repeat=2):
        paths[i, j] = add(combine((1, wire(0, i)), (1, wire(i, n)),
                                  (1, wire(offset, offset+j)), (1, wire(offset+j, offset+n))), 1)
    for start, i in product((0, offset), range(n)):
        add(wire(start+i, start+i+1), Q(1, n))
    # Maximize the two crossing prices. Use four half-weight triangles,
    # the vertical budget and the same-row budget as the dual certificate.
    diag = combine((1, cross(0, n)), (1, cross(n, 0)))
    dual = {vertical: 1, paths[0, 0]: 1}
    for i, j in ((0, n), (n, 0)):
        for mid in (j, offset+i):
            dual[tri[i, mid, offset+j]] = Q(1, 2)
    certify(rows, point, diag, dual, Q(2))

    # Two endpoint routes give 2*d_ij <= vertical + both broken paths.
    # Repeated triangle indices at endpoints must accumulate multiplicity.
    for i, j in product(range(offset), repeat=2):
        weights = {vertical: Q(1, 2), paths[i, j]: Q(1, 2)}
        for end in (0, n):
            for index in (tri[i, end, offset+j], tri[end, offset+end, offset+j]):
                weights[index] = weights.get(index, 0) + Q(1, 2)
        check(upper_bound(rows, cross(i, j), weights) == 1, "both endpoint routes")

    # Fix gamma=1 in this relaxation. Maximize -t, t=x/log(2), with
    # each mixed difference <=2t. Summing the cells gives the dual.
    gamma = Q(1)
    rho = 6 / (gamma*n)
    gap = add(combine((-1, diag)), -(1+gamma))
    metric = rows.copy()
    dual = {gap: Q(1, 2*n*n), vertical: Q(1, 2*n*n)}
    t = gamma / (2*n*n)
    point["t"] = t
    add({"t": -1})
    sharp = []
    for i, j in product(range(n), repeat=2):
        a, b = dot(cross(i, j), point), dot(cross(i+1, j+1), point)
        h = min(a, b)
        check(gamma/2 <= h <= 2 and 3*Q(1, n) <= h*rho, "cell scale")
        check(dot(wire(i, i+1), point) + abs(a-b) <= h*rho and
              dot(wire(offset+j, offset+j+1), point) <= h*rho, "local price hypotheses")
        mixed = combine((1, cross(i, j+1)), (-1, cross(i, j)),
                        (-1, cross(i+1, j+1)), (1, cross(i+1, j)))
        cell = add(combine((1, mixed), (-2, {"t": 1})))
        sharp.append(({"t": -h}, -dot(mixed, point)))
        dual[cell] = Q(1, 2*n*n)
    certify(rows, point, {"t": -1}, dual, -t)
    check(t == gamma**3*rho**2 / 72, "constant after cancelling log 2")
    better = metric + [({"t": -1}, Q(0))]
    for cell in range(n*n):
        row, rhs = rows[len(metric)+1+cell]
        better.append((combine((1, row), (1, {"t": 1})), rhs))
    certify(better, dict(point, t=2*t), {"t": -1},
            {k: 2*v for k, v in dual.items()}, -2*t)
    check(2*t == gamma**3*rho**2 / 36, "two-route improvement")
    # This optimizer is deliberately only for the relaxed inequalities.
    check(dot(diag, point) > Q(1) and any(
        Q(1, n*n) > min(dot(cross(i, j), point), dot(cross(i+1, j+1), point))*t
        for i, j in product(range(n), repeat=2)), "sharper local bound distinguishes relaxation")
    # With distances fixed, the stronger constraint is linear again.
    # At the corner the mixed difference is 1/n^2 and h=1/2.
    strong = Q(2, n*n)
    certify(sharp, {"t": strong}, {"t": -1}, {0: 2}, -strong)
    print(f"wire LP n={n} max diagonal=2 gamma=1 rho={rho} min x/log(2)={t} two-route={2*t}"
          f" stronger fixed-distance min={strong}; dual gaps=0")

    if n == 2:
        # Free distances. Prove sum H <= 5/2 by an LP, with
        # H_ij <= both main-diagonal prices of each cell.
        # Since sum mixed >=1, the sharper minimax t is at least 2/5.
        witness = point.copy()
        witness[1, offset+1] = Q(4, 5)
        objective, certificate = {}, {vertical: 2, paths[1, 1]: Q(1, 2)}
        for i, j in product(range(n), repeat=2):
            key = ("h", i, j)
            objective[key] = 1
            ends = [cross(i, j), cross(i+1, j+1)]
            witness[key] = min(dot(row, witness) for row in ends)
            for r, row in enumerate(ends):
                idx = len(metric)
                metric.append((combine((1, {key: 1}), (-1, row)), Q(0)))
                certificate[idx] = Q(int(i == r)) if i == j else Q(1, 2)
            mixed = combine((1, cross(i, j+1)), (1, cross(i+1, j)), (-1, ends[0]), (-1, ends[1]))
            check(dot(mixed, witness) == Q(2, 5)*witness[key], "joint sharp cell optimum")
        for end in (0, 2):
            certificate[tri[1, end, offset+end]] = Q(1, 2)
            certificate[tri[end, offset+end, offset+1]] = Q(1, 2)
        certify(metric, witness, objective, certificate, Q(5, 2))
        check(upper_bound(metric, combine((-1, diag), (1, rows[vertical][0])),
                          {gap: 1, vertical: 1}) == -1, "mixed sum lower bound")
        print("n=2 free distances sharp minimax t=2/5 via max sum H=5/2; dual gap=0")


def flag_square():
    # A finite common coordinate space with atoms of mass 1/2. Each
    # selected parity exchanges two flag values 0 and 2. This models the
    # joint-law integral and square, not the exponential source marginals.
    for masks in ((1, 2, 4, 8), (3, 4, 8)):
        def flag(z):
            return tuple(v for m in masks for v in
                         ((2, 0) if (z & m).bit_count() % 2 else (0, 2)))

        values = [flag(z) for z in range(16)]
        delta, d2 = {}, {}
        for i, j in product(range(16), repeat=2):
            diffs = [a-b for a, b in zip(values[i], values[j])]
            # Integral over t>0 of (a-b-t)_+ is (a-b)_+^2 / 2.
            integral = sum(Q(max(u, 0)**2, 4) for u in diffs)
            d2[i, j] = sum(Q(u*u, 2) for u in diffs)
            check(d2[i, j] == 4*integral, "squared flag distance")
            check(delta.setdefault(i ^ j, integral) == integral, "XOR invariance")
        for z, w in product(range(16), repeat=2):
            a, b, c, d = 0, z, z ^ w, w
            sides = d2[a, b]+d2[b, c]+d2[c, d]+d2[d, a]
            diagonals = d2[a, c]+d2[b, d]
            check(sides >= diagonals == 8*delta[c], "four point inequality")
            check(sides == 8*(delta[z]+delta[w]), "four point cancellation")
        check(all(delta[1 << i] == 1 for i in range(4)), "singleton masses")
        check(delta[15] == (4 if len(masks) == 4 else 2), "total witness")
    # The ordinary graph metric on a square has sides 1 and diagonals 2.
    # Squaring it need not give a subadditive displacement.
    dist = lambda x, y: (x ^ y).bit_count()
    check(all(dist(a, c) <= dist(a, b)+dist(b, c) for a, b, c in product(range(4), repeat=3)),
          "Hamming metric")
    check(dist(0, 3)**2 + dist(1, 2)**2 > 4*dist(0, 1)**2, "four point negative control")
    print("flags: 512 XOR squares, singleton caps=1 totals=4 or 2; ordinary metric fails")


def saturation():
    # On B2 fix d(empty)=0, d(full)=1. The monotone submodular slice has
    # 0<=a,b<=1 and a+b>=1. Enumerate all intersections of active lines.
    rows = [((1, 0), 1), ((0, 1), 1), ((-1, 0), 0), ((0, -1), 0), ((-1, -1), -1)]
    vertices = set()
    for ((a, b), c), ((d, e), f) in combinations(rows, 2):
        det = a*e-b*d
        if det:
            x, y = Q(c*e-b*f, det), Q(a*f-c*d, det)
            if all(u*x+v*y <= w for (u, v), w in rows):
                vertices.add((x, y))
    check(vertices == {(0, 1), (1, 0), (1, 1)}, "normalized submodular vertices")
    check((1, 1) in vertices and 1+1 != 1, "nonmodular extreme point")
    print("B2 normalized vertices (0,1) (1,0) (1,1); last is nonmodular")

    # B4 with D=1. No submodularity assumed. For each complementary pair
    # the constraints d(X)<=|X|, d(Y)<=|Y|, 4<=d(X)+d(Y) force both caps.
    full = 15
    cap = {i: Q(i.bit_count()) for i in range(16)}
    for i in cap:
        j = i ^ full
        check(cap[i]+cap[j] == 4 and 4-cap[j] == cap[i], "complement squeeze")
        for k in cap:
            check(cap[i ^ k] <= cap[i]+cap[k], "symmetric difference")
            check(cap[i | k]+cap[i & k] == cap[i]+cap[k], "modular identity")
    check(min(cap[i] for i in cap if i) > 0, "nontrivial rank")

    # Extra coordinates model short and full matrix evaluations. A capped
    # point dominates any mean only in the reverse implication tested below.
    # Both stages are nontrivial, with ties on the top-displacement face.
    grid = [Q(i, 2) for i in range(3)]
    candidates = [(scale, a, b, c, d) for scale, a, b, c, d in product(grid, repeat=5)
                  if a+b <= 1 and c+d <= 1 and a+c <= Q(3, 2)]
    # Short evaluations include scale*cap(full) so a dominating average
    # forces maximal displacement for every member. Then select a, then b.
    def short(w):
        return (4*w[0], w[1], w[2])

    def all_values(w):
        return short(w) + w[3:]

    def dominates(x, u, v, project):
        return all(2*a <= b+c for a, b, c in zip(project(x), project(u), project(v)))

    face = [w for w in candidates if w[0] == 1]
    first = max(face, key=short)
    fibre = [w for w in face if short(w) == short(first)]
    second = max(fibre, key=all_values)
    check(len(face) > len(fibre) > 1 and second == (1, 1, 0, Q(1, 2), Q(1, 2)), "two stages")
    counts = [0, 0]
    for u, v in product(candidates, repeat=2):
        for stage, project in enumerate((short, all_values)):
            if dominates(second, u, v, project):
                counts[stage] += 1
                check(project(u) == project(v) == project(second), "mean rigidity")
    check(counts == [len(fibre)**2, 1], "exhaustive rigidity counts")
    print(f"B4 D=1 all 256 identities; toy mean test {len(candidates)**2} pairs,"
          f" short/full dominating pairs={counts}")


def main():
    tensor_test()
    cycle_lp()
    for n in (1, 2, 3, 8):
        wire_lp(n)
    flag_square()
    saturation()
    print("PASS finite certificates only")


if __name__ == "__main__":
    main()

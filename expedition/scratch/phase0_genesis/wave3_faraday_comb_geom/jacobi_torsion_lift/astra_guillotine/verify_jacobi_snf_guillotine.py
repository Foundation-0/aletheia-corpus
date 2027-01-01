#!/usr/bin/env python3
"""Independent integer audit. No file inputs, random state or external packages."""
from collections import Counter
from itertools import combinations, product
from math import gcd, prod


def check(test, *context):
    if not test:
        raise ArithmeticError(context)


def same(actual, expected, *context):
    if actual != expected:
        raise ArithmeticError((*context, "got", actual, "expected", expected))


def smith(matrix):
    """Return nonzero integer Smith factors, including units.

    Work in the trailing rectangle. A remainder gives a smaller pivot.
    With the column cleared, multiples in the pivot row can be cleared
    without altering the trailing rectangle. If the pivot still does not
    divide the rectangle, feed an offending row into the pivot row.
    """
    a = [list(row) for row in matrix]
    if not a:
        return ()
    h, w = len(a), len(a[0])
    out = []
    for k in range(min(h, w)):
        if not a[k][k]:
            start = next(((i, j) for i in range(k, h) for j in range(k, w)
                          if a[i][j]), None)
            if start is None:
                break
            i, j = start
            a[i], a[k] = a[k], a[i]
            if j != k:
                for row in a:
                    row[k], row[j] = row[j], row[k]
        while True:
            top = a[k]
            d = top[k]
            for i in range(k + 1, h):
                row = a[i]
                if row[k]:
                    q, r = divmod(row[k], d)
                    row[k] = r
                    for j in range(k + 1, w):
                        row[j] -= q * top[j]
                    if r:
                        a[i], a[k] = top, row
                        break
            else:
                # All entries below d vanish. A column subtraction now
                # affects only the top entry of the changed column.
                if abs(d) != 1:
                    bad = next((j for j in range(k + 1, w) if top[j] % d), None)
                    if bad is None:
                        i = next((i for i in range(k + 1, h)
                                  if any(x % d for x in a[i][k + 1:])), None)
                        if i is not None:
                            for j in range(k + 1, w):
                                top[j] += a[i][j]
                            continue
                    else:
                        top[bad] %= d
                        for row in a:
                            row[k], row[bad] = row[bad], row[k]
                        continue
                # Omit clearing the pivot row and changing its sign.
                # Subsequent operations read only the trailing rectangle.
                out.append(abs(d))
                break
    check(all(y % x == 0 for x, y in zip(out, out[1:])), "Smith chain", out)
    return tuple(out)


def sub(a, rows, cols=None):
    if cols is None:
        cols = rows
    return [[a[i][j] for j in cols] for i in rows]


def det(a):
    """Laplace expansion, used only on small independent test cases."""
    if not a:
        return 1
    return sum((-1)**j * x * det([r[:j] + r[j+1:] for r in a[1:]])
               for j, x in enumerate(a[0]) if x)


def self_test():
    # Gcds of all minors, including a divisibility repair, singular and
    # rectangular cases, prime powers and >128-bit input.
    examples = [[], [[]], [[6, 0], [0, 10]], [[0, 0], [0, 0]],
                [[2**170, 0, 7], [0, 5**84, 0], [0, 0, 0]],
                [[8, 6, 2, 0], [4, 6, -8, 2], [2, 0, 0, 4]]]
    for flat in product((-4, 0, 6), repeat=6):
        examples.append([flat[:3], flat[3:]])
    for a in examples:
        inv = smith(a)
        m, n = len(a), len(a[0]) if a else 0
        for k in range(1, min(m, n) + 1):
            g = gcd(*(det(sub(a, r, c)) for r in combinations(range(m), k)
                      for c in combinations(range(n), k)))
            same(g, prod(inv[:k]) if k <= len(inv) else 0, "minor gcd", a, k)
        same(smith(zip(*a)), inv, "transpose", a)
    print("Smith self-test via all minors and transpose", len(examples))


def away(d, m):
    """Largest divisor of positive d coprime to m, even for composite m."""
    while (f := gcd(d, m)) != 1:
        d //= f
    return d


def local(inv, m):
    return tuple(t for d in inv if (t := away(d, m)) > 1)


def valuations(d):
    powers = {}
    p = 2
    while p*p <= d:
        while d % p == 0:
            powers[p] = powers.get(p, 0) + 1
            d //= p
        p += 1
    if d > 1:
        powers[d] = 1
    return powers


def rank_mod(matrix, p):
    pivots = {}
    for source in matrix:
        row = [x % p for x in source]
        for j in range(len(row)):
            c = row[j]
            if c:
                if j not in pivots:
                    u = pow(c, -1, p)
                    pivots[j] = [(v*u) % p for v in row]
                    break
                row = [(x-c*y) % p for x, y in zip(row, pivots[j])]
    return len(pivots)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def partition(n, mask):
    return tuple(indices(mask)), tuple(indices(((1 << n) - 1) ^ mask))


def transpose(a):
    return [list(row) for row in zip(*a)]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def multiply(a, b):
    bt = transpose(b)
    return [[dot(x, y) for y in bt] for x in a]


def weighing(a, m, symmetry=None):
    """Check the full Gram matrix exactly, and the indicated symmetry."""
    n = len(a)
    check(all(len(row) == n for row in a), "not square")
    columns = transpose(a)
    ternary = all(x in (-1, 0, 1) for col in columns for x in col)
    masks = []
    for i, col in enumerate(columns):
        if symmetry is not None:
            same(col, [symmetry*v for v in a[i]], "symmetry", i)
        same(dot(col, col), m, "weight", i)
        if ternary:
            support = sum(1 << j for j, x in enumerate(col) if x)
            negative = sum(1 << j for j, x in enumerate(col) if x < 0)
            for j, (other, signs) in enumerate(masks):
                common = support & other
                opposite = common & (negative ^ signs)
                same(common.bit_count(), 2 * opposite.bit_count(), "orthogonality", i, j)
            masks.append((support, negative))
        else:
            for j in range(i):
                same(dot(col, columns[j]), 0, "orthogonality", i, j)


def character(p):
    squares = {i*i % p for i in range(1, p)}
    return [0] + [1 if i in squares else -1 for i in range(1, p)]


def paley(p, border=True):
    sign = character(p)
    a = [[sign[(j-i) % p] for j in range(p)] for i in range(p)]
    if border:
        for row in a:
            row.append(1)
        a.append([sign[-1]] * p + [0])
    return a


def polar(p, k, kind):
    """First-nonzero-one projective points, lexicographic order.

    Consecutive hyperbolic pairs. For Q- replace the last pair by the
    norm of a quadratic field extension. Names use vector dimension 2k.
    """
    dim = 2*k
    t = dim - 2 if kind == "Q-" else dim
    if p != 2:
        nonsquare = character(p).index(-1)

    def quad(x):
        q = sum(x[i]*x[i+1] for i in range(0, t, 2))
        if kind == "Q-":
            a, b = x[-2:]
            q += a*a + a*b + b*b if p == 2 else a*a - nonsquare*b*b
        return q % p

    def functional(x):
        coeff = []
        for i in range(0, t, 2):
            coeff.extend((-x[i+1] if kind == "W" else x[i+1], x[i]))
        if kind == "Q-":
            a, b = x[-2:]
            coeff.extend((b, a) if p == 2 else (2*a, -2*nonsquare*b))
        return coeff

    pts = []
    for i in reversed(range(dim)):
        for tail in product(range(p), repeat=dim-i-1):
            x = (0,)*i + (1,) + tail
            if kind == "W" or quad(x) == 0:
                pts.append(x)
    if kind == "W":
        expected = (p**dim-1) // (p-1)
    else:
        s = 1 if kind == "Q+" else -1
        expected = (p**k-s)*(p**(k-1)+s) // (p-1)
    same(len(pts), expected, "point count", p, k, kind)
    raw = [[dot(f, y) % p for y in pts] for f in map(functional, pts)]
    check(all(row[i] == 0 for i, row in enumerate(raw)), "diagonal", kind)
    return pts, raw


def lift(raw, values):
    return [[values[v] for v in row] for row in raw]


def towers():
    matrices = {}
    for p, k in ((2, 2), (3, 1), (3, 2), (3, 3), (5, 2), (7, 2)):
        for kind in ("W", "Q+", "Q-"):
            tag = (kind, 2*k, p)
            pts, raw = polar(p, k, kind)
            if not pts:
                same(tag, ("Q-", 2, 3), "empty quadric")
                print(tag, "empty, rank 0")
                continue
            expected = p**(2*k - (1 if kind == "W" else 2))
            same(rank_mod(raw, p), 2*k, tag, "raw rank")
            centered = lift(raw, [x if 2*x <= p else x-p for x in range(p)])
            if p != 3:
                norms = sorted({dot(x, x) for x in centered})
                off = next(((i, j, v) for i, x in enumerate(centered)
                            for j in range(i) if (v := dot(x, centered[j]))), None)
                check(off and (p == 2 or len(norms) > 1), tag, "centered")
                print(tag, "centered norms", norms, "row correlation", off)
                if tag == ("W", 4, 5):
                    same(norms, [125, 275, 305, 311, 314, 320], tag)
                if tag == ("Q+", 4, 5):
                    same(norms, [25, 49, 55, 58, 61, 64, 67], tag)
            if p == 2:
                continue
            chi = character(p)
            a = lift(raw, chi)
            eps = chi[-1] if kind == "W" else 1
            weighing(a, expected, eps)
            if p == 3:
                same(a, centered, tag)
                matrices[kind, 2*k] = a
            print(tag, "character order", len(pts), "square scalar", eps*expected,
                  "rank mod p", rank_mod(a, p) if p != 3 else 2*k)
    return matrices


def five_test(a):
    """Independent check of the companion's reduced-support criterion."""
    n = len(a)
    if n in (4, 5, 6):
        return (all(a[i][j] for i, j in combinations(range(n), 2))
                and sum(a[i][j]*a[j][k]*a[k][i]
                        for i, j, k in combinations(range(n), 3)) == 0)
    if n != 8:
        return False
    missing = [{j for j, v in enumerate(row) if not v and j != i}
               for i, row in enumerate(a)]
    if any(len(r) != 2 for r in missing):
        return False
    reached = {0}
    for _ in range(7):
        reached.update(set().union(*(missing[i] for i in reached)))
    return len(reached) == 8


def pair_check(a, b, m, context):
    """Compare entire cokernels away from m, with b transposed conceptually."""
    ia, ib = smith(a), smith(b)
    free = len(a) - len(ia)
    # b has n - |T| columns, even when b has no rows.
    same(free, context[0] - context[1] - len(ib), "free rank", context)
    part = local(ia, m)
    same(part, local(ib, m), "localized Smith", context, ia, ib)
    return ia, ib, free, part


def principal(name, a, m, eps, exponent_counts, five_counts):
    weighing(a, m, eps)
    n = len(a)
    total = 1 << (n-1)
    ((p, e),) = valuations(m).items()
    ambient = rank_mod(a, p)
    maximum = singular = mixed = 0
    maxmask = None
    v_max, e_max = Counter(), Counter()
    orders = Counter()
    # In a bordered Paley matrix translation cycles the finite indices
    # and fixes the border. Both blocks change only by permutations.
    paley_case = name in ("C12", "C14", "C18")
    if paley_case:
        shift = [(i+1) % (n-1) for i in range(n-1)] + [n-1]
        same(sub(a, shift), a, "translation", name)
    seen = bytearray(total)
    for mask in range(total):
        if seen[mask]:
            continue
        weight = 1
        if paley_case:
            x = mask
            while (x := ((x << 1) & (total-1)) | (x >> (n-2))) != mask:
                seen[x] = 1
                weight += 1
        s, u = partition(n, mask)
        block, rest = sub(a, s), sub(a, u)
        ia, ib, free, part = pair_check(block, rest, m, (n, len(s), name, mask))
        if free:
            singular += weight
            mixed += weight * bool(part)
        order = prod(part)
        orders[order] += weight
        if order > maximum:
            maxmask, maximum = mask, order
        if part:
            for q, v in valuations(order).items():
                v_max[q] = max(v_max[q], v)
            for q, v in valuations(part[-1]).items():
                e_max[q] = max(e_max[q], v)
        for inv, x in ((ia, block), (ib, rest)):
            r = len(inv)
            t = prod(inv)
            check(t*t <= m**r, "singular-value bound", name, mask, inv)
            check(t % p**max(0, r-ambient) == 0, "rank bound", name, mask, inv)
            if e == 2:
                check(order <= p**min(r, ambient), "cap", name, mask, inv)
                exponent_counts[inv[-1] if inv else 1] += 1
                same(order % 5 == 0, five_test(x), "5-criterion", name, mask)
                if order % 5 == 0:
                    same(part, (5,), "5-primary multiplicity", name, mask)
                    five_counts[len(x)] += 1
    same(sum(orders.values()), total, "pair coverage", name)
    stats = {q: (v_max[q], e_max[q]) for q in sorted(v_max)}
    print(name, "pairs", total, "singular", singular, "singular+torsion", mixed,
          "max", maximum, "mask", hex(maxmask), "max(v,e)", stats)
    return maximum, stats, orders


def principal_tests(matrices):
    targets = {
        "Q-": (5, {2: (2, 2), 5: (1, 1)}),
        "Q+": (5, {2: (2, 1), 5: (1, 1)}),
        "C12": (81, {3: (4, 2), 5: (2, 1), 7: (2, 1)}),
        "C14": (162, {2: (3, 3), 3: (4, 2), 5: (3, 1),
                      17: (1, 1), 29: (1, 1)})}
    exps, hits = Counter(), Counter()
    for name in ("Q-", "Q+", "C12", "C14", "C18"):
        if name.startswith("Q"):
            a, m, eps = matrices[name, 4], 9, 1
        else:
            m = int(name[1:])-1
            a, eps = paley(m), character(m)[-1]
        largest, stats, orders = principal(name, a, m, eps, exps, hits)
        if name in targets:
            same((largest, stats), targets[name], "table", name)
        else:
            # No seed/masks specified. Test joint feasibility of the
            # published summary among distinct pairs, without inferring a seed.
            reported = {2, 3, 5, 7, 11, 13, 19, 23, 29, 37, 41, 43, 47,
                        101, 103, 109, 181}
            usable = {t for t in orders if t <= 5200 and set(valuations(t)) <= reported}
            check(5200 in usable and sum(orders[t] for t in usable) >= 2000,
                  "C18 incompatible maximum or sample size")
            same({q for t in usable for q in valuations(t)}, reported, "C18 primes")
            print("C18 feasible 2000-pair summary, pairs attaining 5200", orders[5200])
    same(exps, {1: 11357, 2: 720, 3: 45920, 5: 252, 6: 7464, 9: 199,
                12: 180, 15: 252, 18: 216}, "Q exponent census")
    same(hits, {4: 180, 5: 72, 6: 180, 8: 72}, "Q 5-primary census")
    print("Q companion", sum(exps.values()), "exponents", sorted(exps.items()),
          "5-hits", sorted(hits.items()))


def stress_blocks():
    # Left multiplication by a quaternion, then splice in a permuted copy.
    x, y, z, t = 2, 3, 4, 5
    q = [[x, -y, -z, -t], [y, x, -t, z], [z, t, x, -y], [t, -z, y, x]]
    both = [r + [0]*4 for r in q] + [[0]*4 + r for r in q]
    asymmetric = sub(both, (3, 1, 2, 0, 4, 5, 6, 7), (0, 1, 2, 4, 3, 5, 6, 7))
    h = [[(-1)**((i & j).bit_count()) for j in range(8)] for i in range(8)]
    for name, g, m in (("asymmetric", asymmetric, 54), ("Hadamard", h, 8),
                       ("skew", paley(3), 3), ("symmetric", paley(5), 5)):
        weighing(g, m)
        n = len(g)
        cuts = [partition(n, mask) for mask in range(1 << n)]
        rectangles = 0
        for s, sc in cuts:
            for t, tc in cuts:
                # Compare coker(A) to coker(D^t), including empty axes.
                a, d = sub(g, s, t), sub(g, sc, tc)
                ia, ib, free, _ = pair_check(a, d, m, (n, len(t), name, s, t))
                same(len(t)-len(ia), len(sc)-len(ib), "kernel", name, s, t)
                same(free - (len(sc)-len(ib)), len(s)-len(t), "transpose", s, t)
                rectangles += len(s) != len(t)
        print(name, "ordered cuts", len(cuts)**2, "rectangular", rectangles)
    # Sharp boundaries. A 1 by 2 identity slice has zero cokernel.
    eye = [[int(i == j) for i in range(3)] for j in range(3)]
    a, d = sub(eye, [0], [0, 1]), sub(eye, [1, 2], [2])
    same((len(a)-len(smith(a)), len(d)-len(smith(d))), (0, 1), "untransposed")
    h4 = sub(h, range(4))
    weighing(h4, 4)
    same((smith(sub(h4, [0])), smith(sub(h4, (1, 2, 3)))),
         ((1,), (1, 2, 2)), "excluded prime 2")
    print("Boundary failures confirmed for rectangular D and for q dividing m")


def switched(a, points, signs):
    return [[x*signs[i]*signs[j] for j, x in enumerate(row)]
            for i, row in enumerate(sub(a, points))]


def boundaries(matrices):
    # Petersen = disjointness on the ten pairs. Verify an explicit switching.
    edges = list(map(set, combinations(range(5), 2)))
    seidel = [[0 if v == w else 1 if v & w else -1 for w in edges] for v in edges]
    same(switched(matrices["Q-", 4], [0, 1, 2, 5, 3, 9, 6, 8, 7, 4],
                  [1]*7 + [-1]*3), seidel, "Petersen switching")
    c6 = switched(matrices["Q-", 6], [0, 1, 6, 3, 20, 51], [1, 1, -1, -1, 1, -1])
    same(c6, paley(5), "Q- embedding of C6")
    same(det(c6), -125, "C6 determinant")
    cases = [
        ("Q-6", c6, (1,)*3 + (5,)*3),
        ("Q+6", sub(matrices["Q+", 6], [8, 43, 62, 76, 90, 98, 115, 127]),
         (1,)*6 + (3, 255)),
        ("W4", sub(matrices["W", 4], tuple(indices(0xc91f09172f))),
         (1,)*4 + (3,)*14 + (48,)*2)]
    for name, x, expected in cases:
        same(smith(x), expected, "large torsion", name)
        same(rank_mod(x, 3), 4 if name == "W4" else 6, "rank", name)
        order = prod(local(expected, 3))
        check(order > 81, name)
        print(name, "SNF", expected, "3-free order", order)


def trace_orbit(w6):
    """Embed the norm-one orbit of F_27 into the lexicographic W(5,3).

    In F_3[t]/(t^3-t-1), Tr(a+b*t+c*t^2) = -c. Use ordinary coordinates
    on the first copy of F_27 and trace-dual coordinates on the second.
    """
    powers = [(1, 0, 0)]
    for _ in range(13):
        a, b, c = powers[-1]
        powers.append((c, (a+c) % 3, b))
    same(powers[13], powers[0], "norm one")
    same(len(set(powers)), 13, "cyclic order")
    lines, signs = [], []
    for i in range(13):
        x = powers[-2*i % 13]
        y = [-powers[(2*i+j) % 13][2] % 3 for j in range(3)]
        v = tuple(t for pair in zip(x, y) for t in pair)
        scale = next(t for t in v if t)
        signs.append(1 if scale == 1 else -1)
        lines.append(tuple(t*scale % 3 for t in v))
    same(len(set(lines)), 13, "distinct lines")
    # W6 uses exactly these projective representatives.
    reps = [v for v in product(range(3), repeat=6) if next((t for t in v if t), 0) == 1]
    same(len(reps), len(w6), "W6 order")
    return switched(w6, [reps.index(v) for v in lines], signs)


def tournament(half):
    row = (0,) + half + tuple(-x for x in reversed(half))
    return [[row[(j-i) % 13] for j in range(13)] for i in range(13)]


def orbit_law(w6):
    g = trace_orbit(w6)
    same(g, tournament((1, -1, 1, -1, -1, -1)), "orbit signs")
    p = paley(13, False)
    same(multiply(p, p), [[13*int(i == j)-1 for j in range(13)]
                           for i in range(13)], "Paley square")
    same(list(map(sum, p)), [0]*13, "Paley kernel")
    same(list(map(sum, g)), [0]*13, "skew kernel")
    ranks, low = Counter(), set()
    for h in product((-1, 1), repeat=6):
        a = tournament(h)
        r = rank_mod(a, 3)
        inv = smith(a)
        same(sum(v % 3 != 0 for v in inv), r, "modular Smith check", h)
        ranks[r] += 1
        if r == 6:
            low.add(h)
            same(inv, (1,)*6 + (3,)*4 + (39,)*2, "order-13 SNF", h)
    same(ranks, {6: 4, 12: 60}, "rank census")
    dilates = set()
    for u in range(1, 13):
        a = sub(g, [(u*i) % 13 for i in range(13)])
        dilates.add(tuple(a[0][1:7]))
        rhs = [[1-13*int(i == j)+2*p[0][u]*p[i][j] for j in range(13)]
               for i in range(13)]
        same(multiply(a, a), rhs, "quadratic law", u)
    same(low, dilates, "all rank-six signings")
    same(prod(smith(g)), 117**3 // 13, "cofactor product")
    same(117**3, 13 * 351**2, "Pfaffian prediction")
    print("G13 ranks", sorted(ranks.items()), "rank-six signs", sorted(low))
    print("G13 square row", multiply(g, g)[0], "full SNF", smith(g) + (0,))
    return g


def tournament_census(g):
    """Cross-check Smith products via an independent Pfaffian expansion.

    Every even block is invertible mod 2 (off-diagonal ones). For odd
    blocks the absolute maximal Pfaffian divisor is the gcd over one-point
    deletions, since the adjugate is the vector of signed sub-Pfaffians
    times its transpose.
    """
    pf = {0: 1}
    hits = {}
    max_even = max_all = 0
    for mask in range(1, 1 << 13):
        s = tuple(indices(mask))
        n = len(s)
        inv = smith(sub(g, s))
        same(len(inv), n - n % 2, "skew rank", mask)
        same(inv[::2], inv[1::2], "paired factors", mask)
        if n % 2:
            divisor = gcd(*(pf[mask ^ (1 << j)] for j in s))
        else:
            rest = mask ^ (1 << s[0])
            pf[mask] = sum((-1)**i * g[s[0]][j] * pf[rest ^ (1 << j)]
                           for i, j in enumerate(s[1:]))
            divisor = abs(pf[mask])
            max_even = max(max_even, away(divisor, 3))
        same(divisor**2, prod(inv), "Pfaffian vs Smith", mask)
        if n >= 12:
            same(divisor, 351, "maximal Pfaffian divisor", mask)
        stripped = away(divisor, 3)
        max_all = max(max_all, stripped)
        factors = local(inv, 3)
        if factors:
            same(factors, (stripped, stripped), "torsion multiplicity", mask)
            same(valuations(stripped), {stripped: 1}, "prime", mask)
            hits.setdefault(stripped, Counter())[n] += 1
    same((max_even, max_all), (13, 13), "3-free Pfaffian maxima")
    same(hits, {5: {6: 312, 8: 273, 9: 26, 10: 104},
                7: {6: 351, 7: 39, 8: 234, 10: 39},
                11: {8: 78}, 13: {12: 13, 13: 1}}, "torsion census")
    print("G13 nonempty blocks", (1 << 13)-1, "max 3-free Pfaffian divisor", max_all)
    for q in sorted(hits):
        print("prime", q, "count", sum(hits[q].values()), "by size", sorted(hits[q].items()))


def main():
    self_test()
    matrices = towers()
    boundaries(matrices)
    stress_blocks()
    principal_tests(matrices)
    tournament_census(orbit_law(matrices["W", 6]))
    print("PASS including expected counterexamples")


if __name__ == "__main__":
    main()

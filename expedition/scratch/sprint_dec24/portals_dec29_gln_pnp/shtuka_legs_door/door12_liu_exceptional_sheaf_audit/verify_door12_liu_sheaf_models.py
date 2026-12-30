"""Door 12. Exact finite calculations only. See the report for geometric inputs.

The models use Q. Tate twists in Betti tables are recorded in the report.
Nothing here implements an etale topos or infers an infinite limit from sampling.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from hashlib import sha256
from itertools import combinations, product
from math import comb, factorial, prod


def check(condition, reason):
    if not condition:
        raise ArithmeticError(reason)


def rref(rows):
    """Canonical basis of a rational row space."""
    a = [list(map(Q, row)) for row in rows if any(row)]
    if not a:
        return ()
    k = 0
    for j in range(len(a[0])):
        pivot = next((i for i in range(k, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[k], a[pivot] = a[pivot], a[k]
        a[k] = [x / a[k][j] for x in a[k]]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [x - a[i][j] * y for x, y in zip(a[i], a[k])]
        k += 1
    return tuple(tuple(row) for row in a[:k])


def rank(rows):
    return len(rref(rows))


def factored(n):
    n = abs(n)
    check(n > 0, "factorization of zero")
    f = Counter()
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] += 1
            n //= p
        p += 1
    if n > 1:
        f[n] += 1
    return f


def matmul(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def origins(r):
    # Cech overlap model: glue each additional A^1 to the first over G_m.
    # Ordinary H^0 map Q^r -> Q^(r-1), and compact H_c^2 in reverse.
    d = [[int(i == 0) - int(i == j) for i in range(r)] for j in range(1, r)]
    k = rank(d)
    kc = rank(list(zip(*d)))
    ordinary = (r-k, r-1-k, r-1)
    compact = (r-1, r-1-kc, r-kc)
    check(ordinary == (1, 0, r-1) and compact == (r-1, 0, 1), "gluing")
    # Scissors in Z[L], coefficients from degree zero upward.
    motivic = (-1+r, 1)
    check(sum(motivic) == compact[0]-compact[1]+compact[2], "Euler")
    return motivic, ordinary, compact


def double_line():
    print("M1 doubles and supports")
    corners = set(product("+-", repeat=2))
    diag = {p for p in corners if p[0] == p[1]}
    # On each pair of affine charts x-y cuts out the closure.
    eq = (1, -1)
    # Pullback along (x,y)=(t,t) on the punctured lines. In degree d
    # every monomial maps to t^d. Check that the entire homogeneous kernel
    # is spanned by x-y times the monomials in degree d-1.
    for degree in range(1, 10):
        restriction = [1]*(degree+1)
        multiples = [[0]*i + list(eq) + [0]*(degree-1-i) for i in range(degree)]
        check(all(sum(v*x for v, x in zip(row, restriction)) == 0 for row in multiples)
              and rank(multiples) == degree, "principal closure ideal")
    # All four chart pairs meet the punctured diagonal. The quotient by
    # x-y has parameter t in each, with special point at the chart corner.
    def chart_valuations(p):
        # For mixed signs t must be inverted on the image. Saturating
        # (x-y) by t leaves (x-y), since the quotient is Q[t].
        return ("nonzero",) if p[0] != p[1] else ("nonzero", "zero")
    domain = {p: chart_valuations(p) for p in corners}
    closure = {p for p, strata in domain.items() if "nonzero" in strata}
    check(diag == {p for p, strata in domain.items() if "zero" in strata}, "image charts")
    mixed = sorted(closure - diag)
    check(mixed == [("+", "-"), ("-", "+")], "mixed origins")
    for label, pts in (("Delta", diag), ("closure", closure)):
        klass, b, bc = origins(len(pts))
        print(label, "Z[L] ascending", klass, "H", b, "H_c", bc,
              "Euler_c", bc[0]+bc[2])
    check(tuple(x-y for x, y in zip(origins(4)[0], origins(2)[0])) == (2, 0),
          "closure minus image")
    check(rank([eq, (1, 0)]) == 2, "slice x=0")
    for p in sorted(corners):
        here = int(p in diag)
        # Derived direct image on the punctured diagonal uses H^*(punctured trait).
        star = (1, 1-here)
        print("".join(p), "Delta! H0", here, "RDelta* H0,H1", star,
              "slice multiplicity image/closure", here, int(p in closure))
    # Ordinary localization Q(-1) -> Q(-1)^2, t gives relation (1,1).
    check(rank([(1, 1), (1, 0)]) == 2, "nonzero class of one origin")
    # Kunneth on X^2, a,b = pullbacks of the first origin, a^2=b^2=0.
    def cup(v, w):
        return v[0]*w[1] + v[1]*w[0]

    # L=O(2[+]), dual represented by 2[-]. On each chart the two
    # off-diagonal components are t^u and -t^v, and diagonal entries t,-t.
    for u, v in ((2, 0), (0, 2)):
        check(u+v == 2 and min(u, v) == 0, "traceless nilpotent nowhere zero")
        for t in (Q(0), Q(1), Q(-3, 5)):
            h = [[t, t**u], [-t**v, -t]]
            check(rank(h) == 1 and matmul(h, h) == [[0, 0], [0, 0]], "sl2")
    good = cup((2, 0), (-2, 0))
    bad = cup((1, -1), (-1, 1))
    check(good == 0 and bad == 2, "root pair class")
    print("SL2 c2 in units of ab, nilpotent / toral control", good, bad)
    print("mixed boundary length 1 for closure, 0 for image. Closure is principal.")


def roots(cartan):
    """A_ij = <alpha_j, alpha_i^vee>. Close simple roots under reflections."""
    n = len(cartan)
    todo = [tuple(int(i == j) for j in range(n)) for i in range(n)]
    seen = set(todo)
    while todo:
        x = todo.pop()
        for i, row in enumerate(cartan):
            d = sum(a*b for a, b in zip(row, x))
            y = tuple(a - (d if j == i else 0) for j, a in enumerate(x))
            if y not in seen:
                seen.add(y)
                todo.append(y)
        check(len(seen) <= 240, "unexpected root count")
    pos = sorted(x for x in seen if min(x) >= 0)
    check({tuple(-i for i in x) for x in pos} == seen-set(pos), "signs")
    return pos


def root_data(cartan):
    pos = roots(cartan)
    coroots = roots(tuple(zip(*cartan)))
    twice_rho_dual = tuple(map(sum, zip(*coroots)))
    simple = tuple(sum(a*b for a, b in zip(col, twice_rho_dual))
                   for col in zip(*cartan))
    check(simple == (2,)*len(cartan), "sum of positive coroots")
    w = sorted(sum(x*y for x, y in zip(beta, simple)) for beta in pos)
    check(w == sorted(2*sum(beta) for beta in pos), "root evaluation")
    return pos, w


def evaluate(poly, t):
    return sum(a*t**i for i, a in enumerate(poly))


def root_lattice(pos):
    # Intersections of kernels are encoded by spans of normal vectors.
    flats = {()}
    for root in pos:
        flats |= {rref((*f, root)) for f in flats}
    mu = {}
    dim = len(pos[0])
    poly = [0]*(dim+1)
    counts = [0]*(dim+1)
    for f in sorted(flats, key=lambda b: (len(b), b)):
        mu[f] = -sum(val for g, val in mu.items() if rref((*f, *g)) == f) if f else 1
        poly[dim-len(f)] += mu[f]
        counts[len(f)] += 1
    expected = [-1, 1] if dim == 1 else [len(pos)-1, -len(pos), 1]
    check(poly == expected and sum(mu.values()) == 0, "root Mobius")
    return counts, poly


def shapes(n, min_part=1):
    if not n:
        yield ()
    for x in range(min_part, n+1):
        for tail in shapes(n-x, x):
            yield (x, *tail)


def braid(n):
    # All set partitions by block-size type, with multiplicity. Includes translation.
    levels = [0]*(n+1)
    poly = [0]*(n+1)
    for parts in shapes(n):
        den = prod(factorial(x) for x in parts)*prod(factorial(x) for x in Counter(parts).values())
        multiplicity, rem = divmod(factorial(n), den)
        check(rem == 0, "partition multiplicity")
        mu = prod((-1)**(x-1) * factorial(x-1) for x in parts)
        levels[len(parts)] += multiplicity
        poly[len(parts)] += multiplicity*mu
    s = [1]+[0]*n
    for i in range(1, n+1):
        s = [0]+[j*s[j]+s[j-1] for j in range(1, n+1)]
    check(levels == s, "Stirling numbers of second kind")
    for t in range(-1, n+2):
        check(evaluate(poly, t) == prod(t-i for i in range(n)), "falling factorial")
    return levels, poly


def euler(poly):
    # Euler of affine complement, then of its projectivization.
    return evaluate(poly, 1), sum(i*x for i, x in enumerate(poly))


def detector(m):
    # Coefficients summed by EXACT support of a word of length d.
    # 1 - fold_i^* keeps precisely the masks containing i.
    words = {0: 1}
    for d in range(1, m+1):
        next_words = defaultdict(int)
        for mask, a in words.items():
            for i in range(m):
                next_words[mask | (1 << i)] += a
        words = next_words
        check(sum(words.values()) == m**d, "all words")
        full = words.get((1 << m)-1, 0)
        ie = sum((-1)**(m-j)*comb(m, j)*j**d for j in range(m+1))
        check(full == ie == (factorial(m) if d == m else 0), "Boolean projector")
    return full


def star(m):
    # Relative normals for the N_i, and for all pairwise collisions.
    def diff(i, j):
        return tuple(int(k == i) - int(k == j) for k in range(m+1))
    normals = [diff(i, 0) for i in range(1, m+1)]
    all_pairs = [diff(j, i) for i, j in combinations(range(m+1), 2)]
    minor = [a[1:] for a in normals]
    check(minor == [tuple(int(i == j) for i in range(m)) for j in range(m)],
          "unimodular Jacobian")
    check(rank(normals) == rank(all_pairs) == m < len(all_pairs), "braid dependency")
    # A full flag of equalities. All plus is the only sign chart over the
    # total collision carrying all N_i. Each fold sends that sign to minus.
    survivors = 0
    for signs in range(1 << m):
        survivors += int(all(signs & (1 << i) for i in range(m)))
        for i in range(m):
            minus = signs & ~(1 << i)
            check((minus & ~(1 << i)) == minus, "idempotence")
            for j in range(i):
                check((minus & ~(1 << j)) == ((signs & ~(1 << j)) & ~(1 << i)),
                      "commuting folds")
    check(survivors == 1, "one positive diagonal")
    # Local equations for the full L_i are monic of degree i in u_i.
    # Hilbert series of the iterated free quotient over the small diagonal.
    hilbert = [1]
    for i in range(1, m+1):
        poly = [0]*(len(hilbert)+i-1)
        for d, v in enumerate(hilbert):
            for k in range(i):
                poly[d+k] += v
        hilbert = poly
    check(hilbert == hilbert[::-1] and sum(hilbert) == factorial(m), "thick intersection")
    check(len(hilbert) == 1+comb(m, 2) and hilbert[1] == m-1, "nilpotent directions")
    print("  all L_i thick length", sum(hilbert), "all N_i reduced length", 1)
    return len(all_pairs)


def chart_overlaps():
    # Restricted growth strings encode all equality patterns of 0,...,m.
    def patterns(t, size):
        if len(t) == size:
            yield t
        else:
            for j in range(max(t)+2):
                yield from patterns((*t, j), size)
    for m in (2, 3, 4, 6, 8):
        count = 0
        total_doubled = 0
        collision = 0
        for t in patterns((0,), m+1):
            count += 1
            doubled = [i for i in range(1, m+1) if t[i] in t[:i]]
            check(len(doubled) == m-max(t), "double choices")
            total_doubled += 1 << len(doubled)
            collision += int(len(doubled) == m)
            if m > 6:
                continue
            seen = {}
            for mask in range(1 << m):
                plus = [i for i in range(1, m+1) if mask & (1 << (i-1))]
                order = plus[::-1]+[0]+[i for i in range(1, m+1) if i not in plus]
                key = tuple(i for i in doubled if i in plus)
                inside = tuple(tuple(i for i in order if t[i] == block)
                               for block in range(max(t)+1))
                check(seen.setdefault(key, inside) == inside, "order of coincident sites")
            check(len(seen) == 1 << len(doubled), "charts on stratum")
        check(count == sum(braid(m+1)[0]) and collision == 1, "total diagonal")
        print("m", m, "patterns", count, "sign-decorated", total_doubled,
              "order on overlaps", "checked" if m <= 6 else "not enumerated")


def exceptional():
    # Additional root-count and scalar digest regressions against Neon C3.
    f4 = ((2, -1, 0, 0), (-1, 2, -1, 0), (0, -2, 2, -1), (0, 0, -1, 2))
    def e_matrix(n):
        edges = [(0, 2), (1, 3)]+[(i, i+1) for i in range(2, n-1)]
        return tuple(tuple(2 if i == j else -int((min(i, j), max(i, j)) in edges)
                           for j in range(n)) for i in range(n))
    for name, a, m, prefix in (
            ("F4", f4, 48, "082f87dbfff22ab4"),
            ("E6", e_matrix(6), 72, "0760f40f4fb9c2c4"),
            ("E7", e_matrix(7), 126, "d23a1e6a3dffb1e4"),
            ("E8", e_matrix(8), 240, "2fe1328ec84abc98")):
        pos, w = root_data(a)
        check(2*len(pos) == m, "exceptional count")
        val = factorial(m)*prod(-x*x for x in w)
        digest = sha256(str(val).encode("ascii")).hexdigest()
        check(digest.startswith(prefix), name+" scalar")
        print(name, "m", m, "sign", "+" if val > 0 else "-", "digits", len(str(abs(val))),
              "SHA256(signed decimal)", digest)


def collisions():
    print("M2 arrangements, sign charts and root classes")
    chart_overlaps()
    for name, a, expected, bell in (
            ("A1", ((2,),), -8, 5),
            ("A2", ((2, -1), (-1, 2)), -184320, 877),
            ("B2", ((2, -2), (-1, 2)), 371589120, 21147),
            ("G2", ((2, -3), (-1, 2)), 28252663971840000, 27644437)):
        pos, w = root_data(a)
        m = 2*len(pos)
        counts, poly = root_lattice(pos)
        print(name, "positive roots", pos)
        print("  root flats by rank", counts, "chi ascending", poly, "Euler,proj", euler(poly))
        for n in (m, m+1):
            levels, b = braid(n)
            check(n == m or sum(levels) == bell, "Bell count")
            print("  sites", n, "flats", sum(levels), "by dimension", levels[1:],
                  "chi ascending", b, "Euler,proj", euler(b))
        walls = star(m)
        r = prod(-x*x for x in w)
        f = detector(m)
        e = r*f
        factors = factored(f)
        for x in w:
            factors += factored(x)+factored(x)
        check(e == expected and factors == factored(e), "height product")
        check(Q(1, e)*e == 1, "rational invertibility")
        print("  walls", walls, "star rank", m, "positive root weights", w,
              "signed product", r, "projector", f)
        print("  e", e, "absolute factors", " ".join(f"{p}^{v}" for p, v in sorted(factors.items())))
    exceptional()


def tensor(a, b):
    return [[x*y for x in row_a for y in row_b] for row_a in a for row_b in b]


def unit(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def cofiber_square():
    # N_s -> N_eta has both kernel and cokernel. Tensoring its two-term cone
    # with a map of degree zero (or even, after shift) gives a chain map.
    d = [[1, 2, 3], [2, 4, 6]]
    g = [[Q(2, 3), Q(-5, 7)], [0, 1], [1, 0]]
    lhs = matmul(tensor(d, unit(3)), tensor(unit(3), g))
    rhs = matmul(tensor(unit(2), g), tensor(d, unit(2)))
    check(lhs == rhs == tensor(d, g), "cofiber naturality")
    check(rank(lhs) == 2 and (3-rank(d), 2-rank(d)) == (2, 1), "nonzero cone")
    # Finite two-point trait. j_* of a generic line has special stalk Q.
    # Restricting to s before j_* leaves the empty generic fiber.
    before = 1-rank(unit(1))
    after = 1-rank([])
    check((before, after) == (0, 1), "closed base change control")
    print("cone (kernel,cokernel) (2,1), external square rank", rank(lhs),
          "closed pullback of van / van after closed pullback H^-1", before, after)


def shear(i, sign):
    # An infinite first row is allowed. Each of the columns has finite support.
    return {0: Q(1)} if i == 0 else {i: Q(1), 0: Q(sign, i)}


def composite(col, sign):
    out = defaultdict(Q)
    for j, x in col.items():
        for k, y in shear(j, sign).items():
            out[k] += x*y
    return {k: v for k, v in out.items() if v}


def formal():
    print("M3 finite prefixes and right-adjoint controls")
    for n in (1, 2, 4, 8, 16, 32):
        # Algebraic dual of Q^n. All-ones cannot be a combination of the
        # first n-1 coordinate evaluations. Duality twice is perfect here.
        basis = unit(n)
        ones = [1]*n
        check(rank(basis) == rank(basis[:-1]+[ones]) == n, "prefix dual")
        check(matmul(basis, list(zip(*basis))) == basis, "evaluation")
        for i in range(n):
            for sign in (1, -1):
                check(composite(shear(i, sign), -sign) == {i: 1}, "matrix inverse")
        # Open sets excluding the first k isolated points. For every finite
        # n the tail eventually vanishes. For n>k it contains a new witness.
        for k in range(n+1):
            tail = ones[k:]
            check(any(tail) == (k < n), "restriction to tails")
        # C_n = direct sum of Q[-i] for i=0,...,n-1 with zero differentials.
        degrees = Counter(range(n))
        dual = Counter({-i: count for i, count in degrees.items()})
        check(Counter({-i: count for i, count in dual.items()}) == degrees, "dual shifts")
        check(sum(degrees[i]*dual[-i] for i in degrees) == n, "endomorphism diagonal")
        print("n", n, "finite dual rank", n, "last coefficient", ones[-1],
              "stalk tail after n deletions", len(ones[n:]),
              "next-stage tail", len((ones+[1])[n:]),
              "degree window", (min(degrees), max(degrees)))
    print("Finite windows only. Infinite support, nonreflexivity and base change need proofs.")


def form_control():
    # Door 9 coframe, zero-based. Signs cancel when testing diagonal pullback.
    triples = ((0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5),
               (1, 4, 6), (2, 3, 6), (2, 4, 5))
    def multipliers(d):
        return {prod(d[i] for i in t) for t in triples}
    count = sum(multipliers(d) == {1} for d in product((-1, 1), repeat=7))
    check(count == 8, "diagonal sign subgroup")
    check(multipliers((2,)*7) == {8} and 2**7 == 128, "scalar control")
    print("Door 9 diagonal signs preserving phi", count, "2I form multiplier", 8,
          "conjugation multiplier", Q(2)*Q(1, 2))


def main():
    double_line()
    collisions()
    cofiber_square()
    formal()
    form_control()
    print("PASS exact finite checks")


if __name__ == "__main__":
    main()

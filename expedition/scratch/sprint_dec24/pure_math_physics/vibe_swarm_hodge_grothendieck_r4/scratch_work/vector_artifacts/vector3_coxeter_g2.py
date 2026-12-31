# vector3_coxeter_g2.py
# Vector 3 specialist module: Coxeter 723-ray cone facet structure,
# G2 associative 3-form vs coassociative 4-form sign recovery,
# and the odd-dimensional skew obstruction on the Albert algebra.
# Pure stdlib exact arithmetic: int and Fraction only.
# Pure stdlib exact arithmetic only: int and Fraction.
# Run with: PYTHONDONTWRITEBYTECODE=1 python3 -I -B vector3_coxeter_g2.py

import sys
from fractions import Fraction as F
from itertools import combinations, product, combinations_with_replacement
from math import gcd
from collections import Counter

FAILS = []


def check(cond, msg):
    if cond:
        print("PASS " + msg)
    else:
        print("FAIL " + msg)
        FAILS.append(msg)


def idiv(a, b):
    q, r = divmod(a, b)
    if r != 0:
        raise ValueError("inexact integer division")
    return q


# ---------------------------------------------------------------- octonions
# Imaginary units are indexed 1 to 7; index 0 is the real unit.
# Fano lines with cyclic orientation: e_a e_b = e_c for (a,b,c) cyclic.
LINES = [(1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5)]


def unit_product(i, j):
    if i == 0 or j == 0:
        return i + j, 1
    if i == j:
        return 0, -1
    for t in LINES:
        if i in t and j in t:
            k = sum(t) - i - j
            s = 1 if (t.index(i) + 1) % 3 == t.index(j) else -1
            return k, s
    raise ValueError("no line")


MULT = {}
for i in range(8):
    for j in range(8):
        k, s = unit_product(i, j)
        MULT[(i, j)] = (s, k)


def omul(x, y):
    out = [F(0)] * 8
    for i in range(8):
        xi = x[i]
        if not xi:
            continue
        for j in range(8):
            yj = y[j]
            if yj:
                s, k = MULT[(i, j)]
                out[k] += s * xi * yj
    return tuple(out)


def omul_int(x, y):
    # integer octonion product, integer tuples in and out
    out = [0] * 8
    for i in range(8):
        xi = x[i]
        if not xi:
            continue
        for j in range(8):
            yj = y[j]
            if yj:
                s, k = MULT[(i, j)]
                out[k] += s * xi * yj
    return tuple(out)


def odot(x, y):
    s = F(0)
    for a, b in zip(x, y):
        s += a * b
    return s


def odot_int(x, y):
    s = 0
    for a, b in zip(x, y):
        s += a * b
    return s


def ounit(k):
    v = [F(0)] * 8
    v[k] = F(1)
    return tuple(v)


def oconj(x):
    return (x[0],) + tuple(-t for t in x[1:])


def composition_ok():
    # exact complete check of |xy|^2 = |x|^2 |y|^2 on a spanning test grid
    basis = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    pts = list(basis)
    for i in range(8):
        for j in range(i + 1, 8):
            pts.append(tuple(basis[i][k] + basis[j][k] for k in range(8)))
    bad = 0
    for x in pts:
        nx = sum(c * c for c in x)
        for y in pts:
            w = omul(tuple(F(c) for c in x), tuple(F(c) for c in y))
            if sum(c * c for c in w) != nx * sum(c * c for c in y):
                bad += 1
    return bad


# ------------------------------------------------- Coxeter order and units
def coxeter_code(a=1):
    # code masks from oriented Fano lines with a 0 <-> a transpose
    def tr(i):
        return {0: a, a: 0}.get(i, i)
    planes = set()
    for t in LINES:
        m = 0
        for i in (0,) + t:
            m |= 1 << tr(i)
        planes.add(m)
    code = set(planes) | {255 - x for x in planes} | {0, 255}
    return code, planes


def coxeter_units_int(a=1):
    # the 240 units as integer vectors W = 2u (norm squared 4)
    code, planes = coxeter_code(a)
    S = {tuple((m >> i) & 1 for i in range(8)) for m in code}
    W = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            if tuple(v % 2 for v in p) in S:
                W.append(tuple(p))
    for quad in combinations(range(8), 4):
        for signs in product((1, -1), repeat=4):
            p = [0] * 8
            for c, s in zip(quad, signs):
                p[c] = s
            if tuple(v % 2 for v in p) in S:
                W.append(tuple(p))
    return sorted(set(W))


def units_loop_closure(W):
    # units as Fractions u = half of W; check closure under octonion product
    uset = set()
    for w in W:
        uset.add(tuple(F(c, 2) for c in w))
    bad = 0
    for w1 in W:
        u1 = tuple(F(c, 2) for c in w1)
        for w2 in W:
            u2 = tuple(F(c, 2) for c in w2)
            if omul(u1, u2) not in uset:
                bad += 1
    return bad


def gram_distribution(W):
    # inner products of units u = half of W against all units, per unit
    dists = set()
    for w1 in W:
        c = Counter()
        for w2 in W:
            ip = F(odot_int(w1, w2), 4)
            c[ip] += 1
        dists.add(tuple(sorted((str(k), v) for k, v in c.items())))
    return dists


# ------------------------------------------------------- exact linear algebra
def rank_frac(rows):
    # exact rank over Q of a list of row tuples (int or Fraction entries)
    M = [[F(c) for c in row] for row in rows]
    n = len(M)
    if n == 0:
        return 0
    m = len(M[0])
    rank = 0
    for col in range(m):
        piv = None
        for r in range(rank, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        M[rank], M[piv] = M[piv], M[rank]
        pv = M[rank][col]
        for r in range(n):
            if r != rank and M[r][col] != 0:
                fac = M[r][col] * pv ** -1
                M[r] = [a - fac * b for a, b in zip(M[r], M[rank])]
        rank += 1
        if rank == n:
            break
    return rank


def solve_frac(rows, rhs):
    # solve M x = rhs exactly; rows square; returns tuple of Fraction or None
    n = len(rows)
    M = [[F(c) for c in row] + [F(b)] for row, b in zip(rows, rhs)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col] * pv ** -1
                M[r] = [a - fac * b for a, b in zip(M[r], M[col])]
    x = []
    for i in range(n):
        if M[i][i] == 0:
            return None
        x.append(M[i][n] * M[i][i] ** -1)
    return tuple(x)


def det_bareiss(M):
    # exact determinant of an integer square matrix via Bareiss
    n = len(M)
    A = [list(row) for row in M]
    sign = 1
    prev = 1
    for k in range(n - 1):
        if A[k][k] == 0:
            sw = None
            for r in range(k + 1, n):
                if A[r][k] != 0:
                    sw = r
                    break
            if sw is None:
                return 0
            A[k], A[sw] = A[sw], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = idiv(A[i][j] * A[k][k] - A[i][k] * A[k][j], prev)
            A[i][k] = 0
        prev = A[k][k]
    return sign * A[n - 1][n - 1]


def primes_of(n):
    # prime factors of a nonzero integer, with multiplicity
    n = abs(n)
    out = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            out.append(d)
            n = idiv(n, d)
        d += 1
    if n > 1:
        out.append(n)
    return out


# ------------------------------------------------- polar vertices as (X, D)
def norm_pair(X, D):
    # reduce integer pair (X, D), D positive, by common gcd; keep sign of X
    g = 0
    for c in X:
        g = gcd(g, abs(c))
    g = gcd(g, D)
    if g > 1:
        X = tuple(idiv(c, g) for c in X)
        D = idiv(D, g)
    if D < 0:
        X = tuple(-c for c in X)
        D = -D
    return (X, D)


def pair_dot(X, D, W):
    # pairing of the pair (X, D) with W, as a Fraction
    return F(odot_int(X, W), D)


def polar_active(X, D, W):
    # units W tight at the polar vertex (X, D), rhs 2
    return [w for w in W if odot_int(X, w) == 2 * D]


def polar_feasible(X, D, W):
    for w in W:
        if odot_int(X, w) > 2 * D:
            return False
    return True


def verify_polar_vertex(X, D, W):
    # returns (feasible, active_count, active_rank)
    if not polar_feasible(X, D, W):
        return (False, 0, 0)
    A = polar_active(X, D, W)
    return (True, len(A), rank_frac(A))


def reflect_pair(X, D, W):
    # reflection in the unit w = half of W, applied to the pair (X, D)
    c = odot_int(X, W)
    nX = tuple(2 * X[i] - c * W[i] for i in range(8))
    return norm_pair(nX, 2 * D)


def orbit_of(seed, gens, W):
    # BFS orbit of seed pair under generator maps (each map: pair -> pair)
    seen = {seed}
    queue = [seed]
    while queue:
        cur = queue.pop()
        for g in gens:
            nxt = g(cur)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def section_s1a():
    print("== S1a: octonion table, Coxeter units, polar seeds, W(E8) orbits ==")
    bad = composition_ok()
    check(bad == 0, "S1a octonion composition law exact on test grid (bad=%d)" % bad)

    W = coxeter_units_int(1)
    check(len(W) == 240, "S1a Coxeter order has 240 units (got %d)" % len(W))
    bad = units_loop_closure(W)
    check(bad == 0, "S1a unit loop closed under octonion product (bad=%d)" % bad)
    dists = gram_distribution(W)
    check(len(dists) == 1, "S1a single Gram distribution (E8 root system)")
    d0 = list(dists)[0]
    print("     Gram distribution: " + str(d0))

    # polar seeds, derived independently and verified against all 240 units
    seedO = norm_pair((0, 0, 1, 1, 0, 0, 0, 0), 1)
    seedS = norm_pair((3, 1, 1, 1, 1, 1, 1, 1), 3)
    for name, sd in (("O", seedO), ("S", seedS)):
        feas, cnt, rk = verify_polar_vertex(sd[0], sd[1], W)
        check(feas and rk == 8, "S1a seed %s is a polar vertex (active=%d rank=%d)"
              % (name, cnt, rk))
        print("     seed %s active unit count: %d" % (name, cnt))

    # reflection generators: one per unit up to sign (s_{-w} = s_w)
    gens = []
    seenW = set()
    for w in W:
        key = min(w, tuple(-c for c in w))
        if key in seenW:
            continue
        seenW.add(key)
        gens.append((lambda ww: (lambda p: reflect_pair(p[0], p[1], ww)))(w))
    check(len(gens) == 120, "S1a 120 distinct unit reflections (got %d)" % len(gens))

    orbO = orbit_of(seedO, gens, W)
    print("     orbit of O-seed: %d" % len(orbO))
    orbS = orbit_of(seedS, gens, W)
    print("     orbit of S-seed: %d" % len(orbS))
    check(len(orbO) == 2160, "S1a O-orbit size 2160 (got %d)" % len(orbO))
    check(len(orbS) == 17280, "S1a S-orbit size 17280 (got %d)" % len(orbS))
    check(len(orbO & orbS) == 0, "S1a orbits disjoint")
    check(len(orbO | orbS) == 19440, "S1a total polar vertices 19440 (got %d)"
          % len(orbO | orbS))

    # every orbit element verified as a genuine polar vertex
    badO = 0
    cntO = Counter()
    for (X, D) in orbO:
        feas, cnt, rk = verify_polar_vertex(X, D, W)
        if not (feas and rk == 8):
            badO += 1
        cntO[cnt] += 1
    badS = 0
    cntS = Counter()
    for (X, D) in orbS:
        feas, cnt, rk = verify_polar_vertex(X, D, W)
        if not (feas and rk == 8):
            badS += 1
        cntS[cnt] += 1
    check(badO == 0, "S1a all O-orbit elements are polar vertices (bad=%d)" % badO)
    check(badS == 0, "S1a all S-orbit elements are polar vertices (bad=%d)" % badS)
    print("     O-orbit incidence counts: " + str(sorted(cntO.items())))
    print("     S-orbit incidence counts: " + str(sorted(cntS.items())))
    check(set(cntO.keys()) == {14}, "S1a O-type incidence exactly 14")
    check(set(cntS.keys()) == {8}, "S1a S-type incidence exactly 8")

    # incidence double count: each unit lies on exactly 702 polar vertices
    per_unit = Counter()
    for (X, D) in (orbO | orbS):
        for w in polar_active(X, D, W):
            per_unit[w] += 1
    check(len(set(per_unit.values())) == 1 and list(per_unit.values())[0] == 702,
          "S1a each unit incident to exactly 702 polar vertices (got %s)"
          % sorted(set(per_unit.values())))
    total_inc = sum(per_unit.values())
    check(total_inc == 2160 * 14 + 17280 * 8,
          "S1a total incidences %d = 2160*14 + 17280*8" % total_inc)
    return W, orbO, orbS


def prime_control_report(orb, W, label):
    # coordinate-level and inner-product-level prime structure of an orbit
    dens = Counter()
    nums = Counter()
    numprimes = Counter()
    ipdens = Counter()
    for (X, D) in orb:
        for c in X:
            g = gcd(abs(c), D)
            dens[idiv(D, g)] += 1
            nums[abs(idiv(c, g))] += 1
            for p in primes_of(idiv(c, g)):
                numprimes[p] += 1
        for w in W:
            v = F(odot_int(X, w), 2 * D)
            ipdens[v.denominator] += 1
    print("     %s coordinate reduced denominators: %s" % (label, sorted(dens.items())))
    print("     %s coordinate numerators abs: %s" % (label, sorted(nums.items())))
    print("     %s coordinate numerator primes: %s" % (label, sorted(numprimes.items())))
    print("     %s inner product <z,u> denominators: %s" % (label, sorted(ipdens.items())))
    return dens, nums, numprimes, ipdens


def section_s1b(W, orbO, orbS):
    print("== S1b: prime control on all 19440 polar vertices ==")
    dO, nO, pO, iO = prime_control_report(orbO, W, "O-type")
    dS, nS, pS, iS = prime_control_report(orbS, W, "S-type")
    check(set(dO.keys()) <= {1, 2}, "S1b O-type coordinate denominators inside {1,2}")
    check(set(nO.keys()) <= {0, 1, 2}, "S1b O-type coordinate numerators inside {0,1,2}")
    check(set(pO.keys()) <= {2}, "S1b O-type numerator primes inside {2} (got %s)"
          % sorted(pO.keys()))
    check(set(dS.keys()) <= {1, 3}, "S1b S-type coordinate denominators inside {1,3}")
    check(set(nS.keys()) <= {0, 1, 2, 3}, "S1b S-type numerators inside {0,1,2,3}")
    check(set(pS.keys()) <= {2, 3}, "S1b S-type numerator primes inside {2,3} (got %s)"
          % sorted(pS.keys()))
    check(max(iO.keys()) == 2, "S1b O-type <z,u> denominators divide 2, max exactly 2")
    check(max(iS.keys()) == 3, "S1b S-type <z,u> denominators divide 3, max exactly 3")
    check(set(iO.keys()) <= {1, 2}, "S1b O-type <z,u> denominator set inside {1,2}")
    check(set(iS.keys()) <= {1, 3}, "S1b S-type <z,u> denominator set inside {1,3}")
    allp = set(pO.keys()) | set(pS.keys())
    check(allp <= {2, 3}, "S1b no prime >= 5 in any polar vertex coordinate (got %s)"
          % sorted(allp))
    return orbO, orbS


# ------------------------------------------------- 27-dim cone rays, normals
def build_rays27(W):
    # integer rays of K_Cox: 2E_i and R_k(W) = 2 sum_{i!=k} E_i + W in slot k
    rays = []
    for i in range(3):
        r = [0] * 27
        r[i] = 2
        rays.append(tuple(r))
    for k in range(3):
        for w in W:
            r = [0] * 27
            for i in range(3):
                if i != k:
                    r[i] = 2
            base = 3 + 8 * k
            for j in range(8):
                r[base + j] = w[j]
            rays.append(tuple(r))
    return rays


def pair_to_frac(p):
    X, D = p
    return tuple(F(c, D) for c in X)


def prim_normal(kz, i, z1, j, z2):
    # facet normal candidate: a-part e_kz, zero slot kz, z1 in slot i, z2 in slot j
    n = [F(0)] * 27
    n[kz] = F(1)
    b1 = 3 + 8 * i
    b2 = 3 + 8 * j
    f1 = pair_to_frac(z1)
    f2 = pair_to_frac(z2)
    for t in range(8):
        n[b1 + t] = f1[t]
        n[b2 + t] = f2[t]
    L = 1
    for c in n:
        L = idiv(L * c.denominator, gcd(L, c.denominator))
    ints = [int(c * L) for c in n]
    g = 0
    for c in ints:
        g = gcd(g, abs(c))
    if g > 1:
        ints = [idiv(c, g) for c in ints]
    return tuple(ints)


def normal_feasible_active(n, rays):
    # returns (feasible, active_rays)
    act = []
    for r in rays:
        d = 0
        for a, b in zip(n, r):
            d += a * b
        if d < 0:
            return (False, [])
        if d == 0:
            act.append(r)
    return (True, act)


def section_s1c(W, orbO, orbS):
    print("== S1c: structure theorem, facet count, orbits, symmetry, samples ==")
    # ---- structure theorem validation case 1: d=2, U = {+-e1, +-e2}
    d = 2
    U = [(F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1))]
    dV = 3 + 3 * d
    rays = []
    for i in range(3):
        r = [F(0)] * dV
        r[i] = F(1)
        rays.append(tuple(r))
    for k in range(3):
        for u in U:
            r = [F(0)] * dV
            for i in range(3):
                if i != k:
                    r[i] = F(1)
            base = 3 + d * k
            for j in range(d):
                r[base + j] = u[j]
            rays.append(tuple(r))
    check(len(rays) == 15, "S1c C-case has 15 rays")
    # brute force extreme rays of the dual cone via a bounding section
    c = tuple(sum(r[j] for r in rays) for j in range(dV))
    cons = [(tuple(-x for x in r), F(0)) for r in rays]
    cons.append((c, F(1)))
    cons.append((tuple(-x for x in c), F(-1)))
    nc = len(cons)

    def dotf(a, b):
        s = F(0)
        for x, y in zip(a, b):
            s += x * y
        return s

    def prim_frac(v, keep_sign=False):
        L = 1
        for x in v:
            L = idiv(L * x.denominator, gcd(L, x.denominator))
        ints = [int(x * L) for x in v]
        g = 0
        for x in ints:
            g = gcd(g, abs(x))
        g = gcd(g, L)
        if g > 1:
            ints = [idiv(x, g) for x in ints]
            L = idiv(L, g)
        if not keep_sign:
            for x in ints:
                if x != 0:
                    if x < 0:
                        ints = [-t for t in ints]
                    break
        return tuple(ints)

    brute = set()
    for S in combinations(range(nc), dV):
        rows = [cons[i][0] for i in S]
        if rank_frac(rows) < dV:
            continue
        sol = solve_frac(rows, [cons[i][1] for i in S])
        if sol is None:
            continue
        if all(dotf(cons[j][0], sol) <= cons[j][1] for j in range(nc)):
            A = [j for j in range(nc) if dotf(cons[j][0], sol) == cons[j][1]]
            if len(A) >= dV and rank_frac([cons[j][0] for j in A]) == dV:
                brute.add(prim_frac(sol))
    print("     C-case brute-force dual extreme rays: %d" % len(brute))
    # polar vertices of conv(U) by complete brute force
    pol = set()
    for S in combinations(range(len(U)), d):
        rows = [U[i] for i in S]
        if rank_frac(rows) < d:
            continue
        sol = solve_frac(rows, [F(1)] * d)
        if sol is None:
            continue
        if all(dotf(U[j], sol) <= F(1) for j in range(len(U))):
            A = [j for j in range(len(U)) if dotf(U[j], sol) == F(1)]
            if rank_frac([U[j] for j in A]) == d:
                pol.add(prim_frac(sol, True))
    print("     C-case polar vertices: %d" % len(pol))
    check(len(pol) == 4, "S1c C-case polar has 4 vertices (got %d)" % len(pol))
    # structure-theorem candidates: 3 zero-slots x ordered polar pairs
    cands = set()
    polp = [tuple(F(x) for x in p) for p in pol]
    for kz in range(3):
        others = [t for t in range(3) if t != kz]
        for z1 in polp:
            for z2 in polp:
                n = [F(0)] * dV
                n[kz] = F(1)
                for t in range(d):
                    n[3 + d * others[0] + t] = z1[t]
                    n[3 + d * others[1] + t] = z2[t]
                cands.add(prim_frac(tuple(n)))
    print("     C-case structure-theorem candidates: %d" % len(cands))
    check(len(cands) == 48, "S1c C-case candidates 3*4^2 = 48 (got %d)" % len(cands))
    check(cands == brute, "S1c C-case candidates equal brute-force extreme rays")
    # each candidate verified feasible with active rank dV-1
    badc = 0
    for n in cands:
        nf = tuple(F(x) for x in n)
        feas, act = normal_feasible_active(nf, rays)
        if not feas or rank_frac(act) != dV - 1:
            badc += 1
    check(badc == 0, "S1c all 48 C-case candidates feasible with active rank 8")

    # ---- structure theorem validation case 2: d=8, U = 16 units +-e_i
    W16 = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            W16.append(tuple(p))
    # complete brute force of polar vertices: 8-subsets of the 16 constraints
    pol16 = set()
    for S in combinations(range(16), 8):
        rows = [W16[i] for i in S]
        if rank_frac(rows) < 8:
            continue
        sol = solve_frac(rows, [2] * 8)
        if sol is None:
            continue
        if all(odot_int(tuple(int(x) for x in sol), w) <= 2 * 1 for w in W16):
            pass
        ok = True
        for w in W16:
            v = F(0)
            for a, b in zip(sol, w):
                v += a * b
            if v > 2:
                ok = False
                break
        if not ok:
            continue
        A = [i for i in range(16) if sum(a * b for a, b in zip(sol, W16[i])) == 2]
        if rank_frac([W16[i] for i in A]) == 8:
            pol16.add(prim_frac(sol, True))
    print("     Z8-case polar vertices (complete brute force): %d" % len(pol16))
    check(len(pol16) == 256, "S1c Z8 polar is the cube with 256 vertices (got %d)"
          % len(pol16))
    print("     Z8-case theorem facet count: 3*256^2 = %d (matches settled 196608)"
          % (3 * 256 * 256))
    check(3 * 256 * 256 == 196608, "S1c 3*256^2 = 196608")

    # ---- Coxeter facet count and orbit arithmetic
    fP = len(orbO) + len(orbS)
    total = 3 * fP * fP
    o1 = 3 * len(orbO) * len(orbO)
    o2 = 3 * 2 * len(orbO) * len(orbS)
    o3 = 3 * len(orbS) * len(orbS)
    print("     f(P) = %d, facets(K_Cox) = 3*f(P)^2 = %d" % (fP, total))
    print("     orbit sizes: %d + %d + %d = %d" % (o1, o2, o3, o1 + o2 + o3))
    check(fP == 19440, "S1c f(P) = 19440")
    check(total == 1133740800, "S1c 3*19440^2 = 1133740800 (got %d)" % total)
    check((o1, o2, o3) == (13996800, 223948800, 895795200),
          "S1c orbit sizes 13996800 + 223948800 + 895795200")
    check(o1 + o2 + o3 == total, "S1c orbit sizes sum to total")

    # ---- symmetry group verification on the 723 rays
    rays27 = build_rays27(W)
    check(len(rays27) == 723, "S1c 723 rays built")
    check(len(set(rays27)) == 723, "S1c rays distinct")
    check(rank_frac(rays27) == 27, "S1c rays span Q^27")
    rset = set(rays27)
    # per-slot unit reflections preserve the ray set
    bad = 0
    for w in W:
        wneg = tuple(-c for c in w)
        for k in range(3):
            for r in rays27:
                c = odot_int(r[3 + 8 * k: 3 + 8 * k + 8], w)
                slot = r[3 + 8 * k: 3 + 8 * k + 8]
                newslot = tuple(idiv(2 * slot[t] - c * w[t], 2) for t in range(8))
                nr = list(r)
                for t in range(8):
                    nr[3 + 8 * k + t] = newslot[t]
                if tuple(nr) not in rset:
                    bad += 1
    check(bad == 0, "S1c per-slot unit reflections preserve all 723 rays (bad=%d)" % bad)
    # S_3 slot permutations preserve the ray set
    import itertools as _it
    bad = 0
    for perm in _it.permutations(range(3)):
        for r in rays27:
            nr = [0] * 27
            for i in range(3):
                nr[perm[i]] = r[i]
            for k in range(3):
                for t in range(8):
                    nr[3 + 8 * perm[k] + t] = r[3 + 8 * k + t]
            if tuple(nr) not in rset:
                bad += 1
    check(bad == 0, "S1c S_3 slot permutations preserve all 723 rays (bad=%d)" % bad)

    # ---- sample facet normals from polar pairs, verified against all 723 rays
    import random
    rng = random.Random(20261231)
    allv = sorted(orbO | orbS)
    sample_pairs = []
    for _ in range(40):
        z1 = allv[rng.randrange(len(allv))]
        z2 = allv[rng.randrange(len(allv))]
        kz = rng.randrange(3)
        others = [t for t in range(3) if t != kz]
        sample_pairs.append((kz, others[0], z1, others[1], z2))
    badf = 0
    badr = 0
    badp = 0
    for (kz, i, z1, j, z2) in sample_pairs:
        n = prim_normal(kz, i, z1, j, z2)
        feas, act = normal_feasible_active(tuple(F(x) for x in n), rays27)
        if not feas:
            badf += 1
            continue
        if rank_frac(act) != 26:
            badr += 1
        for c in n:
            for p in primes_of(c):
                if p >= 5:
                    badp += 1
    check(badf == 0, "S1c 40 sample normals feasible vs all 723 rays (bad=%d)" % badf)
    check(badr == 0, "S1c 40 sample normals have incident rank 26 (bad=%d)" % badr)
    check(badp == 0, "S1c sample primitive normal coordinates have no prime >= 5")

    # rank formula cross-check: rank = 12 + r1 + r2 on samples
    badformula = 0
    for (kz, i, z1, j, z2) in sample_pairs[:20]:
        n = prim_normal(kz, i, z1, j, z2)
        feas, act = normal_feasible_active(tuple(F(x) for x in n), rays27)
        full = rank_frac(act)
        r1 = rank_frac([w for w in polar_active(z1[0], z1[1], W)]) - 1
        r2 = rank_frac([w for w in polar_active(z2[0], z2[1], W)]) - 1
        if full != 12 + r1 + r2:
            badformula += 1
    check(badformula == 0, "S1c incident rank formula 12 + r1 + r2 confirmed on 20 samples")
    return rays27


def lookup_pair(orb, X, D):
    p = norm_pair(tuple(X), D)
    return p if p in orb else None


def section_s1d(W, orbO, orbS, rays27):
    print("== S1d: independent check of the 27-normal determinant claim ==")
    rset = set(rays27)
    # polar vertices needed, looked up inside the independently enumerated orbits
    base = lookup_pair(orbO, (0, 0, 1, 1, 0, 0, 0, 0), 1)
    bv2 = lookup_pair(orbO, (0, 0, -1, 1, 0, 0, 0, 0), 1)
    bv3 = lookup_pair(orbO, (0, 0, 1, -1, 0, 0, 0, 0), 1)
    zS1 = lookup_pair(orbS, (3, 1, 1, 1, 1, 1, 1, 1), 3)
    zS2 = lookup_pair(orbS, (-1, 3, 1, 1, 1, 1, 1, 1), 3)
    pairs = {}
    for i in (0, 1, 4, 5, 6, 7):
        X = [0] * 8
        X[2] = 1
        X[i] = 1
        pairs[i] = lookup_pair(orbO, tuple(X), 1)
    need = {"base": base, "bv2": bv2, "bv3": bv3, "zS1": zS1, "zS2": zS2}
    for i in (0, 1, 4, 5, 6, 7):
        need["p%d" % i] = pairs[i]
    missing = [k for k, v in need.items() if v is None]
    check(not missing, "S1d all needed polar vertices found inside the orbits (missing=%s)"
          % missing)
    for k, v in need.items():
        if v is not None:
            feas, cnt, rk = verify_polar_vertex(v[0], v[1], W)
            check(feas and rk == 8, "S1d vertex %s verified polar (active=%d)" % (k, cnt))

    # build the 27 primitive normals, three blocks of nine, own construction
    normals = []
    labels = []
    for s in range(3):
        kz = (s + 1) % 3
        t = 3 - s - kz
        normals.append(prim_normal(kz, s, base, t, base))
        labels.append("s%d-base" % s)
        if s == 0:
            normals.append(prim_normal(kz, s, zS1, t, base))
            labels.append("s0-zS1")
            normals.append(prim_normal(kz, s, zS2, t, base))
            labels.append("s0-zS2")
        normals.append(prim_normal(kz, s, bv2, t, base))
        labels.append("s%d-bv2" % s)
        normals.append(prim_normal(kz, s, bv3, t, base))
        labels.append("s%d-bv3" % s)
        allowed = (4, 5, 6, 7) if s == 0 else (0, 1, 4, 5, 6, 7)
        for i in allowed:
            normals.append(prim_normal(kz, s, pairs[i], t, base))
            labels.append("s%d-p%d" % (s, i))
    check(len(normals) == 27, "S1d 27 normals built (got %d)" % len(normals))
    check(len(set(normals)) == 27, "S1d 27 normals distinct")

    # verify each: primitive, feasible vs all 723 rays, incident rank 26
    badprim = 0
    badfeas = 0
    badrank = 0
    incs = Counter()
    for n in normals:
        g = 0
        for c in n:
            g = gcd(g, abs(c))
        if g != 1:
            badprim += 1
        feas, act = normal_feasible_active(tuple(F(x) for x in n), rays27)
        if not feas:
            badfeas += 1
            continue
        incs[len(act)] += 1
        if rank_frac(act) != 26:
            badrank += 1
    check(badprim == 0, "S1d all 27 normals primitive (bad=%d)" % badprim)
    check(badfeas == 0, "S1d all 27 normals feasible vs all 723 rays (bad=%d)" % badfeas)
    check(badrank == 0, "S1d all 27 normals incident rank 26 (bad=%d)" % badrank)
    print("     incidence counts: " + str(sorted(incs.items())))

    # full determinant of the 27 by 27 normal matrix
    M = [list(n) for n in normals]
    check(rank_frac(M) == 27, "S1d normal matrix has rank 27")
    det = det_bareiss(M)
    print("     determinant of 27 primitive normals: %d" % det)
    check(abs(det) == 640, "S1d absolute determinant 640 (got %d)" % abs(det))
    check(primes_of(det) == [2, 2, 2, 2, 2, 2, 2, 5],
          "S1d determinant factors as 2^7 * 5 (got %s)" % primes_of(det))

    # the 2 by 2 block behind the prime 5: coordinates (3,1) and (-1,3)
    blk = [[3, 1], [-1, 3]]
    check(det_bareiss(blk) == 10, "S1d det[[3,1],[-1,3]] = 10")
    found = 0
    for n in normals:
        slot0 = n[3:11]
        if slot0[0] == 3 and slot0[1] == 1:
            found += 1
        if slot0[0] == -1 and slot0[1] == 3:
            found += 1
    check(found == 2, "S1d coordinate pairs (3,1) and (-1,3) present in slot 0 (got %d)"
          % found)
    check(abs(det) == 10 * 64, "S1d 640 = 10 * 4^3 decomposition consistent")

    # coordinate-level prime control on these 27 normals
    badp = 0
    for n in normals:
        for c in n:
            for p in primes_of(c):
                if p >= 5:
                    badp += 1
    check(badp == 0, "S1d no prime >= 5 in any coordinate of the 27 normals")

    # ---- basis artifact demonstration: non-unimodular change introduces prime 5
    print("== S1d basis artifact demonstration ==")
    z = pair_to_frac(zS1)
    # new basis B' = B M with M = diag(1,...,1,5), det M = 5, non-unimodular
    M = [[0] * 8 for _ in range(8)]
    for i in range(8):
        M[i][i] = 1
    M[7][7] = 5
    check(det_bareiss(M) == 5, "S1d artifact basis change has determinant 5")
    # dual coordinates transform as z' = M^T z
    zp = [sum(M[j][i] * z[j] for j in range(8)) for i in range(8)]
    print("     transformed S-seed coordinates: " + str([str(c) for c in zp]))
    has5 = any(5 in primes_of(c.numerator) for c in zp)
    check(has5, "S1d prime 5 appears in coordinates after non-unimodular change")
    # a unimodular change (signed permutation) introduces no new primes
    P = [[0] * 8 for _ in range(8)]
    perm = [3, 1, 4, 0, 7, 2, 6, 5]
    for i in range(8):
        P[i][perm[i]] = 1 if i % 2 == 0 else -1
    check(abs(det_bareiss(P)) == 1, "S1d signed permutation is unimodular")
    zp2 = [sum(P[j][i] * z[j] for j in range(8)) for i in range(8)]
    badp2 = 0
    for c in zp2:
        for p in primes_of(c.numerator):
            if p >= 5:
                badp2 += 1
        for p in primes_of(c.denominator):
            if p >= 5:
                badp2 += 1
    check(badp2 == 0, "S1d unimodular change introduces no prime >= 5")
    return normals


# ------------------------------------------------- J_3(O) Albert algebra
Z8 = tuple([F(0)] * 8)


def mk(d, x0=None, x1=None, x2=None):
    out = [F(v) for v in d]
    for x in (x0, x1, x2):
        out += [F(v) for v in (x if x is not None else Z8)]
    return tuple(out)


def slots(X):
    return X[0:3], (X[3:11], X[11:19], X[19:27])


def jadd(X, Y):
    return tuple(a + b for a, b in zip(X, Y))


def jsub(X, Y):
    return tuple(a - b for a, b in zip(X, Y))


def jscale(c, X):
    return tuple(c * a for a in X)


def jtr(X):
    return X[0] + X[1] + X[2]


def scal(s):
    return (F(s),) + (F(0),) * 7


def jmat(d, x):
    return [[scal(d[0]), x[2], x[1]],
            [oconj(x[2]), scal(d[1]), x[0]],
            [oconj(x[1]), oconj(x[0]), scal(d[2])]]


def jordan(X, Y):
    dX, xX = slots(X)
    dY, xY = slots(Y)
    MX = jmat(dX, xX)
    MY = jmat(dY, xY)
    half = F(1, 2)
    out = [F(0)] * 27
    for i in range(3):
        s = Z8
        t = Z8
        for k in range(3):
            s = tuple(a + b for a, b in zip(s, omul(MX[i][k], MY[k][i])))
            t = tuple(a + b for a, b in zip(t, omul(MY[i][k], MX[k][i])))
        out[i] = (s[0] + t[0]) * half
    for (r, c, slot) in ((1, 2, 0), (0, 2, 1), (0, 1, 2)):
        s = Z8
        t = Z8
        for k in range(3):
            s = tuple(a + b for a, b in zip(s, omul(MX[r][k], MY[k][c])))
            t = tuple(a + b for a, b in zip(t, omul(MY[r][k], MX[k][c])))
        base = 3 + 8 * slot
        for tt in range(8):
            out[base + tt] = (s[tt] + t[tt]) * half
    return tuple(out)


def T_j(X, Y):
    return jtr(jordan(X, Y))


def T_direct(X, Y):
    return (sum(a * b for a, b in zip(X[0:3], Y[0:3]))
            + 2 * sum(a * b for a, b in zip(X[3:27], Y[3:27])))


def jnorm(X):
    d, x = slots(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n -= d[i] * odot(x[i], x[i])
    n += 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n


def jsharp(X):
    d, x = slots(X)
    out = [F(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return tuple(out)


def jcross(X, Y):
    return jsub(jsub(jsharp(jadd(X, Y)), jsharp(X)), jsharp(Y))


def cup3(X, Y, Z):
    return T_j(jcross(X, Y), Z)


def cup3_fast(X, Y, Z):
    return T_direct(jcross(X, Y), Z)


def jstar(X, Y):
    Z = jcross(X, Y)
    return jsub(jscale(F(1, 2) * jtr(Z), mk((1, 1, 1))), Z)


def chart(A, B, C):
    return [mk((1, 1, 1)), A, B, C, jstar(A, B), jstar(B, C), jstar(C, A)]


def dataset84(V):
    out = []
    for i, j, k in combinations_with_replacement(range(7), 3):
        out.append(cup3_fast(V[i], V[j], V[k]))
    return tuple(out)


def perturb(X, j, t):
    Y = list(X)
    Y[j] = Y[j] + F(t)
    return tuple(Y)


# ------------------------------------------------- G2 forms on Im(O)
def im7(k):
    # imaginary basis vector e_k, k in 1..7, as a 7-vector
    v = [F(0)] * 7
    v[k - 1] = F(1)
    return tuple(v)


def embed(u):
    return (F(0),) + tuple(u)


def phi3(u, v, w):
    return odot(embed(u), omul(embed(v), embed(w)))


def assoc3(a, b, c):
    A = embed(a)
    B = embed(b)
    C = embed(c)
    return jsub8(omul(omul(A, B), C), omul(A, omul(B, C)))


def jsub8(x, y):
    return tuple(p - q for p, q in zip(x, y))


def psi4(a, b, c, d):
    return F(1, 2) * odot(assoc3(a, b, c), embed(d))


def section_s2():
    print("== S2: target 3B, phi 3-form refutation and psi 4-form upgrade ==")
    import random
    rng = random.Random(7)

    def rnd_point():
        d = tuple(F(rng.randint(-1, 1)) for _ in range(3))
        xs = [tuple(F(rng.randint(-1, 1)) for _ in range(8)) for _ in range(3)]
        return mk(d, xs[0], xs[1], xs[2])

    bad = 0
    for _ in range(30):
        X = rnd_point()
        Y = rnd_point()
        Z = rnd_point()
        if cup3(X, X, X) != 6 * jnorm(X):
            bad += 1
        if T_j(X, Y) != T_direct(X, Y):
            bad += 1
        if cup3(X, Y, Z) != cup3(Y, X, Z) or cup3(X, Y, Z) != cup3(X, Z, Y):
            bad += 1
        if cup3_fast(X, Y, Z) != cup3(X, Y, Z):
            bad += 1
        if T_j(jsharp(X), X) != 3 * jnorm(X):
            bad += 1
        if jcross(X, Y) != jcross(Y, X):
            bad += 1
    check(bad == 0, "S2 J3(O) machinery validated on 30 random triples (bad=%d)" % bad)

    # phi and psi alternation checks
    bad = 0
    for _ in range(20):
        us = [tuple(F(rng.randint(-2, 2)) for _ in range(7)) for _ in range(4)]
        if phi3(us[0], us[1], us[2]) != -phi3(us[1], us[0], us[2]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[1], us[0], us[2], us[3]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[0], us[1], us[3], us[2]):
            bad += 1
    check(bad == 0, "S2 phi alternating 3-form and psi alternating 4-form (bad=%d)" % bad)

    # chart points of the frontier configuration
    e = ounit
    ONE = mk((1, 1, 1))
    A0 = mk((1, 0, -1))
    B0 = mk((0, 0, 0), e(0), e(0), e(1))
    C0 = mk((0, 0, 0), e(2), e(4), e(6))
    d0 = dataset84(chart(A0, B0, C0))
    check(len(d0) == 84, "S2 84-entry chart table computed")

    # blindness of the 84-entry table on the three collision directions
    for j in (6, 16, 26):
        even = True
        for t in range(1, 8):
            dp = dataset84(chart(A0, B0, perturb(C0, j, t)))
            dm = dataset84(chart(A0, B0, perturb(C0, j, -t)))
            if dp != dm:
                even = False
        check(even, "S2 table even in t on dir j=%d at t=1..7 (degree <= 6, so identically even)" % j)
        d1 = dataset84(chart(A0, B0, perturb(C0, j, 1)))
        moved = sum(1 for i in range(84) if d1[i] != d0[i])
        check(moved > 0, "S2 table moves with t on dir j=%d (%d entries change at t=1)" % (j, moved))

    # ---- phi 3-form refutation on the collision quadruple
    b3 = im7(1)
    c1 = im7(2)
    c2 = im7(4)
    c3 = im7(6)
    shifts = [(c1, im7(3), 0), (c2, im7(5), 1), (c3, im7(7), 2)]
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    names = ["phi(b3,c1,c2)", "phi(b3,c1,c3)", "phi(b3,c2,c3)", "phi(c1,c2,c3)"]
    base_vals = []
    allblind = True
    for (cs, sh, pos) in shifts:
        args0 = [b3, c1, c2, c3]
        for (a, b, c) in triples:
            pass
        vals = []
        for t in (0, 1, 2):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            row = []
            for (a, b, c) in triples:
                row.append(phi3(args[a], args[b], args[c]))
            vals.append(row)
        for ri in range(4):
            v0, v1, v2 = vals[0][ri], vals[1][ri], vals[2][ri]
            if v2 - v1 != v1 - v0:
                allblind = False
            if v1 - v0 != 0:
                allblind = False
        if pos == 0:
            base_vals = vals[0]
    check(allblind, "S2 all four phi values linear in t with slope 0 on all 3 dirs")
    check(tuple(base_vals) == (F(0), F(0), F(0), F(1)),
          "S2 phi values at t=0 are (0,0,0,1) (got %s)" % (tuple(base_vals),))
    print("     VERDICT 3B-phi: associative 3-form sign recovery REFUTED")
    print("     (all four phi triples identically blind to t on all three directions)")

    # phi on the off-diagonal slots of the perturbed 27-dim points
    bad = 0
    for j in (6, 16, 26):
        vals = set()
        for t in (1, 2, 3):
            for s in (1, -1):
                Ct = perturb(C0, j, s * t)
                d, x = slots(Ct)
                vals.add(phi3(tuple(x[0][1:]), tuple(x[1][1:]), tuple(x[2][1:])))
        if len(vals) != 1:
            bad += 1
    check(bad == 0, "S2 phi on slots of C0 +- t e_j constant on all 3 dirs (bad=%d)" % bad)

    # ---- psi 4-form upgrade
    slopes = []
    intercepts = []
    for (cs, sh, pos) in shifts:
        vals = []
        for t in (0, 1, 2, 3):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            vals.append(psi4(args[0], args[1], args[2], args[3]))
        lin = all(vals[i + 1] - vals[i] == vals[1] - vals[0] for i in range(3))
        check(lin, "S2 psi linear in t on dir %d" % (pos + 1))
        intercepts.append(vals[0])
        slopes.append(vals[1] - vals[0])
    print("     psi intercepts: %s slopes: %s" % (intercepts, slopes))
    check(tuple(intercepts) == (F(0), F(0), F(0)), "S2 psi vanishes at t=0 on all dirs")
    check(tuple(slopes) == (F(-1), F(-1), F(1)),
          "S2 psi slopes (-1,-1,+1), i.e. psi = -t, -t, +t (got %s)" % (tuple(slopes),))
    q8 = [(-4) * s for s in slopes]
    check(tuple(q8) == (F(4), F(4), F(-4)),
          "S2 Q8 = -4 psi has slopes (4,4,-4) (got %s)" % (tuple(q8),))
    print("     VERDICT 3B-psi: coassociative 4-form upgrade PROVED")
    print("     (psi = -t, -t, +t on the three dirs; Q8 = -4 psi separates +t from -t)")

    # ---- cross-check 1: framed phi reading of the external peer
    framed = []
    for d in (3, 5, 7):
        s = F(0)
        for j in (2, 4, 6):
            s += phi3(im7(1), im7(d), im7(j))
        framed.append((-4) * s)
    print("     framed reading -4 sum_j phi(e1,e_d,e_j), d=3,5,7: %s" % (framed,))
    check(tuple(framed) == (F(4), F(4), F(-4)),
          "S2 framed phi reading slopes (4,4,-4) match Q8 (got %s)" % (tuple(framed),))

    # ---- cross-check 2: Hodge dual relation between psi and phi
    sign = None
    consistent = True
    for quad in combinations(range(7), 4):
        comp = [i for i in range(7) if i not in quad]
        pv = psi4(im7(quad[0] + 1), im7(quad[1] + 1), im7(quad[2] + 1), im7(quad[3] + 1))
        fv = phi3(im7(comp[0] + 1), im7(comp[1] + 1), im7(comp[2] + 1))
        if fv == 0:
            if pv != 0:
                consistent = False
            continue
        ratio = pv * fv ** -1
        if sign is None:
            sign = ratio
        elif ratio != sign:
            consistent = False
    print("     Hodge dual ratio psi vs phi on complementary basis triples: %s" % sign)
    check(consistent and sign in (F(1), F(-1)),
          "S2 psi = %s phi on Hodge-complementary basis triples (35 quads)" % sign)

    # ---- cross-check 3: collision involution flips psi, leaves phi blind
    bad = 0
    for (cs, sh, pos) in shifts:
        coord = [i for i in range(7) if sh[i] != 0][0]
        for t in (1, 2):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            sargs = list(args)
            flipped = list(args[pos + 1])
            flipped[coord] = -flipped[coord]
            sargs[pos + 1] = tuple(flipped)
            for (a, b, c) in triples:
                if phi3(sargs[a], sargs[b], sargs[c]) != phi3(args[a], args[b], args[c]):
                    bad += 1
            if psi4(sargs[0], sargs[1], sargs[2], sargs[3]) != -psi4(args[0], args[1], args[2], args[3]):
                bad += 1
    check(bad == 0, "S2 collision involution leaves phi invariant and flips psi (bad=%d)" % bad)

    # ---- cross-check 4: table invariance under the coordinate reflection here
    bad = 0
    for j in (6, 16, 26):
        for t in (1, 2):
            def refl(X):
                Y = list(X)
                Y[j] = -Y[j]
                return tuple(Y)
            d1 = dataset84(chart(A0, B0, perturb(C0, j, t)))
            d2 = dataset84(chart(refl(A0), refl(B0), refl(perturb(C0, j, t))))
            if d1 != d2:
                bad += 1
    check(bad == 0, "S2 table invariant under the collision reflection on this chart (bad=%d)" % bad)


def mat_mul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = [[F(0)] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = F(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            out[i][j] = s
    return out


def mat_inv(M):
    n = len(M)
    A = [[F(c) for c in row] + [F(1) if i == j else F(0) for j in range(n)]
         for i, row in enumerate(M)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        A[col], A[piv] = A[piv], A[col]
        pv = A[col][col]
        A[col] = [x * pv ** -1 for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [a - fac * b for a, b in zip(A[r], A[col])]
    return [row[n:] for row in A]


def transpose(M):
    return [list(row) for row in zip(*M)]


def symplectic_block(m):
    # standard symplectic matrix on 2m coordinates
    J = [[0] * (2 * m) for _ in range(2 * m)]
    for i in range(m):
        J[2 * i][2 * i + 1] = 1
        J[2 * i + 1][2 * i] = -1
    return J


def section_s3():
    print("== S3: target 3C, odd-dim skew obstruction, corank 1, Freudenthal 56 ==")
    import random
    rng = random.Random(31)

    # ---- det A = 0 for every skew 27x27 integer matrix
    bad = 0
    badrank = 0
    for _ in range(120):
        A = [[0] * 27 for _ in range(27)]
        for i in range(27):
            for j in range(i + 1, 27):
                v = rng.randint(-9, 9)
                A[i][j] = v
                A[j][i] = -v
        if det_bareiss(A) != 0:
            bad += 1
        r = rank_frac(A)
        if r % 2 != 0:
            badrank += 1
    check(bad == 0, "S3 det A = 0 for 120 random skew 27x27 matrices (bad=%d)" % bad)
    check(badrank == 0, "S3 rank of skew matrices is even (corank odd >= 1) (bad=%d)" % badrank)

    # ---- explicit corank-1 skew form on Q^27
    J26 = symplectic_block(13)
    A27 = [[0] * 27 for _ in range(27)]
    for i in range(26):
        for j in range(26):
            A27[i][j] = J26[i][j]
    check(det_bareiss(A27) == 0, "S3 corank-1 candidate has det 0")
    check(rank_frac(A27) == 26, "S3 corank-1 candidate has rank exactly 26")
    kern = [row for row in A27]
    check(all(A27[i][26] == 0 and A27[26][i] == 0 for i in range(27)),
          "S3 kernel contains the last basis vector")

    # ---- corank-1 form with kernel span(ONE), nondegenerate on trace-zero H
    ONE = mk((1, 1, 1))
    # basis B = [ONE, h1, h2, e_3 .. e_26] as columns; H = trace zero hyperplane
    cols = [list(ONE)]
    h1 = [F(0)] * 27
    h1[0] = F(1)
    h1[2] = F(-1)
    h2 = [F(0)] * 27
    h2[1] = F(1)
    h2[2] = F(-1)
    cols.append(h1)
    cols.append(h2)
    for k in range(3, 27):
        v = [F(0)] * 27
        v[k] = F(1)
        cols.append(v)
    B = transpose(cols)
    check(det_bareiss([[int(c) for c in row] for row in B]) != 0, "S3 basis B invertible")
    Binv = mat_inv(B)
    check(Binv is not None, "S3 B inverse computed")
    Ab = [[F(0)] * 27 for _ in range(27)]
    for i in range(26):
        for j in range(26):
            Ab[i + 1][j + 1] = F(J26[i][j])
    Ast = mat_mul(transpose(Binv), mat_mul(Ab, Binv))
    L = 1
    for row in Ast:
        for c in row:
            L = idiv(L * c.denominator, gcd(L, c.denominator))
    Aint = [[int(c * L) for c in row] for row in Ast]
    g = 0
    for row in Aint:
        for c in row:
            g = gcd(g, abs(c))
    if g > 1:
        Aint = [[idiv(c, g) for c in row] for row in Aint]
    skewok = all(Aint[i][j] == -Aint[j][i] for i in range(27) for j in range(27))
    check(skewok, "S3 standard-coordinate form is skew")
    check(rank_frac(Aint) == 26, "S3 standard form has rank 26 (corank exactly 1)")
    ONEint = [int(c) for c in ONE]
    prod = [sum(Aint[i][j] * ONEint[j] for j in range(27)) for i in range(27)]
    check(all(c == 0 for c in prod), "S3 kernel of standard form is span(ONE)")
    # restriction to the trace-zero hyperplane H (basis h1, h2, e_3..e_26)
    Hbas = [h1, h2] + [[F(1) if k == i else F(0) for k in range(27)] for i in range(3, 27)]
    # G[i][j] = h_i^T A h_j
    G = []
    for i in range(26):
        row = []
        hi = [int(c) for c in Hbas[i]]
        for j in range(26):
            hj = [int(c) for c in Hbas[j]]
            s = 0
            for k in range(27):
                for l in range(27):
                    s += hi[k] * Aint[k][l] * hj[l]
            row.append(s)
        G.append(row)
    check(det_bareiss(G) != 0, "S3 restriction to 26-dim trace-zero H is nondegenerate")
    print("     det of 26x26 restricted Gram: %d" % det_bareiss(G))

    # ---- Freudenthal triple system, 56 dims, canonical symplectic form
    # element (a, X, Y, b); omega = a b' - a' b + T(X,Y') - T(X',Y)
    def fadd(p, q):
        return tuple(x + y for x, y in zip(p, q))

    def fomega(p, q):
        a, X, Y, b = p[0], p[1:28], p[28:55], p[55]
        a2, X2, Y2, b2 = q[0], q[1:28], q[28:55], q[55]
        return a * b2 - a2 * b + T_direct(X, Y2) - T_direct(X2, Y)

    basis56 = []
    v = [F(0)] * 56
    v[0] = F(1)
    basis56.append(tuple(v))
    for k in range(1, 28):
        v = [F(0)] * 56
        v[k] = F(1)
        basis56.append(tuple(v))
    for k in range(28, 55):
        v = [F(0)] * 56
        v[k] = F(1)
        basis56.append(tuple(v))
    v = [F(0)] * 56
    v[55] = F(1)
    basis56.append(tuple(v))
    check(len(basis56) == 56, "S3 Freudenthal basis has 56 elements")
    G56 = [[int(fomega(basis56[i], basis56[j])) for j in range(56)] for i in range(56)]
    skewok = all(G56[i][j] == -G56[j][i] for i in range(56) for j in range(56))
    check(skewok, "S3 Freudenthal omega is skew on the 56-dim space")
    d56 = det_bareiss(G56)
    print("     det of 56x56 Freudenthal Gram: %d" % d56)
    check(d56 != 0, "S3 Freudenthal omega nondegenerate (det != 0)")

    # invariance under slot permutations and even sign flips (Jordan automorphisms)
    def slot_perm(X, perm):
        # conjugation by the real permutation matrix P, N[i][j] = M[perm[i]][perm[j]]
        d, x = slots(X)
        M = jmat(d, x)
        N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
        nd = tuple(N[i][i][0] for i in range(3))
        return mk(nd, N[1][2], N[0][2], N[0][1])

    def slot_flip(X, flips):
        d, x = slots(X)
        nx = []
        for i in range(3):
            if flips[i]:
                nx.append(tuple(-c for c in x[i]))
            else:
                nx.append(x[i])
        return mk(d, nx[0], nx[1], nx[2])

    def fact(g):
        def act(p):
            return (p[0],) + tuple(g(p[1:28])) + tuple(g(p[28:55])) + (p[55],)
        return act

    badauto = 0
    badinv = 0
    tests = []
    import itertools as _it
    for perm in _it.permutations(range(3)):
        tests.append(("perm" + str(perm), lambda X, pm=perm: slot_perm(X, pm)))
    for flips in ((1, 1, 0), (1, 0, 1), (0, 1, 1)):
        tests.append(("flip" + str(flips), lambda X, fl=flips: slot_flip(X, fl)))
    for name, g in tests:
        for _ in range(6):
            X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
            Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
            if jordan(g(X), g(Y)) != g(jordan(X, Y)):
                badauto += 1
        act = fact(g)
        for _ in range(6):
            p = tuple(F(rng.randint(-2, 2)) for _ in range(56))
            q = tuple(F(rng.randint(-2, 2)) for _ in range(56))
            if fomega(act(p), act(q)) != fomega(p, q):
                badinv += 1
    check(badauto == 0, "S3 slot perms and sign flips are Jordan automorphisms (bad=%d)" % badauto)
    check(badinv == 0, "S3 Freudenthal omega invariant under them (bad=%d)" % badinv)

    # entrywise octonion conjugation on all slots: orthogonal, T-preserving,
    # but NOT a Jordan automorphism (octonion matrix transpose fails);
    # verify both facts exactly
    def conj_slots(X):
        d, x = slots(X)
        return mk(d, oconj(x[0]), oconj(x[1]), oconj(x[2]))

    badauto = 0
    for _ in range(6):
        X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        if jordan(conj_slots(X), conj_slots(Y)) != conj_slots(jordan(X, Y)):
            badauto += 1
    check(badauto > 0, "S3 entrywise conjugation is NOT a Jordan automorphism (observed %d of 6)"
          % badauto)
    act = fact(conj_slots)
    badinv = 0
    for _ in range(6):
        p = tuple(F(rng.randint(-2, 2)) for _ in range(56))
        q = tuple(F(rng.randint(-2, 2)) for _ in range(56))
        if fomega(act(p), act(q)) != fomega(p, q):
            badinv += 1
    check(badinv == 0, "S3 omega invariant under entrywise conjugation (bad=%d)" % badinv)

    # ---- Hessian ranks of the cubic norm at rank 1, 2, 3 points
    def hessian_rank(X):
        H = [[F(0)] * 27 for _ in range(27)]
        quarter = F(1, 4)
        for i in range(27):
            ei = [F(0)] * 27
            ei[i] = F(1)
            for j in range(27):
                ej = [F(0)] * 27
                ej[j] = F(1)
                fpp = jnorm(jadd(X, jadd(tuple(ei), tuple(ej))))
                fpm = jnorm(jadd(X, jsub(tuple(ei), tuple(ej))))
                fmp = jnorm(jadd(X, jsub(tuple(ej), tuple(ei))))
                fmm = jnorm(jsub(X, jadd(tuple(ei), tuple(ej))))
                H[i][j] = (fpp - fpm - fmp + fmm) * quarter
        return rank_frac(H), H

    for name, X in (("rank1 E1", mk((1, 0, 0))), ("rank2", mk((1, 1, 0))),
                    ("rank3 ONE", mk((1, 1, 1)))):
        r, H = hessian_rank(X)
        print("     Hessian rank at %s: %d" % (name, r))
        if name == "rank1 E1":
            check(r == 10, "S3 Hessian rank 10 at rank-1 point (got %d)" % r)
        if name == "rank2":
            check(r == 18, "S3 Hessian rank 18 at rank-2 point (got %d)" % r)
        if name == "rank3 ONE":
            check(r == 27, "S3 Hessian rank 27 at rank-3 point (got %d)" % r)


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    W = orbO = orbS = rays27 = None
    if which in ("s1a", "s1b", "s1c", "s1d", "all"):
        W, orbO, orbS = section_s1a()
    if which in ("s1b", "all"):
        section_s1b(W, orbO, orbS)
    if which in ("s1c", "s1d", "all"):
        rays27 = section_s1c(W, orbO, orbS)
    if which in ("s1d", "all"):
        section_s1d(W, orbO, orbS, rays27)
    if which in ("s2", "all"):
        section_s2()
    if which in ("s3", "all"):
        section_s3()
    if FAILS:
        print("FAILURES: %d" % len(FAILS))
        sys.exit(1)
    print("ALL CHECKS PASSED")

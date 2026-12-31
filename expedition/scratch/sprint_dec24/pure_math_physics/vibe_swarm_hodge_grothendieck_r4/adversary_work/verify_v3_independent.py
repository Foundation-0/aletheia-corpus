# verify_v3_independent.py
# Zero-shared-code independent verification of the Vector 3 drop
# (vector3_coxeter_g2.py and VECTOR3_FINDINGS.md, frozen digests
# c8e63668... and ed095b7b...). Written from raw mathematical
# definitions only: no import of the vector module, no copied helpers.
# Pure stdlib int and Fraction. No floats, no assert, no division operator.
# Run from adversary_work:
#   PYTHONDONTWRITEBYTECODE=1 python3 -I -B verify_v3_independent.py STAGE
# Stages: A units, B polar, C rays, D forms, E skew
import hashlib
import sys
import time
from fractions import Fraction as F
from math import gcd
from itertools import combinations, product, permutations, combinations_with_replacement
from collections import Counter

FAILS = []


def check(name, ok):
    if ok:
        print("PASS " + name)
    else:
        print("FAIL " + name)
        FAILS.append(name)


def idiv(a, b):
    q, r = divmod(a, b)
    if r != 0:
        raise ValueError("inexact integer division")
    return q


def lcm2(a, b):
    return idiv(a * b, gcd(a, b))


def digests_ok():
    root = "../"
    expect = {
        "vector3_coxeter_g2.py":
            "c8e63668ef6a046e32d51d06396bd15479d89cc862eb5eae71fe82eeda14170c",
        "VECTOR3_FINDINGS.md":
            "ed095b7b4a0d7d3f1278f942c32db403d70c8723af562e154cecc0a61828e283",
    }
    ok = True
    for name, want in expect.items():
        h = hashlib.sha256()
        with open(root + name, "rb") as fh:
            h.update(fh.read())
        got = h.hexdigest()
        check("frozen digest match for " + name, got == want)
        if got != want:
            ok = False
    return ok


# ------------------------------------------------------------ exact linear algebra
def rank_frac(rows):
    # exact rank over Q, Fraction Gauss-Jordan with full elimination
    A = [[F(c) for c in r] for r in rows]
    n = len(A)
    if n == 0:
        return 0
    m = len(A[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = A[r][c] ** -1
        A[r] = [x * inv for x in A[r]]
        for i in range(n):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [a - fac * b for a, b in zip(A[i], A[r])]
        r += 1
        if r == n:
            break
    return r


def rank_int(rows):
    # exact rank of an integer matrix, fraction-free cross multiplication
    A = [list(r) for r in rows]
    n = len(A)
    if n == 0:
        return 0
    m = len(A[0])
    r = 0
    for c in range(m):
        piv = None
        for i in range(r, n):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][c]
        for i in range(r + 1, n):
            if A[i][c] != 0:
                f = A[i][c]
                A[i] = [pv * x - f * y for x, y in zip(A[i], A[r])]
        r += 1
        if r == n:
            break
    return r


def det_frac(M):
    # exact determinant over Q via Gaussian elimination (Fraction pivots)
    n = len(M)
    A = [[F(c) for c in row] for row in M]
    sign = 1
    det = F(1)
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return F(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        pv = A[col][col]
        det = det * pv
        inv = pv ** -1
        for r in range(col + 1, n):
            if A[r][col] != 0:
                fac = A[r][col] * inv
                A[r] = [a - fac * b for a, b in zip(A[r], A[col])]
    return det * sign


def det_cofactor(M):
    # independent cofactor expansion, used to cross-validate det_frac
    n = len(M)
    if n == 1:
        return F(M[0][0])
    total = F(0)
    for j in range(n):
        if M[0][j] == 0:
            continue
        minor = [[M[i][k] for k in range(n) if k != j] for i in range(1, n)]
        total = total + ((-1) ** j) * F(M[0][j]) * det_cofactor(minor)
    return total


def solve_square(rows, rhs):
    # exact solve of a square system over Q; None when singular
    n = len(rows)
    A = [[F(c) for c in row] + [F(b)] for row, b in zip(rows, rhs)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return None
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv = A[col][col] ** -1
        A[col] = [x * inv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [a - fac * b for a, b in zip(A[r], A[col])]
    return tuple(A[i][n] for i in range(n))


def mat_inv_frac(M):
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
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
        inv = A[col][col] ** -1
        A[col] = [x * inv for x in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [a - fac * b for a, b in zip(A[r], A[col])]
    return [row[n:] for row in A]


def mat_mul_frac(A, B):
    n = len(A)
    m = len(B[0])
    kk = len(B)
    out = [[F(0)] * m for _ in range(n)]
    for i in range(n):
        for j in range(m):
            s = F(0)
            for t in range(kk):
                s = s + A[i][t] * B[t][j]
            out[i][j] = s
    return out


def transpose(M):
    return [list(row) for row in zip(*M)]


def prime_factors(x):
    x = abs(x)
    fs = []
    d = 2
    while d * d <= x:
        while x % d == 0:
            fs.append(d)
            x = idiv(x, d)
        d += 1
    if x > 1:
        fs.append(x)
    return fs


# ------------------------------------------------------------ octonions from raw Fano data
LINES = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6), (2, 5, 7), (3, 4, 7), (3, 6, 5))


def fano_ok():
    # the line list must be a genuine projective plane of order 2
    pts = sorted(set(x for t in LINES for x in t))
    if pts != list(range(1, 8)):
        return False
    if len(LINES) != 7 or any(len(t) != 3 for t in LINES):
        return False
    for a, b in combinations(pts, 2):
        if sum(1 for t in LINES if a in t and b in t) != 1:
            return False
    # explicit isomorphism with PG(2,2) built from scratch
    pg = [v for v in product((0, 1), repeat=3) if v != (0, 0, 0)]
    plines = set()
    for a, b in combinations(pg, 2):
        c = tuple((a[i] + b[i]) % 2 for i in range(3))
        plines.add(frozenset((a, b, c)))
    if len(pg) != 7 or len(plines) != 7:
        return False
    assign = {}
    used = set()
    order = list(pts)

    def bt(idx):
        if idx == len(order):
            return True
        p = order[idx]
        for v in pg:
            if v in used:
                continue
            ok = True
            for t in LINES:
                if p in t:
                    others = [x for x in t if x != p]
                    if all(x in assign for x in others):
                        s = tuple((assign[others[0]][i] + assign[others[1]][i] + v[i]) % 2
                                  for i in range(3))
                        if s != (0, 0, 0):
                            ok = False
                            break
            if not ok:
                continue
            assign[p] = v
            used.add(v)
            if bt(idx + 1):
                return True
            del assign[p]
            used.discard(v)
        return False

    return bt(0)


def build_mult():
    # structure constants straight from the raw Fano definition:
    # e_a e_b = e_c with positive sign when (a,b,c) is cyclic on its line
    M = {}
    for i in range(8):
        for j in range(8):
            if i == 0:
                M[(i, j)] = (1, j)
            elif j == 0:
                M[(i, j)] = (1, i)
            elif i == j:
                M[(i, j)] = (-1, 0)
            else:
                found = None
                for t in LINES:
                    if i in t and j in t:
                        k = sum(t) - i - j
                        cyc = ((t[0], t[1]), (t[1], t[2]), (t[2], t[0]))
                        s = 1 if (i, j) in cyc else -1
                        found = (s, k)
                        break
                if found is None:
                    raise ValueError("pair not on any line")
                M[(i, j)] = found
    return M


MULT = build_mult()


def omul(x, y):
    out = [F(0)] * 8
    for i in range(8):
        xi = x[i]
        if xi == 0:
            continue
        for j in range(8):
            yj = y[j]
            if yj == 0:
                continue
            s, k = MULT[(i, j)]
            out[k] = out[k] + s * xi * yj
    return tuple(out)


def omul_int(x, y):
    out = [0] * 8
    for i in range(8):
        xi = x[i]
        if xi == 0:
            continue
        for j in range(8):
            yj = y[j]
            if yj == 0:
                continue
            s, k = MULT[(i, j)]
            out[k] = out[k] + s * xi * yj
    return tuple(out)


def odot_int(x, y):
    s = 0
    for a, b in zip(x, y):
        s = s + a * b
    return s


def odot_frac(x, y):
    s = F(0)
    for a, b in zip(x, y):
        s = s + a * b
    return s


def oconj(x):
    return (x[0],) + tuple(-c for c in x[1:])


def obasis(k):
    return tuple(F(1) if i == k else F(0) for i in range(8))


# ------------------------------------------------------------ stage A: units
def hamming_code_independent():
    # extended Hamming [8,4,4] code built from the cyclic (7,4) code with
    # generator polynomial x^3 + x + 1, extended by an overall parity bit
    def polymul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i + j] = out[i + j] ^ 1
        return out

    g = [1, 1, 0, 1]
    words = set()
    for m in range(16):
        msg = [(m >> i) & 1 for i in range(4)]
        cw = polymul(msg, g)
        cw = cw + [0] * (7 - len(cw))
        par = sum(cw) % 2
        mask = 0
        for i in range(7):
            if cw[i]:
                mask |= 1 << i
        if par:
            mask |= 1 << 7
        words.add(mask)
    return words


def plane_code():
    # code as specified in the findings: masks from oriented Fano lines
    # with the 0 to 1 coordinate transpose, plus complements, 0 and full
    def tr(i):
        return {0: 1, 1: 0}.get(i, i)

    planes = set()
    for t in LINES:
        m = 0
        for i in (0,) + t:
            m |= 1 << tr(i)
        planes.add(m)
    code = set(planes)
    for m in planes:
        code.add(255 - m)
    code.add(0)
    code.add(255)
    return code


def enumerate_units(code):
    # fully independent brute-force enumeration: all integer vectors with
    # entries in {-2..2}, norm squared 4, and parity mask inside the code
    S = set()
    for m in code:
        S.add(tuple((m >> i) & 1 for i in range(8)))
    W = []
    for c in product((-2, -1, 0, 1, 2), repeat=8):
        if sum(x * x for x in c) != 4:
            continue
        if tuple(x % 2 for x in c) in S:
            W.append(c)
    return W


def stage_A():
    print("== Stage A: octonion table, code, 240 units, 57600 products ==")
    check("Fano line list is a projective plane of order 2 (PG(2,2) isomorph)",
          fano_ok())
    # composition law on an exact spanning grid: the identity is degree 2
    # in each argument, so basis vectors plus pairwise and triple sums
    # suffice; we verify on that grid exactly
    basis = [tuple(1 if i == k else 0 for i in range(8)) for k in range(8)]
    pts = set(basis)
    for i, j in combinations(range(8), 2):
        pts.add(tuple(basis[i][k] + basis[j][k] for k in range(8)))
    for i, j, k in combinations(range(8), 3):
        pts.add(tuple(basis[i][t] + basis[j][t] + basis[k][t] for t in range(8)))
    pts = sorted(pts)
    bad = 0
    for x in pts:
        nx = sum(c * c for c in x)
        for y in pts:
            w = omul_int(x, y)
            if sum(c * c for c in w) != nx * sum(c * c for c in y):
                bad = bad + 1
    check("composition law exact on spanning grid (%d points, %d pairs)"
          % (len(pts), len(pts) * len(pts)), bad == 0)
    # alternativity, flexibility, conjugation identities on random points
    import random
    rng = random.Random(20261231)
    bad = 0
    for _ in range(300):
        x = tuple(rng.randint(-3, 3) for _ in range(8))
        y = tuple(rng.randint(-3, 3) for _ in range(8))
        if omul_int(omul_int(x, y), x) != omul_int(x, omul_int(y, x)):
            bad = bad + 1
        if omul_int(omul_int(x, x), y) != omul_int(x, omul_int(x, y)):
            bad = bad + 1
        if omul_int(x, omul_int(y, y)) != omul_int(omul_int(x, y), y):
            bad = bad + 1
        if omul_int(x, oconj(x)) != tuple([sum(c * c for c in x)] + [0] * 7):
            bad = bad + 1
        if oconj(omul_int(x, y)) != omul_int(oconj(y), oconj(x)):
            bad = bad + 1
    check("alternativity, flexibility, conjugation identities on 300 random pairs",
          bad == 0)
    # code cross-check: independent Hamming construction vs findings code
    ham = hamming_code_independent()
    plane = plane_code()
    check("independent Hamming [8,4,4] code has 16 words", len(ham) == 16)
    wts = sorted(set(bin(m).count("1") for m in ham))
    check("Hamming code weights are exactly {0,4,8}", wts == [0, 4, 8])
    check("findings plane code has 16 words", len(plane) == 16)
    closed = all((a ^ b) in plane for a in plane for b in plane)
    check("findings plane code is XOR-closed (linear)", closed)
    same = (ham == plane)
    if not same:
        # check equivalence under a coordinate permutation
        equiv = False
        for perm in permutations(range(8)):
            img = set()
            for m in ham:
                n = 0
                for i in range(8):
                    if (m >> i) & 1:
                        n |= 1 << perm[i]
                img.add(n)
            if img == plane:
                equiv = True
                break
        check("Hamming code equals plane code up to coordinate permutation", equiv)
    else:
        check("Hamming code equals plane code exactly", True)
    # units by brute force
    W = enumerate_units(plane)
    check("brute-force unit enumeration gives exactly 240 units", len(W) == 240)
    check("240 units distinct", len(set(W)) == 240)
    check("all units have norm squared 4 (E8 roots scaled by 2)",
          all(sum(x * x for x in w) == 4 for w in W))
    uset = set(W)
    # full 57600 product loop: closure, composition, conjugate closure
    bad_close = 0
    bad_comp = 0
    for w1 in W:
        for w2 in W:
            p = omul_int(w1, w2)
            half = tuple(idiv(c, 2) for c in p)
            if half not in uset:
                bad_close = bad_close + 1
            if sum(c * c for c in p) != 16:
                bad_comp = bad_comp + 1
    check("unit loop closed under product on all 57600 pairs", bad_close == 0)
    check("composition law |xy|^2 = |x|^2 |y|^2 on all 57600 unit pairs",
          bad_comp == 0)
    bad_conj = 0
    bad_uu = 0
    for w in W:
        if oconj(w) not in uset:
            bad_conj = bad_conj + 1
        if omul_int(w, oconj(w)) != (4, 0, 0, 0, 0, 0, 0, 0):
            bad_uu = bad_uu + 1
    check("unit loop closed under conjugation", bad_conj == 0)
    check("u times conjugate(u) = 1 for every unit (w times wbar = 4)",
          bad_uu == 0)
    # Gram distribution per unit
    expect = {F(1): 1, F(1, 2): 56, F(0): 126, F(-1, 2): 56, F(-1): 1}
    dists = set()
    for w1 in W:
        c = Counter()
        for w2 in W:
            c[F(odot_int(w1, w2), 4)] += 1
        dists.add(tuple(sorted((str(k), v) for k, v in c.items())))
    check("single Gram distribution across all 240 units", len(dists) == 1)
    d0 = dict()
    for w1 in W[:1]:
        for w2 in W:
            k = F(odot_int(w1, w2), 4)
            d0[k] = d0.get(k, 0) + 1
    check("Gram distribution is exactly {1:1, 1/2:56, 0:126, -1/2:56, -1:1}",
          d0 == expect)
    print("   Gram distribution: " + str(sorted((str(k), v) for k, v in d0.items())))
    return W


# ------------------------------------------------------------ stage B: polar vertices
def norm_pair(X, D):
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


def reflect_pair(X, D, w):
    # reflection of the polar point z = X per D across the unit hyperplane
    # orthogonal to u = w per 2:  z maps to z - 2 <z,u> u
    c = odot_int(X, w)
    nX = tuple(2 * X[i] - c * w[i] for i in range(8))
    return norm_pair(nX, 2 * D)


def polar_feasible_active(X, D, W):
    # polar condition <z,u> <= 1 for all units u = w per 2, i.e.
    # <X,w> <= 2D; active when equality holds
    act = []
    for w in W:
        d = odot_int(X, w)
        if d > 2 * D:
            return False, []
        if d == 2 * D:
            act.append(w)
    return True, act


def orbit_of(seed, gens):
    seen = {seed}
    queue = [seed]
    while queue:
        cur = queue.pop()
        for w in gens:
            nxt = reflect_pair(cur[0], cur[1], w)
            if nxt not in seen:
                seen.add(nxt)
                queue.append(nxt)
    return seen


def stage_B(W):
    print("== Stage B: polar vertices, W(E8) orbits, prime control ==")
    seedO = norm_pair((0, 0, 1, 1, 0, 0, 0, 0), 1)
    seedS = norm_pair((3, 1, 1, 1, 1, 1, 1, 1), 3)
    for name, sd, want in (("O", seedO, 14), ("S", seedS, 8)):
        feas, act = polar_feasible_active(sd[0], sd[1], W)
        rk = rank_int(act) if feas else -1
        check("seed %s is a polar vertex (feasible, active rank 8)" % name,
              feas and rk == 8)
        check("seed %s active unit count is %d" % (name, want),
              feas and len(act) == want)
        print("   seed %s active count %d rank %d" % (name, len(act), rk))
    # 120 reflection generators, one per unit up to sign
    gens = []
    seenk = set()
    for w in W:
        key = min(w, tuple(-c for c in w))
        if key in seenk:
            continue
        seenk.add(key)
        gens.append(w)
    check("120 distinct unit reflections (units up to sign)", len(gens) == 120)
    orbO = orbit_of(seedO, gens)
    orbS = orbit_of(seedS, gens)
    print("   orbit sizes: O %d, S %d" % (len(orbO), len(orbS)))
    check("O-orbit size 2160", len(orbO) == 2160)
    check("S-orbit size 17280", len(orbS) == 17280)
    check("orbits disjoint", len(orbO & orbS) == 0)
    check("total polar vertices 19440", len(orbO | orbS) == 19440)
    # every orbit element verified as a genuine polar vertex
    badO = 0
    cntO = Counter()
    for (X, D) in orbO:
        feas, act = polar_feasible_active(X, D, W)
        if not feas or rank_int(act) != 8:
            badO = badO + 1
        else:
            cntO[len(act)] += 1
    badS = 0
    cntS = Counter()
    for (X, D) in orbS:
        feas, act = polar_feasible_active(X, D, W)
        if not feas or rank_int(act) != 8:
            badS = badS + 1
        else:
            cntS[len(act)] += 1
    check("all 2160 O-orbit elements are polar vertices with active rank 8",
          badO == 0)
    check("all 17280 S-orbit elements are polar vertices with active rank 8",
          badS == 0)
    print("   O incidence counts: " + str(sorted(cntO.items())))
    print("   S incidence counts: " + str(sorted(cntS.items())))
    check("O-type incidence exactly 14 for every vertex", set(cntO.keys()) == {14})
    check("S-type incidence exactly 8 for every vertex", set(cntS.keys()) == {8})
    # incidence double count
    per_unit = Counter()
    for (X, D) in (orbO | orbS):
        feas, act = polar_feasible_active(X, D, W)
        for w in act:
            per_unit[w] += 1
    vals = set(per_unit.values())
    check("each of the 240 units lies on exactly 702 polar vertices",
          len(per_unit) == 240 and vals == {702})
    total = sum(per_unit.values())
    check("total incidences 168480 = 2160*14 + 17280*8",
          total == 168480 and total == 2160 * 14 + 17280 * 8)
    # prime control over all 19440 vertices
    stats = {}
    for label, orb in (("O", orbO), ("S", orbS)):
        dens = Counter()
        nums = Counter()
        nprimes = Counter()
        ipdens = Counter()
        for (X, D) in orb:
            for c in X:
                g = gcd(abs(c), D)
                dens[idiv(D, g)] += 1
                nums[abs(idiv(c, g))] += 1
                for p in prime_factors(idiv(c, g)):
                    nprimes[p] += 1
            for w in W:
                v = odot_int(X, w)
                g = gcd(abs(v), 2 * D)
                ipdens[idiv(2 * D, g)] += 1
        stats[label] = (dens, nums, nprimes, ipdens)
        print("   %s coord dens %s nums %s numprimes %s ipdens %s"
              % (label, sorted(dens.items()), sorted(nums.items()),
                 sorted(nprimes.items()), sorted(ipdens.items())))
    dO, nO, pO, iO = stats["O"]
    dS, nS, pS, iS = stats["S"]
    check("O-type coordinate denominators inside {1,2}", set(dO.keys()) <= {1, 2})
    check("O-type coordinate numerators inside {0,1,2}", set(nO.keys()) <= {0, 1, 2})
    check("O-type numerator primes inside {2}", set(pO.keys()) <= {2})
    check("S-type coordinate denominators inside {1,3}", set(dS.keys()) <= {1, 3})
    check("S-type coordinate numerators inside {0,1,2,3}",
          set(nS.keys()) <= {0, 1, 2, 3})
    check("S-type numerator primes inside {2,3}", set(pS.keys()) <= {2, 3})
    check("O-type inner product denominators inside {1,2} with max exactly 2",
          set(iO.keys()) <= {1, 2} and max(iO.keys()) == 2)
    check("S-type inner product denominators inside {1,3} with max exactly 3",
          set(iS.keys()) <= {1, 3} and max(iS.keys()) == 3)
    allp = set(pO.keys()) | set(pS.keys())
    check("no prime >= 5 in any polar vertex coordinate", allp <= {2, 3})
    return orbO, orbS


# ------------------------------------------------------------ stage C: rays and normals
def build_rays27(W):
    # 27-dim integer rays: 2E_i plus, per slot k and unit w, the ray with
    # diagonal 2 at the two positions other than k and w in slot k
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


def prim_normal(kz, i, z1, j, z2):
    # facet normal candidate: diagonal 1 at kz, z1 in slot i, z2 in slot j,
    # zero in slot kz; scaled to primitive integers
    n = [F(0)] * 27
    n[kz] = F(1)
    b1 = 3 + 8 * i
    b2 = 3 + 8 * j
    f1 = [F(c, z1[1]) for c in z1[0]]
    f2 = [F(c, z2[1]) for c in z2[0]]
    for t in range(8):
        n[b1 + t] = f1[t]
        n[b2 + t] = f2[t]
    L = 1
    for c in n:
        L = lcm2(L, c.denominator)
    ints = [int(c * L) for c in n]
    g = 0
    for c in ints:
        g = gcd(g, abs(c))
    if g > 1:
        ints = [idiv(c, g) for c in ints]
    return tuple(ints)


def normal_feasible_active(n, rays):
    act = []
    for r in rays:
        d = 0
        for a, b in zip(n, r):
            d = d + a * b
        if d < 0:
            return False, []
        if d == 0:
            act.append(r)
    return True, act


def prim_dir(v):
    # primitive integer representative of a rational direction, canonical sign
    L = 1
    for x in v:
        L = lcm2(L, x.denominator)
    ints = [int(x * L) for x in v]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    if g > 1:
        ints = [idiv(x, g) for x in ints]
    for x in ints:
        if x != 0:
            if x < 0:
                ints = [-t for t in ints]
            break
    return tuple(ints)


def prim_point(v):
    # primitive integer representative of a rational point, sign kept
    L = 1
    for x in v:
        L = lcm2(L, x.denominator)
    ints = [int(x * L) for x in v]
    g = 0
    for x in ints:
        g = gcd(g, abs(x))
    if g > 1:
        ints = [idiv(x, g) for x in ints]
    return tuple(ints)


def stage_C(W, orbO, orbS):
    print("== Stage C: 723 rays, structure theorem, facet count, 27 normals ==")
    rays27 = build_rays27(W)
    check("723 rays built", len(rays27) == 723)
    check("723 rays distinct", len(set(rays27)) == 723)
    check("rays span Q^27 (rank 27)", rank_int(rays27) == 27)
    rset = set(rays27)
    # per-slot unit reflections preserve the ray set (full check)
    bad = 0
    for w in W:
        for k in range(3):
            base = 3 + 8 * k
            for r in rays27:
                slot = r[base:base + 8]
                c = odot_int(slot, w)
                newslot = tuple(idiv(2 * slot[t] - c * w[t], 2) for t in range(8))
                nr = list(r)
                for t in range(8):
                    nr[base + t] = newslot[t]
                if tuple(nr) not in rset:
                    bad = bad + 1
    check("per-slot unit reflections preserve all 723 rays (full 240x3x723)",
          bad == 0)
    # S_3 slot permutations preserve the ray set
    bad = 0
    for perm in permutations(range(3)):
        for r in rays27:
            nr = [0] * 27
            for i in range(3):
                nr[perm[i]] = r[i]
            for k in range(3):
                for t in range(8):
                    nr[3 + 8 * perm[k] + t] = r[3 + 8 * k + t]
            if tuple(nr) not in rset:
                bad = bad + 1
    check("S_3 slot permutations preserve all 723 rays", bad == 0)
    # ---- structure theorem validation case 1: d=2 cross polytope
    d = 2
    U = [(F(1), F(0)), (F(-1), F(0)), (F(0), F(1)), (F(0), F(-1))]
    dV = 3 + 3 * d
    rays = []
    for i in range(3):
        r = [0] * dV
        r[i] = 1
        rays.append(tuple(r))
    for k in range(3):
        for u in U:
            r = [0] * dV
            for i in range(3):
                if i != k:
                    r[i] = 1
            base = 3 + d * k
            for j in range(d):
                r[base + j] = int(u[j])
            rays.append(tuple(r))
    check("C-case has 15 rays", len(rays) == 15)
    cvec = tuple(sum(r[j] for r in rays) for j in range(dV))
    cons = [(tuple(-x for x in r), 0) for r in rays]
    cons.append((cvec, 1))
    cons.append((tuple(-x for x in cvec), -1))
    nc = len(cons)
    brute = set()
    for S in combinations(range(nc), dV):
        rows = [cons[i][0] for i in S]
        if rank_int(rows) < dV:
            continue
        sol = solve_square(rows, [cons[i][1] for i in S])
        if sol is None:
            continue
        ok = True
        for j in range(nc):
            dtotal = F(0)
            for a, b in zip(cons[j][0], sol):
                dtotal = dtotal + F(a) * b
            if dtotal > F(cons[j][1]):
                ok = False
                break
        if not ok:
            continue
        act = [j for j in range(nc)
               if sum(F(a) * b for a, b in zip(cons[j][0], sol)) == F(cons[j][1])]
        if len(act) >= dV and rank_frac([cons[j][0] for j in act]) == dV:
            brute.add(prim_dir(sol))
    print("   C-case brute-force dual extreme rays: %d" % len(brute))
    # polar vertices of conv(U) by complete brute force
    pol = set()
    for S in combinations(range(len(U)), d):
        rows = [U[i] for i in S]
        if rank_frac(rows) < d:
            continue
        sol = solve_square(rows, [F(1)] * d)
        if sol is None:
            continue
        ok = True
        for u in U:
            if sum(a * b for a, b in zip(u, sol)) > F(1):
                ok = False
                break
        if not ok:
            continue
        act = [i for i in range(len(U))
               if sum(a * b for a, b in zip(U[i], sol)) == F(1)]
        if rank_frac([U[i] for i in act]) == d:
            pol.add(prim_point(sol))
    print("   C-case polar vertices: %d" % len(pol))
    check("C-case polar has 4 vertices", len(pol) == 4)
    polp = [tuple(F(x) for x in p) for p in pol]
    cands = set()
    for kz in range(3):
        others = [t for t in range(3) if t != kz]
        for z1 in polp:
            for z2 in polp:
                n = [F(0)] * dV
                n[kz] = F(1)
                for t in range(d):
                    n[3 + d * others[0] + t] = z1[t]
                    n[3 + d * others[1] + t] = z2[t]
                cands.add(prim_dir(tuple(n)))
    print("   C-case structure-theorem candidates: %d" % len(cands))
    check("C-case candidates 3*4^2 = 48", len(cands) == 48)
    check("C-case candidates set-equal to brute-force extreme rays",
          cands == brute)
    badc = 0
    for n in cands:
        nf = tuple(F(x) for x in n)
        feas, act = normal_feasible_active(nf, rays)
        if not feas or rank_frac(act) != dV - 1:
            badc = badc + 1
    check("all 48 C-case candidates feasible with active rank 8", badc == 0)
    # ---- structure theorem validation case 2: d=8 with 16 axis units
    W16 = []
    for i in range(8):
        for s in (1, -1):
            p = [0] * 8
            p[i] = 2 * s
            W16.append(tuple(p))
    pol16 = set()
    for S in combinations(range(16), 8):
        rows = [W16[i] for i in S]
        if rank_int(rows) < 8:
            continue
        sol = solve_square(rows, [2] * 8)
        if sol is None:
            continue
        ok = True
        for w in W16:
            if sum(a * b for a, b in zip(sol, w)) > F(2):
                ok = False
                break
        if not ok:
            continue
        act = [i for i in range(16)
               if sum(a * b for a, b in zip(sol, W16[i])) == F(2)]
        if rank_int([W16[i] for i in act]) == 8:
            pol16.add(prim_point(sol))
    print("   Z8-case polar vertices (complete brute force): %d" % len(pol16))
    check("Z8 polar is the cube with 256 vertices", len(pol16) == 256)
    check("Z8 theorem facet count 3*256^2 = 196608", 3 * 256 * 256 == 196608)
    # ---- Coxeter facet count arithmetic
    fP = len(orbO) + len(orbS)
    total = 3 * fP * fP
    o1 = 3 * len(orbO) * len(orbO)
    o2 = 6 * len(orbO) * len(orbS)
    o3 = 3 * len(orbS) * len(orbS)
    print("   f(P) = %d, facets = 3*f(P)^2 = %d" % (fP, total))
    print("   orbit sizes: %d + %d + %d" % (o1, o2, o3))
    check("f(P) = 19440", fP == 19440)
    check("3*19440^2 = 1133740800", total == 1133740800)
    check("orbit sizes 13996800 + 223948800 + 895795200",
          (o1, o2, o3) == (13996800, 223948800, 895795200))
    check("orbit sizes sum to total", o1 + o2 + o3 == total)
    # ---- the 27 primitive normals from the findings recipe
    def look(orb, X, D):
        p = norm_pair(tuple(X), D)
        return p if p in orb else None

    base = look(orbO, (0, 0, 1, 1, 0, 0, 0, 0), 1)
    bv2 = look(orbO, (0, 0, -1, 1, 0, 0, 0, 0), 1)
    bv3 = look(orbO, (0, 0, 1, -1, 0, 0, 0, 0), 1)
    zS1 = look(orbS, (3, 1, 1, 1, 1, 1, 1, 1), 3)
    zS2 = look(orbS, (-1, 3, 1, 1, 1, 1, 1, 1), 3)
    pairs = {}
    for i in (0, 1, 4, 5, 6, 7):
        X = [0] * 8
        X[2] = 1
        X[i] = 1
        pairs[i] = look(orbO, tuple(X), 1)
    need = [base, bv2, bv3, zS1, zS2] + [pairs[i] for i in (0, 1, 4, 5, 6, 7)]
    check("all 11 recipe polar vertices present in the independent orbits",
          all(p is not None for p in need))
    badv = 0
    for p in need:
        if p is None:
            badv = badv + 1
            continue
        feas, act = polar_feasible_active(p[0], p[1], W)
        if not feas or rank_int(act) != 8:
            badv = badv + 1
    check("all 11 recipe vertices verified as polar vertices (rank 8)", badv == 0)
    normals = []
    for s in range(3):
        kz = (s + 1) % 3
        t = 3 - s - kz
        normals.append(prim_normal(kz, s, base, t, base))
        if s == 0:
            normals.append(prim_normal(kz, s, zS1, t, base))
            normals.append(prim_normal(kz, s, zS2, t, base))
        normals.append(prim_normal(kz, s, bv2, t, base))
        normals.append(prim_normal(kz, s, bv3, t, base))
        allowed = (4, 5, 6, 7) if s == 0 else (0, 1, 4, 5, 6, 7)
        for i in allowed:
            normals.append(prim_normal(kz, s, pairs[i], t, base))
    check("27 normals built from the recipe", len(normals) == 27)
    check("27 normals distinct", len(set(normals)) == 27)
    badprim = 0
    badfeas = 0
    badrank = 0
    incs = Counter()
    for n in normals:
        g = 0
        for c in n:
            g = gcd(g, abs(c))
        if g != 1:
            badprim = badprim + 1
        feas, act = normal_feasible_active(tuple(F(x) for x in n), rays27)
        if not feas:
            badfeas = badfeas + 1
            continue
        incs[len(act)] += 1
        if rank_int(act) != 26:
            badrank = badrank + 1
    check("all 27 normals primitive (entry gcd 1)", badprim == 0)
    check("all 27 normals feasible vs all 723 rays (min inner product 0)",
          badfeas == 0)
    check("all 27 normals have incident-ray rank exactly 26", badrank == 0)
    print("   incidence counts: " + str(sorted(incs.items())))
    check("incidence counts are 264 twice and 270 twenty-five times",
          incs == Counter({264: 2, 270: 25}))
    M = [list(n) for n in normals]
    check("normal matrix has rank 27", rank_int(M) == 27)
    det = det_frac(M)
    print("   determinant of the 27 normals: %s" % det)
    check("absolute determinant 640", abs(det) == F(640))
    check("determinant factors as 2^7 * 5", prime_factors(int(det)) == [2] * 7 + [5])
    # cross-validate det_frac against cofactor expansion on a minor
    minor = [row[:6] for row in M[:6]]
    check("det_frac cross-validated against cofactor expansion on a 6x6 minor",
          det_frac(minor) == det_cofactor(minor))
    blk = [[3, 1], [-1, 3]]
    check("det[[3,1],[-1,3]] = 10", det_frac(blk) == F(10))
    found = 0
    for n in normals:
        slot0 = n[3:11]
        if slot0[0] == 3 and slot0[1] == 1:
            found = found + 1
        if slot0[0] == -1 and slot0[1] == 3:
            found = found + 1
    check("coordinate pairs (3,1) and (-1,3) present in slot 0 (count 2)",
          found == 2)
    check("640 = 10 * 4^3 decomposition consistent", 640 == 10 * 64)
    badp = 0
    for n in normals:
        for c in n:
            for p in prime_factors(c):
                if p >= 5:
                    badp = badp + 1
    check("no prime >= 5 in any coordinate of the 27 normals", badp == 0)
    # ---- basis artifact demonstration
    z = [F(c, zS1[1]) for c in zS1[0]]
    Mx = [[0] * 8 for _ in range(8)]
    for i in range(8):
        Mx[i][i] = 1
    Mx[7][7] = 5
    check("artifact basis change has determinant 5", det_frac(Mx) == F(5))
    zp = [sum(F(Mx[j][i]) * z[j] for j in range(8)) for i in range(8)]
    has5 = any(5 in prime_factors(c.numerator) for c in zp)
    check("prime 5 appears in coordinates after the non-unimodular change", has5)
    P = [[0] * 8 for _ in range(8)]
    perm = [3, 1, 4, 0, 7, 2, 6, 5]
    for i in range(8):
        P[i][perm[i]] = 1 if i % 2 == 0 else -1
    check("signed permutation is unimodular", abs(det_frac(P)) == F(1))
    zp2 = [sum(F(P[j][i]) * z[j] for j in range(8)) for i in range(8)]
    badp2 = 0
    for c in zp2:
        for p in prime_factors(c.numerator):
            if p >= 5:
                badp2 = badp2 + 1
        for p in prime_factors(c.denominator):
            if p >= 5:
                badp2 = badp2 + 1
    check("unimodular change introduces no prime >= 5", badp2 == 0)
    # ---- independent random normal samples (own seed) vs all 723 rays
    import random
    rng = random.Random(777)
    allv = sorted(orbO | orbS)
    badf = 0
    badr = 0
    badp3 = 0
    badformula = 0
    nsample = 25
    for _ in range(nsample):
        z1 = allv[rng.randrange(len(allv))]
        z2 = allv[rng.randrange(len(allv))]
        kz = rng.randrange(3)
        others = [t for t in range(3) if t != kz]
        n = prim_normal(kz, others[0], z1, others[1], z2)
        feas, act = normal_feasible_active(tuple(F(x) for x in n), rays27)
        if not feas:
            badf = badf + 1
            continue
        full = rank_int(act)
        if full != 26:
            badr = badr + 1
        r1 = rank_int(polar_feasible_active(z1[0], z1[1], W)[1])
        r2 = rank_int(polar_feasible_active(z2[0], z2[1], W)[1])
        if full != 10 + r1 + r2:
            badformula = badformula + 1
        for c in n:
            for p in prime_factors(c):
                if p >= 5:
                    badp3 = badp3 + 1
    check("%d independent sample normals feasible vs all 723 rays" % nsample,
          badf == 0)
    check("%d independent sample normals have incident rank 26" % nsample,
          badr == 0)
    check("incident rank formula 10 + r1 + r2 confirmed on samples",
          badformula == 0)
    check("sample normal coordinates have no prime >= 5", badp3 == 0)
    return rays27


# ------------------------------------------------------------ stage D: Albert algebra, phi, psi
Z8T = (F(0),) * 8


def mk27(d, x0=None, x1=None, x2=None):
    out = [F(v) for v in d]
    for x in (x0, x1, x2):
        if x is None:
            out.extend(Z8T)
        else:
            out.extend(F(v) for v in x)
    return tuple(out)


def slots27(X):
    return X[0:3], (X[3:11], X[11:19], X[19:27])


def scal8(v):
    return (F(v),) + (F(0),) * 7


def jmat27(X):
    # Hermitian 3x3 octonion matrix: x0 at (1,2), x1 at (0,2), x2 at (0,1)
    d, x = slots27(X)
    return [[scal8(d[0]), x[2], x[1]],
            [oconj(x[2]), scal8(d[1]), x[0]],
            [oconj(x[1]), oconj(x[0]), scal8(d[2])]]


def oct_matmul(A, B):
    n = len(A)
    m = len(B[0])
    kk = len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = Z8T
            for t in range(kk):
                s = tuple(a + b for a, b in zip(s, omul(A[i][t], B[t][j])))
            row.append(s)
        out.append(row)
    return out


def jordan27(X, Y):
    # Jordan product (XY + YX) per 2 on Hermitian octonion matrices
    MX = jmat27(X)
    MY = jmat27(Y)
    P = oct_matmul(MX, MY)
    Q = oct_matmul(MY, MX)
    half = F(1, 2)
    out = [F(0)] * 27
    badimag = 0
    for i in range(3):
        s = tuple(a + b for a, b in zip(P[i][i], Q[i][i]))
        if any(c != 0 for c in s[1:]):
            badimag = badimag + 1
        out[i] = s[0] * half
    for (r, c, slot) in ((1, 2, 0), (0, 2, 1), (0, 1, 2)):
        v = tuple((P[r][c][t] + Q[r][c][t]) * half for t in range(8))
        base = 3 + 8 * slot
        for t in range(8):
            out[base + t] = v[t]
    return tuple(out), badimag


def jadd(X, Y):
    return tuple(a + b for a, b in zip(X, Y))


def jsub(X, Y):
    return tuple(a - b for a, b in zip(X, Y))


def jscale(c, X):
    return tuple(c * a for a in X)


def jtr(X):
    return X[0] + X[1] + X[2]


ONE27 = mk27((1, 1, 1))


def T_j(X, Y):
    P, _ = jordan27(X, Y)
    return P[0] + P[1] + P[2]


def T_direct(X, Y):
    return (sum(a * b for a, b in zip(X[0:3], Y[0:3]))
            + 2 * sum(a * b for a, b in zip(X[3:27], Y[3:27])))


def norm_ch(X):
    # cubic norm from the Jordan Cayley-Hamilton identity
    # X^3 - T(X) X^2 + S(X) X - N(X) ONE = 0
    X2, _ = jordan27(X, X)
    X3, _ = jordan27(X, X2)
    T = jtr(X)
    S = (T * T - jtr(X2)) * F(1, 2)
    R = jadd(jsub(X3, jscale(T, X2)), jscale(S, X))
    return R[0], R


def norm_dir(X):
    # direct coordinate formula for the cubic norm
    d, x = slots27(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n = n - d[i] * odot_frac(x[i], x[i])
    n = n + 2 * omul(omul(x[0], x[1]), x[2])[0]
    return n


def sharp27(X):
    # adjoint from the literature formula X# = X^2 - T(X) X + S(X) ONE
    X2, _ = jordan27(X, X)
    T = jtr(X)
    S = (T * T - jtr(X2)) * F(1, 2)
    return jadd(jsub(X2, jscale(T, X)), jscale(S, ONE27))


def cross27(X, Y):
    return jsub(jsub(sharp27(jadd(X, Y)), sharp27(X)), sharp27(Y))


def cup3(X, Y, Z):
    return T_j(cross27(X, Y), Z)


def star27(X, Y):
    Z = cross27(X, Y)
    return jsub(jscale(jtr(Z) * F(1, 2), ONE27), Z)


def chart27(A, B, C):
    return [ONE27, A, B, C, star27(A, B), star27(B, C), star27(C, A)]


def dataset84(V):
    out = []
    for i, j, k in combinations_with_replacement(range(7), 3):
        out.append(cup3(V[i], V[j], V[k]))
    return tuple(out)


def perturb27(X, j, t):
    Y = list(X)
    Y[j] = Y[j] + F(t)
    return tuple(Y)


def im7(k):
    v = [F(0)] * 7
    v[k - 1] = F(1)
    return tuple(v)


def embed7(u):
    return (F(0),) + tuple(u)


def phi3(u, v, w):
    return odot_frac(embed7(u), omul(embed7(v), embed7(w)))


def assoc3(a, b, c):
    A = embed7(a)
    B = embed7(b)
    C = embed7(c)
    return tuple(p - q for p, q in zip(omul(omul(A, B), C), omul(A, omul(B, C))))


def psi4(a, b, c, d):
    return F(1, 2) * odot_frac(assoc3(a, b, c), embed7(d))


# ---- norm candidates and adjoint helpers (added for the norm finding)
def norm_true(X):
    # Albert determinant in the module slot layout (Baez, The Octonions,
    # node "OP2 and the Exceptional Jordan Algebra", mapped to this layout):
    # triple term 2Re(x2 x0 conj(x1))
    d, x = slots27(X)
    n = d[0] * d[1] * d[2]
    for i in range(3):
        n = n - d[i] * odot_frac(x[i], x[i])
    return n + 2 * omul(omul(x[2], x[0]), oconj(x[1]))[0]


def their_jsharp_mine(X):
    # the module jsharp formula, implemented independently
    d, x = slots27(X)
    out = [F(0)] * 27
    for i in range(3):
        out[i] = d[(i + 1) % 3] * d[(i + 2) % 3] - odot_frac(x[i], x[i])
    for i in range(3):
        u = oconj(omul(x[(i + 1) % 3], x[(i + 2) % 3]))
        base = 3 + 8 * i
        for t in range(8):
            out[base + t] = u[t] - d[i] * x[i][t]
    return tuple(out)


def sharp_grad(normf, X):
    # polarization adjoint of normf via the gradient (T-gram is diag(1,1,1,2..2))
    Ne = []
    for j in range(27):
        e = [F(0)] * 27
        e[j] = F(1)
        Ne.append(normf(tuple(e)))
    out = []
    for j in range(27):
        ep = list(X)
        ep[j] = ep[j] + 1
        em = list(X)
        em[j] = em[j] - 1
        lin = (normf(tuple(ep)) - normf(tuple(em))) * F(1, 2) - Ne[j]
        g = 1 if j < 3 else 2
        out.append(lin * F(1, g))
    return tuple(out)


def slot_perm27(X, perm):
    d, x = slots27(X)
    M = jmat27(X)
    N = [[M[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
    nd = tuple(N[i][i][0] for i in range(3))
    return mk27(nd, N[1][2], N[0][2], N[0][1])


def crossH(X, Y):
    return jsub(jsub(their_jsharp_mine(jadd(X, Y)), their_jsharp_mine(X)),
                their_jsharp_mine(Y))


def cup3H(X, Y, Z):
    return T_j(crossH(X, Y), Z)


def starH(X, Y):
    Z = crossH(X, Y)
    return jsub(jscale(jtr(Z) * F(1, 2), ONE27), Z)


def chartH(A, B, C):
    return [ONE27, A, B, C, starH(A, B), starH(B, C), starH(C, A)]


def datasetH(V):
    out = []
    for i, j, k in combinations_with_replacement(range(7), 3):
        out.append(cup3H(V[i], V[j], V[k]))
    return tuple(out)


def stage_D():
    print("== Stage D: Albert machinery, norm finding, 84-table, phi and psi ==")
    import random
    rng = random.Random(4242)

    def rnd27():
        return tuple(F(rng.randint(-2, 2)) for _ in range(27))

    perms6 = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
    # ---- finding evidence: automorphism invariance and the characteristic equation
    bad_inv_true = 0
    bad_inv_mod = 0
    for _ in range(20):
        X = rnd27()
        for p in perms6:
            Y = slot_perm27(X, p)
            if norm_true(Y) != norm_true(X):
                bad_inv_true += 1
            if norm_dir(Y) != norm_dir(X):
                bad_inv_mod += 1
    print("   slot-perm invariance failures (of 120): true norm %d, module norm %d"
          % (bad_inv_true, bad_inv_mod))
    check("true norm invariant under slot-permutation automorphisms",
          bad_inv_true == 0)
    check("module norm NOT invariant under slot-permutation automorphisms (finding)",
          bad_inv_mod > 0)
    bad_ch_true = 0
    bad_ch_mod = 0
    for _ in range(20):
        X = rnd27()
        X2, _ = jordan27(X, X)
        X3, _ = jordan27(X, X2)
        T = jtr(X)
        S = (T * T - jtr(X2)) * F(1, 2)
        R = jadd(jsub(X3, jscale(T, X2)), jscale(S, X))
        Rt = jsub(R, jscale(norm_true(X), ONE27))
        Rh = jsub(R, jscale(norm_dir(X), ONE27))
        if any(c != 0 for c in Rt):
            bad_ch_true += 1
        if any(c != 0 for c in Rh):
            bad_ch_mod += 1
    print("   characteristic equation failures (of 20): true norm %d, module norm %d"
          % (bad_ch_true, bad_ch_mod))
    check("true norm satisfies the characteristic equation", bad_ch_true == 0)
    check("module norm violates the characteristic equation (finding)",
          bad_ch_mod > 0)
    Xh = mk27((0, 0, 0), obasis(1), obasis(2), obasis(3))
    print("   hand example mk((0,0,0),e1,e2,e3): module norm %s, true norm %s"
          % (norm_dir(Xh), norm_true(Xh)))
    check("hand example: module norm -2 vs true norm +2 (finding)",
          norm_dir(Xh) == F(-2) and norm_true(Xh) == F(2))
    # ---- adjoint coherence
    bad_adj_true = 0
    bad_adj_mod = 0
    bad_jsharp_diff = 0
    for _ in range(6):
        X = rnd27()
        Pt, _ = jordan27(X, sharp27(X))
        if Pt != jscale(norm_true(X), ONE27):
            bad_adj_true += 1
        Ph, _ = jordan27(X, their_jsharp_mine(X))
        if Ph != jscale(norm_dir(X), ONE27):
            bad_adj_mod += 1
        if their_jsharp_mine(X) != sharp27(X):
            bad_jsharp_diff += 1
    check("true adjoint satisfies the adjugate identity X o X# = N ONE",
          bad_adj_true == 0)
    check("module jsharp fails the adjugate identity for the module norm (finding)",
          bad_adj_mod > 0)
    check("module jsharp differs from the true adjoint (finding)",
          bad_jsharp_diff > 0)
    bad_spot = 0
    for _ in range(2):
        X = rnd27()
        if sharp27(X) != sharp_grad(norm_true, X):
            bad_spot += 1
        if their_jsharp_mine(X) != sharp_grad(norm_dir, X):
            bad_spot += 1
    check("adjoints match polarization gradients (spot check)", bad_spot == 0)
    # ---- machinery validation on random points (both machineries)
    bad = 0
    for _ in range(20):
        X = rnd27()
        Y = rnd27()
        Z = rnd27()
        if T_j(X, Y) != T_direct(X, Y):
            bad += 1
        if cup3(X, X, X) != 6 * norm_true(X):
            bad += 1
        if cup3H(X, X, X) != 6 * norm_dir(X):
            bad += 1
        if cup3(X, Y, Z) != cup3(Y, X, Z) or cup3(X, Y, Z) != cup3(X, Z, Y):
            bad += 1
        if cup3H(X, Y, Z) != cup3H(Y, X, Z) or cup3H(X, Y, Z) != cup3H(X, Z, Y):
            bad += 1
        if T_j(sharp27(X), X) != 3 * norm_true(X):
            bad += 1
        if T_j(their_jsharp_mine(X), X) != 3 * norm_dir(X):
            bad += 1
        if cross27(X, Y) != cross27(Y, X):
            bad += 1
        if crossH(X, Y) != crossH(Y, X):
            bad += 1
    check("both machineries internally consistent on 20 random triples", bad == 0)
    # ---- phi and psi alternation (pure Im O, independent of the norm)
    bad = 0
    for _ in range(20):
        us = [tuple(F(rng.randint(-2, 2)) for _ in range(7)) for _ in range(4)]
        if phi3(us[0], us[1], us[2]) != -phi3(us[1], us[0], us[2]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[1], us[0], us[2], us[3]):
            bad += 1
        if psi4(us[0], us[1], us[2], us[3]) != -psi4(us[0], us[1], us[3], us[2]):
            bad += 1
    check("phi alternating 3-form and psi alternating 4-form on random inputs",
          bad == 0)
    # ---- chart points of the frontier configuration
    A0 = mk27((1, 0, -1))
    B0 = mk27((0, 0, 0), obasis(0), obasis(0), obasis(1))
    C0 = mk27((0, 0, 0), obasis(2), obasis(4), obasis(6))
    machineries = [("TRUE", chart27, dataset84), ("MODULE", chartH, datasetH)]
    tables = {}
    for name, chartf, dataf in machineries:
        d0 = dataf(chartf(A0, B0, C0))
        tables[name] = d0
        check("84-entry table computed (%s machinery)" % name, len(d0) == 84)
        moved_counts = []
        for j in (6, 16, 26):
            even = True
            for t in range(1, 8):
                dp = dataf(chartf(A0, B0, perturb27(C0, j, t)))
                dm = dataf(chartf(A0, B0, perturb27(C0, j, -t)))
                if dp != dm:
                    even = False
            check("table even in t on dir j=%d at t=1..7 (%s)" % (j, name), even)
            d1 = dataf(chartf(A0, B0, perturb27(C0, j, 1)))
            moved = sum(1 for i in range(84) if d1[i] != d0[i])
            moved_counts.append(moved)
            check("table moves with t on dir j=%d (%s)" % (j, name), moved > 0)
        print("   moved counts (%s machinery): %s" % (name, moved_counts))
        check("moved counts are (12, 3, 12) (%s machinery)" % name,
              tuple(moved_counts) == (12, 3, 12))
        V = [[F(t) ** p for p in range(7)] for t in range(7)]
        Vinv = mat_inv_frac(V)
        check("Vandermonde inverse computed (%s)" % name, Vinv is not None)
        for j in (6, 16, 26):
            tabs = [dataf(chartf(A0, B0, perturb27(C0, j, t))) for t in range(7)]
            odd_bad = 0
            high_bad = 0
            maxdeg = -1
            for e in range(84):
                vals = [tabs[t][e] for t in range(7)]
                coeffs = [sum(Vinv[p][q] * vals[q] for q in range(7))
                          for p in range(7)]
                if coeffs[1] != 0 or coeffs[3] != 0 or coeffs[5] != 0:
                    odd_bad += 1
                if coeffs[4] != 0 or coeffs[6] != 0:
                    high_bad += 1
                for p in range(6, -1, -1):
                    if coeffs[p] != 0:
                        if p > maxdeg:
                            maxdeg = p
                        break
            print("   dir j=%d (%s): max entry degree %d" % (j, name, maxdeg))
            check("dir j=%d: every entry has zero odd part in t (%s)" % (j, name),
                  odd_bad == 0)
            check("dir j=%d: every entry has degree at most 2 (%s)" % (j, name),
                  high_bad == 0 and maxdeg <= 2)
        bad = 0
        for j in (6, 16, 26):
            def refl(X, jj=j):
                Y = list(X)
                Y[jj] = -Y[jj]
                return tuple(Y)
            if refl(A0) != A0 or refl(B0) != B0:
                bad += 1
            for t in (1, 2):
                d1 = dataf(chartf(A0, B0, perturb27(C0, j, t)))
                d2 = dataf(chartf(refl(A0), refl(B0), refl(perturb27(C0, j, t))))
                if d1 != d2:
                    bad += 1
        check("reflection fixes A0 and B0 and leaves the table invariant (%s)"
              % name, bad == 0)
    check("module machinery table differs from true machinery table (finding)",
          tables["TRUE"] != tables["MODULE"])
    # ---- phi kill gate on the collision quadruple (pure Im O)
    b3 = im7(1)
    c1 = im7(2)
    c2 = im7(4)
    c3 = im7(6)
    shifts = [(im7(3), 0), (im7(5), 1), (im7(7), 2)]
    triples = [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)]
    allblind = True
    base_vals = None
    for (sh, pos) in shifts:
        vals = []
        for t in (0, 1, 2):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            row = [phi3(args[a], args[b], args[c]) for (a, b, c) in triples]
            vals.append(row)
        for ri in range(4):
            v0, v1, v2 = vals[0][ri], vals[1][ri], vals[2][ri]
            if v2 - v1 != v1 - v0 or v1 - v0 != 0:
                allblind = False
        if pos == 0:
            base_vals = tuple(vals[0])
    check("all four phi values linear in t with slope 0 on all 3 directions",
          allblind)
    check("phi values at t=0 are (0,0,0,1)", base_vals == (F(0), F(0), F(0), F(1)))
    print("   VERDICT 3B-phi: associative 3-form sign recovery REFUTED (slope 0)")
    bad = 0
    slotvals = []
    for j in (6, 16, 26):
        vals = set()
        for t in (1, 2, 3):
            for s in (1, -1):
                Ct = perturb27(C0, j, s * t)
                d, x = slots27(Ct)
                vals.add(phi3(tuple(x[0][1:]), tuple(x[1][1:]), tuple(x[2][1:])))
        slotvals.append(sorted(vals))
        if len(vals) != 1:
            bad += 1
    check("phi on slots of C0 +- t e_j constant on all 3 dirs", bad == 0)
    check("the constant slot phi value is 1 on all 3 dirs",
          all(v == [F(1)] for v in slotvals))
    # ---- psi 4-form upgrade (pure Im O)
    slopes = []
    intercepts = []
    for (sh, pos) in shifts:
        vals = []
        for t in (0, 1, 2, 3):
            args = [b3, c1, c2, c3]
            args[pos + 1] = tuple(x + F(t) * y for x, y in zip(args[pos + 1], sh))
            vals.append(psi4(args[0], args[1], args[2], args[3]))
        lin = all(vals[i + 1] - vals[i] == vals[1] - vals[0] for i in range(3))
        check("psi linear in t on dir pos %d" % pos, lin)
        intercepts.append(vals[0])
        slopes.append(vals[1] - vals[0])
    print("   psi intercepts %s slopes %s" % (intercepts, slopes))
    check("psi vanishes at t=0 on all dirs", tuple(intercepts) == (F(0),) * 3)
    check("psi slopes (-1,-1,+1), i.e. psi = -t, -t, +t",
          tuple(slopes) == (F(-1), F(-1), F(1)))
    q8 = tuple((-4) * s for s in slopes)
    check("Q8 = -4 psi has slopes (4,4,-4)", q8 == (F(4), F(4), F(-4)))
    print("   VERDICT 3B-psi: coassociative 4-form upgrade PROVED")
    framed = []
    for dd in (3, 5, 7):
        s = F(0)
        for j in (2, 4, 6):
            s = s + phi3(im7(1), im7(dd), im7(j))
        framed.append((-4) * s)
    print("   framed reading -4 sum phi(e1,e_d,e_j): %s" % (framed,))
    check("framed phi reading slopes (4,4,-4) match Q8",
          tuple(framed) == (F(4), F(4), F(-4)))
    sign = None
    consistent = True
    nzero = 0
    for quad in combinations(range(7), 4):
        comp = [i for i in range(7) if i not in quad]
        pv = psi4(im7(quad[0] + 1), im7(quad[1] + 1), im7(quad[2] + 1),
                  im7(quad[3] + 1))
        fv = phi3(im7(comp[0] + 1), im7(comp[1] + 1), im7(comp[2] + 1))
        if fv == 0:
            if pv != 0:
                consistent = False
            nzero += 1
            continue
        ratio = pv * fv ** -1
        if sign is None:
            sign = ratio
        elif ratio != sign:
            consistent = False
    print("   Hodge dual ratio psi per phi: %s (zero-phi quads: %d)" % (sign, nzero))
    check("psi = -phi on Hodge-complementary basis triples (35 quads)",
          consistent and sign == F(-1))
    bad = 0
    for (sh, pos) in shifts:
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
            if psi4(sargs[0], sargs[1], sargs[2], sargs[3]) != -psi4(
                    args[0], args[1], args[2], args[3]):
                bad += 1
    check("collision involution leaves phi invariant and flips psi", bad == 0)
    bad = 0
    for _ in range(20):
        us = [tuple(F(rng.randint(-2, 2)) for _ in range(7)) for _ in range(3)]
        if phi3(tuple(-x for x in us[0]), tuple(-x for x in us[1]),
                tuple(-x for x in us[2])) != -phi3(us[0], us[1], us[2]):
            bad += 1
    check("full conjugation (-Id on Im O, det -1) scales phi by exactly -1",
          bad == 0)
    counts = []
    for k in range(7):
        cnt = 0
        for (a, b, c) in combinations(range(7), 3):
            ua = im7(a + 1)
            ub = im7(b + 1)
            uc = im7(c + 1)

            def neg(v, kk=k):
                w = list(v)
                w[kk] = -w[kk]
                return tuple(w)
            if phi3(neg(ua), neg(ub), neg(uc)) != -phi3(ua, ub, uc):
                cnt += 1
        counts.append(cnt)
    print("   coordinate-reflection phi non-equivariance counts: " + str(counts))
    check("some coordinate reflection does NOT scale phi by det (count > 0)",
          any(c > 0 for c in counts))


# ------------------------------------------------------------ stage E: skew obstruction
def stage_E():
    print("== Stage E: skew 27 obstruction, corank 1, Freudenthal 56, Hessian ==")
    import random
    rng = random.Random(31337)
    # det A = 0 for every skew 27x27 integer matrix (parity proof plus samples)
    bad = 0
    badrank = 0
    for _ in range(60):
        A = [[0] * 27 for _ in range(27)]
        for i in range(27):
            for j in range(i + 1, 27):
                v = rng.randint(-9, 9)
                A[i][j] = v
                A[j][i] = -v
        if det_frac(A) != 0:
            bad = bad + 1
        r = rank_frac(A)
        if r % 2 != 0:
            badrank = badrank + 1
    check("det A = 0 for 60 random skew 27x27 matrices (own seed)", bad == 0)
    check("rank of skew matrices is even (corank odd, at least 1)", badrank == 0)
    # ---- reconstruct the findings corank-1 form exactly
    ONEint = [1, 1, 1] + [0] * 24
    h1 = [1, 0, -1] + [0] * 24
    h2 = [0, 1, -1] + [0] * 24
    cols = [ONEint, h1, h2]
    for k in range(3, 27):
        v = [0] * 27
        v[k] = 1
        cols.append(v)
    B = [[cols[j][i] for j in range(27)] for i in range(27)]
    check("basis B invertible", det_frac(B) != 0)
    Binv = mat_inv_frac(B)
    check("B inverse computed", Binv is not None)
    J26 = [[0] * 26 for _ in range(26)]
    for i in range(13):
        J26[2 * i][2 * i + 1] = 1
        J26[2 * i + 1][2 * i] = -1
    Ab = [[F(0)] * 27 for _ in range(27)]
    for i in range(26):
        for j in range(26):
            Ab[i + 1][j + 1] = F(J26[i][j])
    Ast = mat_mul_frac(transpose(Binv), mat_mul_frac(Ab, Binv))
    L = 1
    for row in Ast:
        for c in row:
            L = lcm2(L, c.denominator)
    Aint = [[int(c * L) for c in row] for row in Ast]
    g = 0
    for row in Aint:
        for c in row:
            g = gcd(g, abs(c))
    if g > 1:
        Aint = [[idiv(c, g) for c in row] for row in Aint]
    skewok = all(Aint[i][j] == -Aint[j][i] for i in range(27) for j in range(27))
    check("reconstructed standard-coordinate form is skew", skewok)
    check("reconstructed form has rank 26 (corank exactly 1)",
          rank_frac(Aint) == 26)
    prod = [sum(Aint[i][j] * ONEint[j] for j in range(27)) for i in range(27)]
    check("kernel of the reconstructed form contains ONE", all(c == 0 for c in prod))
    check("kernel is exactly span(ONE) (rank 26 plus ONE in kernel)",
          rank_frac(Aint) == 26 and all(c == 0 for c in prod))
    Hbas = [h1, h2]
    for k in range(3, 27):
        v = [0] * 27
        v[k] = 1
        Hbas.append(v)
    G = []
    for i in range(26):
        row = []
        hi = Hbas[i]
        for j in range(26):
            hj = Hbas[j]
            s = 0
            for k in range(27):
                for l in range(27):
                    s = s + hi[k] * Aint[k][l] * hj[l]
            row.append(s)
        G.append(row)
    dG = det_frac(G)
    print("   det of 26x26 restricted Gram: %s" % dG)
    check("restriction to the 26-dim trace-zero hyperplane is nondegenerate",
          dG != 0)
    check("restricted Gram determinant is exactly 2541865828329",
          dG == F(2541865828329))
    check("2541865828329 = 3^26", 3 ** 26 == 2541865828329
          and prime_factors(2541865828329) == [3] * 26)
    # ---- own independent corank-1 form: standard symplectic form on the
    # trace-zero hyperplane extended by zero on ONE
    Amine = [[0] * 27 for _ in range(27)]
    for p in range(13):
        u = Hbas[2 * p]
        v = Hbas[2 * p + 1]
        for k in range(27):
            for l in range(27):
                Amine[k][l] = Amine[k][l] + u[k] * v[l] - v[k] * u[l]
    skewok = all(Amine[i][j] == -Amine[j][i] for i in range(27) for j in range(27))
    check("own corank-1 form is skew", skewok)
    check("own corank-1 form has rank 26", rank_frac(Amine) == 26)
    prod = [sum(Amine[i][j] * ONEint[j] for j in range(27)) for i in range(27)]
    check("own form kernel contains ONE", all(c == 0 for c in prod))
    Gmine = []
    for i in range(26):
        row = []
        hi = Hbas[i]
        for j in range(26):
            hj = Hbas[j]
            s = 0
            for k in range(27):
                for l in range(27):
                    s = s + hi[k] * Amine[k][l] * hj[l]
            row.append(s)
        Gmine.append(row)
    dGmine = det_frac(Gmine)
    print("   own form restricted Gram det: %s" % dGmine)
    check("own form nondegenerate on trace-zero (restricted det != 0)",
          dGmine != 0)
    # ---- Freudenthal triple system, 56 dims
    def fomega(p, q):
        a = p[0]
        X = p[1:28]
        Y = p[28:55]
        b = p[55]
        a2 = q[0]
        X2 = q[1:28]
        Y2 = q[28:55]
        b2 = q[55]
        return a * b2 - a2 * b + T_direct(X, Y2) - T_direct(X2, Y)

    basis56 = []
    for k in range(56):
        v = [F(0)] * 56
        v[k] = F(1)
        basis56.append(tuple(v))
    G56 = [[int(fomega(basis56[i], basis56[j])) for j in range(56)]
           for i in range(56)]
    skewok = all(G56[i][j] == -G56[j][i] for i in range(56) for j in range(56))
    check("Freudenthal omega is skew on the 56-dim space", skewok)
    d56 = det_frac(G56)
    print("   det of 56x56 Freudenthal Gram: %s" % d56)
    check("Freudenthal omega nondegenerate with det exactly 2^48",
          d56 == F(2 ** 48))
    check("2^48 = 281474976710656", 2 ** 48 == 281474976710656)
    # block-structure cross-check: det = det(Tgram)^2 with Tgram the trace form
    Tg = [[0] * 27 for _ in range(27)]
    for i in range(3):
        Tg[i][i] = 1
    for i in range(3, 27):
        Tg[i][i] = 2
    dT = det_frac(Tg)
    check("trace-form Gram determinant is 2^24", dT == F(2 ** 24))
    check("Freudenthal det equals det(Tgram)^2 (block structure)",
          d56 == dT * dT)
    # invariance under slot permutations and sign flips (Jordan automorphisms)
    def slot_perm(X, perm):
        d, x = slots27(X)
        Mx = jmat27(X)
        N = [[Mx[perm[i]][perm[j]] for j in range(3)] for i in range(3)]
        nd = tuple(N[i][i][0] for i in range(3))
        return mk27(nd, N[1][2], N[0][2], N[0][1])

    def slot_flip(X, flips):
        d, x = slots27(X)
        nx = []
        for i in range(3):
            if flips[i]:
                nx.append(tuple(-c for c in x[i]))
            else:
                nx.append(x[i])
        return mk27(d, nx[0], nx[1], nx[2])

    def fact(g):
        def act(p):
            return (p[0],) + tuple(g(p[1:28])) + tuple(g(p[28:55])) + (p[55],)
        return act

    badauto = 0
    badinv = 0
    tests = []
    for perm in permutations(range(3)):
        tests.append(lambda X, pm=perm: slot_perm(X, pm))
    for flips in ((1, 1, 0), (1, 0, 1), (0, 1, 1)):
        tests.append(lambda X, fl=flips: slot_flip(X, fl))
    for g in tests:
        for _ in range(6):
            X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
            Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
            if jordan27(g(X), g(Y))[0] != g(jordan27(X, Y)[0]):
                badauto = badauto + 1
        act = fact(g)
        for _ in range(6):
            p = tuple(F(rng.randint(-2, 2)) for _ in range(56))
            q = tuple(F(rng.randint(-2, 2)) for _ in range(56))
            if fomega(act(p), act(q)) != fomega(p, q):
                badinv = badinv + 1
    check("slot perms and sign flips are Jordan automorphisms (54 sample pairs)",
          badauto == 0)
    check("Freudenthal omega invariant under them (54 sample pairs)", badinv == 0)
    # entrywise conjugation: NOT a Jordan automorphism, but omega-invariant
    def conj_slots(X):
        d, x = slots27(X)
        return mk27(d, oconj(x[0]), oconj(x[1]), oconj(x[2]))

    badauto = 0
    for _ in range(6):
        X = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        Y = tuple(F(rng.randint(-2, 2)) for _ in range(27))
        if jordan27(conj_slots(X), conj_slots(Y))[0] != conj_slots(jordan27(X, Y)[0]):
            badauto = badauto + 1
    print("   entrywise conjugation Jordan-automorphism failures: %d of 6" % badauto)
    check("entrywise conjugation is NOT a Jordan automorphism (failures > 0)",
          badauto > 0)
    act = fact(conj_slots)
    badinv = 0
    for _ in range(6):
        p = tuple(F(rng.randint(-2, 2)) for _ in range(56))
        q = tuple(F(rng.randint(-2, 2)) for _ in range(56))
        if fomega(act(p), act(q)) != fomega(p, q):
            badinv = badinv + 1
    check("omega invariant under entrywise conjugation", badinv == 0)
    # ---- Hessian ranks of the cubic norm at rank 1, 2, 3 points
    grid = list(product(range(4), repeat=2))
    Mon = []
    for (s, t) in grid:
        row = []
        for a in range(4):
            for b in range(4):
                row.append(F(s) ** a * F(t) ** b)
        Mon.append(row)
    Minv = mat_inv_frac(Mon)
    check("Hessian interpolation matrix invertible", Minv is not None)
    idx11 = 1 * 4 + 1

    def hessian_rank(normf, X):
        H = [[F(0)] * 27 for _ in range(27)]
        for i in range(27):
            ei = [F(0)] * 27
            ei[i] = F(1)
            for j in range(27):
                ej = [F(0)] * 27
                ej[j] = F(1)
                vals = []
                for (s, t) in grid:
                    Y = list(X)
                    for k in range(27):
                        Y[k] = Y[k] + F(s) * ei[k] + F(t) * ej[k]
                    vals.append(normf(tuple(Y)))
                coeffs = [sum(Minv[p][q] * vals[q] for q in range(16))
                          for p in range(16)]
                H[i][j] = coeffs[idx11]
        return rank_frac(H)

    for name, X, want in (("rank1 E1", mk27((1, 0, 0)), 10),
                          ("rank2", mk27((1, 1, 0)), 18),
                          ("rank3 ONE", ONE27, 27)):
        r_mod = hessian_rank(norm_dir, X)
        r_true = hessian_rank(norm_true, X)
        print("   Hessian rank at %s: module norm %d, true norm %d"
              % (name, r_mod, r_true))
        check("Hessian rank %d at %s point (module norm)" % (want, name),
              r_mod == want)
        check("Hessian rank %d at %s point (true norm)" % (want, name),
              r_true == want)


# ------------------------------------------------------------ main
def main():
    t0 = time.time()
    which = sys.argv[1] if len(sys.argv) > 1 else "all"
    if not digests_ok():
        print("DIGEST MISMATCH - aborting")
        sys.exit(2)
    W = None
    orbO = None
    orbS = None
    if which in ("A", "all"):
        W = stage_A()
    if which in ("B", "all"):
        if W is None:
            W = enumerate_units(plane_code())
        orbO, orbS = stage_B(W)
    if which in ("C", "all"):
        if W is None:
            W = enumerate_units(plane_code())
        if orbO is None:
            orbO, orbS = stage_B(W)
        stage_C(W, orbO, orbS)
    if which in ("D", "all"):
        stage_D()
    if which in ("E", "all"):
        stage_E()
    print("elapsed seconds: %d" % int(time.time() - t0))
    if FAILS:
        print("FAILURES: %d" % len(FAILS))
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()

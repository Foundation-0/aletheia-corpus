"""Independent exact verifier.

Recomputes every numerical claim of the study with integers and fractions only.
Methods differ from the formal development on purpose: the ring identity is
checked in the integral group algebra, codes by enumeration of all 2^15 error
patterns, the five-qubit map from dense 32 x 32 matrices at enough points to fix
the polynomials, and threshold uniqueness by Sturm sequences.

Writes verifier_receipt.json beside this file and prints its SHA-256 digest.
"""

import hashlib
import itertools
import json
from fractions import Fraction as Q
from pathlib import Path


def need(condition, label):
    if not condition:
        raise RuntimeError("check failed: " + label)


RECEIPT = {}


# --------------------------------------------------------------- polynomials
def ptrim(a):
    a = list(a)
    while a and a[-1] == 0:
        a.pop()
    return a


def padd(a, b, s=1):
    n = max(len(a), len(b))
    a = list(a) + [0] * (n - len(a))
    b = list(b) + [0] * (n - len(b))
    return ptrim([x + s * y for x, y in zip(a, b)])


def pmul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            r[i + j] += x * y
    return ptrim(r)


def ppow(a, n):
    r = [1]
    for _ in range(n):
        r = pmul(r, a)
    return r


def pscale(c, a):
    return ptrim([c * x for x in a])


def peval(a, x):
    r = Q(0)
    for c in reversed(a):
        r = r * x + c
    return r


def prem(a, b):
    a = [Q(x) for x in ptrim(a)]
    b = [Q(x) for x in ptrim(b)]
    while len(a) >= len(b):
        f = a[-1] / b[-1]
        s = len(a) - len(b)
        for i, y in enumerate(b):
            a[i + s] -= f * y
        a.pop()
        a = ptrim(a)
    return a


def sturm_count(poly, lo, hi):
    """Number of distinct real roots in (lo, hi]; endpoints must not be roots."""
    need(peval(poly, lo) != 0 and peval(poly, hi) != 0, "Sturm endpoints")
    chain = [[Q(x) for x in ptrim(poly)]]
    chain.append(ptrim([i * c for i, c in enumerate(chain[0])][1:]))
    while True:
        r = prem(chain[-2], chain[-1])
        if not r:
            break
        chain.append([-x for x in r])

    def variations(x):
        signs = [v > 0 for v in (peval(p, x) for p in chain) if v != 0]
        return sum(1 for u, v in zip(signs, signs[1:]) if u != v)

    return variations(lo) - variations(hi)


def divisors(n):
    n = abs(n)
    return [d for d in range(1, n + 1) if n % d == 0]


def rational_roots(poly):
    poly = ptrim(poly)
    out = set()
    for a in divisors(poly[0]):
        for b in divisors(poly[-1]):
            for s in (1, -1):
                if peval(poly, Q(s * a, b)) == 0:
                    out.add(Q(s * a, b))
    return sorted(out)


# ------------------------------------------------- complex integers as pairs
def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mmul(A, B):
    n, m = len(A), len(B[0])
    out = [[(0, 0)] * m for _ in range(n)]
    for i in range(n):
        row = [(k, v) for k, v in enumerate(A[i]) if v != (0, 0)]
        for j in range(m):
            re = im = 0
            for k, v in row:
                w = B[k][j]
                if w != (0, 0):
                    re += v[0] * w[0] - v[1] * w[1]
                    im += v[0] * w[1] + v[1] * w[0]
            out[i][j] = (re, im)
    return out


def kron(A, B):
    return [[cmul(a, b) for a in ra for b in rb] for ra in A for rb in B]


def kronall(ms):
    r = [[(1, 0)]]
    for m in ms:
        r = kron(r, m)
    return r


def madd(A, B, s=1):
    return [[(x[0] + s * y[0], x[1] + s * y[1]) for x, y in zip(r, t)] for r, t in zip(A, B)]


def identity(n, c=1):
    return [[(c if i == j else 0, 0) for j in range(n)] for i in range(n)]


PAULI = {
    "I": [[(1, 0), (0, 0)], [(0, 0), (1, 0)]],
    "X": [[(0, 0), (1, 0)], [(1, 0), (0, 0)]],
    "Y": [[(0, 0), (0, -1)], [(0, 1), (0, 0)]],
    "Z": [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]],
}


def pstr(s):
    return kronall([PAULI[c] for c in s])


# ------------------------------------------------------------- 1. contextuality
def parity_max(rows, signs, n):
    """Maximum number of satisfied parity contexts and its multiplicity."""
    best, count = -1, 0
    for x in range(1 << n):
        k = sum(1 for r, b in zip(rows, signs) if bin(r & x).count("1") % 2 == b)
        if k > best:
            best, count = k, 1
        elif k == best:
            count += 1
    return best, count


PM_GRID = [["XI", "IX", "XX"], ["IZ", "ZI", "ZZ"], ["XZ", "ZX", "YY"]]


def pm_signs(grid):
    mats = [[pstr(s) for s in row] for row in grid]
    lines = [[mats[r][c] for c in range(3)] for r in range(3)]
    lines += [[mats[r][c] for r in range(3)] for c in range(3)]
    signs = []
    for line in lines:
        for A, B in itertools.combinations(line, 2):
            need(mmul(A, B) == mmul(B, A), "context commutes")
        P = mmul(mmul(line[0], line[1]), line[2])
        if P == identity(4):
            signs.append(0)
        elif P == identity(4, -1):
            signs.append(1)
        else:
            raise RuntimeError("check failed: product is not plus or minus identity")
    return signs


def check_contextuality():
    signs = pm_signs(PM_GRID)
    need(signs == [0, 0, 0, 0, 0, 1], "Peres-Mermin signs")
    rows = [0b111 << (3 * r) for r in range(3)] + [0b1001001 << c for c in range(3)]
    acc = 0
    for r in rows:
        acc ^= r
    need(acc == 0 and sum(signs) % 2 == 1, "Peres-Mermin dual witness")
    best, count = parity_max(rows, signs, 9)
    need(best == 5, "Peres-Mermin ceiling")

    ghz = [[(1 if i in (0, 7) else 0, 0)] for i in range(8)]
    eig = {}
    for s in ("XXX", "XYY", "YXY", "YYX"):
        w = mmul(pstr(s), ghz)
        if w == ghz:
            eig[s] = 1
        elif w == [[(-x[0][0], -x[0][1])] for x in ghz]:
            eig[s] = -1
        else:
            raise RuntimeError("check failed: GHZ is not an eigenvector")
    need(eig == {"XXX": 1, "XYY": -1, "YXY": -1, "YYX": -1}, "GHZ eigenvalues")
    vals = set()
    for x in itertools.product((1, -1), repeat=6):
        vals.add(x[0] * x[1] * x[2] - x[0] * x[4] * x[5] - x[3] * x[1] * x[5] - x[3] * x[4] * x[2])
    need(vals == {2, -2}, "classical Mermin values")
    grows = [0b000111, 0b110001, 0b101010, 0b011100]
    gbest, gcount = parity_max(grows, [0, 1, 1, 1], 6)
    need(gbest == 3, "GHZ ceiling")

    # Duality on every 3 x 3 binary system: solvable exactly when no witness exists.
    systems = 0
    for A in itertools.product(range(8), repeat=3):
        for b in itertools.product((0, 1), repeat=3):
            solvable = any(all(bin(r & x).count("1") % 2 == t for r, t in zip(A, b))
                           for x in range(8))
            witness = False
            for y in itertools.product((0, 1), repeat=3):
                col = 0
                for yi, r in zip(y, A):
                    if yi:
                        col ^= r
                if col == 0 and sum(u * v for u, v in zip(y, b)) % 2 == 1:
                    witness = True
            need(solvable != witness, "parity duality")
            systems += 1
    RECEIPT["contextuality"] = {
        "peres_mermin": {"signs": signs, "classical_max": "5/6", "optimal_assignments": count},
        "ghz": {"eigenvalues": eig, "mermin_quantum": sum(abs(v) for v in eig.values()),
                "mermin_classical": 2, "classical_max": "3/4", "optimal_assignments": gcount},
        "duality_systems_checked": systems,
    }


# ------------------------------------------------------------- 2. CHSH algebra
def red(word):
    out = []
    for c in word:
        if out and out[-1] == c:
            out.pop()
        else:
            out.append(c)
    return tuple(out)


def amul(x, y):
    """Product in the integral group algebra of (Z2*Z2) x (Z2*Z2)."""
    r = {}
    for (a, b), u in x.items():
        for (c, d), v in y.items():
            k = (red(a + c), red(b + d))
            r[k] = r.get(k, 0) + u * v
    return {k: v for k, v in r.items() if v}


def aadd(x, y, s=1):
    r = dict(x)
    for k, v in y.items():
        r[k] = r.get(k, 0) + s * v
    return {k: v for k, v in r.items() if v}


def scalar(n):
    return {((), ()): n} if n else {}


def chsh_ops():
    A = [{((i,), ()): 1} for i in (0, 1)]
    B = [{((), (i,)): 1} for i in (0, 1)]
    plus, minus = aadd(B[0], B[1]), aadd(B[0], B[1], -1)
    S = aadd(amul(A[0], plus), amul(A[1], minus))
    T = aadd(amul(A[0], minus), amul(A[1], plus))
    Tm = aadd(amul(A[0], minus), amul(A[1], plus), -1)
    return A, B, S, T, Tm


def pell(n):
    a, b = 1, 0
    for _ in range(n):
        a, b = 2 * a + b, a
    return a, b


def planar_value(c, s):
    """<S>/<1> on |00>+|11> from explicit 4 x 4 rational matrices."""
    def kr(M, N):
        return [[x * y for x in r for y in t] for r in M for t in N]
    one = [[1, 0], [0, 1]]
    A = [kr([[1, 0], [0, -1]], one), kr([[0, 1], [1, 0]], one)]
    B = [kr(one, [[c, s], [s, -c]]), kr(one, [[c, -s], [-s, -c]])]

    def app(M, v):
        return [sum(m * x for m, x in zip(r, v)) for r in M]
    v = [Q(1), Q(0), Q(0), Q(1)]
    for M in A + B:
        for e in range(4):
            u = [Q(1) if i == e else Q(0) for i in range(4)]
            need(app(M, app(M, u)) == u, "involution")
    b0, b1 = app(B[0], v), app(B[1], v)
    w = [x + y for x, y in zip(app(A[0], [p + q for p, q in zip(b0, b1)]),
                               app(A[1], [p - q for p, q in zip(b0, b1)]))]
    return sum(x * y for x, y in zip(v, w)) / 2


def check_chsh():
    A, B, S, T, Tm = chsh_ops()
    comm = amul(aadd(amul(A[0], A[1]), amul(A[1], A[0]), -1),
                aadd(amul(B[0], B[1]), amul(B[1], B[0]), -1))
    S2 = amul(S, S)
    need(S2 == aadd(scalar(4), comm, -1), "S squared")
    need(amul(T, T) == aadd(scalar(4), comm), "T squared")
    need(aadd(S2, amul(T, T)) == scalar(8), "Tsirelson identity")
    need(amul(Tm, Tm) == S2, "sign variant squares to S squared")
    need(aadd(S2, amul(Tm, Tm)) != scalar(8), "sign variant fails")
    need(aadd(S2, amul(amul(A[0], S2), A[0])) == scalar(8), "averaging obstruction")
    values = set()
    for a0, a1, b0, b1 in itertools.product((1, -1), repeat=4):
        values.add(a0 * (b0 + b1) + a1 * (b0 - b1))
    need(values == {2, -2}, "classical CHSH values")
    need(planar_value(Q(3, 5), Q(4, 5)) == Q(14, 5), "3-4-5 value")
    last = Q(0)
    for n in range(12):
        a, b = pell(n)
        h = a * a + b * b
        v = planar_value(Q(a * a - b * b, h), Q(2 * a * b, h))
        need(v * v == 8 - Q(4, h * h), "Pell value")
        need(v > last and v * v < 8, "Pell monotone")
        last = v
    for q in (Q(14, 5), Q(28, 10), Q(2828427, 1000000), Q(28284271247461, 10 ** 13)):
        need(q * q < 8, "target below sqrt 8")
        a, b = pell(2 * q.denominator if q.denominator < 50 else 60)
        h = a * a + b * b
        need(q < Q(2 * (a * a - b * b + 2 * a * b), h), "density")
    RECEIPT["chsh"] = {
        "identity": "S^2 + T^2 = 8 with T = A0(B0-B1) + A1(B0+B1)",
        "sign_variant": "A0(B0-B1) - A1(B0+B1) squares to S^2",
        "averaging": "S^2 + A0 S^2 A0 = 8, so S^2 = 8 forces 8 = 0",
        "value_345": "14/5", "pell_values": [str(planar_value(
            Q(a * a - b * b, a * a + b * b), Q(2 * a * b, a * a + b * b)))
            for a, b in (pell(n) for n in range(6))],
    }


# ----------------------------------------------------------------- 3. qutrit
def emul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])


def econj(x):
    return (x[0] - x[1], -x[1])


W3 = [(Q(1), Q(0)), (Q(0), Q(1)), (Q(-1), Q(-1))]
E0 = (Q(0), Q(0))
E1 = W3[0]
PTS = list(itertools.product(range(3), repeat=2))


def emm(A, B):
    out = []
    for i in range(3):
        row = []
        for j in range(3):
            s = E0
            for k in range(3):
                s = cadd(s, emul(A[i][k], B[k][j]))
            row.append(s)
        out.append(row)
    return out


def edag(A):
    return [[econj(A[j][i]) for j in range(3)] for i in range(3)]


def esc(c, A):
    return [[(c * x[0], c * x[1]) for x in r] for r in A]


def etr(A):
    return cadd(cadd(A[0][0], A[1][1]), A[2][2])


def ediag(e):
    return [[W3[e[i] % 3] if i == j else E0 for j in range(3)] for i in range(3)]


SHIFT = [[E1 if i == (j + 1) % 3 else E0 for j in range(3)] for i in range(3)]
CLOCK = ediag([0, 1, 2])
FLIP = [[E1 if (i + j) % 3 == 0 else E0 for j in range(3)] for i in range(3)]
ONE3 = ediag([0, 0, 0])


def emat_pow(A, n):
    r = ONE3
    for _ in range(n):
        r = emm(r, A)
    return r


def phase_points():
    out = {}
    for q, p in PTS:
        D = emm(emat_pow(CLOCK, p), emat_pow(SHIFT, q))
        out[(q, p)] = emm(emm(D, FLIP), edag(D))
    return out


APTS = phase_points()


def wigner(rho):
    out = {}
    for u in PTS:
        t = etr(emm(APTS[u], rho))
        need(t[1] == 0, "Wigner value is rational")
        out[u] = t[0] / 3
    return out


def l1(W):
    return sum(abs(v) for v in W.values())


def eproj(v, n):
    return [[(x[0] / n, x[1] / n) for x in (emul(a, econj(b)) for b in v)] for a in v]


def ratvec(*v):
    return [(Q(x), Q(0)) for x in v]


def stab_states():
    out = {}
    for m in range(3):
        for k in range(3):
            v = [W3[(m * (x * (x - 1) // 2) + k * x) % 3] for x in range(3)]
            out[(m, k)] = eproj(v, 3)
    for k in range(3):
        out[(3, k)] = eproj([E1 if x == k else E0 for x in range(3)], 1)
    return out


def depol(t, rho):
    return [[cadd((x[0] * (1 - t), x[1] * (1 - t)), (t / 3 if i == j else Q(0), Q(0)))
             for j, x in enumerate(r)] for i, r in enumerate(rho)]


def check_qutrit():
    for u in PTS:
        need(edag(APTS[u]) == APTS[u] and etr(APTS[u]) == E1, "phase-point operator")
        for v in PTS:
            need(etr(emm(APTS[u], APTS[v])) == ((Q(3), Q(0)) if u == v else E0), "orthogonality")
    total = [[E0] * 3 for _ in range(3)]
    for u in PTS:
        total = [[cadd(x, y) for x, y in zip(r, s)] for r, s in zip(total, APTS[u])]
    need(total == esc(3, ONE3), "resolution of identity")

    stabs = stab_states()
    lines = set()
    for key, rho in stabs.items():
        need(emm(rho, rho) == rho and etr(rho) == E1, "stabiliser projector")
        W = wigner(rho)
        need(set(W.values()) == {Q(0), Q(1, 3)} and l1(W) == 1, "Hudson forward")
        sup = [u for u in PTS if W[u] != 0]
        need(len(sup) == 3 and all(sum(u[i] for u in sup) % 3 == 0 for i in (0, 1)),
             "support is an affine line")
        lines.add(tuple(sup))
    need(len(lines) == 12, "all twelve lines occur")

    gens = {"X": (SHIFT, Q(1)), "Z": (CLOCK, Q(1)), "S": (ediag([0, 0, 1]), Q(1)),
            "F": ([[W3[(i * j) % 3] for j in range(3)] for i in range(3)], Q(1, 3))}
    maps = {}
    for name, (U, s) in gens.items():
        m = {}
        for u in PTS:
            M = esc(s, emm(emm(edag(U), APTS[u]), U))
            hits = [v for v in PTS if APTS[v] == M]
            need(len(hits) == 1, "covariance")
            m[u] = hits[0]
        need(len(set(m.values())) == 9, "bijection")
        o = m[(0, 0)]
        a = tuple((m[(1, 0)][i] - o[i]) % 3 for i in (0, 1))
        b = tuple((m[(0, 1)][i] - o[i]) % 3 for i in (0, 1))
        for q, p in PTS:
            need(m[(q, p)] == tuple((o[i] + a[i] * q + b[i] * p) % 3 for i in (0, 1)), "affine")
        need((a[0] * b[1] - a[1] * b[0]) % 3 == 1, "determinant one")
        maps[name] = m
    group = {tuple(PTS)}
    frontier = list(group)
    while frontier:
        new = []
        for g in frontier:
            for m in maps.values():
                h = tuple(m[u] for u in g)
                if h not in group:
                    group.add(h)
                    new.append(h)
        frontier = new
    need(len(group) == 216, "affine symplectic group order")

    strange = eproj(ratvec(0, 1, -1), 2)
    magic = {"strange": (strange, Q(5, 3), Q(3, 4), Q(-1, 3)),
             "norrell": (eproj(ratvec(-1, 2, -1), 6), Q(5, 3), Q(3, 5), Q(-1, 6)),
             "sign_diagonal": (eproj(ratvec(1, 1, -1), 3), Q(13, 9), Q(1, 2), Q(-1, 9))}
    rec = {}
    for name, (rho, norm, crit, low) in magic.items():
        W = wigner(rho)
        need(sum(W.values()) == 1 and l1(W) == norm and min(W.values()) == low, name + " values")
        need(-low / (Q(1, 9) - low) == crit, name + " threshold formula")
        need(min(wigner(depol(crit, rho)).values()) == 0, name + " critical point")
        need(min(wigner(depol(crit - Q(1, 10 ** 6), rho)).values()) < 0, name + " below")
        rec[name] = {"wigner": {str(k[0]) + str(k[1]): str(v) for k, v in W.items()},
                     "l1": str(norm), "critical_depolarisation": str(crit)}
    # Explicit stabiliser mixtures at t = 3/4 and t = 1 give the whole segment by convexity.
    off = [k for k, r in stabs.items() if wigner(r)[(0, 0)] == 0]
    need(len(off) == 8, "eight lines miss the origin")
    for keys, t in ((off, Q(3, 4)), ([(3, k) for k in range(3)], Q(1))):
        mix = [[E0] * 3 for _ in range(3)]
        for k in keys:
            mix = [[cadd(x, y) for x, y in zip(r, s)] for r, s in zip(mix, stabs[k])]
        need(esc(Q(1, len(keys)), mix) == depol(t, strange), "polytope boundary")
    RECEIPT["qutrit"] = {"stabiliser_states": 12, "affine_group_order": 216, "magic": rec,
                         "strange_polytope_boundary": "3/4"}


# ------------------------------------------------------------------ 4. codes
def popcount(x):
    return bin(x).count("1")


def span(gens):
    out = {0}
    for g in gens:
        out |= {x ^ g for x in out}
    return out


def mask(points):
    return sum(1 << (j - 1) for j in points)


STEANE = [mask([j for j in range(1, 8) if (j >> i) & 1]) for i in range(3)]
RMX = [mask([j for j in range(1, 16) if (j >> i) & 1]) for i in range(4)]


def css_distances(hx, hz, n):
    """Exact distances by enumeration of all 2^n vectors."""
    rx, rz = span(hx), span(hz)
    dx = dz = n + 1
    for v in range(1 << n):
        w = popcount(v)
        if w < dx and v not in rx and all(popcount(v & h) % 2 == 0 for h in hz):
            dx = w
        if w < dz and v not in rz and all(popcount(v & h) % 2 == 0 for h in hx):
            dz = w
    return dx, dz


def check_codes():
    need(len(span(STEANE)) == 8, "Steane rank")
    need(all(popcount(a & b) % 2 == 0 for a in STEANE for b in STEANE), "Steane self-orthogonal")
    need(css_distances(STEANE, STEANE, 7) == (3, 3), "Steane distance")
    sw = sorted(popcount(s) for s in span(STEANE))
    sl = sorted(popcount(s ^ 127) for s in span(STEANE))
    need(sw == [0] + [4] * 7 and sl == [3] * 7 + [7], "Steane weights")
    need(popcount(STEANE[0] & STEANE[1] & STEANE[2]) == 1, "Steane triple overlap")

    full = (1 << 15) - 1
    dual = [v for v in range(1 << 15)
            if popcount(v) % 2 == 0 and all(popcount(v & g) % 2 == 0 for g in RMX)]
    need(len(dual) == 1024, "Z-check space has dimension ten")
    basis, seen = [], {0}
    for v in sorted((v for v in dual if popcount(v) == 4)):
        if v not in seen:
            basis.append(v)
            seen |= {x ^ v for x in seen}
    need(len(basis) == 10 and seen == set(dual), "weight-four Z-check basis")
    need(css_distances(RMX, basis, 15) == (7, 3), "Reed-Muller distances")
    rw = sorted(popcount(s) for s in span(RMX))
    rl = sorted(popcount(s ^ full) for s in span(RMX))
    need(rw == [0] + [8] * 15 and rl == [7] * 15 + [15], "Reed-Muller weights")
    need(all(w % 8 == 0 for w in rw) and all(w % 8 == 7 for w in rl), "phase uniformity")
    need(mask([1, 2, 4, 7]) in seen and mask([1, 2, 4, 7]) not in span(RMX), "Hadamard obstruction")
    RECEIPT["codes"] = {
        "steane": {"n_k_dX_dZ": [7, 1, 3, 3], "zero_coset": sw, "one_coset": sl},
        "reed_muller": {"n_k_dX_dZ": [15, 1, 7, 3], "ranks": [4, 10], "zero_coset": rw,
                        "one_coset": rl, "logical_T_exponent": 7}}


# ----------------------------------------------------------- 5. distillation
def enumerator15():
    even, odd = [0] * 16, [0] * 16
    for e in range(1 << 15):
        if all(popcount(e & g) % 2 == 0 for g in RMX):
            w = popcount(e)
            (odd if w % 2 else even)[w] += 1
    return even, odd


def mass(counts, n):
    r = []
    for w, c in enumerate(counts):
        if c:
            r = padd(r, pscale(c, pmul(ppow([0, 1], w), ppow([1, -1], n - w))))
    return r


THETA = [1, -2]


def pout15(p):
    t = 1 - 2 * p
    return (1 - 15 * t ** 7 + 15 * t ** 8 - t ** 15) / (2 * (1 + 15 * t ** 8))


def pout5(p):
    q = 1 - p
    f = p ** 5 + 5 * p ** 2 * q ** 3
    return f / (f + 5 * p ** 3 * q ** 2 + q ** 5)


def five_qubit(k, n):
    """Dense evaluation at a = k/n, returning (success, X, Y, Z) as fractions."""
    rho = [[(n + k, 0), (k, -k)], [(k, k), (n - k, 0)]]
    state = kronall([rho] * 5)
    proj = identity(32)
    for g in ("XZZXI", "IXZZX", "XIXZZ", "ZXIXZ"):
        proj = mmul(proj, madd(identity(32), pstr(g)))
    need(mmul(proj, proj) == [[(16 * x[0], 16 * x[1]) for x in r] for r in proj], "projector")
    out = []
    ps = mmul(proj, state)
    for L in ("IIIII", "XXXXX", "YYYYY", "ZZZZZ"):
        M = mmul(pstr(L), ps)
        t = (sum(M[i][i][0] for i in range(32)), sum(M[i][i][1] for i in range(32)))
        need(t[1] == 0, "real expectation")
        out.append(Q(t[0], 16 * (2 * n) ** 5))
    return out


SEXTIC = [1, 1, 1, -14, 1, 1, 1]
CROSS = [10, 18, -19, -56, -18, -10, -5]


def check_distillation():
    even, odd = enumerator15()
    need({w: c for w, c in enumerate(odd) if c}
         == {3: 35, 5: 168, 7: 435, 9: 280, 11: 105, 15: 1}, "odd weight enumerator")
    fault = mass(odd, 15)
    accept = padd(fault, mass(even, 15))
    t7, t8, t15 = ppow(THETA, 7), ppow(THETA, 8), ppow(THETA, 15)
    need(pscale(16, accept) == padd([1], pscale(15, t8)), "acceptance polynomial")
    need(pscale(32, fault) == padd(padd(padd([1], t7, -15), t8, 15), t15, -1), "fault polynomial")
    rem = padd(fault, pmul([0, 0, 0, 35], accept), -1)
    need(all(c == 0 for c in rem[:4]) and rem[4] == 105, "cubic suppression")

    # Fixed points: fault - p accept = theta (1 - theta^2) sextic(theta^2) / 32.
    th2 = ppow(THETA, 2)

    def compose(poly, inner):
        r = []
        for c in reversed(poly):
            r = padd(pmul(r, inner), [c])
        return r
    lhs = pscale(32, padd(fault, pmul([0, 1], accept), -1))
    rhs = pmul(pmul(THETA, padd([1], th2, -1)), compose(SEXTIC, th2))
    need(lhs == rhs, "15-to-1 fixed-point factorisation")
    need(sturm_count(SEXTIC, Q(1, 10 ** 9), Q(999999, 10 ** 6)) == 1, "unique 15-to-1 threshold")
    need(sturm_count([-16, -2, 1, 1], Q(2), Q(3)) == 1, "cubic resolvent root")
    need(rational_roots(SEXTIC) == [], "sextic has no rational root")
    unit = 10 ** 12
    lo15, hi15 = Q(141480292656, unit), Q(141480292657, unit)
    need(pout15(lo15) < lo15 and pout15(hi15) > hi15, "15-to-1 bracket")
    need(pout15(Q(141, 1000)) < Q(141, 1000) and pout15(Q(142, 1000)) > Q(142, 1000), "coarse")
    need(pout15(Q(141478, 10 ** 6)) < Q(141478, 10 ** 6), "displaced bracket lies below")
    p1 = pout15(Q(1, 100))
    p2 = pout15(p1)
    need(p1 < Q(4, 10 ** 5) and Q(16, 10 ** 13) < p2 < Q(2, 10 ** 12), "two-round cascade")
    x = Q(142, 1000)
    for _ in range(3):
        y = pout15(x)
        need(x < y < Q(1, 2), "divergence")
        x = y

    # Five-qubit code: six points determine polynomials of degree at most five.
    for k in range(6):
        s, X, Y, Z = five_qubit(k, 7)
        a = Q(k, 7)
        need(s == (1 + 15 * a ** 4) / 16, "five-qubit success")
        need(X == Y == Z == (6 * a ** 5 - 10 * a ** 3) / 16, "five-qubit output")
    q = [1, -1]
    f5 = padd(ppow([0, 1], 5), pscale(5, pmul([0, 0, 1], ppow(q, 3))))
    d5 = padd(padd(f5, pscale(5, pmul([0, 0, 0, 1], ppow(q, 2)))), ppow(q, 5))
    need(pscale(8, d5) == padd([3], pscale(5, ppow(THETA, 4))), "five-qubit denominator")
    rem5 = padd(f5, pmul([0, 0, 5], d5), -1)
    need(rem5[:3] == [0, 0, 0] and rem5[3:] == [10, -60, 96, -50], "quadratic suppression")
    lhs5 = pscale(8, padd(f5, pmul([0, 1], d5), -1))
    rhs5 = pscale(2, pmul(pmul([0, 1, -1], THETA), padd([3], pscale(7, th2), -1)))
    need(lhs5 == rhs5, "5-to-1 fixed-point factorisation")
    lo5, hi5 = Q(172673, 10 ** 6), Q(172674, 10 ** 6)
    need(pout5(lo5) < lo5 and pout5(hi5) > hi5, "5-to-1 bracket")
    need(7 * (1 - 2 * lo5) ** 2 > 3 > 7 * (1 - 2 * hi5) ** 2, "threshold equation")

    # Crossover.
    diff = padd(pmul(fault, d5), pmul(f5, accept), -1)
    want = pmul(pmul(ppow(THETA, 3), ppow(padd([1], th2, -1), 2)), compose(CROSS, th2))
    need(pscale(2 * 16 * 8, diff) == want, "crossover factorisation")
    need(sturm_count(CROSS, Q(0), Q(1)) == 1, "unique crossover")
    # A rational crossover needs u = t^2 with t rational; test the degree-12 polynomial directly.
    doubled = []
    for c in CROSS:
        doubled += [c, 0]
    need(rational_roots(doubled) == [], "no rational crossover")
    c0, c1 = Q(118266, 10 ** 6), Q(118267, 10 ** 6)
    need(pout15(c0) < pout5(c0) and pout5(c1) < pout15(c1), "crossover bracket")
    for i in range(29):
        p = Q(142 + i, 1000)
        need(pout5(p) < p < pout15(p), "regime separation")
    s15 = peval(accept, Q(1, 100))
    s5 = peval(d5, Q(1, 100)) / 6
    need(15 / s15 < 18 and 30 < 5 / s5, "raw-state cost")
    RECEIPT["distillation"] = {
        "accepted_even": even, "accepted_odd": odd,
        "fifteen": {"leading": "35 p^3", "next_cofactor": rem[4],
                    "threshold": ["141480292656/10^12", "141480292657/10^12"],
                    "sextic": SEXTIC, "two_round": "16/10^13 < p2 < 2/10^12",
                    "p1": str(p1), "p2_sha256": hashlib.sha256(str(p2).encode()).hexdigest()},
        "five": {"leading": "5 p^2", "threshold_equation": "7(1-2p)^2 = 3",
                 "component_equation": "7 a^2 = 1",
                 "threshold": ["172673/10^6", "172674/10^6"]},
        "crossover": {"sextic": CROSS, "bracket": ["118266/10^6", "118267/10^6"]}}


# -------------------------------------------------------------- 6. mutations
def rejects(test):
    try:
        return not test()
    except RuntimeError:
        return True


def check_mutations():
    A, B, S, T, Tm = chsh_ops()
    strange = eproj(ratvec(0, 1, -1), 2)
    even, odd = enumerator15()
    fault = mass(odd, 15)
    accept = padd(fault, mass(even, 15))
    t7, t8, t15 = ppow(THETA, 7), ppow(THETA, 8), ppow(THETA, 15)
    rm_rows = [0b111 << (3 * r) for r in range(3)] + [0b1001001 << c for c in range(3)]
    bent = [list(r) for r in PM_GRID]
    bent[2][2] = "YZ"
    swapped = [r ^ (0b11 if i == 0 else 0) for i, r in enumerate(RMX)]
    suite = {
        "pm_unsigned_square": lambda: parity_max(rm_rows, [0] * 6, 9)[0] == 5,
        "pm_replaced_cell": lambda: pm_signs(bent) == [0, 0, 0, 0, 0, 1],
        "ghz_flipped_sign": lambda: parity_max([7, 49, 42, 28], [0, 0, 1, 1], 6)[0] == 3,
        "chsh_wrong_T_sign": lambda: aadd(amul(S, S), amul(Tm, Tm)) == scalar(8),
        "chsh_wrong_constant": lambda: aadd(amul(S, S), amul(T, T)) == scalar(6),
        "strategy_not_unit": lambda: planar_value(Q(3, 5), Q(3, 5)) == Q(12, 5),
        "strategy_345_overclaim": lambda: planar_value(Q(3, 5), Q(4, 5)) == Q(17, 6),
        "strange_point_sign": lambda: wigner(strange)[(1, 1)] < 0,
        "strange_threshold_low": lambda: min(wigner(depol(Q(74, 100), strange)).values()) >= 0,
        "strange_wrong_norm": lambda: l1(wigner(strange)) == Q(4, 3),
        "qutrit_nonhermitian_input": lambda: bool(wigner([[E0, W3[1], E0], [E0] * 3, [E0] * 3])),
        "steane_claimed_mod8": lambda: all(popcount(s) % 8 == 0 for s in span(STEANE)),
        "rm_perturbed_check": lambda: all(popcount(s) % 8 == 0 for s in span(swapped)),
        "rm_wrong_logical_phase": lambda: all(popcount(s ^ 32767) % 8 == 1 for s in span(RMX)),
        "rm_wrong_distance": lambda: min(popcount(s ^ 32767) for s in span(RMX)) == 8,
        "accept_normalisation_2_10": lambda: pscale(1024, accept) == padd([1], pscale(15, t8)),
        "fault_sign_error": lambda: pscale(32, fault) == padd(
            padd(padd([1], t7, 15), t8, 15), t15, 1),
        "cubic_coefficient_34": lambda: padd(fault, pmul([0, 0, 0, 34], accept), -1)[3] == 0,
        "bracket_141477_141478": lambda: pout15(Q(141478, 10 ** 6)) > Q(141478, 10 ** 6),
        "bracket_reversed": lambda: pout15(Q(142, 1000)) < Q(142, 1000),
        "five_threshold_equation_1": lambda: pout5(Q(311, 1000)) < Q(311, 1000),
        "five_threshold_bracket_high": lambda: pout5(Q(173, 1000)) < Q(173, 1000),
        "five_wrong_output_sign": lambda: five_qubit(3, 7)[1] > 0,
        "crossover_naive_1_7": lambda: pout15(Q(1, 7)) < pout5(Q(1, 7)),
        "sextic_coefficient": lambda: sturm_count(
            [1, 1, 1, -5, 1, 1, 1], Q(1, 10 ** 9), Q(999999, 10 ** 6)) == 1,
    }
    result = {name: rejects(test) for name, test in suite.items()}
    need(all(result.values()), "mutation survived: " + ",".join(
        sorted(k for k, v in result.items() if not v)))
    RECEIPT["mutations"] = {"total": len(result), "rejected": sum(result.values()),
                            "names": sorted(result)}


def main():
    check_contextuality()
    check_chsh()
    check_qutrit()
    check_codes()
    check_distillation()
    check_mutations()
    RECEIPT["status"] = "PASS"
    text = json.dumps(RECEIPT, indent=1, sort_keys=True) + "\n"
    Path(__file__).resolve().with_name("verifier_receipt.json").write_text(text, encoding="utf-8")
    print("PASS", hashlib.sha256(text.encode("utf-8")).hexdigest())


main()

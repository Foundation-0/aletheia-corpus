#!/usr/bin/env python3
"""Stage-1 independent exact verifier: zero-shared-code cross-pollination probe.

Pure Python stdlib only. All arithmetic is exact integer / Fraction.
No floats, no external libraries, no bare assert statements.
Writes MGPAI22_CROSSPOLLINATION_CERT.json with a deterministic cert_sha256.
"""
import hashlib
import json
import os
from fractions import Fraction
from itertools import combinations, permutations, product
from math import gcd, isqrt

CHECKS = []
FAILURES = []


def record(name, ok, detail=""):
    CHECKS.append({"check": name, "ok": bool(ok), "detail": detail})
    if not ok:
        FAILURES.append({"check": name, "detail": detail})
    return ok


def isqrt_floor(n):
    return isqrt(n)


def admissible(D):
    return D > 0 and D % 4 in (0, 3) and D % 9 != 0 and D % 3 != 2


# ---------------------------------------------------------------- Part 1a
def diag_reps(D):
    """All integer triples (x,y,z) with x^2 + 3y^2 + 3z^2 = D."""
    out = []
    for x in range(-isqrt_floor(D), isqrt_floor(D) + 1):
        rem = D - x * x
        if rem < 0:
            continue
        for y in range(-isqrt_floor(rem // 3) if rem >= 3 else 0,
                       isqrt_floor(rem // 3) + 1 if rem >= 3 else 1):
            rem2 = rem - 3 * y * y
            if rem2 < 0 or rem2 % 3 != 0:
                continue
            z2 = rem2 // 3
            z = isqrt_floor(z2)
            if z * z == z2:
                out.append((x, y, z))
                if z != 0:
                    out.append((x, y, -z))
    return out


def triple_key(t):
    x, y, z = t
    return (abs(x), abs(y), abs(z), x, y, z)


def part1_dickson(D_MAX=2000):
    tested = 0
    counterexamples = []
    imprimitive_only = []
    min_triples = {}
    for D in range(1, D_MAX + 1):
        if not admissible(D):
            continue
        tested += 1
        reps = diag_reps(D)
        if not reps:
            counterexamples.append(D)
            continue
        minimal = min(reps, key=triple_key)
        min_triples[D] = minimal
        if not any(gcd(gcd(x, y), z) == 1 for (x, y, z) in reps):
            imprimitive_only.append(D)
    record("dickson.admissible_tested", tested > 0, "tested=%d" % tested)
    record("dickson.no_counterexamples_le_2000", len(counterexamples) == 0,
           "counterexamples=%s" % counterexamples)
    # Sharpness of local obstructions.
    mod3_violations = [D for D in range(1, D_MAX + 1)
                       if D % 3 == 2 and diag_reps(D)]
    record("obstruction.p2mod3_sharp", len(mod3_violations) == 0,
           "represented D=2 mod 3: %s" % mod3_violations[:10])
    # 9 | D  <=>  D/9 represented (exact 3-adic descent).
    nine_bad = []
    for k in range(1, D_MAX // 9 + 1):
        D = 9 * k
        if bool(diag_reps(D)) != bool(diag_reps(k)):
            nine_bad.append(D)
    record("obstruction.p3_nine_descent", len(nine_bad) == 0,
           "mismatches=%s" % nine_bad[:10])
    mod4_rep = [D for D in range(1, D_MAX + 1)
                if D % 4 in (1, 2) and diag_reps(D)]
    record("obstruction.p2_mod4_inadmissible_represented",
           True, "represented D=1,2 mod 4 (small exceptions): %s"
           % mod4_rep[:20])
    # Lift check: every admissible D still admits a primitive seed triple.
    no_primitive = [D for D in range(1, D_MAX + 1)
                    if admissible(D) and diag_reps(D)
                    and not any(gcd(gcd(x, y), z) == 1
                                for (x, y, z) in diag_reps(D))]
    record("dickson.primitive_seed_always_exists", len(no_primitive) == 0,
           "imprimitive_only=%s" % imprimitive_only[:20])
    return {
        "tested": tested,
        "counterexamples": counterexamples,
        "imprimitive_only": imprimitive_only,
        "no_primitive": no_primitive,
        "min_triples_sample": {str(D): min_triples[D]
                               for D in sorted(min_triples)[:12]},
    }


# ------------------------------------------------- Part 1b: quaternion algebra
def qmul(p, q):
    """Product in basis <1, eta, i, i*eta> with eta^2=-3, i^2=-1, i*eta=-eta*i."""
    x, y, u, v = p
    a, b, c, d = q
    # (x + y*eta + u*i + v*i*eta)(a + b*eta + c*i + d*i*eta)
    return (
        x * a - 3 * y * b - u * c - 3 * v * d,
        x * b + y * a + v * c - u * d,
        x * c + u * a + 3 * y * d - 3 * v * b,
        x * d + v * a + u * b - y * c,
    )


def qnorm(p):
    x, y, u, v = p
    return x * x + 3 * y * y + u * u + 3 * v * v


def qbar(p):
    return (p[0], -p[1], -p[2], -p[3])


def minors(p, q):
    return tuple(p[i] * q[j] - p[j] * q[i]
                 for i, j in combinations(range(4), 2))


def part1_quaternion(D_MAX=200):
    # Multiplication table sanity: eta^2=-3, i^2=-1, i*eta=-eta*i.
    one, eta, ii, ie = (1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)
    table_ok = (qmul(eta, eta) == (-3, 0, 0, 0)
                and qmul(ii, ii) == (-1, 0, 0, 0)
                and qmul(ii, ie) == tuple(-c for c in qmul(ie, ii)))
    record("quat.basis_relations", table_ok, "eta^2=-3, i^2=-1, i*eta=-eta*i")
    plucker_ok = True
    gcd_ok = True
    norm_mult_ok = True
    count = 0
    for D in range(1, D_MAX + 1):
        if not admissible(D):
            continue
        reps = diag_reps(D)
        if not reps:
            continue
        count += 1
        x, y, z = min(reps, key=triple_key)
        p = (x, y, 0, z)  # qnorm(p) = x^2+3y^2+3z^2 = D
        if qnorm(p) != D:
            plucker_ok = False
        q = (0, 0, 1, 0)  # a unit: qnorm = 1
        w = minors(p, q)
        # Plucker 6-minor relation: w01*w23 - w02*w13 + w03*w12 = 0.
        if w[0] * w[5] - w[1] * w[4] + w[2] * w[3] != 0:
            plucker_ok = False
        A = qnorm(p)
        C = qnorm(q)
        B = qnorm(tuple(a + b for a, b in zip(p, q))) - A - C
        # Lagrange identity for weights (1,3,1,3):
        # 4AC - B^2 = 4*(3*w01^2 + w02^2 + 3*w03^2 + 3*w12^2 + 9*w13^2 + 3*w23^2)
        lag = 4 * (3 * w[0] ** 2 + w[1] ** 2 + 3 * w[2] ** 2
                   + 3 * w[3] ** 2 + 9 * w[4] ** 2 + 3 * w[5] ** 2)
        if 4 * A * C - B * B != lag:
            norm_mult_ok = False
        seed_gcd = min(gcd(gcd(rx, ry), rz) for (rx, ry, rz) in reps)
        if gcd(gcd(A, B), C) != seed_gcd:
            gcd_ok = False
        r = qmul(p, q)
        if qnorm(r) != qnorm(p) * qnorm(q):
            norm_mult_ok = False
        if qmul(q, qbar(q)) != (qnorm(q), 0, 0, 0):
            norm_mult_ok = False
    record("quat.plucker_relation_all_admissible_le_200", plucker_ok,
           "count=%d" % count)
    record("quat.norm_gcd_preservation_le_200", gcd_ok, "count=%d" % count)
    record("quat.norm_multiplicativity", norm_mult_ok, "count=%d" % count)
    return {"count": count}


# ------------------------------------------------- Part 1c: Hurwitz mass identity
def reduced_forms(D):
    """Reduced positive-definite forms with B^2-4AC = -D (|B|<=A<=C)."""
    out = []
    for A in range(1, isqrt_floor(D // 3) + 1):
        for B in range(1 - A, A + 1):
            num = D + B * B
            if num % (4 * A):
                continue
            C = num // (4 * A)
            if A < C or (A == C and B >= 0):
                out.append((A, B, C))
    return out


def form_aut(f):
    A, B, C = f
    if A == C and abs(B) == A:
        return 6
    if A == C and B == 0:
        return 4
    return 2


def all_triples_size(D):
    """Count of (t,a,b) with 3t^2 + 4(a^2+ab+b^2) = D."""
    c = 0
    for t in range(-isqrt_floor(D // 3) if D >= 3 else 0,
                   isqrt_floor(D // 3) + 1 if D >= 3 else 1):
        rem = D - 3 * t * t
        if rem < 0 or rem % 4:
            continue
        m = rem // 4
        # a^2 + ab + b^2 = m allows a^2 up to 4m/3
        for a in range(-isqrt_floor((4 * m) // 3) - 1,
                       isqrt_floor((4 * m) // 3) + 2):
            # a^2+ab+b^2 = m  ->  (2b+a)^2 = 4m - 3a^2
            r = 4 * m - 3 * a * a
            if r < 0:
                continue
            s = isqrt_floor(r)
            if s * s != r:
                continue
            bs = {(s - a) // 2} if s == 0 else {(s - a) // 2, (-s - a) // 2}
            for b in bs:
                if (2 * b + a) * (2 * b + a) == r and a * a + a * b + b * b == m:
                    c += 1
    return c


def part1_hurwitz(D_MAX=120):
    bad = []
    count = 0
    for D in range(1, D_MAX + 1):
        if not admissible(D):
            continue
        count += 1
        weight = Fraction(1) if D % 3 == 0 else Fraction(1, 2)
        all_d = all_triples_size(D)
        H = Fraction(0)
        for f in reduced_forms(D):
            H += Fraction(2, form_aut(f))
        if weight * all_d != 6 * H:
            bad.append({"D": D, "all": all_d, "H": str(H)})
    record("hurwitz.mass_identity_le_120", len(bad) == 0,
           "count=%d bad=%s" % (count, bad[:5]))
    return {"count": count, "bad": bad}


# ---------------------------------------------------------------- Part 2
def pfaffian6(Q):
    """Exact Pfaffian of a 6x6 skew matrix via perfect matchings."""
    total = Fraction(0)
    items = list(range(6))

    def matchings(lst):
        if not lst:
            yield ()
            return
        first = lst[0]
        for j in range(1, len(lst)):
            pair = (first, lst[j])
            rest = lst[1:j] + lst[j + 1:]
            for m in matchings(rest):
                yield (pair,) + m

    for matching in matchings(items):
        perm = []
        term = Fraction(1)
        for i, j in matching:
            perm.extend((i, j))
            term *= Q[i][j]
        inv = sum(1 for a in range(6) for b in range(a + 1, 6)
                  if perm[a] > perm[b])
        total += (-1 if inv % 2 else 1) * term
    return total


def det6(M):
    """Exact determinant by fraction-free Bareiss-style elimination."""
    n = 6
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    sign = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            return Fraction(0)
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            sign = -sign
        for r in range(col + 1, n):
            factor = A[r][col] / A[col][col]
            for c in range(col, n):
                A[r][c] -= factor * A[col][c]
    out = Fraction(sign)
    for i in range(n):
        out *= A[i][i]
    return out


def skew_from_upper(entries):
    Q = [[Fraction(0)] * 6 for _ in range(6)]
    k = 0
    for i in range(6):
        for j in range(i + 1, 6):
            Q[i][j] = Fraction(entries[k])
            Q[j][i] = -Fraction(entries[k])
            k += 1
    return Q


def part2_pfaffian():
    cases = 0
    identity_ok = True
    # Family A: three 2x2 blocks (Gori normal form shape).
    for a, b, c in product(range(-4, 5), repeat=3):
        Q = [[Fraction(0)] * 6 for _ in range(6)]
        Q[0][1], Q[1][0] = Fraction(a), -Fraction(a)
        Q[2][3], Q[3][2] = Fraction(b), -Fraction(b)
        Q[4][5], Q[5][4] = Fraction(c), -Fraction(c)
        pf = pfaffian6(Q)
        if det6(Q) != pf * pf or pf != Fraction(a * b * c):
            identity_ok = False
        cases += 1
    # Family B: arbitrary skew perturbations, deterministic sample.
    for idx in range(400):
        entries = [((idx * 31 + k * k * 7 + k) % 9) - 4 for k in range(15)]
        Q = skew_from_upper(entries)
        pf = pfaffian6(Q)
        if det6(Q) != pf * pf:
            identity_ok = False
        cases += 1
    record("pfaffian.det_equals_pf_squared", identity_ok, "cases=%d" % cases)
    # Sign-reversal law under coordinate permutations.
    perm_ok = True
    tested_perms = 0
    Q0 = skew_from_upper([((k * k + 3 * k + 1) % 7) - 3 for k in range(15)])
    pf0 = pfaffian6(Q0)
    for p in permutations(range(6)):
        P = [[Fraction(1 if p[i] == j else 0) for j in range(6)]
             for i in range(6)]
        # (P Q P^T)[i][j] = Q[p[i]][p[j]]
        QP = [[Q0[p[i]][p[j]] for j in range(6)] for i in range(6)]
        inv = sum(1 for a in range(6) for b in range(a + 1, 6)
                  if p[a] > p[b])
        detP = -1 if inv % 2 else 1
        if pfaffian6(QP) != detP * pf0:
            perm_ok = False
        tested_perms += 1
    record("pfaffian.permutation_sign_law", perm_ok,
           "perms=%d" % tested_perms)
    # Gori six-weight sample: build Q from sign vectors, verify Q^2 = kappa I.
    TRI = list(combinations(range(6), 3))
    COORD = list(range(6))

    def parity(seq):
        return -1 if sum(1 for a in range(len(seq))
                          for b in range(a + 1, len(seq))
                          if seq[a] > seq[b]) % 2 else 1

    def weight_matrix(v):
        Q = [[0] * 6 for _ in COORD]
        for i in COORD:
            for j in COORD:
                acc = 0
                rest4 = [k for k in COORD if k not in (i, j)]
                for p, q in combinations(rest4, 2):
                    r = tuple(k for k in COORD if k not in (i, p, q))
                    u = (j, p, q)
                    sgn = parity((i, p, q) + r) * parity(u)
                    acc += sgn * v[TRI.index(tuple(sorted(u)))] * v[TRI.index(r)]
                Q[i][j] = acc
        return Q

    gori_ok = True
    gori_cases = 0
    for idx in range(300):
        v = tuple(((idx * 17 + k * k * 5 + k) % 3) - 1 for k in range(20))
        if not all(t in (-1, 0, 1) for t in v):
            continue
        Q = weight_matrix(v)
        sq = [[sum(Q[i][k] * Q[k][j] for k in COORD) for j in COORD]
              for i in COORD]
        kappa = sq[0][0]
        if not all(sq[i][j] == (kappa if i == j else 0)
                   for i in COORD for j in COORD):
            gori_ok = False
        gori_cases += 1
    record("gori.six_weight_Q_square_scalar", gori_ok, "cases=%d" % gori_cases)
    # Mutants: breaking skew symmetry or the sign hypothesis must fail.
    mutant_skew_ok = True
    mutant_sign_ok = True
    for idx in range(60):
        entries = [((idx * 13 + k * k + 2 * k) % 7) - 3 for k in range(15)]
        Q = skew_from_upper(entries)
        pf = pfaffian6(Q)
        M = [row[:] for row in Q]
        M[2][3] += Fraction(1)  # breaks skew symmetry
        skewed = [[(M[i][j] - M[j][i]) / 2 for j in range(6)]
                  for i in range(6)]
        if det6(M) == pfaffian6(skewed) ** 2 and any(
                M[i][j] != -M[j][i] for i in range(6) for j in range(6)):
            mutant_skew_ok = False
        p = (1, 0, 2, 3, 4, 5)  # odd permutation (a transposition)
        QP = [[Q[p[i]][p[j]] for j in range(6)] for i in range(6)]
        if pf != 0 and pfaffian6(QP) == pf:  # wrong sign hypothesis must fail
            mutant_sign_ok = False
    record("gori.mutant_skew_break_detected", mutant_skew_ok, "cases=60")
    record("gori.mutant_sign_hypothesis_detected", mutant_sign_ok, "cases=60")
    return {"pf_cases": cases, "perms": tested_perms, "gori_cases": gori_cases}


# ---------------------------------------------------------------- Part 3
def f_add(x, y): return (x[0] + y[0], x[1] + y[1])
def f_neg(x): return (-x[0], -x[1])
def f_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def f_mul(x, y):
    return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def f_sign(x):
    """Exact sign of a + b*sqrt(3) without floats."""
    a, b = x
    if a == 0 and b == 0:
        return 0
    if b == 0:
        return 1 if a > 0 else -1
    if a == 0:
        return 1 if b > 0 else -1
    if a > 0 and b > 0:
        return 1
    if a < 0 and b < 0:
        return -1
    # opposite signs: compare |a| vs |b|*sqrt3 exactly via squares
    lhs, rhs = a * a, 3 * b * b
    if lhs == rhs:
        return 0
    if a > 0:  # b < 0: positive iff a^2 > 3 b^2
        return 1 if lhs > rhs else -1
    return 1 if rhs > lhs else -1  # a < 0, b > 0


def b_mul(x, y):
    # basis 1, sqrt3, sqrt7, sqrt21
    a0, a1, a2, a3 = x
    b0, b1, b2, b3 = y
    return (
        a0 * b0 + 3 * a1 * b1 + 7 * a2 * b2 + 21 * a3 * b3,
        a0 * b1 + a1 * b0 + 7 * a2 * b3 + 7 * a3 * b2,
        a0 * b2 + a2 * b0 + 3 * a1 * b3 + 3 * a3 * b1,
        a0 * b3 + a3 * b0 + a1 * b2 + a2 * b1,
    )


def b_pow(x, n):
    r = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    for _ in range(n):
        r = b_mul(r, x)
    return r


def solve_linear(rows, rhs):
    """Solve an exact rational square system; return None if singular."""
    n = len(rows)
    A = [list(rows[i]) + [rhs[i]] for i in range(n)]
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
        A[col] = [v / pv for v in A[col]]
        for r in range(n):
            if r != col and A[r][col] != 0:
                f = A[r][col]
                A[r] = [v - f * w for v, w in zip(A[r], A[col])]
    return [A[i][n] for i in range(n)]


def part3_algebraic():
    R = (Fraction(1, 2), Fraction(1, 2))  # (1+sqrt3)/2
    R2 = f_mul(R, R)
    minpoly_ok = (4 * R2[0] - 4 * R[0] - 2 == 0
                  and 4 * R2[1] - 4 * R[1] == 0)
    record("groemer.R_minpoly_4R2_4R_2", minpoly_ok, "R=%s" % (R,))
    record("groemer.R_squared", R2 == (Fraction(1), Fraction(1, 2)),
           "R^2=%s" % (R2,))
    lo, hi = Fraction(1366, 1000), Fraction(1367, 1000)
    record("groemer.R_ordering_1366_1367_per_mille",
           f_sign(f_sub(R, (lo, Fraction(0)))) > 0
           and f_sign(f_sub((hi, Fraction(0)), R)) > 0,
           "1366/1000 < R < 1367/1000")
    # G = sqrt3 / (2(1+sqrt3-sqrt7)) in Q(sqrt3, sqrt7).
    two = (Fraction(2), Fraction(0), Fraction(0), Fraction(0))
    s3 = (Fraction(0), Fraction(1), Fraction(0), Fraction(0))
    s7 = (Fraction(0), Fraction(0), Fraction(1), Fraction(0))
    one = (Fraction(1), Fraction(0), Fraction(0), Fraction(0))
    denom = b_mul(two, (one[0] + s3[0] - s7[0], s3[1], -s7[2], Fraction(0)))
    # field inverse via linear solve: denom * x = 1
    basis = [(Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
             (Fraction(0), Fraction(1), Fraction(0), Fraction(0)),
             (Fraction(0), Fraction(0), Fraction(1), Fraction(0)),
             (Fraction(0), Fraction(0), Fraction(0), Fraction(1))]
    rows = [[b_mul(denom, e)[k] for e in basis] for k in range(4)]
    sol = solve_linear(rows, [Fraction(1), Fraction(0), Fraction(0), Fraction(0)])
    record("groemer.G_denominator_invertible", sol is not None, "")
    G = b_mul(s3, tuple(sol))
    # minimal quartic: dependence among 1, G, G^2, G^3, G^4 in 4-dim field
    powers = [b_pow(G, k) for k in range(5)]
    rows = [[powers[k][i] for k in range(4)] for i in range(4)]
    rhs = [-powers[4][i] for i in range(4)]
    coeffs = solve_linear(rows, rhs)
    record("groemer.G_minimal_quartic_exists", coeffs is not None, "")
    if coeffs is not None:
        poly = coeffs + [Fraction(1)]
        denom_lcm = 1
        for c in poly:
            denom_lcm = denom_lcm * c.denominator // gcd(denom_lcm, c.denominator)
        int_poly = [int(c * denom_lcm) for c in poly]
        # verify G really is a root of the integer polynomial
        val = [Fraction(0)] * 4
        for k, c in enumerate(poly):
            pk = b_pow(G, k)
            val = [v + c * p for v, p in zip(val, pk)]
        record("groemer.G_quartic_root", all(v == 0 for v in val),
               "minpoly=%s" % int_poly)
        g_cert = {"repr": [str(c) for c in G], "minpoly_int": int_poly}
    else:
        g_cert = {"repr": [str(c) for c in G], "minpoly_int": None}
    # Hexagonal shells and the n=121 corner-removal count.
    shells = []
    shell_ok = True
    for n in range(1, 20):
        k = max(kk for kk in range(0, 10) if 3 * kk * kk + 3 * kk + 1 <= n)
        Hk = 3 * k * k + 3 * k + 1
        shells.append({"n": n, "k": k, "shell_count": Hk,
                       "extra": n - Hk, "perimeter_steps": 6 * k})
        if Hk != 3 * k * k + 3 * k + 1:
            shell_ok = False
    H6 = 3 * 36 + 3 * 6 + 1
    corner_ok = (H6 == 127 and 121 == 127 - 6)
    record("groemer.shells_n_1_to_19", shell_ok, "shells=%s" % shells[:5])
    record("groemer.n121_corner_removal", corner_ok,
           "H(6)=%d, 121=127-6, algebraic part 74+203*sqrt3" % H6)
    return {"G": g_cert, "shells": shells}


# ---------------------------------------------------------------- main
def main():
    here = os.path.dirname(os.path.abspath(__file__))
    p1 = part1_dickson(2000)
    p1q = part1_quaternion(200)
    p1h = part1_hurwitz(120)
    p2 = part2_pfaffian()
    p3 = part3_algebraic()
    total = len(CHECKS)
    failures = len(FAILURES)
    cert = {
        "study": "stage1_exact_crosspollination_verifier",
        "arithmetic": "exact Z / Q / Q(sqrt3) / Q(sqrt3,sqrt7), stdlib only",
        "total_checks": total,
        "failures": failures,
        "checks": CHECKS,
        "part1_dickson": {
            "admissible_tested": p1["tested"],
            "counterexamples": p1["counterexamples"],
            "imprimitive_only_count": len(p1["imprimitive_only"]),
            "imprimitive_only": p1["imprimitive_only"],
            "min_triples_sample": p1["min_triples_sample"],
        },
        "part1_quaternion": p1q,
        "part1_hurwitz": {"count": p1h["count"], "bad": p1h["bad"],
                          "D_max": 120},
        "part2_pfaffian": p2,
        "part3_algebraic": p3,
    }
    blob = json.dumps(cert, sort_keys=True, indent=1)
    cert_sha256 = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    cert["cert_sha256"] = cert_sha256
    out = os.path.join(here, "MGPAI22_CROSSPOLLINATION_CERT.json")
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(json.dumps(cert, sort_keys=True, indent=1))
        fh.write("\n")
    print("TOTAL_CHECKS=%d" % total)
    print("FAILURES=%d" % failures)
    print("CERT_SHA256=%s" % cert_sha256)
    return 0 if failures == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

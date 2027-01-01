#!/usr/bin/env python3
"""Exact miner for two Wave-7 KdV/shtuka anomalies.

Arithmetic is integer and fractions.Fraction only. No bare assert.
The script recomputes every witness, writes JSON, and prints a summary.

Anomaly A. Period-1 sign glide of Somos-4,
    tau_n * tau_{n-4} = tau_{n-1} * tau_{n-3} + (beta + gamma*(-1)^n) * tau_{n-2}^2,
    tau_0 = tau_1 = tau_2 = tau_3 = 1.
    Integrality locus, Hankel SNF, and the size-5 purity wall on the ray
    where the even-step coefficient vanishes.

Anomaly B. Period-T glide versus repeat monodromy in SL_2(Z),
    L(x) = [[x, -1], [1, 0]].
    Period 2 has a closed form (proved here by polynomial identity): the
    difference is a scalar times a det ±1 matrix, so modulo every prime it is
    either zero or invertible. Odd periods have explicit rank-1 and split
    witnesses. The scalar couples to the Somos window (tau_4, tau_5).
"""

from fractions import Fraction
import itertools
import json
import math
import os

OUT_NAME = "anomalies_out.json"


def gcd(a, b):
    return math.gcd(int(a), int(b))


def chi_square(n, period):
    """Square-wave glide. period 1 is (-1)^n."""
    block = int(n) // int(period)
    if block % 2 == 0:
        return 1
    return -1


def vp(n, p):
    n = abs(int(n))
    if n == 0:
        return None
    v = 0
    pp = int(p)
    while n % pp == 0:
        n //= pp
        v += 1
    return v


def factor_int(n):
    n = abs(int(n))
    factors = []
    if n <= 1:
        return factors
    p = 2
    while p * p <= n:
        if n % p == 0:
            e = 0
            while n % p == 0:
                n //= p
                e += 1
            factors.append([p, e])
        if p == 2:
            p = 3
        else:
            p += 2
    if n > 1:
        factors.append([int(n), 1])
    return factors


def odd_part(n):
    n = abs(int(n))
    while n > 0 and n % 2 == 0:
        n //= 2
    return n


def snf(rows):
    """Positive invariant factors d1 | d2 | ... of an integer matrix."""
    A = [[int(x) for x in row] for row in rows]
    m = len(A)
    n = len(A[0]) if m else 0
    if m == 0 or n == 0:
        return []
    r = 0
    steps = 0
    while r < min(m, n):
        steps += 1
        if steps > 250000:
            raise SystemExit("snf step budget exceeded")
        best = None
        pr = None
        pc = None
        for i in range(r, m):
            for j in range(r, n):
                v = A[i][j]
                if v != 0 and (best is None or abs(v) < best):
                    best = abs(v)
                    pr = i
                    pc = j
        if pr is None:
            break
        if pr != r:
            A[r], A[pr] = A[pr], A[r]
        if pc != r:
            for i in range(m):
                A[i][r], A[i][pc] = A[i][pc], A[i][r]
        if A[r][r] < 0:
            for j in range(n):
                A[r][j] = -A[r][j]
        piv = A[r][r]
        restart = False
        for j in range(r + 1, n):
            q = A[r][j] // piv
            rem = A[r][j] - q * piv
            if q:
                for i in range(m):
                    A[i][j] -= q * A[i][r]
            if rem != 0:
                for i in range(m):
                    A[i][r], A[i][j] = A[i][j], A[i][r]
                restart = True
                break
        if restart:
            continue
        for i in range(r + 1, m):
            q = A[i][r] // piv
            rem = A[i][r] - q * piv
            if q:
                for j in range(n):
                    A[i][j] -= q * A[r][j]
            if rem != 0:
                A[r], A[i] = A[i], A[r]
                restart = True
                break
        if restart:
            continue
        bad = None
        for i in range(r + 1, m):
            for j in range(r + 1, n):
                if A[i][j] % piv != 0:
                    bad = i
                    break
            if bad is not None:
                break
        if bad is not None:
            for j in range(n):
                A[r][j] += A[bad][j]
            continue
        r += 1
    diags = [abs(int(A[i][i])) for i in range(r) if A[i][i] != 0]
    changed = True
    guard = 0
    while changed and guard < 80:
        guard += 1
        changed = False
        for i in range(len(diags) - 1):
            a, b = diags[i], diags[i + 1]
            g = gcd(a, b)
            if g != a:
                diags[i] = g
                diags[i + 1] = (a // g) * b
                changed = True
    return diags


def det_leibniz(A):
    n = len(A)
    total = 0
    for perm in itertools.permutations(range(n)):
        inv = 0
        for i in range(n):
            for j in range(i + 1, n):
                if perm[i] > perm[j]:
                    inv += 1
        term = -1 if (inv % 2) else 1
        for i in range(n):
            term *= int(A[i][perm[i]])
        total += term
    return int(total)


def check_snf_consistency(A, factors, failures, label):
    entries = [int(A[i][j]) for i in range(len(A)) for j in range(len(A[0]))]
    g = 0
    for x in entries:
        g = gcd(g, x)
    if not factors:
        if g != 0:
            failures.append("%s: empty snf but entry gcd %s" % (label, g))
        return
    if factors[0] != g:
        failures.append("%s: d1 %s != entry gcd %s" % (label, factors[0], g))
    for i in range(len(factors) - 1):
        if factors[i + 1] % factors[i] != 0:
            failures.append("%s: divisibility break %s" % (label, factors))
            return
    if len(A) == len(A[0]) and len(factors) == len(A) and len(A) <= 4:
        d = det_leibniz(A)
        prod = 1
        for f in factors:
            prod *= int(f)
        if prod != abs(d):
            failures.append("%s: det %s != product %s factors %s" % (label, d, prod, factors))


def gcd_of_k_minors(A, k):
    """gcd of all k x k minors. k <= 3 is used; k=4 uses det."""
    n = len(A)
    if k == n:
        return abs(det_leibniz(A))
    g = 0
    for rows in itertools.combinations(range(n), k):
        for cols in itertools.combinations(range(n), k):
            minor = [[int(A[i][j]) for j in cols] for i in rows]
            g = gcd(g, det_leibniz(minor))
    return abs(int(g))


def hankel(seq, offset, size):
    last = offset + 2 * size - 2
    if last >= len(seq):
        return None
    return [[int(seq[offset + i + j]) for j in range(size)] for i in range(size)]


def evolve_somos4(initials, alpha, beta, gamma, period, n_terms):
    """Return (prefix_ints, fail_n or None, fail_fraction or None, fail_kind or None).

    fail_kind is 'zero_den' or 'fraction'. Prefix stops before the bad term.
    """
    tau = [Fraction(int(x)) for x in initials]
    k = 4
    for n in range(k, int(n_terms)):
        den = tau[n - k]
        if den == 0:
            return [int(x) for x in tau], int(n), None, "zero_den"
        coeff = Fraction(int(beta) + int(gamma) * chi_square(n, period))
        num = Fraction(int(alpha)) * tau[n - 1] * tau[n - 3] + coeff * (tau[n - 2] ** 2)
        val = num / den
        if val.denominator != 1:
            return [int(x) for x in tau], int(n), val, "fraction"
        tau.append(val)
    return [int(x) for x in tau], None, None, None


def evolve_somos_k(k, initials, alpha, beta, gamma, period, n_terms):
    tau = [Fraction(int(x)) for x in initials]
    if len(tau) != k:
        raise SystemExit("initial length must equal k")
    for n in range(k, int(n_terms)):
        den = tau[n - k]
        if den == 0:
            return [int(x) for x in tau], int(n), None, "zero_den"
        if k == 4:
            term_a = tau[n - 1] * tau[n - 3]
            term_b = tau[n - 2] ** 2
            term_c = Fraction(0)
        elif k == 5:
            term_a = tau[n - 1] * tau[n - 4]
            term_b = tau[n - 2] * tau[n - 3]
            term_c = Fraction(0)
        elif k == 6:
            term_a = tau[n - 1] * tau[n - 5]
            term_b = tau[n - 2] * tau[n - 4]
            term_c = tau[n - 3] ** 2
        elif k == 7:
            term_a = tau[n - 1] * tau[n - 6]
            term_b = tau[n - 2] * tau[n - 5]
            term_c = tau[n - 3] * tau[n - 4]
        else:
            raise SystemExit("unsupported k")
        coeff_b = Fraction(int(beta) + int(gamma) * chi_square(n, period))
        num = Fraction(int(alpha)) * term_a + coeff_b * term_b + Fraction(int(alpha)) * Fraction(0) * term_c
        # Somos-6/7 third monomial uses coefficient 1 in this survey, not alpha.
        if k == 6 or k == 7:
            num = Fraction(int(alpha)) * term_a + coeff_b * term_b + term_c
        val = num / den
        if val.denominator != 1:
            return [int(x) for x in tau], int(n), val, "fraction"
        tau.append(val)
    return [int(x) for x in tau], None, None, None


def on_locus(beta, gamma):
    cp = int(beta) + int(gamma)
    cm = int(beta) - int(gamma)
    if cp * cm == 0:
        return True
    if abs(cp) == abs(cm):
        return True
    return False


def locus_kind(beta, gamma):
    cp = int(beta) + int(gamma)
    cm = int(beta) - int(gamma)
    if cp == 0 and cm == 0:
        return "degenerate"
    if cp == 0:
        return "even_coeff_killed"
    if cm == 0:
        return "odd_coeff_killed"
    if cp == cm:
        return "autonomous"
    if cp == -cm:
        return "pure_alternating"
    return "off_locus"


def mat_mul_int(A, B):
    return [
        [
            int(A[0][0]) * int(B[0][0]) + int(A[0][1]) * int(B[1][0]),
            int(A[0][0]) * int(B[0][1]) + int(A[0][1]) * int(B[1][1]),
        ],
        [
            int(A[1][0]) * int(B[0][0]) + int(A[1][1]) * int(B[1][0]),
            int(A[1][0]) * int(B[0][1]) + int(A[1][1]) * int(B[1][1]),
        ],
    ]


def monodromy_int(potential):
    M = [[1, 0], [0, 1]]
    for a in potential:
        L = [[int(a), -1], [1, 0]]
        M = mat_mul_int(L, M)
    return M


def glide_potential(base, eps):
    T = len(base)
    out = [int(x) for x in base]
    for i in range(T):
        out.append(int(eps) * int(base[T - 1 - i]))
    return out


def repeat_potential(base):
    return [int(x) for x in base] + [int(x) for x in base]


def difference(A, B):
    return [[int(A[i][j]) - int(B[i][j]) for j in range(2)] for i in range(2)]


def rank_mod_p(A, p):
    """Rank over the field Z/pZ. p must be prime."""
    mod = int(p)
    M = [[int(x) % mod for x in row] for row in A]
    m = len(M)
    n = len(M[0])
    r = 0
    for col in range(n):
        piv = None
        for i in range(r, m):
            if M[i][col] % mod != 0:
                piv = i
                break
        if piv is None:
            continue
        if piv != r:
            M[r], M[piv] = M[piv], M[r]
        inv = pow(int(M[r][col]), -1, mod)
        for j in range(col, n):
            M[r][j] = (M[r][j] * inv) % mod
        for i in range(m):
            if i == r:
                continue
            factor = M[i][col]
            if factor % mod != 0:
                for j in range(col, n):
                    M[i][j] = (M[i][j] - factor * M[r][j]) % mod
        r += 1
    return int(r)


# --- polynomial arithmetic in Z[a, b], keys (pow_a, pow_b) ---

def p_monomial(coeff, pow_a, pow_b):
    if int(coeff) == 0:
        return {}
    return {(int(pow_a), int(pow_b)): int(coeff)}


def p_add(p, q):
    r = dict(p)
    for key, val in q.items():
        r[key] = r.get(key, 0) + int(val)
        if r[key] == 0:
            del r[key]
    return r


def p_scale(p, s):
    s = int(s)
    if s == 0:
        return {}
    return {key: int(val) * s for key, val in p.items()}


def p_sub(p, q):
    return p_add(p, p_scale(q, -1))


def p_mul(p, q):
    r = {}
    for (i, j), c in p.items():
        for (k, l), d in q.items():
            key = (i + k, j + l)
            r[key] = r.get(key, 0) + int(c) * int(d)
            if r[key] == 0:
                del r[key]
    return r


def p_eq(p, q):
    return p_add(p, p_scale(q, -1)) == {}


P0 = {}
P1 = p_monomial(1, 0, 0)
PA = p_monomial(1, 1, 0)
PB = p_monomial(1, 0, 1)


def p_mat_mul(A, B):
    out = [[P0, P0], [P0, P0]]
    for i in range(2):
        for j in range(2):
            out[i][j] = p_add(p_mul(A[i][0], B[0][j]), p_mul(A[i][1], B[1][j]))
    return out


def p_L(entry):
    return [[entry, p_monomial(-1, 0, 0)], [P1, P0]]


def p_monodromy(entries):
    M = [[P1, P0], [P0, P1]]
    for entry in entries:
        M = p_mat_mul(p_L(entry), M)
    return M


def p_mat_sub(A, B):
    return [[p_sub(A[i][j], B[i][j]) for j in range(2)] for i in range(2)]


def prove_period1_rank1(failures):
    """Two linear matrices, so entries have degree at most 2.

    Agreement on [-6, 6] with [[-2 a^2, 2 a], [0, 0]] is the identity for all a.
    """
    mismatches = 0
    for a in range(-6, 7):
        D = difference(
            monodromy_int(glide_potential([a], -1)),
            monodromy_int(repeat_potential([a])),
        )
        pred = [[-2 * a * a, 2 * a], [0, 0]]
        if D != pred:
            mismatches += 1
        Dp = difference(
            monodromy_int(glide_potential([a], 1)),
            monodromy_int(repeat_potential([a])),
        )
        if Dp != [[0, 0], [0, 0]]:
            mismatches += 1
        fs = snf(D)
        if a == 0:
            if fs != []:
                mismatches += 1
        elif fs != [abs(2 * a)]:
            mismatches += 1
    if mismatches:
        failures.append("period-1 identity mismatches: %s" % mismatches)
    return {
        "eps_minus": "[[-2*a*a, 2*a],[0,0]]",
        "eps_plus": "zero matrix (glide equals repeat)",
        "snf_eps_minus": "|2a| (single factor, rank 1) for a != 0",
        "checked_a": "[-6,6]",
        "mismatches": mismatches,
        "minimal_rank1": {"a": 1, "eps": -1, "D": [[-2, 2], [0, 0]], "snf": [2]},
    }


def prove_period2_closed_form(failures):
    """Polynomial identity over Z[a, b]. Degree is at most 4, identity is exact."""
    # eps = -1: glide (a, b, -b, -a), monodromy L(-a) L(-b) L(b) L(a)
    glide_m = p_monodromy([PA, PB, p_scale(PB, -1), p_scale(PA, -1)])
    repeat = p_monodromy([PA, PB, PA, PB])
    diff_m = p_mat_sub(glide_m, repeat)
    scalar = p_add(PA, PB)  # a + b
    U = [
        [PA, p_monomial(-1, 0, 0)],
        [p_sub(P1, p_mul(PA, PB)), PB],
    ]
    pred_m = [[p_mul(scalar, U[i][j]) for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            if not p_eq(diff_m[i][j], pred_m[i][j]):
                failures.append("period-2 eps=-1 polynomial mismatch at entry %s,%s" % (i, j))
    det_u = p_sub(p_mul(U[0][0], U[1][1]), p_mul(U[0][1], U[1][0]))
    if not p_eq(det_u, P1):
        failures.append("period-2 eps=-1 companion det is not 1")

    # eps = +1: glide (a, b, b, a)
    glide_p = p_monodromy([PA, PB, PB, PA])
    diff_p = p_mat_sub(glide_p, repeat)
    scalar_p = p_sub(PA, PB)  # a - b
    Up = [
        [p_scale(PA, -1), P1],
        [p_sub(P1, p_mul(PA, PB)), PB],
    ]
    pred_p = [[p_mul(scalar_p, Up[i][j]) for j in range(2)] for i in range(2)]
    for i in range(2):
        for j in range(2):
            if not p_eq(diff_p[i][j], pred_p[i][j]):
                failures.append("period-2 eps=+1 polynomial mismatch at entry %s,%s" % (i, j))
    det_up = p_sub(p_mul(Up[0][0], Up[1][1]), p_mul(Up[0][1], Up[1][0]))
    if not p_eq(det_up, p_monomial(-1, 0, 0)):
        failures.append("period-2 eps=+1 companion det is not -1")

    # Independent numeric audit on a box larger than the degree.
    numeric_fail = 0
    for a, b in itertools.product(range(-6, 7), repeat=2):
        Mg = monodromy_int([a, b, -b, -a])
        Mr = monodromy_int([a, b, a, b])
        D = difference(Mg, Mr)
        s = a + b
        pred = [[s * Uij for Uij in row] for row in [[a, -1], [1 - a * b, b]]]
        if D != pred:
            numeric_fail += 1
        Mp = monodromy_int([a, b, b, a])
        Dp = difference(Mp, Mr)
        sp = a - b
        predp = [[sp * Uij for Uij in row] for row in [[-a, 1], [1 - a * b, b]]]
        if Dp != predp:
            numeric_fail += 1
        fs = snf(D)
        if s == 0:
            if fs != []:
                numeric_fail += 1
        elif fs != [abs(s), abs(s)]:
            numeric_fail += 1
        fsp = snf(Dp)
        if sp == 0:
            if fsp != []:
                numeric_fail += 1
        elif fsp != [abs(sp), abs(sp)]:
            numeric_fail += 1
    if numeric_fail:
        failures.append("period-2 numeric audit failures: %s" % numeric_fail)
    return {
        "eps_minus": {
            "scalar": "a+b",
            "companion": [[ "a", -1], ["1-ab", "b"]],
            "companion_det": 1,
        },
        "eps_plus": {
            "scalar": "a-b",
            "companion": [["-a", 1], ["1-ab", "b"]],
            "companion_det": -1,
        },
        "numeric_box": "[-6,6]^2",
        "numeric_failures": numeric_fail,
    }


def period_parity_census():
    """Count rank-1 and unequal SNF for glide-minus-repeat."""
    jobs = [
        (1, range(-4, 5), "full"),
        (2, range(-4, 5), "full"),
        (3, range(-2, 3), "full"),
        (4, range(-3, 4), "full"),
        (6, range(-1, 2), "full"),
    ]
    reports = []
    for T, box, mode in jobs:
        rank1 = 0
        equal = 0
        zero = 0
        unequal = 0
        witness_rank1 = None
        witness_unequal = None
        values = list(box)
        for base in itertools.product(values, repeat=T):
            for eps in (-1, 1):
                D = difference(
                    monodromy_int(glide_potential(base, eps)),
                    monodromy_int(repeat_potential(base)),
                )
                fs = snf(D)
                if fs == []:
                    zero += 1
                elif len(fs) == 1:
                    rank1 += 1
                    if witness_rank1 is None:
                        witness_rank1 = {
                            "base": list(base),
                            "eps": eps,
                            "snf": fs,
                            "D": D,
                        }
                elif len(fs) == 2 and fs[0] == fs[1]:
                    equal += 1
                else:
                    unequal += 1
                    if witness_unequal is None or (fs[0] != fs[1] and witness_unequal.get("prefer") is not True):
                        witness_unequal = {
                            "base": list(base),
                            "eps": eps,
                            "snf": fs,
                            "D": D,
                            "prefer": fs[0] != fs[1],
                        }
        reports.append({
            "T": T,
            "box": [values[0], values[-1]],
            "mode": mode,
            "rank1": rank1,
            "equal_factors": equal,
            "zero": zero,
            "unequal_factors": unequal,
            "witness_rank1": witness_rank1,
            "witness_unequal": witness_unequal,
        })
    # Stress period 4 along axes with one large coordinate.
    stress_bad = []
    for big in (-12, -7, 5, 9, 11):
        for pos in range(4):
            for eps in (-1, 1):
                base = [0, 1, -1, 2]
                base[pos] = big
                D = difference(
                    monodromy_int(glide_potential(base, eps)),
                    monodromy_int(repeat_potential(base)),
                )
                fs = snf(D)
                bad = False
                if len(fs) == 1:
                    bad = True
                elif len(fs) == 2 and fs[0] != fs[1]:
                    bad = True
                if bad:
                    stress_bad.append({"base": base, "eps": eps, "snf": fs, "D": D})
    return reports, stress_bad


def frac_payload(fr):
    if fr is None:
        return None
    return {"numerator": int(fr.numerator), "denominator": int(fr.denominator)}


def scan_somos_rectangle(failures):
    lo = -8
    hi = 8
    horizon = 32
    on_ok = []
    on_fail = []
    off_integral = []
    off_fail_hist = {}
    snf_mismatches = []
    purity_rows = []
    mirror_cofactors = []
    singular_windows = []
    checked_on = 0

    for beta in range(lo, hi + 1):
        for gamma in range(lo, hi + 1):
            seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, beta, gamma, 1, horizon)
            locus = on_locus(beta, gamma)
            if locus and fail_n is None:
                on_ok.append((beta, gamma))
            elif locus and fail_n is not None:
                on_fail.append({
                    "beta": beta,
                    "gamma": gamma,
                    "kind_coeff": locus_kind(beta, gamma),
                    "fail_n": fail_n,
                    "fail_kind": kind,
                    "fraction": frac_payload(frac),
                    "prefix": seq[:8],
                })
            elif (not locus) and fail_n is None:
                off_integral.append({"beta": beta, "gamma": gamma, "head": seq[:8]})
            else:
                off_fail_hist[fail_n] = off_fail_hist.get(fail_n, 0) + 1

    # SNF law on every on-locus point that stays integral through the horizon,
    # plus the two singular exceptions on the window that still exists.
    singular_candidates = [(beta, gamma) for beta in range(lo, hi + 1) for gamma in range(lo, hi + 1) if on_locus(beta, gamma)]
    for beta, gamma in singular_candidates:
        seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, beta, gamma, 1, 12)
        H4 = hankel(seq, 0, 4)
        if H4 is None:
            snf_mismatches.append({"beta": beta, "gamma": gamma, "reason": "no 4x4 window", "len": len(seq)})
            continue
        fs4 = snf(H4)
        check_snf_consistency(H4, fs4, failures, "H4(%s,%s)" % (beta, gamma))
        H5 = hankel(seq, 0, 5)
        fs5 = snf(H5) if H5 is not None else None
        if H5 is not None and len(H5) <= 4:
            check_snf_consistency(H5, fs5, failures, "H5(%s,%s)" % (beta, gamma))
        cp = beta + gamma
        cm = beta - gamma
        kind_name = locus_kind(beta, gamma)
        if kind_name == "degenerate":
            expect4 = [1]
            expect5 = [1]
            s = 0
        elif kind_name == "even_coeff_killed":
            s = abs(cm)
            expect4 = [1, s, s]
            expect5 = [1, s, s, s, s]
        else:
            s = abs(cp)
            expect4 = [1, s, s, s]
            expect5 = None
        if fs4 != expect4:
            snf_mismatches.append({
                "beta": beta,
                "gamma": gamma,
                "kind": kind_name,
                "snf4": fs4,
                "expect4": expect4,
                "fail_n": fail_n,
            })
        row = {
            "beta": beta,
            "gamma": gamma,
            "kind": kind_name,
            "c_plus": cp,
            "c_minus": cm,
            "s": s,
            "snf4": fs4,
            "snf5": fs5,
            "fail_n": fail_n,
            "gcd_2x2": gcd_of_k_minors(H4, 2),
        }
        if kind_name == "even_coeff_killed" and fs5 is not None and fs5 != expect5:
            snf_mismatches.append({
                "beta": beta,
                "gamma": gamma,
                "kind": kind_name,
                "snf5": fs5,
                "expect5": expect5,
            })
        if kind_name == "even_coeff_killed" and fs5 == expect5:
            purity_rows.append({"beta": beta, "gamma": gamma, "s": s, "snf5": fs5})
        if kind_name != "even_coeff_killed" and kind_name != "degenerate" and fs5 is not None and s != 0:
            # last factor should be a multiple of s, and for the mirror the quotient carries a new prime
            last = fs5[-1]
            if last % s != 0:
                snf_mismatches.append({
                    "beta": beta,
                    "gamma": gamma,
                    "reason": "s does not divide last snf5 factor",
                    "s": s,
                    "snf5": fs5,
                })
            else:
                extra = last // s
                if extra != 1:
                    mirror_cofactors.append({
                        "beta": beta,
                        "gamma": gamma,
                        "kind": kind_name,
                        "s": s,
                        "snf5": fs5,
                        "extra": extra,
                        "extra_factors": factor_int(extra),
                        "odd_extra": odd_part(extra),
                    })
        if fail_n is not None:
            singular_windows.append({
                "beta": beta,
                "gamma": gamma,
                "kind": kind_name,
                "fail_n": fail_n,
                "fail_kind": kind,
                "prefix": seq,
                "snf4": fs4,
                "snf5": fs5,
            })
        if fail_n is None:
            checked_on += 1
        # minor ideal: gcd of 2x2 minors equals s, except degenerate s=0 where every 2x2 minor vanishes
        g2 = row["gcd_2x2"]
        if kind_name == "degenerate":
            if g2 != 0:
                snf_mismatches.append({"beta": beta, "gamma": gamma, "reason": "degenerate 2x2 gcd", "g": g2})
        elif g2 != s:
            snf_mismatches.append({
                "beta": beta,
                "gamma": gamma,
                "reason": "2x2 minor gcd",
                "got": g2,
                "expect": s,
            })

    # Spot checks beyond the rectangle.
    spot = []
    spot_params = []
    for beta in (9, 10, 12, 15, -9, -12):
        for gamma in (0, beta, -beta):
            spot_params.append((beta, gamma))
    for gamma in (9, 10, 12, 15, -9, -12):
        spot_params.append((0, gamma))
    for beta, gamma in ((9, 3), (9, 6), (12, 4), (15, 1), (8, 3), (-7, 2)):
        spot_params.append((beta, gamma))
    for beta, gamma in spot_params:
        seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, beta, gamma, 1, 24)
        H4 = hankel(seq, 0, 4)
        fs4 = snf(H4) if H4 is not None else None
        spot.append({
            "beta": beta,
            "gamma": gamma,
            "on_locus": on_locus(beta, gamma),
            "kind": locus_kind(beta, gamma),
            "fail_n": fail_n,
            "fail_kind": kind,
            "fraction": frac_payload(frac),
            "snf4": fs4,
        })

    return {
        "rectangle": [lo, hi],
        "horizon": horizon,
        "on_ok_count": len(on_ok),
        "on_fail": on_fail,
        "off_integral": off_integral,
        "off_fail_hist": {str(k): off_fail_hist[k] for k in sorted(off_fail_hist)},
        "off_fail_n_min": min(off_fail_hist) if off_fail_hist else None,
        "off_fail_n_max": max(off_fail_hist) if off_fail_hist else None,
        "snf_mismatch_count": len(snf_mismatches),
        "snf_mismatches": snf_mismatches[:30],
        "purity_count": len(purity_rows),
        "purity_sample": [row for row in purity_rows if abs(row["beta"]) <= 3],
        "mirror_cofactor_sample": [
            row for row in mirror_cofactors
            if row["beta"] in (1, -1, 2, 0) and row["gamma"] in (0, 1, -1, 2, -2, 3)
        ],
        "singular_windows": singular_windows,
        "checked_on_integral": checked_on,
        "spot_checks": spot,
    }


def minimal_off_locus_witnesses():
    """Smallest off-locus failures, one fraction and one zero-denominator if both exist."""
    found = []
    # Search by increasing max-norm so the first hits are minimal.
    for radius in range(0, 6):
        for beta in range(-radius, radius + 1):
            for gamma in range(-radius, radius + 1):
                if max(abs(beta), abs(gamma)) != radius:
                    continue
                if on_locus(beta, gamma):
                    continue
                seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, beta, gamma, 1, 20)
                found.append({
                    "beta": beta,
                    "gamma": gamma,
                    "c_plus": beta + gamma,
                    "c_minus": beta - gamma,
                    "fail_n": fail_n,
                    "fail_kind": kind,
                    "fraction": frac_payload(frac),
                    "prefix": seq,
                })
        if len(found) >= 12:
            break
    fraction_hit = None
    zero_hit = None
    for row in found:
        if row["fail_kind"] == "fraction" and fraction_hit is None:
            fraction_hit = row
        if row["fail_kind"] == "zero_den" and zero_hit is None:
            zero_hit = row
    return {"search_hits": found, "first_fraction": fraction_hit, "first_zero_den": zero_hit}


def boundary_surveys():
    """Where the Somos-4 wall stops: other k, other T, other initials."""
    other_k = []
    for k in (5, 6, 7):
        init = tuple([1] * k)
        for gamma in range(-3, 4):
            seq, fail_n, frac, kind = evolve_somos_k(k, init, 1, 1, gamma, 1, 16)
            other_k.append({
                "k": k,
                "gamma": gamma,
                "beta": 1,
                "on_somos4_locus_analogue": on_locus(1, gamma),
                "fail_n": fail_n,
                "fail_kind": kind,
                "fraction": frac_payload(frac),
                "head": seq[:8],
            })
    other_T = []
    for period in (2, 4):
        for beta, gamma in ((1, 0), (1, 1), (1, -1), (0, 2), (2, 2), (2, -2), (1, 2)):
            seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, beta, gamma, period, 18)
            other_T.append({
                "period": period,
                "beta": beta,
                "gamma": gamma,
                "on_locus": on_locus(beta, gamma),
                "fail_n": fail_n,
                "fail_kind": kind,
                "fraction": frac_payload(frac),
            })
    other_init = []
    inits = [
        (1, 1, 1, 1),
        (-1, -1, -1, -1),
        (1, -1, 1, -1),
        (-1, 1, -1, 1),
        (1, 1, 1, 2),
        (1, 2, 1, 2),
        (2, 2, 2, 2),
        (1, 1, 1, -1),
    ]
    for init in inits:
        for beta, gamma in ((1, 0), (1, 1), (1, -1), (0, 3), (2, 0), (3, -3)):
            seq, fail_n, frac, kind = evolve_somos4(init, 1, beta, gamma, 1, 14)
            H4 = hankel(seq, 0, 4)
            fs4 = snf(H4) if H4 is not None else None
            other_init.append({
                "init": list(init),
                "beta": beta,
                "gamma": gamma,
                "fail_n": fail_n,
                "fail_kind": kind,
                "snf4": fs4,
            })
    return {"somos_k": other_k, "period": other_T, "initials": other_init}


def coupling_and_ranks(failures):
    """Couple (tau_4, tau_5) of the pure alternating family to the eps=+1 glide."""
    primes = [2, 3, 5, 7, 11, 13, 17, 19, 23]
    rows = []
    for gamma in (1, 2, 3, 4, 5, 6, -2, -3, -4, 15):
        seq, fail_n, frac, kind = evolve_somos4((1, 1, 1, 1), 1, 0, gamma, 1, 16)
        if len(seq) < 8:
            failures.append("coupling sequence too short for gamma %s" % gamma)
            continue
        # Closed form predictions for the pure alternating ray: tau_4 = 1+gamma, tau_5 = 1.
        if seq[4] != 1 + gamma or seq[5] != 1:
            failures.append(
                "tau_4/tau_5 prediction failed at gamma %s: got %s %s" % (gamma, seq[4], seq[5])
            )
        a = seq[4]
        b = seq[5]
        D = difference(
            monodromy_int([a, b, b, a]),
            monodromy_int([a, b, a, b]),
        )
        formula = [[(a - b) * u for u in row] for row in [[-a, 1], [1 - a * b, b]]]
        if D != formula:
            failures.append("coupling formula mismatch gamma %s" % gamma)
        H = hankel(seq, 0, 4)
        fs = snf(H)
        s = abs(gamma)
        if fs != [1, s, s, s]:
            failures.append("coupling Hankel snf gamma %s got %s" % (gamma, fs))
        valuations = {}
        for p in primes:
            valuations[str(p)] = [vp(x, p) for x in seq[:12]]
        ranks = {}
        for p in primes:
            ranks[str(p)] = {
                "hankel_rank": rank_mod_p(H, p),
                "glide_rank": rank_mod_p(D, p),
                "p_divides_gamma": (gamma % p == 0),
            }
        # Unramified check when p divides gamma to order 1: the unit entry of the
        # companion forces v_p(D_01) = v_p(gamma), so D is 0 mod p and not 0 mod p^2.
        entry_v = {}
        for p in primes:
            if gamma % p == 0:
                entry_v[str(p)] = vp(D[0][1], p)
        rows.append({
            "gamma": gamma,
            "beta": 0,
            "seq_head": seq[:10],
            "tau4": a,
            "tau5": b,
            "glide_scalar": a - b,
            "D": D,
            "snf_hankel4": fs,
            "snf_glide": snf(D),
            "ranks": ranks,
            "v_p_glide_entry_01": entry_v,
            "valuations_head": valuations,
        })
    return rows


def minimal_split_witness():
    """Odd-period ramified split, kept as an explicit matrix."""
    base = (-2, -2, -2)
    eps = -1
    D = difference(
        monodromy_int(glide_potential(base, eps)),
        monodromy_int(repeat_potential(base)),
    )
    return {
        "T": 3,
        "base": list(base),
        "eps": eps,
        "glide_potential": glide_potential(base, eps),
        "repeat_potential": repeat_potential(base),
        "D": D,
        "snf": snf(D),
        "entry_gcd": gcd(gcd(gcd(D[0][0], D[0][1]), D[1][0]), D[1][1]),
        "det": int(D[0][0] * D[1][1] - D[0][1] * D[1][0]),
    }


def rank1_witness_T1():
    base = (-4,)
    eps = -1
    D = difference(
        monodromy_int(glide_potential(base, eps)),
        monodromy_int(repeat_potential(base)),
    )
    return {"T": 1, "base": [-4], "eps": -1, "D": D, "snf": snf(D)}


def self_check_snf(failures):
    samples = [
        ([[2, 0], [0, 4]], [2, 4]),
        ([[4, 2], [2, 4]], [2, 6]),
        ([[6, 0, 0], [0, 10, 0], [0, 0, 15]], [1, 30, 30]),
        ([[3, 5], [1, 2]], [1, 1]),
        ([[0, 0], [0, 0]], []),
        ([[1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1], [1, 1, 1, 1]], [1]),
    ]
    for M, expect in samples:
        got = snf(M)
        if got != expect:
            failures.append("snf self-check %s got %s expect %s" % (M, got, expect))
        check_snf_consistency(M, got, failures, "self")


def main():
    failures = []
    self_check_snf(failures)
    closed1 = prove_period1_rank1(failures)
    closed = prove_period2_closed_form(failures)
    parity, stress_bad = period_parity_census()
    if stress_bad:
        failures.append("period-4 axis stress found non-scalar SNF: %s" % stress_bad[:3])
    somos = scan_somos_rectangle(failures)
    if somos["off_integral"]:
        failures.append("off-locus integral points inside the rectangle: %s" % somos["off_integral"][:5])
    if somos["snf_mismatch_count"]:
        failures.append("snf mismatches: %s" % somos["snf_mismatch_count"])
    witnesses = minimal_off_locus_witnesses()
    boundaries = boundary_surveys()
    coupled = coupling_and_ranks(failures)
    split = minimal_split_witness()
    rank1 = rank1_witness_T1()

    # Expected singular on-locus failures inside the rectangle: exactly (-1,0) and (0,-1).
    sig = sorted((row["beta"], row["gamma"]) for row in somos["on_fail"])
    if sig != [(-1, 0), (0, -1)]:
        failures.append("unexpected on-locus failures: %s" % sig)

    payload = {
        "schema": "kdv-shtuka-wave7-anomalies-v1",
        "checks_failed": failures,
        "checks_failed_count": len(failures),
        "anomaly_A": {
            "name": "somos4_sign_glide_hankel_snf",
            "recurrence": "tau_n*tau_{n-4} = tau_{n-1}*tau_{n-3} + (beta + gamma*(-1)^n)*tau_{n-2}^2",
            "initial": [1, 1, 1, 1],
            "alpha": 1,
            "period": 1,
            "c_plus": "beta+gamma (even n)",
            "c_minus": "beta-gamma (odd n)",
            "locus": "c_plus*c_minus==0 or abs(c_plus)==abs(c_minus)",
            "scan": somos,
            "minimal_off_locus": witnesses,
        },
        "anomaly_B": {
            "name": "glide_monodromy_equal_invariant_factors",
            "transfer": "L(x)=[[x,-1],[1,0]]",
            "closed_form_T1": closed1,
            "closed_form_T2": closed,
            "period_census": parity,
            "period4_axis_stress_counterexamples": stress_bad,
            "odd_period_rank1": rank1,
            "odd_period_split": split,
            "coupling_beta0": coupled,
        },
        "boundaries": boundaries,
    }

    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, OUT_NAME)
    with open(out_path, "w", encoding="utf-8") as handle:
        json.dump(payload, handle, indent=2, sort_keys=True)
        handle.write("\n")

    print("kdv-shtuka anomaly miner")
    print("checks_failed", len(failures))
    for item in failures:
        print(" FAIL", item)
    print("period2_closed_form numeric_failures", closed["numeric_failures"])
    print("somos rectangle", somos["rectangle"], "horizon", somos["horizon"])
    print(" on_ok", somos["on_ok_count"], "on_fail", len(somos["on_fail"]), "off_integral", len(somos["off_integral"]))
    print(" off_fail_n", somos["off_fail_n_min"], "..", somos["off_fail_n_max"], "hist", somos["off_fail_hist"])
    print(" snf_mismatches", somos["snf_mismatch_count"], "purity_rows", somos["purity_count"])
    print(" singular", somos["singular_windows"])
    print("period census:")
    for row in parity:
        print(
            " T", row["T"], "box", row["box"],
            "rank1", row["rank1"], "equal", row["equal_factors"],
            "zero", row["zero"], "unequal", row["unequal_factors"],
        )
    print("odd split", split["snf"], "D", split["D"])
    print("json", out_path)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()

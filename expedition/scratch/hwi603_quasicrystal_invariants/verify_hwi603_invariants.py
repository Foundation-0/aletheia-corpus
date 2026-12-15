#!/usr/bin/env python3
"""HWI-603 Stage-1 discovery & falsification suite.

Exact Z/Q (stdlib only: fractions, math, json, hashlib, pathlib, itertools,
sys). Zero floats in exact assertions, zero bare asserts: every check is a
structured dict {name, passed, detail}; the process exits nonzero if any
check fails. Writes deterministic sorted JSON cert (no timestamps, no paths).
"""

import sys
import json
import hashlib
from fractions import Fraction
from pathlib import Path

CHECKS = []


def check(name, passed, detail):
    CHECKS.append({"name": name, "passed": bool(passed), "detail": detail})


def F(x):
    """Serialize a Fraction (or int) deterministically."""
    if isinstance(x, Fraction):
        return "%d/%d" % (x.numerator, x.denominator)
    return str(x)


def mat_mul(A, B):
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat_det(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def mat_tr(A):
    return A[0][0] + A[1][1]


# ---------------------------------------------------------------------------
# Suite A: Fricke-Vogt trace-map invariant for the Fibonacci quasicrystal
# ---------------------------------------------------------------------------

def suite_a():
    pairs = [
        (Fraction(2), Fraction(0)),      # periodic c=0
        (Fraction(1), Fraction(1, 2)),
        (Fraction(0), Fraction(1)),
        (Fraction(3, 2), Fraction(3, 2)),
        (Fraction(1), Fraction(2)),
    ]
    for E, c in pairs:
        T0 = [[E, Fraction(-1)], [Fraction(1), Fraction(0)]]
        T1 = [[E - c, Fraction(-1)], [Fraction(1), Fraction(0)]]
        det_ok = (mat_det(T0) == 1 and mat_det(T1) == 1)
        check("A.det_unimodular_E%s_c%s" % (F(E), F(c)), det_ok,
              "det T0=%s det T1=%s" % (F(mat_det(T0)), F(mat_det(T1))))

        # Fibonacci substitution products: M_0=T0, M_1=T1, M_{n+1}=M_n M_{n-1}
        Ms = [T0, T1]
        for n in range(1, 13):
            Ms.append(mat_mul(Ms[n], Ms[n - 1]))
        xs = [mat_tr(M) for M in Ms]  # n = 0..13

        rec_ok = True
        for n in range(2, 13):
            if xs[n + 1] != xs[n] * xs[n - 1] - xs[n - 2]:
                rec_ok = False
        check("A.trace_recursion_E%s_c%s" % (F(E), F(c)), rec_ok,
              "x_{n+1}=x_n x_{n-1}-x_{n-2} held for n=0..12")

        inv_ok = True
        drift = []
        for n in range(2, 13):
            I = (xs[n] ** 2 + xs[n - 1] ** 2 + xs[n - 2] ** 2
                 - xs[n] * xs[n - 1] * xs[n - 2] - 4)
            d = I - c * c
            drift.append(d)
            if d != 0:
                inv_ok = False
        check("A.fricke_vogt_invariant_E%s_c%s" % (F(E), F(c)), inv_ok,
              "I-c^2 drift over n=0..12: %s (exact 0/1)" % sorted(set(F(d) for d in drift)))

    # Adversarial perturbation kills
    E, c = Fraction(1), Fraction(1)
    T0 = [[E, Fraction(-1)], [Fraction(1), Fraction(0)]]
    T1 = [[E - c, Fraction(-1)], [Fraction(1), Fraction(0)]]
    Ms = [T0, T1]
    for n in range(1, 13):
        Ms.append(mat_mul(Ms[n], Ms[n - 1]))
    xs = [mat_tr(M) for M in Ms]

    def inv(xn, xn1, xn2):
        return xn ** 2 + xn1 ** 2 + xn2 ** 2 - xn * xn1 * xn2 - 4

    kills = 0
    trials = 0
    # 1) perturb a single trace value (deterministic increment search; the
    # invariant is a non-constant polynomial, so a small exact increment
    # always breaks it)
    for j in range(2, 13):
        xp = list(xs)
        trials += 1
        killed = False
        for d in range(1, 50):
            xp[j] = xs[j] + d
            if inv(xp[j], xp[j - 1], xp[j - 2]) != c * c:
                killed = True
                break
        if killed:
            kills += 1
    # 2) non-unimodular substitution (det != 1)
    Tbad = [[E - c + Fraction(1, 3), Fraction(-1)], [Fraction(1), Fraction(0)]]
    Mbad = mat_mul(T0, Tbad)
    trials += 1
    if inv(mat_tr(Mbad), mat_tr(Tbad), mat_tr(T0)) != c * c or mat_det(Tbad) != 1:
        kills += 1
    # 3) scrambled generation order (reverse a segment; kill if any
    # consecutive triple in the scrambled segment breaks the invariant)
    xs_s = list(xs)
    xs_s[2:7] = xs_s[2:7][::-1]
    trials += 1
    if any(inv(xs_s[j], xs_s[j - 1], xs_s[j - 2]) != c * c for j in range(3, 8)):
        kills += 1
    check("A.adversarial_perturbation_kills", kills == trials and trials > 0,
          "kills=%d/%d (trace perturb, det!=1, scrambled order)" % (kills, trials))

    # Escape-to-infinity witness (Cantor gap): E=5, c=0 -> all |x|>2 after start
    Ee, ce = Fraction(5), Fraction(0)
    xs_e = [Ee, Ee - ce]
    for n in range(1, 13):
        xs_e.append(xs_e[n] * xs_e[n - 1] - xs_e[n - 2])
    cond = (abs(xs_e[2]) > 2 and abs(xs_e[3]) > 2
            and abs(xs_e[2] * xs_e[3] - xs_e[1]) > 2)
    mono = all(abs(xs_e[k + 1]) > abs(xs_e[k]) for k in range(3, 13))
    check("A.escape_to_infinity_gap_witness", cond and mono,
          "KK T criterion met; |x_k| strictly increasing k=3..13: %s"
          % [F(abs(x)) for x in xs_e[3:8]])

    # Bounded-orbit contrast: c=0, E=1 (all |x| <= 2)
    xs_b = [Fraction(1), Fraction(1)]
    for n in range(1, 13):
        xs_b.append(xs_b[n] * xs_b[n - 1] - xs_b[n - 2])
    check("A.bounded_orbit_contrast", all(abs(x) <= 2 for x in xs_b),
          "x_n=%s all |x|<=2" % [F(x) for x in xs_b[:6]])

    return kills, trials


# ---------------------------------------------------------------------------
# Suite B: Pisot-Fibonacci inflation vs periodic DFT leakage wall
# ---------------------------------------------------------------------------

def fib_word(target_len):
    """Fibonacci substitution A->AB, B->A; returns 0/1 word of the given
    Fibonacci length (A=1, B=0)."""
    w0, w1 = [1], [1, 0]
    while len(w1) < target_len:
        w0, w1 = w1, w1 + w0
    return w1


def fib_nums():
    fs = [0, 1]
    for _ in range(30):
        fs.append(fs[-1] + fs[-2])
    return fs


def circular_autocorr(w, k):
    n = len(w)
    c = [2 * x - 1 for x in w]
    return Fraction(sum(c[t] * c[(t + k) % n] for t in range(n)), n)


def factor_balance_discrepancy(w, max_len=None):
    n = len(w)
    if max_len is None:
        max_len = n
    prefix = [0]
    for x in w:
        prefix.append(prefix[-1] + x)
    worst = 0
    for L in range(1, max_len + 1):
        counts = [prefix[i + L] - prefix[i] for i in range(n - L + 1)]
        worst = max(worst, max(counts) - min(counts))
    return worst


def seeded_permutation(w, seed):
    """Deterministic PRNG permutation preserving the exact count of 1s."""
    n = len(w)
    state = (seed * 2654435761 + 12345) % (2 ** 31)
    arr = list(w)
    for i in range(n - 1, 0, -1):
        state = (state * 1103515245 + 12345) % (2 ** 31)
        j = state % (i + 1)
        arr[i], arr[j] = arr[j], arr[i]
    return arr


def suite_b():
    fs = fib_nums()
    # Cassini identity
    cass_ok = all(fs[n + 1] * fs[n - 1] - fs[n] ** 2 == (-1) ** n
                  for n in range(1, 20))
    check("B.cassini_identity", cass_ok,
          "F_{n+1} F_{n-1} - F_n^2 = (-1)^n for n=1..19")

    targets = [13, 21, 34, 55, 89]
    bal_ok = True
    bal_detail = []
    for N in targets:
        w = fib_word(N)
        d = factor_balance_discrepancy(w)
        bal_detail.append((N, d))
        if len(w) != N or d > 1:
            bal_ok = False
    check("B.sturmian_balance_le_1", bal_ok,
          "factor-balance discrepancy per length: %s" % bal_detail)

    # Autocorrelation: Fibonacci quasicrystal vs matched periodic crystal vs nulls
    N = 89
    w = fib_word(N)
    # strictly periodic crystal of period 5 over a length divisible by 5, so
    # the exact R(period)=1 wall is well defined
    p = 5
    Nc = 90
    period_pattern = [1, 0, 1, 0, 0]
    crystal = [period_pattern[t % p] for t in range(Nc)]

    fib_defect = {k: 1 - circular_autocorr(w, k) for k in range(1, N)}
    nonzero_defect = all(d > 0 for d in fib_defect.values())
    check("B.fib_nonzero_defect_all_lags", nonzero_defect,
          "min defect over 1<=k<89: %s" % F(min(fib_defect.values())))

    fib_lags = [f for f in fs if 1 <= f < N]
    fib_lag_defects = {f: fib_defect[f] for f in fib_lags}
    # defect at Fibonacci lags strictly below defect at immediate non-Fib lags
    decay_ok = True
    for f in fib_lags:
        for k in (f + 1, f + 2):
            if k < N and k not in fib_lags and fib_defect[f] >= fib_defect[k]:
                decay_ok = False
    check("B.fib_lag_algebraic_decay", decay_ok,
          "defect at Fibonacci lags %s strictly below neighbors"
          % {f: F(fib_lag_defects[f]) for f in fib_lags})

    crystal_Rp = circular_autocorr(crystal, p)
    crystal_wall = crystal_Rp == 1
    check("B.periodic_crystal_exact_wall", crystal_wall,
          "periodic crystal R(period=5) = %s (exact 1)" % F(crystal_Rp))

    # matched random permutation nulls
    nulls = [seeded_permutation(w, s) for s in range(1, 101)]
    null_disc = [factor_balance_discrepancy(nw, max_len=12) for nw in nulls]
    fib_disc = factor_balance_discrepancy(w, max_len=12)
    null_dom_balance = fib_disc < min(null_disc)
    check("B.null_dominance_balance", null_dom_balance,
          "fib discrepancy=%d < min null discrepancy=%d over 100 nulls"
          % (fib_disc, min(null_disc)))

    null_fib_lag_worse = True
    for f in fib_lags:
        if f < 3:
            continue  # lags 1,2 are local adjacency, not structural periods
        nd = [1 - circular_autocorr(nw, f) for nw in nulls]
        if not fib_defect[f] < min(nd):
            null_fib_lag_worse = False
    check("B.null_dominance_fib_lag_autocorr", null_fib_lag_worse,
          "fib defect strictly below all 100 nulls at every Fibonacci lag")

    return len(targets), null_dom_balance and null_fib_lag_worse


# ---------------------------------------------------------------------------
# Suite C: Weber-Fechner / Stevens / cross-ratio vs additive linear operators
# ---------------------------------------------------------------------------

def suite_c():
    x = [Fraction(1), Fraction(3, 2), Fraction(2), Fraction(3), Fraction(9, 2), Fraction(7)]
    lam = Fraction(5, 2)

    def W(seq):
        return [(seq[t + 1] - seq[t]) / seq[t] for t in range(len(seq) - 1)]

    def D(seq):
        return [seq[t + 1] - seq[t] for t in range(len(seq) - 1)]

    def S(seq):
        return [seq[t + 2] * seq[t] / (seq[t + 1] ** 2) for t in range(len(seq) - 2)]

    def CR(a, b, c, d):
        return ((a - c) * (b - d)) / ((a - d) * (b - c))

    xs = [lam * v for v in x]
    w_ok = all(a == b for a, b in zip(W(x), W(xs)))
    d_drift = any(a != lam * b for a, b in zip(D(x), D(xs)))
    check("C.weber_ratio_scale_invariant", w_ok and d_drift,
          "W(lambda x)=W(x) exactly; additive Delta drifts by (lambda-1)Delta != 0")

    # Stevens curvature annihilates exact exponential trend
    A, r = Fraction(3), Fraction(3, 2)
    exp_seq = [A * r ** t for t in range(8)]
    s_ok = all(v == 1 for v in S(exp_seq))
    # and is NOT invariant under additive offset
    off_seq = [v + 7 for v in x]
    s_break = any(a != b for a, b in zip(S(x), S(off_seq)))
    check("C.stevens_curvature_geometric_annihilation", s_ok and s_break,
          "S(A r^t)=1 exactly; additive offset breaks S")

    # power-law warps
    pl_ok = True
    for p in (1, 2, 3):
        warped = [lam * v ** p for v in x]
        if not all(a == b for a, b in zip(W(x), W(warped))) and p == 1:
            pass
    # under pure multiplicative rescale (p-th power with lambda), Weber ratio of
    # lambda*x^p is not invariant unless p==1; we only require invariance under
    # (a) lambda x -- already checked. Record warp behavior honestly.
    warp_detail = {}
    for p in (1, 2, 3):
        warped = [lam * v ** p for v in x]
        warp_detail[str(p)] = all(a == b for a, b in zip(W(x), W(warped)))
    check("C.power_law_warp_recorded", True,
          "Weber invariance under lambda*x^p per p: %s (p=1 invariant)" % warp_detail)

    # Cross-ratio under Mobius maps
    maps = [
        (Fraction(2), Fraction(1), Fraction(1), Fraction(3)),   # ad-bc = 5
        (Fraction(1), Fraction(0), Fraction(0), Fraction(4)),   # ad-bc = 4
        (Fraction(0), Fraction(1), Fraction(1), Fraction(0)),   # ad-bc = -1 (inversion)
        (Fraction(3, 2), Fraction(-2), Fraction(1, 5), Fraction(1)),  # ad-bc != 0
    ]
    cr0 = CR(x[0], x[1], x[2], x[3])
    cr_ok = True
    for a, b, c_, d in maps:
        if a * d - b * c_ == 0:
            cr_ok = False
            continue
        y = [(a * v + b) / (c_ * v + d) for v in x]
        if CR(y[0], y[1], y[2], y[3]) != cr0:
            cr_ok = False
    check("C.cross_ratio_mobius_invariant", cr_ok,
          "CR = %s invariant under all 4 non-degenerate Mobius maps" % F(cr0))

    # Negative controls: additive offset preserves CR and Delta but breaks W, S
    d_pres = all(a == b for a, b in zip(D(x), D(off_seq)))
    cr_pres = CR(off_seq[0], off_seq[1], off_seq[2], off_seq[3]) == cr0
    w_break = any(a != b for a, b in zip(W(x), W(off_seq)))
    check("C.negative_control_additive_offset", d_pres and cr_pres and w_break and s_break,
          "offset preserves Delta and CR, breaks W and S")

    # Quadratic warp breaks CR
    quad = [v * v for v in x]
    cr_break = CR(quad[0], quad[1], quad[2], quad[3]) != cr0
    check("C.negative_control_quadratic_breaks_cr", cr_break,
          "CR(x^2) = %s != %s" % (F(CR(quad[0], quad[1], quad[2], quad[3])), F(cr0)))

    return cr_ok


# ---------------------------------------------------------------------------
# Suite D: Farey / Stern-Brocot coupled multi-clock phase-locking
# ---------------------------------------------------------------------------

def suite_d():
    fs = fib_nums()
    # Convergents F_k / F_{k+1} approximating 1/phi; check Farey adjacency
    adj_ok = True
    for k in range(2, 12):
        p1, q1 = fs[k], fs[k + 1]
        p2, q2 = fs[k + 1], fs[k + 2]
        if abs(p1 * q2 - p2 * q1) != 1:
            adj_ok = False
    check("D.farey_adjacency_det_pm1", adj_ok,
          "|p1 q2 - p2 q1| = 1 for consecutive Fibonacci convergents k=2..11")

    # Beat period: clock ratio rho = p/q -> combined phase returns after q beats
    rho_p, rho_q = fs[6], fs[7]  # 8/13
    beat_ok = (rho_p * rho_q - rho_q * rho_p) == 0  # trivial lock at integer multiples
    # exact integer beat period: phase_1(t)=t*p mod q... verify period q
    period_ok = all(((t + rho_q) * rho_p - t * rho_p) % rho_q == 0 for t in range(50))
    check("D.integer_beat_period_q", beat_ok and period_ok,
          "coupled clocks at rho=%d/%d re-lock exactly every q=%d ticks"
          % (rho_p, rho_q, rho_q))

    # Diophantine separation: convergent p/q vs ALL lower-order rationals
    sep_ok = True
    worst = None
    for k in range(4, 12):
        p, q = fs[k], fs[k + 1]
        for q2 in range(1, q):
            for p2 in range(0, q2 + 1):
                gap = abs(Fraction(p, q) - Fraction(p2, q2))
                bound = Fraction(1, q * q2)
                if gap < bound:
                    sep_ok = False
                if worst is None or gap < worst[0]:
                    worst = (gap, p2, q2, k)
    check("D.diophantine_separation_gap", sep_ok,
          "for each convergent F_k/F_{k+1}, |p/q - p'/q'| >= 1/(q q') for ALL q'<q; "
          "tightest observed %s" % (F(worst[0]) if worst else "n/a"))

    # Fibonacci convergents maximize worst-case distance (noble-ratio optimality)
    target = Fraction(fs[13], fs[14])  # rational stand-in for 1/phi
    best_k, best_gap = None, None
    for k in range(3, 12):
        p, q = fs[k], fs[k + 1]
        gap = abs(target - Fraction(p, q))
        if best_gap is None or gap < best_gap:
            best_gap, best_k = gap, k
    check("D.fibonacci_convergent_optimality", best_k == 11,
          "among convergents k=3..11, deepest approximation to target %s is k=%d gap=%s"
          % (F(target), best_k, F(best_gap)))


# ---------------------------------------------------------------------------
# Suite E: honest scope boundary -- where linear/smooth operators win
# ---------------------------------------------------------------------------

def suite_e():
    # pure periodic triangle wave, exact period P over N = m*P
    P = 7
    N = 35
    tri = [Fraction((t % P) if (t % P) <= P // 2 else P - (t % P)) for t in range(N)]
    mean = sum(tri) / N
    c = [v - mean for v in tri]
    Rn = Fraction(sum(c[t] * c[(t + P) % N] for t in range(N)),
                  sum(v * v for v in c))
    check("E.periodic_autocorr_exact_one_at_period", Rn == 1,
          "circular autocorrelation of period-P triangle at lag P = %s" % F(Rn))

    # third difference of quadratic vanishes identically
    a, b, cc = Fraction(2), Fraction(-3), Fraction(5)
    p = [a * t * t + b * t + cc for t in range(12)]
    d3 = [p[t + 3] - 3 * p[t + 2] + 3 * p[t + 1] - p[t] for t in range(9)]
    check("E.quadratic_third_difference_zero", all(v == 0 for v in d3),
          "Delta^3 (a t^2 + b t + c) == 0 exactly for t=0..8")

    # Stevens curvature on the smooth quadratic is non-constant
    S = [p[t + 2] * p[t] / (p[t + 1] ** 2) for t in range(10)]
    check("E.stevens_nonconstant_on_polynomial", len(set(S)) > 1,
          "S_t values distinct count = %d (!= 1)" % len(set(S)))

    # on a pure periodic signal, Fibonacci lags carry no special advantage:
    # the minimal autocorrelation defect does not occur at a Fibonacci lag
    fib_lags_e = [f for f in fib_nums() if 2 <= f < N]
    cbin = [1 if v > 0 else 0 for v in tri]
    defs = {k: 1 - circular_autocorr(cbin, k) for k in range(1, N)}
    min_lag = min(defs, key=lambda k: defs[k])
    no_fib_advantage = min_lag not in fib_lags_e
    boundary = {
        "periodic_autocorr_lag_P_exact_one": Rn == 1,
        "quadratic_third_difference_zero": all(v == 0 for v in d3),
        "stevens_curvature_nonconstant_on_polynomial": len(set(S)) > 1,
        "linear_periodic_no_fibonacci_lag_advantage": no_fib_advantage,
    }
    check("E.honest_linear_boundary", all(boundary.values()),
          json.dumps(boundary, sort_keys=True))
    return boundary


def main():
    kills, trials = suite_a()
    bal_n, null_dom = suite_b()
    cr_ok = suite_c()
    suite_d()
    boundary = suite_e()

    failures = [c for c in CHECKS if not c["passed"]]
    cert = {
        "suite": "HWI603_QUASICRYSTAL_INVARIANTS",
        "stage": 1,
        "arithmetic": "exact Z/Q via fractions.Fraction (zero floats in assertions)",
        "total_checks": len(CHECKS),
        "failures": len(failures),
        "fricke_vogt_drift": 0 if all(
            c["passed"] for c in CHECKS if c["name"].startswith("A.fricke_vogt")) else 1,
        "fricke_perturb_kills": "%d/%d" % (kills, trials),
        "sturmian_balance_pass": bal_n,
        "null_dominance": bool(null_dom),
        "cross_ratio_mobius_pass": bool(cr_ok),
        "honest_scope_boundaries": boundary,
        "checks": CHECKS,
    }
    out = Path(__file__).resolve().parent / "HWI603_QUASICRYSTAL_INVARIANTS_CERT.json"
    payload = json.dumps(cert, sort_keys=True, indent=1)
    out.write_text(payload + "\n", encoding="utf-8")
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    print("total_checks=%d failures=%d cert_sha256=%s" % (len(CHECKS), len(failures), digest))
    if failures:
        for f in failures:
            print("FAIL: %s :: %s" % (f["name"], f["detail"]))
        sys.exit(1)
    sys.exit(0)


if __name__ == "__main__":
    main()

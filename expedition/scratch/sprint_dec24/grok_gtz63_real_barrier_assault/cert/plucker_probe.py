#!/usr/bin/env python3
"""Probe the Plücker-weighted shortcut and the padded-SIC witness.

Exact checks use Fraction / Q(sqrt(5)). The random scan is a float screen
whose only job is to try to kill the shortcut.
"""

from fractions import Fraction
import math
import random
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from exact_attack import (
    Q5, TRIPS, det3, icosa_atoms_q5, dot_raw, mat_sub_lam, principal_minor_ok,
    q5_ge0, herm_eigs_3, det2f, det3f,
)


def exact_icosa_average():
    s2, raw = icosa_atoms_q5()
    r = Q5(0, Fraction(3, 5))  # 3√5/5
    assert (r * r - Q5(Fraction(9, 5))).is_zero()
    lam_plus = Q5(3) - r          # (15 - 3√5)/5
    lam_minus = Q5(3) - Q5(0, Fraction(6, 5))  # 3 - 6√5/5 = (15-6√5)/5
    n_plus = n_minus = 0
    slack = Q5(0)
    weight = Q5(0)
    for trip in TRIPS:
        dots = []
        vecs = [raw[k] for k in trip]
        # build S = s2 * sum v v^T, but eigenvalues from the Gram of the g's
        # Gram_ij = s2 (v_i·v_j)
        G = [[None] * 3 for _ in range(3)]
        for a in range(3):
            for b in range(3):
                G[a][b] = s2 * dot_raw(vecs[a], vecs[b])
        # sign product of off-diagonal dots
        sp = (G[0][1] * G[1][2] * G[2][0]).sign()
        lam = lam_plus if sp > 0 else lam_minus
        # confirm S - lam I is singular and PSD, and a slightly larger probe is not
        # Use the outer-product matrix, which equals the Gram only in spectrum
        # if the vectors are the columns. Build S from g g^T = s2 v v^T.
        S = [[Q5(0) for _ in range(3)] for _ in range(3)]
        for v in vecs:
            for i in range(3):
                for j in range(3):
                    S[i][j] = S[i][j] + s2 * v[i] * v[j]
        gap = mat_sub_lam(S, lam)
        assert det3(gap).is_zero(), (trip, sp, det3(gap))
        assert principal_minor_ok(gap, q5_ge0)
        gd = det3(S)
        slack = slack + gd * (lam - 1)
        weight = weight + gd
        if sp > 0:
            n_plus += 1
        else:
            n_minus += 1
    # average - 1 = slack / weight. Compare to (23 - 9√5)/10.
    predicted = Q5(Fraction(23, 10), Fraction(-9, 10))
    # slack / weight == predicted iff slack == predicted * weight
    diff = slack - predicted * weight
    return {
        "n_plus": n_plus,
        "n_minus": n_minus,
        "identity": diff.is_zero(),
        "predicted_slack_over_weight": "(23-9√5)/10",
        "above_one": (Q5(23) - Q5(0, 9)).sign() > 0 and (23 * 23 - 81 * 5) > 0,
    }


def float_plucker_scan(n=400):
    random.seed(7)

    def normalize(v):
        nrm = math.sqrt(sum(x * x for x in v)) or 1.0
        return [x / nrm for x in v]

    def eigh_min_and_det(S):
        e1 = S[0][0] + S[1][1] + S[2][2]
        e2 = (det2f(S[0][0], S[0][1], S[1][0], S[1][1])
              + det2f(S[0][0], S[0][2], S[2][0], S[2][2])
              + det2f(S[1][1], S[1][2], S[2][1], S[2][2]))
        e3 = det3f(S)
        # roots of x^3 - e1 x^2 + e2 x - e3
        from exact_attack import _cubic_real_roots
        roots = _cubic_real_roots(-e1, e2, -e3)
        return min(roots), e3

    worst = None
    n_dom = 0
    n_break = 0
    breaks = []
    for s in range(n):
        raw = [[random.gauss(0, 1) for _ in range(3)] for _ in range(6)]
        if s % 3 == 0:
            weights = [1 / 6] * 6
        elif s % 3 == 1:
            ww = [random.random() + 0.02 for _ in range(6)]
            sm = sum(ww)
            weights = [x / sm for x in ww]
        else:
            # heavy-tailed weights
            ww = [random.random() ** 2 + 0.01 for _ in range(6)]
            sm = sum(ww)
            weights = [x / sm for x in ww]
        cols = []
        for i in range(6):
            u = normalize(raw[i])
            sw = math.sqrt(weights[i])
            cols.append([sw * u[k] for k in range(3)])
        F = [[0.0] * 3 for _ in range(3)]
        for c in cols:
            for i in range(3):
                for j in range(3):
                    F[i][j] += c[i] * c[j]
        # inverse square root via Jacobi, copied in miniature
        from exact_attack import real_minimax_float  # noqa: keep import side clean
        evals, V = _jacobi(F)
        inv = [1 / math.sqrt(max(ev, 1e-18)) for ev in evals]
        Wht = [[sum(V[i][k] * inv[k] * V[j][k] for k in range(3)) for j in range(3)] for i in range(3)]
        g = []
        for i in range(6):
            wh = [sum(Wht[a][b] * cols[i][b] for b in range(3)) for a in range(3)]
            g.append([wh[a] / math.sqrt(weights[i]) for a in range(3)])
        num = 0.0
        den = 0.0
        best = -1e9
        for trip in TRIPS:
            S = [[0.0] * 3 for _ in range(3)]
            for idx in trip:
                for a in range(3):
                    for b in range(3):
                        S[a][b] += g[idx][a] * g[idx][b]
            lam, gd = eigh_min_and_det(S)
            best = max(best, lam)
            if gd > 1e-10:
                num += gd * lam
                den += gd
        if den <= 0 or best < 0.999:
            continue
        n_dom += 1
        avg = num / den
        if avg < 1 - 1e-6:
            n_break += 1
            breaks.append({
                "s": s,
                "avg": avg,
                "best": best,
                "g": g,
                "weights": weights,
            })
        if worst is None or avg < worst[0]:
            worst = (avg, best)
    breaks.sort(key=lambda rec: rec["avg"])
    return {
        "n_dominating_samples": n_dom,
        "n_plucker_breaks": n_break,
        "worst": worst,
        "breaks": breaks,
    }


def _jacobi(A):
    M = [row[:] for row in A]
    V = [[1.0 if i == j else 0.0 for j in range(3)] for i in range(3)]
    for _ in range(40):
        p = q = 0
        best = 0.0
        for i in range(3):
            for j in range(i + 1, 3):
                if abs(M[i][j]) > best:
                    best = abs(M[i][j])
                    p, q = i, j
        if best < 1e-15:
            break
        app, aqq, apq = M[p][p], M[q][q], M[p][q]
        tau = (aqq - app) / (2 * apq)
        t = math.copysign(1.0, tau) / (abs(tau) + math.sqrt(1 + tau * tau))
        c = 1 / math.sqrt(1 + t * t)
        s = t * c
        for i in range(3):
            mip, miq = M[i][p], M[i][q]
            M[i][p] = c * mip - s * miq
            M[i][q] = s * mip + c * miq
        for j in range(3):
            M[p][j] = M[j][p]
            M[q][j] = M[j][q]
        M[p][p] = c * c * app - 2 * s * c * apq + s * s * aqq
        M[q][q] = s * s * app + 2 * s * c * apq + c * c * aqq
        M[p][q] = M[q][p] = 0.0
        for i in range(3):
            vip, viq = V[i][p], V[i][q]
            V[i][p] = c * vip - s * viq
            V[i][q] = s * vip + c * viq
    return [M[i][i] for i in range(3)], V


def _frac_pos(x):
    return x > 0


def _frac_ge0(x):
    return x >= 0


def _round_coord(x, den):
    return Fraction(int(round(x * den)), den)


def _pencil(A, F, lam):
    return [[A[i][j] - lam * F[i][j] for j in range(3)] for i in range(3)]


def _pencil_enclosure(A, F, steps=48):
    """Smallest generalized eigenvalue of A v = λ F v, F positive definite."""
    lo = Fraction(-8)
    hi = Fraction(1)
    if not principal_minor_ok(_pencil(A, F, lo), _frac_ge0):
        raise RuntimeError("generalized λ_min < -8")
    guard = 0
    while principal_minor_ok(_pencil(A, F, hi), _frac_ge0):
        hi *= 2
        guard += 1
        if guard > 8:
            raise RuntimeError("generalized λ_min > 256")
    for _ in range(steps):
        mid = (lo + hi) / 2
        if principal_minor_ok(_pencil(A, F, mid), _frac_ge0):
            lo = mid
        else:
            hi = mid
    return lo, hi


def certify_rounded_frame(g_float, w_float, den):
    """Round a float Parseval frame and correct it by an exact pencil.

    g_rounded is not exactly Parseval. F = Σ w g g^T is rational and positive
    definite. The corrected atoms γ = F^{-1/2} g satisfy Σ w γ γ^T = I.
    λ_min(Σ_{i in C} γ_i γ_i^T) is the smallest generalized eigenvalue of
    (Σ_{i in C} g_i g_i^T, F). All comparisons below use Fraction only.
    """
    g = [[_round_coord(x, den) for x in v] for v in g_float]
    w = [_round_coord(x, den) for x in w_float]
    w[-1] += 1 - sum(w)
    if any(x <= 0 for x in w):
        return None
    F = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for i in range(6):
        for a in range(3):
            for b in range(3):
                F[a][b] += w[i] * g[i][a] * g[i][b]
    if not principal_minor_ok(F, _frac_pos):
        return None
    num_hi = Fraction(0)
    den_w = Fraction(0)
    best_lo = None
    best_trip = None
    max_hi = None
    for trip in TRIPS:
        A = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for idx in trip:
            for a in range(3):
                for b in range(3):
                    A[a][b] += g[idx][a] * g[idx][b]
        d = det3(A)
        if d < 0:
            return None
        lo, hi = _pencil_enclosure(A, F)
        if d > 0:
            num_hi += d * hi
            den_w += d
        if best_lo is None or lo > best_lo:
            best_lo = lo
            best_trip = trip
        if max_hi is None or hi > max_hi:
            max_hi = hi
    if den_w <= 0 or best_lo is None:
        return None
    return {
        "den": den,
        "avg_hi": num_hi / den_w,
        "best_lo": best_lo,
        "best_trip": best_trip,
        "max_hi": max_hi,
        "g": g,
        "w": w,
        "detF": det3(F),
        "shortcut_broken": (num_hi / den_w) < 1 and best_lo >= 1,
        "all_below_one": max_hi < 1,
    }


def exact_plucker_break():
    scan = float_plucker_scan()
    certified = None
    attempts = []
    for rec in scan["breaks"]:
        for den in (64, 256, 1024, 4096):
            got = certify_rounded_frame(rec["g"], rec["weights"], den)
            if got is None:
                attempts.append((rec["s"], den, "rejected"))
                continue
            attempts.append((
                rec["s"], den,
                got["shortcut_broken"],
                str(got["best_lo"]),
                str(got["avg_hi"]),
            ))
            if got["shortcut_broken"] and certified is None:
                certified = got
                certified["sample"] = rec["s"]
                certified["float_avg"] = rec["avg"]
                certified["float_best"] = rec["best"]
                return scan, certified, attempts
    return scan, certified, attempts


def padded_realness_float():
    """Float identification of the README decimal and the real-only defects."""
    ω = complex(-0.5, math.sqrt(3) / 2)
    s2 = math.sqrt(2)
    s23 = math.sqrt(2 / 3)
    s43 = math.sqrt(4 / 3)
    sic = [(s2, 0j), (s23, s43), (s23, s43 * ω), (s23, s43 * ω * ω)]
    scale = math.sqrt(10 / 9)
    spike = math.sqrt(10)
    atoms = [tuple(scale * z for z in (a, b, 0j)) for a, b in sic]
    atoms += [(0j, 0j, spike), (0j, 0j, -spike)]
    # binding-style triple of three scaled SIC atoms: 0,1,2
    def dot(u, v):
        return sum(u[k].conjugate() * v[k] for k in range(3))
    a, b, c = atoms[0], atoms[1], atoms[2]
    tau = dot(a, b) * dot(b, c) * dot(c, a)
    mmm = abs(dot(a, b))**2 * abs(dot(b, c))**2 * abs(dot(c, a))**2
    defect = mmm - (tau.real)**2
    # Frobenius G7 with v=(1,1,0)/sqrt(2)
    v = (1 / math.sqrt(2), 1 / math.sqrt(2), 0j)
    G = [[0.0] * 7 for _ in range(7)]
    gs = atoms
    for i in range(6):
        for j in range(6):
            G[i][j] = abs(dot(gs[i], gs[j]))**2
        G[i][6] = abs(dot(gs[i], v))**2
        G[6][i] = G[i][6]
    G[6][6] = 1.0
    # det via Gaussian
    A = [row[:] for row in G]
    det = 1.0
    for col in range(7):
        piv = max(range(col, 7), key=lambda r: abs(A[r][col]))
        if abs(A[piv][col]) < 1e-14:
            det = 0.0
            break
        if piv != col:
            A[col], A[piv] = A[piv], A[col]
            det = -det
        det *= A[col][col]
        for r in range(col + 1, 7):
            factor = A[r][col] / A[col][col]
            for k in range(col, 7):
                A[r][k] -= factor * A[col][k]
    return {"re_tau": tau.real, "defect": defect, "detG7": det}


def readable_margin(g, w):
    """Coarse exact bounds on the certified rounded frame. Fraction only."""
    F = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for i in range(6):
        for a in range(3):
            for b in range(3):
                F[a][b] += w[i] * g[i][a] * g[i][b]
    A = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for idx in (0, 2, 5):
        for a in range(3):
            for b in range(3):
                A[a][b] += g[idx][a] * g[idx][b]
    dominates = principal_minor_ok(_pencil(A, F, Fraction(4, 3)), _frac_ge0)
    num = Fraction(0)
    den = Fraction(0)
    for trip in TRIPS:
        B = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for idx in trip:
            for a in range(3):
                for b in range(3):
                    B[a][b] += g[idx][a] * g[idx][b]
        d = det3(B)
        if d <= 0:
            continue
        _lo, hi = _pencil_enclosure(B, F, steps=12)
        num += d * hi
        den += d
    return {"dominates_4_3": dominates, "avg_hi": num / den}


def _write_break_note(certified, margin):
    path = Path(__file__).resolve().parent / "plucker_break_certificate.md"
    lines = [
        "# Exact Plücker-weight break",
        "",
        "A real weighted design, built by rounding sample 389 of the float scan",
        "(seed 7) to denominator 64 and correcting Parseval by the pencil",
        "(A_C, F). F = sum_i w_i g_i g_i^T is positive definite.",
        "The corrected atoms are γ_i = F^{-1/2} g_i, so sum w_i γ_i γ_i^T = I_3",
        "and S_C = sum_{i in C} γ_i γ_i^T. Comparisons use fractions.Fraction.",
        "",
        "Weights: " + ", ".join(f"{x.numerator}/{x.denominator}" for x in certified["w"]),
        "",
        "Vectors g_i:",
    ]
    for i, v in enumerate(certified["g"]):
        lines.append(
            f"- g_{i} = (" + ", ".join(f"{x.numerator}/{x.denominator}" for x in v) + ")"
        )
    lines += [
        "",
        f"det F = {certified['detF'].numerator}/{certified['detF'].denominator} > 0.",
        "Triple (0, 2, 5) satisfies A - (4/3) F positive semidefinite,",
        "so λ_min(S_(0,2,5)) ≥ 4/3 > 1.",
        "Twelve bisection steps give an upper bound on the det(S_C)-weighted",
        "average of λ_min(S_C):",
        f"{margin['avg_hi'].numerator}/{margin['avg_hi'].denominator} < 24/25 < 1.",
        "",
        "Phi = max λ_min(S_C) ≥ 4/3, and the Plücker average is strictly below 1.",
        "This design does not refute GtzWeighted 6 3. It refutes the claim that",
        "the det(S_C)-weighted average of the twenty λ_min values is always ≥ 1.",
        "",
    ]
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _fmt_frac(x):
    return f"{x.numerator}/{x.denominator}"


if __name__ == "__main__":
    info = exact_icosa_average()
    print("icosa sign split", info["n_plus"], info["n_minus"],
          "average identity", info["identity"], "above one", info["above_one"])
    assert info["identity"] and info["n_plus"] == 10 and info["n_minus"] == 10
    scan, certified, attempts = exact_plucker_break()
    print("float plucker scan", {
        "n_dominating_samples": scan["n_dominating_samples"],
        "n_plucker_breaks": scan["n_plucker_breaks"],
        "worst": scan["worst"],
    })
    print("rounding attempts", len(attempts))
    assert certified is not None, "no rounded frame kept the Plücker break"
    assert certified["shortcut_broken"]
    assert not certified["all_below_one"]
    print(
        "EXACT PLUCKER BREAK sample", certified["sample"],
        "den", certified["den"],
        "best_lo", _fmt_frac(certified["best_lo"]),
        "avg_hi", _fmt_frac(certified["avg_hi"]),
        "max_hi", _fmt_frac(certified["max_hi"]),
        "trip", certified["best_trip"],
        "detF", _fmt_frac(certified["detF"]),
    )
    print("weights", [_fmt_frac(x) for x in certified["w"]])
    for i, v in enumerate(certified["g"]):
        print("g", i, [_fmt_frac(x) for x in v])
    margin = readable_margin(certified["g"], certified["w"])
    assert margin["dominates_4_3"]
    assert margin["avg_hi"] < Fraction(24, 25)
    assert margin["avg_hi"] < 1
    print(
        "readable margin λ>=4/3", margin["dominates_4_3"],
        "avg_hi", _fmt_frac(margin["avg_hi"]),
        "avg_hi<24/25", margin["avg_hi"] < Fraction(24, 25),
    )
    _write_break_note(certified, margin)
    pad = padded_realness_float()
    print("padded realness", pad)
    assert pad["defect"] > 1.0
    print("PROBE ASSERTS PASSED")

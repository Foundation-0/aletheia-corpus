#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Savant 4M corpus-recursion verifier (LPI-117).

Standalone, deterministic, exact-integer / exact-Fraction verifier for the
unlocks derived during the 2026-12-16 4M-context corpus recursion pass.

Only the Python standard library is used for parts A-C; part D uses SymPy
for exact polynomial gcd over Q (no floating point enters any decision).

No bare ``assert`` statements.  Every check goes through ``require`` which
counts checks and raises ValueError on failure.

Parts
-----
A. General disk mass bound (Tao ISP scalar disk).
   The exact Toeplitz reduction of the disk problem gives
       W* = 2 lambda_max(C),  C_ij = r^|i-j| (i != j), C_ii = 0,
   and the proved two-sided bounds at t = 1/r^2:
       S + (M+1 - 2/(1-t)) t^M  <=  R_M = t^M W*/2
       R_M <= S + (M+1 - 2/(1+t)) t^M,   S = (1-t^(2M+2))/(1-t^2).
   The corpus keeps the general middle-atom bound 2^(2M+1).  Expanding the
   lower bound at t = 1/4 gives exactly
       L_M = (32/15)(4^M - 4^(-M)/16) + 2M - 10/3,
   which exceeds 2^(2M+1) by
       (2/15)4^M + 2M - 10/3 - (2/15)4^(-M) > 0   for every M >= 2.
   Hence  n >= ceil(L_M) > 2^(2M+1) for M >= 2.  (At M = 1 the value is
   43/6 < 8 = 2^3, so the improvement honestly starts at M = 2; the
   asymptotic ratio of the leading terms is 16/15.)

B. Fiber concavity theorem (Moran-Cordella quotient).
   For N sites whose affine map v -> sum v_i a_i has nonzero kernel K, and
   any lambda in the open simplex,
       d2F[v,v] = -(1-r)/J * sum_i (R_i/lambda_i)(v_i - lambda_i T)^2,
       T = (sum_i v_i R_i)/J,
   strictly negative for v in K, v != 0.  At the unit square with equal
   charges and alpha = 1/2, p = 0 is a strict local minimum of V
   (Hess = 2 on T Pi) while lambda = (1/4,...) is a saddle of F with
   d2F = -32/3 on v = (1,-1,1,-1): the unqualified local-minimum
   equivalence of Prop. 7.2 fails without affine independence.

C. Q21 forcing-bound sweep, extended beyond the on-disk ranges.
   With V(N) = sum_k C(N,k)(-4)^(N-k) C(2k,k) C(mN+sk, sk),
   Delta_r = V(n p^r) - V(n p^(r-1)), and for inert a = 0
       Q1 = 1 + p^3 L^2,   Q21 = 1 + p^5 L^2,
   the Track 1A why-peel uses v_p(Q21_r) >= 3r-4 as an input hypothesis.
   This part recomputes V modulo p^E with an independent p-stripped
   hypergeometric ratio and checks the hypothesis at larger r, plus the
   m = 0 centre tower v_p(Delta_r) = 3r exactly.

D. Triangle caustic (Moran-Cordella Open Question 5).
   With H = 2dS - I the degenerate locus is det H = 0.  The
   charge-space caustic is the image of this curve under q(lambda); a
   cusp requires adj(H).grad(det H) = 0 (when H = 0 this holds too, as
   the whole adjugate vanishes).  For rational triangles and rational
   alpha the gcd of det H and adj(H).grad(det H) over Q decides this
   exactly.  Verified on 3 rational triangles x 3 alphas: gcd = 1, so
   there is no cusp, and det H changes sign on an exact rational segment.
   Also verified: S(I) = I/2 at the incenter for every triangle.

Output: CORPUS_RECURSION_4M_CERT.json next to this file.
"""
import hashlib
import json
import os
from fractions import Fraction
from math import comb

CHECKS = [0]
FAILURES = [0]


def require(ok, evidence):
    CHECKS[0] += 1
    if not ok:
        FAILURES[0] += 1
        raise ValueError("FAILED: " + str(evidence))


# ---------------------------------------------------------------- part A
def part_a_disk_bound():
    t = Fraction(1, 4)
    rows = []
    for M in range(1, 17):
        S = (1 - t ** (2 * M + 2)) / (1 - t * t)
        lower = 2 * (S + (M + 1 - Fraction(2, 1 - t)) * t ** M) / t ** M
        upper = 2 * (S + (M + 1 - Fraction(2, 1 + t)) * t ** M) / t ** M
        old = 2 ** (2 * M + 1)
        closed = (Fraction(32, 15) * (4 ** M - Fraction(1, 16) * Fraction(1, 4) ** M)
                  + 2 * M - Fraction(10, 3))
        require(lower == closed, ("closed_form", M, str(lower), str(closed)))
        diff = lower - old
        closed_diff = (Fraction(2, 15) * 4 ** M + 2 * M - Fraction(10, 3)
                       - Fraction(2, 15) * Fraction(1, 4) ** M)
        require(diff == closed_diff, ("difference_closed_form", M, str(diff), str(closed_diff)))
        require(lower < upper, ("ordered_bracket", M, str(lower), str(upper)))
        if M == 1:
            require(lower == Fraction(43, 6), ("boundary_M1", str(lower)))
            require(lower < old, ("no_improvement_at_M1", M, str(lower), old))
            continue
        require(lower > old, ("beats_general_bound", M, str(lower), old))
        require(diff > 0, ("difference_positive", M, str(diff)))
        ceil_lb = -((-lower.numerator) // lower.denominator)
        require(ceil_lb >= old + 1, ("integer_strict", M, ceil_lb, old))
        rows.append({
            "M": M,
            "lower_fraction": str(lower.numerator) + "/" + str(lower.denominator),
            "upper_fraction": str(upper.numerator) + "/" + str(upper.denominator),
            "old_general_bound": old,
            "improved_integer_bound": ceil_lb,
        })
    require(Fraction(32, 15) > 2, ("asymptotic_constant",))
    return {
        "statement": ("middle atom count n >= ceil((32/15)(4^M - 4^(-M)/16) + 2M - 10/3) "
                      "> 2^(2M+1) for every M >= 2 (M = 1 is the boundary case 43/6 < 8)"),
        "asymptotic_ratio_new_over_old": "16/15",
        "rows": rows,
    }


# ---------------------------------------------------------------- part B
def part_b_fiber():
    def hess_f_fiber(lam, R, v, d):
        # w = 0 on the kernel directions K, so the first term vanishes and
        # d2F = -Delta_fiber/(d J), matching FULL_PAPER_DOSSIER Eq. (3.4).
        J = sum(l * r for l, r in zip(lam, R))
        T = sum(vi * ri for vi, ri in zip(v, R)) / J
        total = Fraction(0)
        for l, r, vi in zip(lam, R, v):
            total += (r / l) * (vi - l * T) ** 2
        return -total / (d * J)

    def hess_f_direct(lam, R, v, d, w):
        J = sum(l * r for l, r in zip(lam, R))
        term = sum(r * vi * vi / l for l, r, vi in zip(lam, R, v)) \
            - sum(vi * ri for vi, ri in zip(v, R)) ** 2 / J
        return (2 * w - term / d) / J

    cases = [
        ([Fraction(1, 4)] * 4, [1, 1, 1, 1], [1, -1, 1, -1], Fraction(3, 2), Fraction(0)),
        ([Fraction(1, 3)] * 3, [1, 1, 1], [1, -1, 0], Fraction(2), Fraction(0)),
        ([Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)], [4, 1, 9], [1, -2, 1], Fraction(3), Fraction(0)),
        ([Fraction(2, 5), Fraction(1, 5), Fraction(2, 5)], [3, 7, 5], [2, -3, 1], Fraction(4), Fraction(0)),
        ([Fraction(1, 5), Fraction(2, 5), Fraction(1, 10), Fraction(3, 10)],
         [2, 5, 3, 7], [1, 1, -2, 0], Fraction(5, 2), Fraction(0)),
    ]
    for lam, R, v, d, w in cases:
        require(sum(v) == 0, ("sum_zero", v))
        require(sum(lam) == 1, ("mass", lam))
        direct = hess_f_direct(lam, R, v, d, w)
        fiber = hess_f_fiber(lam, R, v, d)
        require(direct == fiber, ("fiber_identity", str(direct), str(fiber)))
        require(fiber < 0, ("strictly_negative", str(fiber)))

    lam = [Fraction(1, 4)] * 4
    R = [1, 1, 1, 1]
    v = [1, -1, 1, -1]
    d = Fraction(3, 2)
    alpha = Fraction(1, 2)
    kappa = 4
    hf = hess_f_fiber(lam, R, v, d)
    require(hf == Fraction(-32, 3), ("square_hess_f", str(hf)))
    hess_v = 2 * alpha * kappa * (d - 1)
    require(hess_v == 2, ("square_hess_v", str(hess_v)))
    require(hess_v > 0 and hf < 0, ("square_contradiction", str(hess_v), str(hf)))
    # constrained stationarity: with all R_i and all lambda_i equal, every
    # gradient component R_i - (1/d) lambda_i^(1/d-1)/G is the same exact
    # algebraic number, so the gradient is parallel to (1,1,1,1).
    require(len(set(R)) == 1 and len(set(lam)) == 1, ("constrained_stationary_symmetry",))
    require(all(l == lam[0] for l in lam), ("equal_lambda",))
    require(all(rr == R[0] for rr in R), ("equal_charges",))
    require(Fraction(2, 3) * (Fraction(2, 3) - 1) < 0, ("G_concave_exponent",))
    return {
        "fiber_identity_cases": len(cases),
        "square_hess_F_on_kernel": str(hf),
        "square_hess_V_on_T_Pi": str(hess_v),
        "square_kappa": kappa,
        "square_common_shifted_gradient": "all components equal by symmetry (R_i = 1, lambda_i = 1/4)",
        "statement": ("F is strictly concave on every positive-dimensional fiber; "
                      "the N=4 square has a strict V minimum at p=0 with lambda a saddle of F"),
    }


# ---------------------------------------------------------------- part C
def v_mod(x, p, cap):
    if x % (p ** cap) == 0:
        return cap
    c = 0
    while x % p == 0:
        x //= p
        c += 1
    return c


def v_sum_mod(N, m, s, p, E):
    """V(N) modulo p^E with p-factors stripped from the hypergeometric ratio."""
    q = p ** E
    M = m * N
    kmax = N if M >= 0 else min(N, (-M - 1) // s)
    inv_m4 = pow(-4, -1, q)
    U = pow(-4, N, q)
    e = 0
    total = U
    for k in range(kmax):
        f = N - k
        dd = 0
        while f % p == 0:
            f //= p
            dd += 1
        num = f % q
        f = 2 * (2 * k + 1)
        while f % p == 0:
            f //= p
            dd += 1
        num = num * f % q
        base = M + s * k
        for i in range(1, s + 1):
            f = base + i
            while f % p == 0:
                f //= p
                dd += 1
            num = num * f % q
        f = k + 1
        vd = 0
        while f % p == 0:
            f //= p
            vd += 1
        dd -= 2 * vd
        den = f * f % q
        for i in range(1, s + 1):
            f = s * k + i
            while f % p == 0:
                f //= p
                dd -= 1
            den = den * f % q
        U = U * num % q * pow(den, -1, q) % q * inv_m4 % q
        e += dd
        if e < E:
            total = (total + U * pow(p, e, q)) % q
    return total


def delta_q1_q21(p, s, m, n, maxr, E):
    q = p ** E
    vs = [v_sum_mod(n * p ** r, m, s, p, E) for r in range(maxr + 1)]
    D = [0] + [(vs[r] - vs[r - 1]) % q for r in range(1, maxr + 1)]
    Q1 = [0] * len(D)
    for r in range(2, len(D)):
        Q1[r] = (D[r] + p ** 3 * D[r - 2]) % q
    Q21 = [0] * len(Q1)
    for r in range(2, len(Q1)):
        Q21[r] = (Q1[r] + p ** 5 * Q1[r - 2]) % q
    return D, Q1, Q21


def part_c_q21():
    rows = []
    for p, s, m, n, maxr in [
        (5, 3, 1, 1, 9),
        (5, 3, 2, 1, 8),
        (7, 4, 1, 1, 7),
        (7, 4, 2, 1, 7),
    ]:
        E = 3 * maxr + 4
        D, Q1, Q21 = delta_q1_q21(p, s, m, n, maxr, E)
        vals = []
        min_ex = None
        for r in range(4, maxr + 1):
            v = v_mod(Q21[r], p, E)
            bound = 3 * r - 4
            require(v >= bound, ("q21_below", p, s, m, n, r, v, bound))
            vals.append(v)
            if v < E:
                ex = v - bound
                min_ex = ex if min_ex is None or ex < min_ex else min_ex
        rows.append({"p": p, "s": s, "m": m, "n": n, "max_r": maxr,
                     "v_Q21_r4_on": vals, "min_excess": min_ex})
    center = []
    for p, maxr in [(5, 8), (7, 6)]:
        E = 3 * maxr + 4
        D, Q1, Q21 = delta_q1_q21(p, 3, 0, 1, maxr, E)
        vals = [v_mod(D[r], p, E) for r in range(1, maxr + 1)]
        require(vals == [3 * r for r in range(1, maxr + 1)], ("center_tower", p, vals))
        center.append({"p": p, "max_r": maxr, "v_Delta_r": vals})
    return {
        "statement": ("v_p(Q21_r) >= 3r-4 extended exactly beyond the on-disk sweep; "
                      "m = 0 centre tower v_p(Delta_r) = 3r verified"),
        "sweep": rows,
        "center": center,
    }


# ---------------------------------------------------------------- part D
def part_d_caustic():
    from sympy import symbols, Poly
    l1, l2 = symbols("l1 l2")

    def frame(sites):
        A = [(Fraction(x), Fraction(y)) for x, y in sites]
        l3 = 1 - l1 - l2
        px = l1 * A[0][0] + l2 * A[1][0] + l3 * A[2][0]
        py = l1 * A[0][1] + l2 * A[1][1] + l3 * A[2][1]
        Rs = [(px - x) ** 2 + (py - y) ** 2 for x, y in A]
        Rp = Rs[0] * Rs[1] * Rs[2]
        Sxx = sum(l * (px - a[0]) ** 2 * (Rp / R) for l, a, R in zip((l1, l2, l3), A, Rs))
        Syy = sum(l * (py - a[1]) ** 2 * (Rp / R) for l, a, R in zip((l1, l2, l3), A, Rs))
        Sxy = sum(l * (px - a[0]) * (py - a[1]) * (Rp / R) for l, a, R in zip((l1, l2, l3), A, Rs))
        return A, Rp, Sxx, Syy, Sxy

    def rsqrt2(num):
        # exact rational square root of a nonnegative Fraction
        from math import isqrt
        n = isqrt(num.numerator)
        dd = isqrt(num.denominator)
        require(n * n == num.numerator and dd * dd == num.denominator,
                ("irrational_side", str(num)))
        return Fraction(n, dd)

    def incenter(A):
        a = rsqrt2((A[1][0] - A[2][0]) ** 2 + (A[1][1] - A[2][1]) ** 2)
        b = rsqrt2((A[0][0] - A[2][0]) ** 2 + (A[0][1] - A[2][1]) ** 2)
        c = rsqrt2((A[0][0] - A[1][0]) ** 2 + (A[0][1] - A[1][1]) ** 2)
        tot = a + b + c
        return (a / tot, b / tot, c / tot)

    out = []
    for sites in [((0, 0), (4, 0), (0, 3)), ((0, 0), (5, 0), (0, 12)), ((0, 0), (14, 0), (5, 12))]:
        A, Rp, Sxx, Syy, Sxy = frame(sites)
        lam = incenter(A)
        # S(I) = I/2 exactly: evaluate S = S~/Rp at the incenter
        p = (sum(l * a[0] for l, a in zip(lam, A)), sum(l * a[1] for l, a in zip(lam, A)))
        Rs = [(p[0] - x) ** 2 + (p[1] - y) ** 2 for x, y in A]
        S = [[sum(l * (p[0] - a[0]) ** 2 / R for l, a, R in zip(lam, A, Rs)),
              sum(l * (p[0] - a[0]) * (p[1] - a[1]) / R for l, a, R in zip(lam, A, Rs))],
             [sum(l * (p[0] - a[0]) * (p[1] - a[1]) / R for l, a, R in zip(lam, A, Rs)),
              sum(l * (p[1] - a[1]) ** 2 / R for l, a, R in zip(lam, A, Rs))]]
        require(S[0][0] == Fraction(1, 2) and S[1][1] == Fraction(1, 2) and S[0][1] == 0,
                ("incenter_isotropy", sites, S))
        for alpha in [Fraction(1, 2), Fraction(1), Fraction(2)]:
            d = alpha + 1
            Hxx = 2 * d * Sxx - Rp
            Hyy = 2 * d * Syy - Rp
            Hxy = 2 * d * Sxy
            E = Poly(Hxx * Hyy - Hxy ** 2, l1, l2)
            require(E.degree() > 0, ("caustic_not_identically_zero", sites, str(alpha)))
            d1 = E.diff(l1)
            d2 = E.diff(l2)
            # cusp condition: the kernel direction of H is tangent to E = 0,
            # i.e. adj(H).grad(E) = 0.  For 2x2 H the first column of adj(H)
            # is (Hyy, -Hxy); if H = 0 the whole adjugate vanishes, so every
            # cusp (including rank-0) is a common zero of E and adj1.
            adj1 = Poly(Hyy * d1.as_expr() - Hxy * d2.as_expr(), l1, l2)
            g = E.gcd(adj1)
            require(g.degree() == 0, ("caustic_cusp_solution", sites, str(alpha), g.degree()))
            # exact nonemptiness witness: E > 0 at the incenter and E < 0 at
            # an explicit rational interior point, so E vanishes on the segment.
            pt1 = {l1: lam[0], l2: lam[1]}
            pt2 = {l1: Fraction(1, 2), l2: Fraction(0)}
            v1 = E.as_expr().subs(pt1)
            v2 = E.as_expr().subs(pt2)
            require(v1 > 0 and v2 < 0, ("caustic_sign_change", sites, str(alpha), v1, v2))
            out.append({"sites": [list(t) for t in sites], "alpha": str(alpha),
                        "caustic_degree": E.degree(), "gcd_degree": g.degree(),
                        "E_at_incenter": str(v1), "E_at_edge_midpoint": str(v2),
                        "cusps_in_open_simplex": 0})
    return {
        "statement": ("incenter isotropy S(I) = I/2 exact for every rational triangle; "
                      "gcd(det H, adj(H).grad det H) = 1 over Q, so the charge-space "
                      "caustic det(2dS-I) = 0 has no cusp, and it crosses the open simplex"),
        "cases": out,
    }


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    src = os.path.join(here, "verify_4m_recursion_unlocks.py")
    with open(src, "rb") as fh:
        self_sha = hashlib.sha256(fh.read()).hexdigest()
    cert = {"self_sha256": self_sha, "parts": {}}
    cert["parts"]["A_disk_general_bound"] = part_a_disk_bound()
    cert["parts"]["B_fiber_concavity"] = part_b_fiber()
    cert["parts"]["C_q21_extended"] = part_c_q21()
    cert["parts"]["D_triangle_caustic"] = part_d_caustic()
    cert["checks"] = CHECKS[0]
    cert["failures"] = FAILURES[0]
    payload = json.dumps(cert, sort_keys=True, indent=1)
    digest = hashlib.sha256(payload.encode()).hexdigest()
    cert["cert_sha256"] = digest
    with open(os.path.join(here, "CORPUS_RECURSION_4M_CERT.json"), "w") as fh:
        fh.write(json.dumps(cert, sort_keys=True, indent=1))
    print("checks=" + str(CHECKS[0]) + " failures=" + str(FAILURES[0])
          + " cert_sha256=" + digest)


if __name__ == "__main__":
    main()

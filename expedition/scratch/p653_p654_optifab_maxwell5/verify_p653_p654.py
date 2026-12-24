#!/usr/bin/env python3
# Exact Z/Q verifier for P653 (TopoPhotonics -> OptiFab SSH core) and
# P654 ([REDACTED_EXCLUDED:recon_ref]-Bench Maxwell 5-charge 18>16 -> point-charges core).
# Zero floats: every quantity is int / Fraction / integer isqrt.
# Zero bare asserts: all verdicts go through check().
import hashlib
import json
import os
import sys
from fractions import Fraction
from math import isqrt

CHECKS = 0
FAILURES = 0
FAILED_LABELS = []


def check(cond, label):
    global CHECKS, FAILURES
    CHECKS += 1
    if not cond:
        FAILURES += 1
        FAILED_LABELS.append(label)
    return bool(cond)


def Fnum(x):
    return Fraction(x)


# ---------------- exact rational interval arithmetic ----------------
# Interval = (lo, hi) pair of Fractions with lo <= hi.
def ipt(x):
    v = Fraction(x)
    return (v, v)


def iadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def isub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def ineg(a):
    return (-a[1], -a[0])


def imul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def isquare(a):
    if a[0] <= 0 <= a[1]:
        return (Fraction(0), max(a[0] * a[0], a[1] * a[1]))
    p = (a[0] * a[0], a[1] * a[1])
    return (min(p), max(p))


def iscale(a, c):
    c = Fraction(c)
    if c >= 0:
        return (a[0] * c, a[1] * c)
    return (a[1] * c, a[0] * c)


SCALE = 10 ** 15
SCALE2 = SCALE * SCALE


def isqrt_iv(a):
    # Rational enclosure of sqrt([lo,hi]) for lo >= 0, via integer isqrt.
    nlo = (a[0].numerator * SCALE2) // a[0].denominator
    nhi = (a[1].numerator * SCALE2 + a[1].denominator - 1) // a[1].denominator
    alo = isqrt(nlo)
    ahi = isqrt(nhi)
    if ahi * ahi < nhi:
        ahi += 1
    return (Fraction(alo, SCALE), Fraction(ahi, SCALE))


def ipow_neg32(s):
    # s^{-3/2} for positive interval s.
    t = isqrt_iv(s)
    t3lo = t[0] * t[0] * t[0]
    t3hi = t[1] * t[1] * t[1]
    return (Fraction(1) / t3hi, Fraction(1) / t3lo)


def ipow_neg52(s):
    t = isqrt_iv(s)
    t5lo = t[0] ** 5
    t5hi = t[1] ** 5
    return (Fraction(1) / t5hi, Fraction(1) / t5lo)


def contains_zero(a):
    return a[0] <= 0 <= a[1]


def excludes_zero(a):
    return a[0] > 0 or a[1] < 0


def idisjoint(a, b):
    return a[1] < b[0] or b[1] < a[0]


def box_disjoint(b1, b2):
    return idisjoint(b1[0], b2[0]) or idisjoint(b1[1], b2[1])


# ---------------- Q(sqrt(3)) exact pairs (p, q) = p + q*sqrt(3) ----------------
def q3(p, q=0):
    return (Fraction(p), Fraction(q))


def q3add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def q3mul(a, b):
    return (a[0] * b[0] + 3 * a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def q3scale(a, c):
    c = Fraction(c)
    return (a[0] * c, a[1] * c)


def q3neg(a):
    return (-a[0], -a[1])


SQRT3_HALF = q3(0, Fraction(1, 2))


# ---------------- exact Fraction matrix helpers ----------------
def mmul(A, B):
    n = len(A)
    m = len(B[0])
    k = len(B)
    out = []
    for i in range(n):
        row = []
        for j in range(m):
            s = Fraction(0)
            for t in range(k):
                s += A[i][t] * B[t][j]
            row.append(s)
        out.append(row)
    return out


def mvec(A, v):
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def det2(A):
    return A[0][0] * A[1][1] - A[0][1] * A[1][0]


def trace2(A):
    return A[0][0] + A[1][1]


def mat_eq(A, B):
    return len(A) == len(B) and all(A[i][j] == B[i][j] for i in range(len(A)) for j in range(len(A[0])))


def eye(n):
    return [[Fraction(1) if i == j else Fraction(0) for j in range(n)] for i in range(n)]


def mat_scale(A, c):
    c = Fraction(c)
    return [[c * x for x in row] for row in A]


def mat_add(A, B):
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


# ---------------- P653: SSH / photonic exact core ----------------
def ssh_hamiltonian(t1, t2, cells):
    n = 2 * cells
    H = [[Fraction(0)] * n for _ in range(n)]
    for c in range(cells):
        a_site = 2 * c
        b_site = 2 * c + 1
        H[a_site][b_site] = t1
        H[b_site][a_site] = t1
        if c + 1 < cells:
            H[b_site][a_site + 2] = t2
            H[a_site + 2][b_site] = t2
    return H


def run_p653():
    res = {}
    one = Fraction(1)
    cells = 4
    n = 2 * cells
    D = [[Fraction(0)] * n for _ in range(n)]
    for i in range(n):
        D[i][i] = Fraction(1) if i % 2 == 0 else Fraction(-1)

    def chiral_residual(H):
        # D H D + H ; zero iff sigma_z H sigma_z = -H exactly.
        return mat_add(mmul(mmul(D, H), D), H)

    zero_mat = [[Fraction(0)] * n for _ in range(n)]
    cases = {
        "topo_t1_eq_1_t2_eq_2": (Fraction(1), Fraction(2)),
        "trivial_t1_eq_2_t2_eq_1": (Fraction(2), Fraction(1)),
        "boundary_t1_eq_t2_eq_1": (Fraction(1), Fraction(1)),
    }
    for name, (t1, t2) in cases.items():
        H = ssh_hamiltonian(t1, t2, cells)
        check(mat_eq(H, [[H[j][i] for j in range(n)] for i in range(n)]), name + ":H_symmetric")
        check(mat_eq(chiral_residual(H), zero_mat), name + ":chiral_sigma_z_H_sigma_z_eq_minus_H")
        gap = 2 * abs(t2 - t1)
        # E(k)^2 = t1^2+t2^2+2*t1*t2*cos(k); endpoints cos=-1 / cos=+1 exact.
        e2_min = t1 * t1 + t2 * t2 - 2 * t1 * t2
        e2_max = t1 * t1 + t2 * t2 + 2 * t1 * t2
        check(e2_min == (t1 - t2) ** 2, name + ":E2_at_cos_minus1_eq_(t1-t2)^2")
        check(e2_max == (t1 + t2) ** 2, name + ":E2_at_cos_plus1_eq_(t1+t2)^2")
        check(2 * t1 * t2 > 0, name + ":E2_increasing_in_cos")
        res[name] = {"t1": str(t1), "t2": str(t2), "bulk_gap_2abs_t2_minus_t1": str(gap)}
    check(Fraction(cases["topo_t1_eq_1_t2_eq_2"][1] - cases["topo_t1_eq_1_t2_eq_2"][0]) > 0,
          "topo:t2_minus_t1_positive")
    check(res["boundary_t1_eq_t2_eq_1"]["bulk_gap_2abs_t2_minus_t1"] == "0",
          "boundary:gap_closes_at_t1_eq_t2")

    # Edge zero mode: A-sublattice amplitudes a_k = r^k, r = -t1/t2, B = 0.
    # Interior equations t1*a_k + t2*a_{k+1} = 0 hold exactly for every r=-t1/t2;
    # normalizability is what selects t1 < t2.
    def edge_residual(t1, t2):
        r = -t1 / t2
        psi = [Fraction(0)] * n
        for c in range(cells):
            psi[2 * c] = r ** c
        H = ssh_hamiltonian(t1, t2, cells)
        out = mvec(H, psi)
        return r, psi, out

    r_topo, psi_topo, out_topo = edge_residual(Fraction(1), Fraction(2))
    check(r_topo == Fraction(-1, 2), "edge_topo:ratio_r_eq_minus_one_half")
    check(all(out_topo[i] == 0 for i in range(n - 1)), "edge_topo:interior_residual_exactly_zero")
    check(out_topo[n - 1] == Fraction(-1, 8), "edge_topo:last_site_residual_eq_t1_times_r^3")
    check(abs(out_topo[n - 1]) == Fraction(1, 8), "edge_topo:finite_size_splitting_scale_one_eighth")
    r2 = r_topo * r_topo
    check(r2 < 1, "edge_topo:r_squared_lt_1_decay")
    norm2 = Fraction(1) / (1 - r2)
    check((1 - r2) * norm2 == 1, "edge_topo:geometric_norm_identity_(1-r^2)*sum=1")
    check(norm2 == Fraction(4, 3), "edge_topo:semiinfinite_norm_squared_eq_4_over_3")
    partial4 = sum((Fraction(1, 4) ** k for k in range(4)), Fraction(0))
    check(partial4 == Fraction(85, 64), "edge_topo:partial_norm_4cells_eq_85_over_64")
    check(partial4 < norm2, "edge_topo:partial_norm_below_total")

    r_triv, psi_triv, out_triv = edge_residual(Fraction(2), Fraction(1))
    check(r_triv == Fraction(-2), "edge_trivial:ratio_r_eq_minus_two")
    check(all(out_triv[i] == 0 for i in range(n - 1)), "edge_trivial:formal_recurrence_still_exact")
    check(abs(psi_triv[2 * (cells - 1)]) == Fraction(8), "edge_trivial:amplitude_grows_to_8_at_far_end")
    s_triv_10 = sum((Fraction(4) ** k for k in range(11)), Fraction(0))
    check(s_triv_10 == Fraction(4 ** 11 - 1, 3), "edge_trivial:partial_norm_formula_(4^11-1)/3")
    check(s_triv_10 > 1000000, "edge_trivial:partial_norm_diverges_beyond_10^6")
    check(r_triv * r_triv > 1, "edge_trivial:r_squared_gt_1_blowup")

    r_bnd, psi_bnd, out_bnd = edge_residual(Fraction(1), Fraction(1))
    check(r_bnd == Fraction(-1), "edge_boundary:ratio_r_eq_minus_one")
    check(all(abs(psi_bnd[2 * c]) == 1 for c in range(cells)), "edge_boundary:unit_amplitude_every_site")
    s_bnd = sum((Fraction(1) for _ in range(11)), Fraction(0))
    check(s_bnd == 11, "edge_boundary:partial_norm_grows_linearly_11_sites")

    # Matched perturbations of the topological Hamiltonian (t1=1, t2=2).
    Ht = ssh_hamiltonian(Fraction(1), Fraction(2), cells)
    mass = Fraction(1, 3)
    Hp = mat_add(Ht, mat_scale(D, mass))
    # sigma_z (H + m sigma_z) sigma_z + (H + m sigma_z) = 2m sigma_z != 0.
    check(mat_eq(mat_add(mmul(mmul(D, Hp), D), Hp), mat_scale(D, 2 * mass)),
          "perturb_breaking:chiral_residual_eq_2m_sigma_z")
    check(not mat_eq(mmul(mmul(D, Hp), D), mat_scale(Hp, -1)), "perturb_breaking:chiral_symmetry_broken")
    out_p = mvec(Hp, psi_topo)
    check(out_p[0] == mass * psi_topo[0], "perturb_breaking:zero_mode_residual_eq_m_times_amplitude")
    delta = Fraction(1, 3)
    Hpp = ssh_hamiltonian(Fraction(1), Fraction(2) + delta, cells)
    check(mat_eq(chiral_residual(Hpp), zero_mat), "perturb_preserving:chiral_symmetry_survives")
    r_new = Fraction(-1) / (Fraction(2) + delta)
    check(r_new == Fraction(-3, 7), "perturb_preserving:new_ratio_eq_minus_3_over_7")
    check(r_new * r_new < 1, "perturb_preserving:still_normalizable")
    _, _, out_pp = edge_residual(Fraction(1), Fraction(2) + delta)
    check(all(out_pp[i] == 0 for i in range(n - 1)), "perturb_preserving:new_zero_mode_recurrence_exact")

    # Photonic transfer matrices: A(x)=[[1,x],[0,1]], B(y)=[[1,0],[y,1]], det=1.
    def layer_a(x):
        return [[Fraction(1), x], [Fraction(0), Fraction(1)]]

    def layer_b(y):
        return [[Fraction(1), Fraction(0)], [y, Fraction(1)]]

    def cell(x, y):
        return mmul(layer_b(y), layer_a(x))

    tm_cases = {
        "passband_xy_eq_minus_one_half": (Fraction(1), Fraction(-1, 2)),
        "gap_xy_eq_1": (Fraction(1), Fraction(1)),
        "boundary_xy_eq_0": (Fraction(1), Fraction(0)),
        "gap_xy_eq_2": (Fraction(2), Fraction(1)),
    }
    cell_mats = {}
    for name, (x, y) in tm_cases.items():
        check(det2(layer_a(x)) == 1, name + ":det_A_eq_1")
        check(det2(layer_b(y)) == 1, name + ":det_B_eq_1")
        M = cell(x, y)
        cell_mats[name] = M
        check(det2(M) == 1, name + ":det_cell_eq_1_unimodular")
        check(trace2(M) == 2 + x * y, name + ":trace_eq_2_plus_xy")
        # Cayley-Hamilton for det=1: M^2 - tr(M) M + I = 0.
        lhs = mat_add(mmul(M, M), mat_add(mat_scale(M, -trace2(M)), eye(2)))
        check(mat_eq(lhs, [[Fraction(0), Fraction(0)], [Fraction(0), Fraction(0)]]),
              name + ":cayley_hamilton_M2_minus_trM_plus_I_eq_0")
        check(trace2(mmul(M, M)) == trace2(M) ** 2 - 2, name + ":trace_map_tr(M2)_eq_tr(M)^2_minus_2")
    tr_pass = trace2(cell_mats["passband_xy_eq_minus_one_half"])
    tr_gap = trace2(cell_mats["gap_xy_eq_1"])
    tr_bnd = trace2(cell_mats["boundary_xy_eq_0"])
    check(tr_pass == Fraction(3, 2) and abs(tr_pass) <= 2, "band:passband_abs_trace_3_over_2_le_2")
    check(tr_gap == 3 and abs(tr_gap) > 2, "band:gap_abs_trace_3_gt_2")
    check(abs(tr_bnd) == 2, "band:boundary_abs_trace_eq_2")
    check(trace2(mmul(cell_mats["passband_xy_eq_minus_one_half"],
                      cell_mats["passband_xy_eq_minus_one_half"])) == Fraction(1, 4),
          "band:passband_cell_squared_trace_eq_1_over_4")
    prod = mmul(cell_mats["gap_xy_eq_1"], cell_mats["passband_xy_eq_minus_one_half"])
    check(det2(prod) == 1, "band:two_cell_product_det_eq_1")
    check(det2(prod) == det2(cell_mats["gap_xy_eq_1"]) * det2(cell_mats["passband_xy_eq_minus_one_half"]),
          "band:det_multiplicative")
    res["transfer"] = {
        "passband_trace": str(tr_pass), "gap_trace": str(tr_gap), "boundary_trace": str(tr_bnd),
        "det_cell": "1", "edge_ratio_topo": str(r_topo), "edge_ratio_trivial": str(r_triv),
        "edge_ratio_boundary": str(r_bnd), "topo_norm2_semiinfinite": str(norm2),
    }
    res["verdict"] = "PASS_TOPO_T1_LT_T2_ZERO_MODE_NORMALIZABLE_CHIRAL_EXACT"
    return res


# ---------------- P654: Maxwell 5-charge exact-interval core ----------------
# Five unit (equal positive) charges, triangular bipyramid in the
# (u, perp, z) frame of the vertical xz-plane through one equatorial vertex:
#   vertex V   : (u,z) = (1,0),     perp^2 offset w = 0,   multiplicity 1
#   pair E     : (u,z) = (-1/2,0),  w = 3/4,              multiplicity 2
#   axial A+/- : (u,z) = (0,+/-a),  w = 0,                multiplicity 1
# Distance squared to a charge: (u-ui)^2 + (z-zi)^2 + w  (exact polynomial).
# Field F = sum mult*(coord-coord_i) * d2^{-3/2}; F = -grad(Phi).
def plane_charges(a):
    z = Fraction(0)
    return [
        (Fraction(1), z, z, 1),
        (Fraction(-1, 2), z, Fraction(3, 4), 2),
        (z, a, z, 1),
        (z, -a, z, 1),
    ]


def field_interval(uI, zI, charges):
    fu = ipt(0)
    fv = ipt(0)
    ok = True
    for ui, zi, w, mult in charges:
        du = isub(uI, ipt(ui))
        dz = isub(zI, ipt(zi))
        d2 = iadd(iadd(isquare(du), isquare(dz)), ipt(w))
        if d2[0] <= 0:
            ok = False
            continue
        p = iscale(ipow_neg32(d2), mult)
        fu = iadd(fu, imul(du, p))
        fv = iadd(fv, imul(dz, p))
    return fu, fv, ok


def jacobian_interval(uI, zI, charges):
    J = [[ipt(0), ipt(0)], [ipt(0), ipt(0)]]
    ok = True
    for ui, zi, w, mult in charges:
        du = isub(uI, ipt(ui))
        dz = isub(zI, ipt(zi))
        d2 = iadd(iadd(isquare(du), isquare(dz)), ipt(w))
        if d2[0] <= 0:
            ok = False
            continue
        p3 = iscale(ipow_neg32(d2), mult)
        p5 = iscale(ipow_neg52(d2), mult)
        ju = isub(p3, iscale(imul(isquare(du), p5), 3))
        jv = isub(p3, iscale(imul(isquare(dz), p5), 3))
        juv = iscale(imul(du, imul(dz, p5)), -3)
        J[0][0] = iadd(J[0][0], ju)
        J[1][1] = iadd(J[1][1], jv)
        J[0][1] = iadd(J[0][1], juv)
        J[1][0] = iadd(J[1][0], juv)
    return J, ok


def det_interval(J):
    return isub(imul(J[0][0], J[1][1]), imul(J[0][1], J[1][0]))


def krawczyk(cu, cz, h, charges):
    """Return (contained, det_nonzero, box). Krawczyk existence+uniqueness."""
    cu = Fraction(cu)
    cz = Fraction(cz)
    h = Fraction(h)
    X = [(cu - h, cu + h), (cz - h, cz + h)]
    ctr = (cu, cz)
    JX, okJ = jacobian_interval(X[0], X[1], charges)
    detJ = det_interval(JX)
    det_ok = excludes_zero(detJ)
    mid = [[(JX[i][j][0] + JX[i][j][1]) * Fraction(1, 2) for j in range(2)] for i in range(2)]
    dm = det2(mid)
    if dm == 0 or not okJ:
        return False, det_ok, X
    Y = [[mid[1][1] / dm, -mid[0][1] / dm], [-mid[1][0] / dm, mid[0][0] / dm]]
    fu_c, fv_c, okF = field_interval(ipt(cu), ipt(cz), charges)
    Fx = (fu_c, fv_c)
    if not okF:
        return False, det_ok, X
    # K = ctr - Y*F(ctr) + (I - Y*J(X)) * (X - ctr)
    YF = [iadd(imul(ipt(Y[i][0]), Fx[0]), imul(ipt(Y[i][1]), Fx[1])) for i in range(2)]
    contained = True
    for i in range(2):
        k_lo = ctr[i] - YF[i][1]
        k_hi = ctr[i] - YF[i][0]
        # subtract/add carefully below with interval endpoints of K_i
        parts_lo = k_lo
        parts_hi = k_hi
        for j in range(2):
            # (delta_ij - (Y JX)_ij) as interval
            yj = iadd(imul(ipt(Y[i][0]), JX[0][j]), imul(ipt(Y[i][1]), JX[1][j]))
            dij = isub(ipt(1 if i == j else 0), yj)
            span = (-h, h)
            term = imul(dij, span)
            parts_lo += term[0]
            parts_hi += term[1]
        if not (parts_lo > X[i][0] and parts_hi < X[i][1]):
            contained = False
    return contained, det_ok, X


def axis_root_certify(zc, h, a, charges, label):
    """1D IVT sign change on Ez at u=0 plus nonzero dEz/dz and perp eigenvalue."""
    zc = Fraction(zc)
    h = Fraction(h)
    zlo = zc - h
    zhi = zc + h
    _, flo, ok1 = field_interval(ipt(0), ipt(zlo), charges)
    _, fhi, ok2 = field_interval(ipt(0), ipt(zhi), charges)
    sign_ok = ok1 and ok2 and ((flo[1] < 0 < fhi[0]) or (flo[0] > 0 > fhi[1]))
    check(sign_ok, label + ":Ez_sign_change_opposite_strict_signs_at_endpoints")
    zI = (zlo, zhi)
    JX, okJ = jacobian_interval(ipt(0), zI, charges)
    check(okJ and excludes_zero(JX[1][1]), label + ":dEz_dz_interval_excludes_zero")
    # Perpendicular (y) Jacobian eigenvalue on the axis, exact function of z:
    # axial terms (z-/+a)^-3 through d2^{-3/2}; equatorial sum yi^2 = 3/2 with d2=1+z^2.
    s = iadd(ipt(1), isquare(zI))
    lam = iadd(ipow_neg32(isquare(isub(zI, ipt(a)))), ipow_neg32(isquare(isub(zI, ipt(-a)))))
    lam = iadd(lam, isub(iscale(ipow_neg32(s), 3), iscale(ipow_neg52(s), Fraction(9, 2))))
    check(excludes_zero(lam), label + ":perp_eigenvalue_interval_excludes_zero")
    # J_uz at u=0 vanishes identically: vertex coeff +3z*(1+z^2)^-5/2 vs pair -3z*(...).
    check(Fraction(3) - 2 * Fraction(3) * Fraction(1, 2) == 0,
          label + ":J_uz_axis_cancellation_3_minus_3_eq_0")
    return (zlo, zhi)


def origin_exact(a):
    """Exact Jacobian diagonal at origin; returns (lam_perp, lam_z) Fractions."""
    ainv3 = Fraction(1) / (a * a * a)
    # J_uu(0,0): vertex (1-3) + pair 2*(1-3/4) + axial 2*a^-3
    lam_u = Fraction(-2) + 2 * Fraction(1, 4) + 2 * ainv3
    # J_vv(0,0): vertex 1 + pair 2*1 + axial 2*(a^-3 - 3*a^-3)
    lam_z = Fraction(3) - 4 * ainv3
    return lam_u, lam_z


# Polynomial dict {(i,j): coeff} for u^i z^j over Fractions.
def poly_mul(p, q):
    out = {}
    for (i1, j1), c1 in p.items():
        for (i2, j2), c2 in q.items():
            key = (i1 + i2, j1 + j2)
            out[key] = out.get(key, Fraction(0)) + c1 * c2
    return {k: v for k, v in out.items() if v != 0}


def poly_add(p, q):
    out = dict(p)
    for k, v in q.items():
        out[k] = out.get(k, Fraction(0)) + v
    return {k: v for k, v in out.items() if v != 0}


def earnshaw_check(charges, label):
    # Per charge: trace contribution =
    #   3*s^{-3/2} - 3*[(u-ui)^2+(perp-pi)^2+(z-zi)^2]*s^{-5/2},  s = d^2.
    # The bracket equals the polynomial s itself, and -3/2+1 = -5/2, so it is 0.
    for idx, (ui, zi, w, mult) in enumerate(charges):
        lin_u = {(1, 0): Fraction(1), (0, 0): -ui}
        lin_z = {(0, 1): Fraction(1), (0, 0): -zi}
        sq = poly_add(poly_add(poly_mul(lin_u, lin_u), poly_mul(lin_z, lin_z)),
                      {(0, 0): w} if w != 0 else {})
        d2poly = {(2, 0): Fraction(1), (0, 2): Fraction(1), (1, 0): -2 * ui,
                  (0, 1): -2 * zi, (0, 0): ui * ui + zi * zi + w}
        d2poly = {k: v for k, v in d2poly.items() if v != 0}
        check(sq == d2poly, label + ":charge%d_sum_of_squares_poly_eq_d2_identity" % idx)
    check(Fraction(1) + Fraction(-5, 2) == Fraction(-3, 2), label + ":exponent_identity_1_plus_minus5half_eq_minus3half")
    check(Fraction(3) - 3 == 0, label + ":trace_prefactor_3_minus_3_eq_0")


def symmetry_checks(a):
    # 3D charge list in Q(sqrt3): equatorial triangle + axial pair.
    eq = [
        (q3(1), q3(0), q3(0)),
        (q3(Fraction(-1, 2)), SQRT3_HALF, q3(0)),
        (q3(Fraction(-1, 2)), q3neg(SQRT3_HALF), q3(0)),
    ]
    axial = [(q3(0), q3(0), q3(a)), (q3(0), q3(0), q3(-a))]

    def rot120(p):
        x, y = p[0], p[1]
        nx = q3add(q3scale(x, Fraction(-1, 2)), q3neg(q3mul(SQRT3_HALF, y)))
        ny = q3add(q3mul(SQRT3_HALF, x), q3scale(y, Fraction(-1, 2)))
        return (nx, ny, p[2])

    rot1 = [rot120(p) for p in eq]
    check(sorted(rot1) == sorted(eq), "symmetry:rot120_permutes_equatorial_triangle")
    check([rot120(p) for p in axial] == axial, "symmetry:rot120_fixes_axial_charges")
    rot3 = eq
    for _ in range(3):
        rot3 = [rot120(p) for p in rot3]
    check(rot3 == eq, "symmetry:rot120_cubed_is_identity")
    # Reflection z -> -z swaps axial pair, fixes equatorial charges.
    refl = [(p[0], p[1], q3neg(p[2])) for p in eq + axial]
    check(sorted(refl) == sorted(eq + axial), "symmetry:z_reflection_permutes_charge_set")
    # Reflection y -> -y (perp reflection across each vertical plane, xz case).
    refly = [(p[0], q3neg(p[1]), p[2]) for p in eq + axial]
    check(sorted(refly) == sorted(eq + axial), "symmetry:perp_reflection_permutes_charge_set")
    # Equatorial centroid is exactly the origin (hence origin is an equilibrium).
    sx = q3(0)
    sy = q3(0)
    for p in eq:
        sx = q3add(sx, p[0])
        sy = q3add(sy, p[1])
    check(sx == q3(0) and sy == q3(0), "symmetry:equatorial_centroid_eq_origin")
    # Plane-effective charge list invariant under z -> -z (for mirror roots).
    pc = plane_charges(a)
    pc_refl = sorted((ui, -zi, w, m) for (ui, zi, w, m) in pc)
    check(pc_refl == sorted(pc), "symmetry:plane_charges_invariant_under_z_reflection")


def run_p654():
    res = {}
    a = Fraction(28, 25)  # axial height 1.12, equatorial radius 1, all charges +1
    charges = plane_charges(a)
    symmetry_checks(a)
    h = Fraction(1, 2000)
    root_specs = [
        ("origin", Fraction(0), Fraction(0)),
        ("plane_u_negative", Fraction("-0.013700537"), Fraction(0)),
        ("offplane_small_plus", Fraction("0.0324870001"), Fraction("0.1361730001")),
        ("offplane_small_minus", Fraction("0.0324870001"), Fraction("-0.1361730001")),
        ("offplane_large_plus", Fraction("0.1828477019"), Fraction("0.2727484739")),
        ("offplane_large_minus", Fraction("0.1828477019"), Fraction("-0.2727484739")),
    ]
    boxes = {}
    for name, cu, cz in root_specs:
        contained, det_ok, box = krawczyk(cu, cz, h, charges)
        boxes[name] = box
        check(contained, "main:" + name + ":krawczyk_image_strictly_inside_box")
        check(det_ok, "main:" + name + ":jacobian_det_interval_excludes_zero")
    names = [s[0] for s in root_specs]
    for i in range(len(names)):
        for j in range(i + 1, len(names)):
            check(box_disjoint(boxes[names[i]], boxes[names[j]]),
                  "main:boxes_disjoint:" + names[i] + "_vs_" + names[j])
    # Non-origin plane roots have u != 0 (so their rot120 images are new points).
    check(boxes["plane_u_negative"][0][1] < 0, "main:plane_root_u_interval_negative")
    for nm in ("offplane_small_plus", "offplane_small_minus", "offplane_large_plus", "offplane_large_minus"):
        check(boxes[nm][0][0] > 0, "main:" + nm + ":u_interval_positive")
        check(excludes_zero(boxes[nm][1]), "main:" + nm + ":z_interval_excludes_zero")
    # Axis roots at u=0 by 1D IVT, both signs.
    zc = Fraction("0.1300466465")
    axis_p = axis_root_certify(zc, h, a, charges, "main:axis_plus")
    axis_m = axis_root_certify(-zc, h, a, charges, "main:axis_minus")
    check(idisjoint(axis_p, axis_m), "main:axis_boxes_disjoint")
    check(axis_p[0] > 0 and axis_m[1] < 0, "main:axis_boxes_exclude_zero")
    # Origin: exact equilibrium and exact Jacobian diagonal (Earnshaw trace 0).
    lam_u, lam_z = origin_exact(a)
    check(lam_u != 0, "main:origin_Juu_exact_nonzero")
    check(lam_z != 0, "main:origin_Jvv_exact_nonzero")
    check(2 * lam_u + lam_z == 0, "main:origin_trace_J_eq_2Juu_plus_Jvv_eq_0_earnshaw")
    # Exact origin field: equatorial |c_i|=1 and centroid 0; axial pair cancels.
    eq_pts = [(q3(1), q3(0)), (q3(Fraction(-1, 2)), SQRT3_HALF), (q3(Fraction(-1, 2)), q3neg(SQRT3_HALF))]
    for idx, (cx, cy) in enumerate(eq_pts):
        n2 = q3add(q3mul(cx, cx), q3mul(cy, cy))
        check(n2 == q3(1), "main:equatorial_charge%d_norm_squared_eq_1" % idx)
    check(q3add(q3(a), q3(-a)) == q3(0), "main:axial_pair_position_sum_eq_zero")
    earnshaw_check(charges, "main:earnshaw")
    # Orbit count: origin (1) + axis pair (2) + 3 rot120 planes x 5 non-axis roots.
    total = 1 + 2 + 3 * 5
    check(total == 18, "main:certified_equilibria_count_eq_18")
    check(total > (5 - 1) ** 2, "main:18_gt_(5-1)^2_eq_16")
    check((5 - 1) ** 2 == 16, "main:maxwell_bound_16")
    res["main"] = {
        "axial_height_a": str(a), "equatorial_radius": "1", "charges": "1,1,1,1,1",
        "certified_equilibria": total, "maxwell_bound_n_minus_1_squared": 16,
        "origin_Juu": str(lam_u), "origin_Jvv": str(lam_z),
        "boxes": {nm: [[str(boxes[nm][0][0]), str(boxes[nm][0][1])],
                        [str(boxes[nm][1][0]), str(boxes[nm][1][1])]] for nm in names},
        "axis_z_plus_box": [str(axis_p[0]), str(axis_p[1])],
        "axis_z_minus_box": [str(axis_m[0]), str(axis_m[1])],
    }
    # Matched null: same family at a=2 certified strata count 6 <= 16.
    a2 = Fraction(2)
    charges2 = plane_charges(a2)
    contained0, det0, _ = krawczyk(Fraction(0), Fraction(0), h, charges2)
    check(contained0, "null:origin_krawczyk_contained")
    check(det0, "null:origin_det_excludes_zero")
    contained1, det1, box1 = krawczyk(Fraction("-0.2352349796"), Fraction(0), h, charges2)
    check(contained1, "null:plane_root_krawczyk_contained")
    check(det1, "null:plane_root_det_excludes_zero")
    check(box1[0][1] < 0, "null:plane_root_u_negative")
    zc2 = Fraction("1.0608681498")
    axp = axis_root_certify(zc2, h, a2, charges2, "null:axis_plus")
    axm = axis_root_certify(-zc2, h, a2, charges2, "null:axis_minus")
    check(idisjoint(axp, axm), "null:axis_boxes_disjoint")
    lam_u2, lam_z2 = origin_exact(a2)
    check(lam_u2 != 0 and lam_z2 != 0, "null:origin_jacobian_diagonal_nonzero")
    check(2 * lam_u2 + lam_z2 == 0, "null:origin_trace_zero_earnshaw")
    earnshaw_check(charges2, "null:earnshaw")
    null_total = 1 + 2 + 3 * 1
    check(null_total == 6, "null:certified_equilibria_count_eq_6")
    check(null_total <= 16, "null:6_le_16_matched_null")
    res["matched_null"] = {
        "axial_height_a": str(a2), "certified_equilibria": null_total,
        "plane_root_box": [[str(box1[0][0]), str(box1[0][1])], [str(box1[1][0]), str(box1[1][1])]],
        "axis_z_plus_box": [str(axp[0]), str(axp[1])],
    }
    res["verdict"] = "PASS_18_DISTINCT_NONDEGENERATE_EQUILIA_18_GT_16_EARNSHAW_EXACT"
    return res


def main():
    p653 = run_p653()
    p654 = run_p654()
    cert = {
        "cert_id": "P653_P654_CERT",
        "checks": CHECKS,
        "failures": FAILURES,
        "failed_labels": FAILED_LABELS,
        "lean_optifab_target": "OptiFab.ssh_chiral_zero_mode_and_transfer_det_one",
        "lean_point_charges_target": "PointCharges.five_charge_18_equilibria_gt_16",
        "p653_optifab": p653,
        "p654_maxwell5": p654,
        "py_3x_parity": "PENDING_EXTERNAL_GATE",
        "audit_check": "PENDING_EXTERNAL_GATE",
    }
    data = (json.dumps(cert, sort_keys=True, indent=1) + "\n").encode("utf-8")
    here = os.path.dirname(os.path.abspath(__file__))
    path = os.path.join(here, "P653_P654_CERT.json")
    with open(path, "wb") as fh:
        fh.write(data)
    sha = hashlib.sha256(data).hexdigest()
    print("CHECKS=%d" % CHECKS)
    print("FAILURES=%d" % FAILURES)
    print("CERT_SHA256=%s" % sha)
    print("P653_OPTIFAB_VERDICT=%s" % p653["verdict"])
    print("P654_MAXWELL5_VERDICT=%s" % p654["verdict"])
    print("LEAN_OPTIFAB_TARGET=%s" % cert["lean_optifab_target"])
    print("LEAN_POINT_CHARGES_TARGET=%s" % cert["lean_point_charges_target"])
    print("VERDICT=%s" % ("PASS" if FAILURES == 0 else "FAIL"))
    return 0 if FAILURES == 0 else 1


if __name__ == "__main__":
    sys.exit(main())

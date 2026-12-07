#!/usr/bin/env python3
"""
check_035_audit046_ramanujan_pgl2_mellin.py
Independent zero-shared-code SymPy verification for AUDIT-046 (Round 4 Arm R4-3:
symbiosis/round4/ramanujan-pgl2-mellin/).

Performs genuine non-tautological symbolic & exact checks across all 3 pillars:
  1. JSON zero-float check on `ramanujan_pgl2_mellin.py --json`.
  2. Pillar 1:
     - Symbolic SymPy proof of the consecutive-convergent cross-ratio law
       CR(C_n, C_{n+1}; C_{n+2}, C_{n+3}) == d_{n+1} d_{n+2} / (d_{n+1} d_{n+2} + a_{n+2}).
     - True matrix det(J_N(q)) (via SymPy Matrix.det, NOT cofactor recurrence) for N=10
       matching G(q), H(q) (to q^10) and R~(q) == H(q)/G(q) (to q^36), plus independent
       SymPy series checks of Rogers-Ramanujan, Cubic C~(q), Gollnitz-Gordon S~(q),
       Ramanujan quintic identity, Klein icosahedral syzygy (symbolic in u!), and
       two-oracle BigInt j(tau) == E_4^3 / Delta through q^6.
     - Fresh unseen q = 3/7 rational 4-point cross-ratio check.
  3. Pillar 2:
     - Exact symbolic Z_2 block diagonalization of T_2(z) and T_3(z) for symbolic z.
     - Exact algebraic Perron root (via SymPy CRootOf / charpoly sign changes + Descartes
       inertia of lam*W - W*A*W) verifying all 4 rational Perron brackets strictly enclose
       lambda_max.
     - Exact enumeration of ALL simple directed cycles on W=3 hard-core graph confirming
       Karp max cycle mean == 3/2 < 2 and coboundary dual validity on all allowed edges.
  4. Pillar 3 (NON-TAUTOLOGICAL analytic Mellin & Laurent proofs):
     - True symbolic Laurent expansion of sum_i w_i (-1/lam_i d/deps)^k (1/(exp(lam_i eps)-1))
       via sp.series for all 4 nets + UNSEEN 3-scale net [(5/3,1/3),(-2,2),(4/3,7)] for k=0..5.
     - True symbolic shifted-cutoff expansion (-d/deps) (exp(-alpha*eps)/(exp(eps)-1))
       proving [eps^0] == -1/12 + alpha^2/2 for arbitrary symbolic alpha.
     - True SymPy sp.integrate Mellin integrals & sp.series Taylor parity for ALL 4 RMT
       families + symbolic Mellin scale equivariance.
"""
from __future__ import annotations

import json
import subprocess
import sys
from pathlib import Path
from typing import Any

import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.ring_series import rs_mul, rs_pow, rs_series_inversion, rs_trunc

SCRIPT_PATH = Path(
    "[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round4/ramanujan-pgl2-mellin/ramanujan_pgl2_mellin.py"
)


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-046 CHECK FAILED: {msg}")


def has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_any_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(has_any_float(v) for v in obj)
    return False


def ring_coeffs(el: Any, mod: int) -> list[sp.Rational]:
    d = el.to_dict()
    return [sp.Rational(int(d[(k,)].numerator), int(d[(k,)].denominator)) if (k,) in d else sp.Integer(0) for k in range(mod)]


def verify_pillar1(p1: dict[str, Any]) -> dict[str, Any]:
    # 1. SYMBOLIC PROOF of consecutive-convergent cross-ratio law
    d0, d1, d2, d3 = sp.symbols("d0 d1 d2 d3")
    a1, a2, a3 = sp.symbols("a1 a2 a3")
    c1 = 1 / d0
    c2 = 1 / (d0 + a1 / d1)
    c3 = 1 / (d0 + a1 / (d1 + a2 / d2))
    c4 = 1 / (d0 + a1 / (d1 + a2 / (d2 + a3 / d3)))
    cr_1234 = sp.simplify(((c1 - c3) * (c2 - c4)) / ((c1 - c4) * (c2 - c3)))
    expected_cr = (d2 * d3) / (d2 * d3 + a3)
    must(sp.simplify(cr_1234 - expected_cr) == 0, f"Symbolic CR law failed: {cr_1234}")

    # Also prove for general step n via arbitrary symbolic M = [[m00,m01],[m10,m11]] in GL(2):
    m00, m01, m10, m11, dn1, dn2, an2 = sp.symbols("m00 m01 m10 m11 dn1 dn2 an2")
    y0 = m00 / m10
    y1 = m01 / m11
    u2 = 1 / dn1
    u3 = 1 / (dn1 + an2 / dn2)
    y2 = (m00 * u2 + m01) / (m10 * u2 + m11)
    y3 = (m00 * u3 + m01) / (m10 * u3 + m11)
    cr_gen = sp.simplify(((y0 - y2) * (y1 - y3)) / ((y0 - y3) * (y1 - y2)))
    must(sp.simplify(cr_gen - (dn1 * dn2) / (dn1 * dn2 + an2)) == 0, f"General GL(2) CR proof failed: {cr_gen}")

    # 2. Symbolic Klein icosahedral syzygy in symbolic u (exact polynomial identity!)
    u = sp.Symbol("u")
    T_u = 1 + 228 * u + 494 * u**2 - 228 * u**3 + u**4
    H_u = -1 + 11 * u + u**2
    F_u = 1 - 522 * u - 10005 * u**2 - 10005 * u**4 + 522 * u**5 + u**6
    must(sp.expand(T_u**3 + 1728 * u * H_u**5 - F_u**2) == 0, "Symbolic Klein syzygy failed")
    z = sp.Symbol("z")
    must(sp.simplify((z**2 - 11 * z - 1) - (-z**2 * H_u.subs(u, 1 / z))) == 0, "Symbolic Baxter identity failed")

    # 3. True Matrix.det() on 10x10 skew-tridiagonal Rogers-Ramanujan J_10(q) + fast SymPy QQ[[q]] ring_series!
    R, qr = ring("q", sp.QQ)
    q = sp.Symbol("q")
    N = 10
    J = sp.zeros(N, N)
    for k in range(N):
        J[k, k] = 1
        if k + 1 < N:
            J[k, k + 1] = q ** (k + 1)
            J[k + 1, k] = -1
    B10_expr = sp.expand(J.det())
    A10_expr = sp.expand(J[1:, 1:].det())
    B10_r = R.from_expr(B10_expr)
    A10_r = R.from_expr(A10_expr)

    mod = 36
    def poch_r(start: int, step: int, m: int) -> Any:
        acc = R.one
        deg = start
        while deg < m:
            acc = rs_mul(acc, R.one - qr**deg, qr, m)
            deg += step
        return acc

    G_den = rs_mul(poch_r(1, 5, mod), poch_r(4, 5, mod), qr, mod)
    H_den = rs_mul(poch_r(2, 5, mod), poch_r(3, 5, mod), qr, mod)
    G_r = rs_series_inversion(G_den, qr, mod)
    H_r = rs_series_inversion(H_den, qr, mod)
    RR_r = rs_mul(G_den, H_r, qr, mod)
    RR_from_J10_r = rs_mul(A10_r, rs_series_inversion(B10_r, qr, mod), qr, mod)

    G_ser = ring_coeffs(G_r, mod)
    H_ser = ring_coeffs(H_r, mod)
    must(ring_coeffs(RR_from_J10_r, mod) == ring_coeffs(RR_r, mod), "det(J_10[1:,1:])/det(J_10) != H(q)/G(q) mod q^36")
    must([int(x) for x in G_ser[:12]] == p1["rogers_ramanujan"]["G_first_12_coeffs"], "G first 12 mismatch")
    must([int(x) for x in H_ser[:12]] == p1["rogers_ramanujan"]["H_first_12_coeffs"], "H first 12 mismatch")
    # Linear lock-in B10 matches G up to q^9, first differs at q^10
    B10_c = ring_coeffs(B10_r, 12)
    must(B10_c[:10] == G_ser[:10] and B10_c[10] != G_ser[10], "B10 linear lock-in check failed")

    # 4. Ramanujan quintic identity mod q^36 via fast QQ[[q]] ring_series!
    r5 = rs_pow(RR_r, 5, qr, mod)
    r5_inv = rs_series_inversion(r5, qr, mod)
    lhs_q = rs_trunc(r5_inv - 11 * qr - rs_mul(qr**2, r5, qr, mod), qr, mod)
    f1_6 = rs_pow(poch_r(1, 1, mod), 6, qr, mod)
    f5_6 = rs_pow(poch_r(5, 5, mod), 6, qr, mod)
    rhs_q = rs_mul(f1_6, rs_series_inversion(f5_6, qr, mod), qr, mod)
    must(ring_coeffs(lhs_q, mod) == ring_coeffs(rhs_q, mod), "Independent SymPy quintic identity failed mod q^36")

    # j(tau) = T(u)^3 / (- R~^5 H(u)^5) vs E4^3 / Delta through q^16 (coeffs q^-1..q^14)
    j_mod = 16
    r5_j = rs_trunc(r5, qr, j_mod)
    u_j = rs_mul(qr, r5_j, qr, j_mod)
    u2 = rs_mul(u_j, u_j, qr, j_mod)
    u3 = rs_mul(u2, u_j, qr, j_mod)
    u4 = rs_mul(u2, u2, qr, j_mod)
    Tu_j = R.one + 228 * u_j + 494 * u2 - 228 * u3 + u4
    Hu_j = -R.one + 11 * u_j + u2
    qj_rr = rs_mul(rs_pow(Tu_j, 3, qr, j_mod), rs_series_inversion(-rs_mul(r5_j, rs_pow(Hu_j, 5, qr, j_mod), qr, j_mod), qr, j_mod), qr, j_mod)
    e4_j = R.one + sum(int(240 * sp.divisor_sigma(n, 3)) * qr**n for n in range(1, j_mod))
    delta_q_j = rs_pow(poch_r(1, 1, j_mod), 24, qr, j_mod)
    qj_mod = rs_mul(rs_pow(e4_j, 3, qr, j_mod), rs_series_inversion(delta_q_j, qr, j_mod), qr, j_mod)
    must(ring_coeffs(qj_rr, j_mod) == ring_coeffs(qj_mod, j_mod), "j(tau) RR vs E4^3/Delta mismatch mod q^16")
    must([int(x) for x in ring_coeffs(qj_rr, 8)] == p1["rogers_ramanujan"]["j_tau_coeffs_q_neg1_to_q6"], "j(tau) JSON mismatch")

    # 5. Cubic C~(q) and Gollnitz-Gordon S~(q) via true Matrix.det() on J_10 / J_8 mod q^36
    J_cub = sp.zeros(10, 10)
    for k in range(10):
        J_cub[k, k] = 1
        if k + 1 < 10:
            J_cub[k, k + 1] = q ** (k + 1) + q ** (2 * (k + 1))
            J_cub[k + 1, k] = -1
    cub_det_r = rs_mul(R.from_expr(sp.expand(J_cub[1:, 1:].det())), rs_series_inversion(R.from_expr(sp.expand(J_cub.det())), qr, mod), qr, mod)
    cub_prod_r = rs_mul(
        rs_mul(poch_r(1, 6, mod), poch_r(5, 6, mod), qr, mod),
        rs_series_inversion(rs_pow(poch_r(3, 6, mod), 2, qr, mod), qr, mod),
        qr,
        mod,
    )
    must(ring_coeffs(cub_det_r, mod) == ring_coeffs(cub_prod_r, mod), "Cubic CF J_10 det != product mod q^36")
    must([int(x) for x in ring_coeffs(cub_prod_r, 10)] == p1["ramanujan_cubic"]["first_10_coeffs"], "Cubic first 10 mismatch")

    J_gg = sp.zeros(8, 8)
    for k in range(8):
        J_gg[k, k] = 1 + q ** (2 * k + 1)
        if k + 1 < 8:
            J_gg[k, k + 1] = q ** (2 * (k + 1))
            J_gg[k + 1, k] = -1
    gg_det_r = rs_mul(R.from_expr(sp.expand(J_gg[1:, 1:].det())), rs_series_inversion(R.from_expr(sp.expand(J_gg.det())), qr, mod), qr, mod)
    gg_prod_r = rs_mul(
        rs_mul(poch_r(1, 8, mod), poch_r(7, 8, mod), qr, mod),
        rs_series_inversion(rs_mul(poch_r(3, 8, mod), poch_r(5, 8, mod), qr, mod), qr, mod),
        qr,
        mod,
    )
    must(ring_coeffs(gg_det_r, mod) == ring_coeffs(gg_prod_r, mod), "GG CF J_8 det != product mod q^36")
    must([int(x) for x in ring_coeffs(gg_prod_r, 10)] == p1["gollnitz_gordon"]["first_10_coeffs"], "GG first 10 mismatch")

    # 6. Fresh UNSEEN q = 3/7 rational consecutive-convergent CR check on RR
    q_unseen = sp.Rational(3, 7)
    def rr_conv(depth: int, qv: sp.Rational) -> sp.Rational:
        s = sp.Integer(1)
        for k in range(depth - 2, -1, -1):
            s = 1 + (qv ** (k + 1)) / s
        return 1 / s
    c_u = [rr_conv(n, q_unseen) for n in (2, 3, 4, 5)]
    cr_u = ((c_u[0] - c_u[2]) * (c_u[1] - c_u[3])) / ((c_u[0] - c_u[3]) * (c_u[1] - c_u[2]))
    must(cr_u == 1 / (1 + q_unseen**4), f"Unseen q=3/7 RR CR failed: {cr_u}")

    return {
        "symbolic_consec_cr_law_proved": True,
        "symbolic_klein_syzygy_and_baxter_proved": True,
        "true_matrix_det_RR_Cubic_GG_mod_q36_verified": True,
        "j_tau_two_oracle_mod_q16_verified": True,
        "unseen_q_3_7_cr_exact": str(cr_u),
    }


def symmetric_inertia_descartes(M: sp.Matrix) -> tuple[int, int, int]:
    x = sp.Symbol("_x")
    coeffs = sp.Poly(M.charpoly(x).as_expr(), x, domain="QQ").all_coeffs()
    n_zero = 0
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
        n_zero += 1
    def sc(seq: list[sp.Rational]) -> int:
        nz = [1 if c > 0 else -1 for c in seq if c != 0]
        return sum(1 for a, b in zip(nz, nz[1:]) if a * b < 0)
    n_pos = sc(coeffs)
    deg = len(coeffs) - 1
    n_neg = sc([c * ((-1) ** (deg - i)) for i, c in enumerate(coeffs)])
    must(n_pos + n_zero + n_neg == M.rows, "Descartes sum mismatch")
    return (n_pos, n_zero, n_neg)


def verify_pillar2(p2: dict[str, Any]) -> dict[str, Any]:
    # 1. Exact SYMBOLIC Z_2 block diagonalization for arbitrary symbolic z
    z = sp.Symbol("z")
    T2 = sp.Matrix([[1, z, z], [1, 0, z], [1, z, 0]])
    Q2 = sp.Matrix([[1, 0, 0], [0, 1, 1], [0, 1, -1]])
    B2 = sp.Matrix([[1, 2 * z, 0], [1, z, 0], [0, 0, -z]])
    must(sp.simplify(T2 * Q2 - Q2 * B2) == sp.zeros(3, 3), "Symbolic W=2 Z2 block failed")

    st3 = [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 0, 1)]
    T3 = sp.Matrix(5, 5, lambda i, j: z ** sum(st3[j]) if all(st3[i][r] * st3[j][r] == 0 for r in range(3)) else 0)
    Q3 = sp.Matrix([
        [1, 0, 0, 0, 0],
        [0, 0, 0, 1, 1],
        [0, 1, 0, 0, 0],
        [0, 0, 0, 1, -1],
        [0, 0, 1, 0, 0],
    ])
    B3 = sp.Matrix([
        [1, z, z**2, 2 * z, 0],
        [1, 0, z**2, 2 * z, 0],
        [1, z, 0, 0, 0],
        [1, z, 0, z, 0],
        [0, 0, 0, 0, -z],
    ])
    must(sp.simplify(T3 * Q3 - Q3 * B3) == sp.zeros(5, 5), "Symbolic W=3 Z2 block failed")

    # 2. Independent algebraic Perron root & Descartes inertia check on all 4 brackets
    def build_hc_transfer(w: int, zv: sp.Rational) -> tuple[sp.Matrix, sp.Matrix]:
        sts = [tuple((m >> i) & 1 for i in range(w)) for m in range(1 << w) if (m & (m >> 1)) == 0]
        m = len(sts)
        Wmat = sp.diag(*[zv ** sum(s) for s in sts])
        Amat = sp.Matrix(m, m, lambda i, j: 1 if all(sts[i][r] * sts[j][r] == 0 for r in range(w)) else 0)
        return Wmat, Amat

    x = sp.Symbol("_lam")
    perron_checks: list[dict[str, Any]] = []
    for br in p2["exact_perron_brackets"]:
        w = br["width"]
        zv = sp.Rational(br["fugacity_z"])
        lo = sp.Rational(br["lower_exact"])
        hi = sp.Rational(br["upper_exact"])
        Wmat, Amat = build_hc_transfer(w, zv)
        Tmat = Amat * Wmat
        # Exact largest real eigenvalue via CRootOf
        poly = sp.Poly(Tmat.charpoly(x).as_expr(), x, domain="QQ")
        roots = sp.real_roots(poly)
        lam_max = max(roots)
        must(lo < lam_max < hi, f"Perron root {lam_max.evalf()} not inside ({lo}, {hi}) for W={w}, z={zv}")
        in_lo = symmetric_inertia_descartes(lo * Wmat - Wmat * Amat * Wmat)
        in_hi = symmetric_inertia_descartes(hi * Wmat - Wmat * Amat * Wmat)
        must(list(in_lo) == br["inertia_at_lower"], f"Inertia lo mismatch W={w}, z={zv}")
        must(list(in_hi) == br["inertia_at_upper"], f"Inertia hi mismatch W={w}, z={zv}")
        perron_checks.append({"W": w, "z": str(zv), "strict_enclosure": True})

    # 3. Exhaustive enumeration of ALL simple directed cycles on W=3 hard-core graph
    adj: dict[int, list[int]] = {
        i: [j for j in range(5) if all(st3[i][r] * st3[j][r] == 0 for r in range(3))]
        for i in range(5)
    }
    cycle_means: list[sp.Rational] = []
    def dfs(start: int, cur: int, path: list[int]) -> None:
        for nxt in adj[cur]:
            if nxt == start:
                mean = sp.Rational(sum(sum(st3[v]) for v in path), len(path))
                cycle_means.append(mean)
            elif nxt > start and nxt not in path:
                dfs(start, nxt, path + [nxt])
    for s in range(5):
        dfs(s, s, [s])
    max_cycle_mean = max(cycle_means)
    must(max_cycle_mean == sp.Rational(3, 2), f"W=3 Karp max cycle mean={max_cycle_mean}")
    phi3 = [sp.Rational(v) for v in p2["tropical_cochain_peeling_w3"]["peeled_potential_phi"]]
    max_peeled = max(
        sp.Rational(sum(st3[j])) + phi3[j] - phi3[i]
        for i in range(5) for j in adj[i]
    )
    must(max_peeled == sp.Rational(3, 2), f"W=3 peeled max={max_peeled}")

    return {
        "symbolic_Z2_blocks_W2_W3_proved": True,
        "all_4_perron_brackets_exact_CRootOf_and_Descartes": perron_checks,
        "w3_all_simple_cycles_count": len(cycle_means),
        "w3_karp_max_cycle_mean": str(max_cycle_mean),
    }


def verify_pillar3(p3: dict[str, Any]) -> dict[str, Any]:
    # 1. Independent SymPy Bernoulli & Shift Anomaly (k=0..8)
    b_sp = [sp.bernoulli(m) for m in range(13)]
    # SymPy uses B_1 = +1/2 by default? Check! In SymPy sp.bernoulli(1) == 1/2, zeta(-k) = -B_{k+1}/(k+1) for k>=0!
    must(sp.bernoulli(1) == sp.Rational(1, 2), "Unexpected SymPy bernoulli(1) convention")
    # Convert to B_1^- = -1/2 to compare JSON B0..B10
    b_minus = [sp.Rational(-1, 2) if i == 1 else b_sp[i] for i in range(11)]
    must([str(x) for x in b_minus] == p3["bernoulli_B0_to_B10"], "Bernoulli B0..B10 mismatch")

    for k in range(9):
        zk = sp.zeta(-k)
        lhs = sum(sp.binomial(k, j) * sp.zeta(-j) for j in range(k + 1)) - (zk - 1)
        must(sp.simplify(lhs - sp.Rational(1, k + 1)) == 0, f"Shift anomaly failed at k={k}")

    # 2. TRUE SYMBOLIC LAURENT SERIES via sp.series for all 4 nets + UNSEEN 3-scale net (k=0..5)!
    eps = sp.Symbol("eps", positive=True)
    nets: dict[str, list[tuple[sp.Rational, sp.Rational]]] = {
        "net1_bare_exp": [(sp.Rational(1), sp.Rational(1))],
        "net2_scaled_7_3": [(sp.Rational(1), sp.Rational(7, 3))],
        "net3_flat_top_2scale": [(sp.Rational(2), sp.Rational(1)), (sp.Rational(-1), sp.Rational(2))],
        "net4_3scale_rational": [
            (sp.Rational(3, 2), sp.Rational(1, 2)),
            (sp.Rational(-1), sp.Rational(3)),
            (sp.Rational(1, 2), sp.Rational(5)),
        ],
        "unseen_net5": [
            (sp.Rational(5, 3), sp.Rational(1, 3)),
            (sp.Rational(-2), sp.Rational(2)),
            (sp.Rational(4, 3), sp.Rational(7)),
        ],
    }
    must(sum(w for w, _ in nets["unseen_net5"]) == 1, "unseen_net5 not normalized")

    # Compute genuine Laurent series of G(eps) = sum_{n>=1} exp(-lam*eps*n) = 1/(exp(lam*eps)-1)
    # and apply (-1/lam d/deps)^k directly!
    k1_poles_sympy: dict[str, str] = {}
    for k in range(6):
        zk = sp.zeta(-k)
        for name, terms in nets.items():
            # Build generating function directly: sum_i w_i * (-1/lam_i d/deps)^k (1/(exp(lam_i*eps)-1))
            expr = sp.Integer(0)
            for w, lam in terms:
                # Differentiate with respect to x = lam*eps then substitute
                x = sp.Symbol("x")
                base = sp.series(1 / (sp.exp(x) - 1), x, 0, k + 3).removeO()
                dk = sp.diff(base, x, k) * ((-1) ** k)
                expr += w * dk.subs(x, lam * eps)
            laurent = sp.expand(expr)
            const_term = sp.simplify(laurent.coeff(eps, 0))
            pole_term = sp.simplify(laurent.coeff(eps, -(k + 1)))
            must(const_term == zk, f"Laurent eps^0 mismatch k={k}, net={name}: {const_term} vs {zk}")
            if k == 1:
                k1_poles_sympy[name] = str(pole_term)

    # Match JSON k=1 poles
    k1_json = p3["regulator_net_equalizer"]["k1_table"]["poles_eps_neg_k1"]
    for nm in ("net1_bare_exp", "net2_scaled_7_3", "net3_flat_top_2scale", "net4_3scale_rational"):
        must(k1_poles_sympy[nm] == k1_json[nm], f"k=1 pole mismatch for {nm}: {k1_poles_sympy[nm]} vs {k1_json[nm]}")

    # 3. TRUE SYMBOLIC SHIFTED-CUTOFF BREAKAGE for arbitrary symbolic alpha at k=1!
    alpha = sp.Symbol("alpha")
    # sum_{n>=1} n * exp(-eps*(n + alpha)) = exp(-alpha*eps) * (-d/deps)(1/(exp(eps)-1))
    f1_eps = sp.diff(sp.series(1 / (sp.exp(eps) - 1), eps, 0, 5).removeO(), eps, 1) * (-1)
    shifted_series = sp.series(sp.exp(-alpha * eps) * f1_eps, eps, 0, 2).removeO()
    shifted_const_sym = sp.simplify(sp.expand(shifted_series).coeff(eps, 0))
    must(
        sp.simplify(shifted_const_sym - (sp.Rational(-1, 12) + alpha**2 / 2)) == 0,
        f"Symbolic shifted cutoff const failed: {shifted_const_sym}",
    )

    # 4. TRUE NON-TAUTOLOGICAL SYMPY MELLIN INTEGRALS (sp.integrate) + sp.series for ALL 4 RMT families!
    x_pos = sp.Symbol("x", positive=True)
    # Family 1: exp(-x), phi(n)=1 -> M{f}(s) = Gamma(s)
    # Family 2: (1+x)^(-3/2), phi(n)=Gamma(n+3/2)/Gamma(3/2) -> M{f}(s) = Gamma(s)*Gamma(3/2-s)/Gamma(3/2) at s=1
    # Family 3: (1-exp(-x))/x, phi(n)=1/(n+1) -> M{f}(s) = Gamma(s)/(1-s) at s=1/2
    # Family 4: exp(-7x/3), phi(n)=(7/3)^n -> M{f}(s) = (7/3)^(-s) * Gamma(s) at s=1,2,3
    rmt_integral_tests = [
        ("exp_neg_x", sp.exp(-x_pos), lambda s: sp.Integer(1), sp.Rational(3, 2)),
        ("binomial_1_plus_x_neg_3_2", (1 + x_pos) ** sp.Rational(-3, 2), lambda s: sp.gamma(s + sp.Rational(3, 2)) / sp.gamma(sp.Rational(3, 2)), sp.Rational(1, 2)),
        ("sinc_exp_1_minus_exp_over_x", (1 - sp.exp(-x_pos)) / x_pos, lambda s: sp.Rational(1, 1) / (s + 1), sp.Rational(1, 2)),
        ("scaled_exp_neg_7_3_x", sp.exp(-sp.Rational(7, 3) * x_pos), lambda s: sp.Rational(7, 3) ** s, sp.Rational(3, 2)),
    ]
    for fname, fx, phi_sym, s_val in rmt_integral_tests:
        # Actual Mellin integral!
        mellin_int = sp.simplify(sp.integrate(x_pos ** (s_val - 1) * fx, (x_pos, 0, sp.oo)))
        rmt_pred = sp.simplify(sp.gamma(s_val) * phi_sym(-s_val))
        must(sp.simplify(mellin_int - rmt_pred) == 0, f"True Mellin integral RMT failed for {fname}: {mellin_int} vs {rmt_pred}")
        # Actual Taylor series vs (-1)^n/n! * phi(n) for n=0..9!
        t_ser = sp.series(fx, x_pos, 0, 10).removeO()
        t_poly = sp.Poly(sp.expand(t_ser), x_pos)
        for n in range(10):
            expected_c = sp.simplify(((-1) ** n / sp.factorial(n)) * phi_sym(n))
            actual_c = sp.Rational(t_poly.nth(n))
            must(actual_c == expected_c, f"Taylor coeff mismatch {fname} n={n}: {actual_c} vs {expected_c}")

    # True symbolic Mellin scale equivariance via sp.integrate!
    lam_pos = sp.Symbol("lam_pos", positive=True)
    for s_int in (1, 2, 3):
        lhs_m = sp.integrate(x_pos ** (s_int - 1) * sp.exp(-lam_pos * x_pos), (x_pos, 0, sp.oo))
        rhs_m = lam_pos ** (-s_int) * sp.integrate(x_pos ** (s_int - 1) * sp.exp(-x_pos), (x_pos, 0, sp.oo))
        must(sp.simplify(lhs_m - rhs_m) == 0, f"True Mellin scale equivariance failed at s={s_int}")

    return {
        "true_laurent_5_nets_k0_to_5_verified": True,
        "unseen_net5_k1_pole": k1_poles_sympy["unseen_net5"],
        "symbolic_shifted_cutoff_alpha_proved": True,
        "true_sympy_mellin_integrals_4_families_verified": True,
        "true_sympy_mellin_scale_equivariance_verified": True,
    }


def main() -> None:
    proc = subprocess.run(
        [sys.executable, "-I", "-B", str(SCRIPT_PATH), "--json"],
        capture_output=True,
        text=True,
        check=True,
    )
    data = json.loads(proc.stdout)
    must(not has_any_float(data), "Float detected in ramanujan_pgl2_mellin.py --json output!")
    must(data["honest_novelty_class"] == "N1", "Unexpected honest_novelty_class")

    r1 = verify_pillar1(data["pillar_1_continued_fractions_pgl2_schur"])
    r2 = verify_pillar2(data["pillar_2_hardcore_transfer_inertia_peeling"])
    r3 = verify_pillar3(data["pillar_3_ramanujan_master_mellin_summation"])

    out = {
        "audit": "AUDIT-046",
        "zero_floats_in_json": True,
        "pillar_1": r1,
        "pillar_2": r2,
        "pillar_3": r3,
        "verdict": "ALL_INDEPENDENT_SYMBOLIC_AND_EXACT_CHECKS_PASSED",
    }
    print(json.dumps(out, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

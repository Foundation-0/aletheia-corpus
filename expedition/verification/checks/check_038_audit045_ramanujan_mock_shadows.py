#!/usr/bin/env python3
"""
check_038_audit045_ramanujan_mock_shadows.py
Independent zero-shared-code SymPy + literal partition-enumeration + 3-lab anchor
verification for AUDIT-045 (Round 4 Arm R4-2: symbiosis/round4/ramanujan-mock-shadows/).
"""
from __future__ import annotations

import json
import random
import subprocess
from pathlib import Path
from typing import Any

import sympy as sp
from sympy.polys.rings import ring
from sympy.polys.ring_series import rs_diff, rs_mul, rs_pow, rs_series_inversion, rs_trunc

DIR = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round4/ramanujan-mock-shadows")
CERT_PATH = DIR / "ramanujan_mock_shadows_certificate.json"
REPOS_ROOT = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/symbiosis/round3/repos")


def must(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"AUDIT-045 CHECK FAILED: {msg}")


def has_any_float(obj: Any) -> bool:
    if isinstance(obj, float):
        return True
    if isinstance(obj, dict):
        return any(has_any_float(v) for v in obj.values())
    if isinstance(obj, list):
        return any(has_any_float(v) for v in obj)
    return False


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


def to_list_qq(el: Any, n: int) -> list[sp.Rational]:
    d = el.to_dict()
    return [sp.Rational(int(d[(k,)].numerator), int(d[(k,)].denominator)) if (k,) in d else sp.Integer(0) for k in range(n)]


def euler_witt_mobius_sympy(seq: list[int], max_n: int) -> tuple[list[sp.Rational], list[sp.Rational]]:
    """Independent Euler-Witt transform via SymPy ring_series log-derivative (q A'/A)
    followed by explicit Mobius inversion b_n = (1/n) sum_{d|n} mu(n/d) c_d!
    """
    R, qr = ring("q", sp.QQ)
    mod = max_n + 1
    a0 = sp.Rational(seq[0])
    A = sum(sp.Rational(seq[k]) / a0 * qr**k for k in range(mod))
    dA = rs_diff(A, qr)
    logd = rs_mul(qr * dA, rs_series_inversion(A, qr, mod), qr, mod)
    c_all = to_list_qq(logd, mod)
    c = c_all[1:]  # c_1 .. c_{max_n}
    b: list[sp.Rational] = []
    for n in range(1, max_n + 1):
        s = sum(sp.mobius(n // d) * c[d - 1] for d in sp.divisors(n))
        b.append(sp.Rational(s, n))
    return b, c


def hankel_sp(seq: list[Any], m: int, shift: int = 0) -> sp.Matrix:
    return sp.Matrix(m, m, lambda i, j: sp.Rational(seq[i + j + shift]))


def verify_part1_and_part2(p1: dict[str, Any], p2: dict[str, Any]) -> dict[str, Any]:
    R, qr = ring("q", sp.QQ)
    N = 52

    def poch_r(sgn: int, start: int, step: int, cnt: int | None) -> Any:
        acc = R.one
        k = 0
        while True:
            if cnt is not None and k >= cnt:
                break
            e = start + k * step
            if e >= N:
                break
            acc = rs_mul(acc, R.one - sgn * qr**e, qr, N)
            k += 1
        return acc

    eta1 = poch_r(1, 1, 1, None)
    eta2 = poch_r(1, 2, 2, None)
    neg_q = poch_r(-1, 1, 1, None)
    crank_m1 = rs_mul(eta1, rs_series_inversion(rs_pow(neg_q, 2, qr, N), qr, N), qr, N)
    theta3_c = [1] + [2 if sp.integer_nthroot(k, 2)[1] else 0 for k in range(1, N)]
    theta4_c = [1] + [(2 if (sp.integer_nthroot(k, 2)[0] % 2 == 0) else -2) if sp.integer_nthroot(k, 2)[1] else 0 for k in range(1, N)]
    pt_c = [1] + [1 if sp.integer_nthroot(k, 2)[1] else 0 for k in range(1, N)]

    # Build 3rd-order f, psi, phi, omega, nu, chi; 5th-order f0, psi0; 7th-order F0, F1, F2 via ring_series
    m3_f = R.zero
    m3_psi = R.zero
    m3_phi = R.zero
    m3_omega = R.zero
    m3_nu = R.zero
    m3_chi = R.zero
    m5_f0 = R.zero
    m5_psi0 = R.zero
    m7_F0 = R.zero
    m7_F1 = R.zero
    m7_F2 = R.zero

    for n in range(N):
        sq = n * n
        if sq < N:
            df = poch_r(-1, 1, 1, n)
            m3_f = rs_trunc(m3_f + rs_mul(qr**sq, rs_series_inversion(rs_pow(df, 2, qr, N), qr, N), qr, N), qr, N)
            m3_phi = rs_trunc(m3_phi + rs_mul(qr**sq, rs_series_inversion(poch_r(-1, 2, 2, n), qr, N), qr, N), qr, N)
            m3_chi = rs_trunc(m3_chi + rs_mul(qr**sq, rs_mul(df, rs_series_inversion(poch_r(-1, 3, 3, n), qr, N), qr, N), qr, N), qr, N)
            if n >= 1:
                m3_psi = rs_trunc(m3_psi + rs_mul(qr**sq, rs_series_inversion(poch_r(1, 1, 2, n), qr, N), qr, N), qr, N)
                m7_F1 = rs_trunc(m7_F1 + rs_mul(qr**sq, rs_series_inversion(poch_r(1, n, 1, n), qr, N), qr, N), qr, N)
            m5_f0 = rs_trunc(m5_f0 + rs_mul(qr**sq, rs_series_inversion(df, qr, N), qr, N), qr, N)
            m7_F0 = rs_trunc(m7_F0 + rs_mul(qr**sq, rs_series_inversion(poch_r(1, n + 1, 1, n), qr, N), qr, N), qr, N)
        e_nu = n * n + n
        if e_nu < N:
            m3_nu = rs_trunc(m3_nu + rs_mul(qr**e_nu, rs_series_inversion(poch_r(-1, 1, 2, n + 1), qr, N), qr, N), qr, N)
            m7_F2 = rs_trunc(m7_F2 + rs_mul(qr**e_nu, rs_series_inversion(poch_r(1, n + 1, 1, n + 1), qr, N), qr, N), qr, N)
        e_om = 2 * n * n + 2 * n
        if e_om < N:
            dom = poch_r(1, 1, 2, n + 1)
            m3_omega = rs_trunc(m3_omega + rs_mul(qr**e_om, rs_series_inversion(rs_pow(dom, 2, qr, N), qr, N), qr, N), qr, N)
        e_t1 = (n + 1) * (n + 2) // 2
        if e_t1 < N:
            m5_psi0 = rs_trunc(m5_psi0 + rs_mul(qr**e_t1, poch_r(-1, 1, 1, n), qr, N), qr, N)

    f_c = [int(x) for x in to_list_qq(m3_f, N)]
    psi_c = [int(x) for x in to_list_qq(m3_psi, N)]
    phi_c = [int(x) for x in to_list_qq(m3_phi, N)]
    om_c = [int(x) for x in to_list_qq(m3_omega, N)]
    nu_c = [int(x) for x in to_list_qq(m3_nu, N)]
    chi_c = [int(x) for x in to_list_qq(m3_chi, N)]
    f0_c = [int(x) for x in to_list_qq(m5_f0, N)]
    psi0_c = [int(x) for x in to_list_qq(m5_psi0, N)]
    F0_c = [int(x) for x in to_list_qq(m7_F0, N)]
    F1_c = [int(x) for x in to_list_qq(m7_F1, N)]
    F2_c = [int(x) for x in to_list_qq(m7_F2, N)]
    cr_c = [int(x) for x in to_list_qq(crank_m1, N)]

    # Match Part 1 first-12 samples & Watson + Appell-Lerch identities
    s12 = p1["sample_coeffs_first_12"]
    must(f_c[:12] == s12["m3_f"], "m3_f first 12 mismatch")
    must(om_c[:12] == s12["m3_omega"], "m3_omega first 12 mismatch")
    must(f0_c[:12] == s12["m5_f0"], "m5_f0 first 12 mismatch")
    must(F0_c[:12] == s12["m7_F0"] and F1_c[:12] == s12["m7_F1"] and F2_c[:12] == s12["m7_F2"], "m7 first 12 mismatch")
    must(cr_c[:12] == s12["crank_neg1"], "crank_neg1 first 12 mismatch")

    psi_neg = [psi_c[i] * ((-1) ** i) for i in range(N)]
    phi_neg = [phi_c[i] * ((-1) ** i) for i in range(N)]
    must([f_c[i] + 4 * psi_neg[i] for i in range(N)] == cr_c, "f + 4*psi(-q) != crank(-1)")
    must([2 * phi_neg[i] - f_c[i] for i in range(N)] == cr_c, "2*phi(-q) - f != crank(-1)")

    # Bilateral Appell-Lerch for (q;q)_inf f(q) via ring_series geometric series 1/(1+q^n)
    al_f = R.one
    n = 1
    while n * (3 * n + 1) // 2 < N:
        e = n * (3 * n + 1) // 2
        al_f = rs_trunc(al_f + (4 * ((-1) ** n)) * rs_mul(qr**e, rs_series_inversion(R.one + qr**n, qr, N), qr, N), qr, N)
        n += 1
    must(to_list_qq(rs_mul(eta1, m3_f, qr, N), N) == to_list_qq(al_f, N), "Appell-Lerch (q;q) f(q) failed")

    # Law-3 refutation: theta3 vs partial_theta & partition Turan s=25..67 via SymPy sp.partition!
    must(hankel_sp(theta3_c, 12, 1) == 2 * hankel_sp(pt_c, 12, 1), "theta3 vs partial_theta H12^(1) ratio 2 failed")
    must(all(int(sp.partition(s)) * int(sp.partition(s + 2)) - int(sp.partition(s + 1)) ** 2 < 0 for s in range(25, 68)), "Turan negativity s=25..67 failed")

    # Tier 2: Independent Mobius Euler-Witt Hankel ranks (saturation vs growth + shadow cancellation + unseen shuffle!)
    eta1_c = [int(x) for x in to_list_qq(eta1, N)]
    cancel_nu_om = [nu_c[i] + (om_c[(i - 1) // 2] if (i >= 1 and (i - 1) % 2 == 0) else 0) for i in range(N)]
    cancel_4chi_f = [4 * chi_c[i] - f_c[i] for i in range(N)]
    cancel_f0_2psi0 = [f0_c[i] + 2 * psi0_c[i] * ((-1) ** i) for i in range(N)]
    double_f_psi = [f_c[i] - 4 * psi_neg[i] for i in range(N)]

    expected_ew = [
        ("eta1", eta1_c, 1, 1),
        ("theta4", theta4_c, 2, 2),
        ("theta3", theta3_c, 3, 3),
        ("m3_cancel_f_plus_4psi_neg", cr_c, 2, 2),
        ("m3_cancel_nu_plus_q_om_q2", cancel_nu_om, 4, 4),
        ("m3_cancel_4chi_minus_f", cancel_4chi_f, 5, 5),
        ("m5_cancel_f0_plus_2psi0_neg", cancel_f0_2psi0, 6, 6),
        ("m3_f", f_c, 10, 14),
        ("partial_theta", pt_c, 10, 14),
        ("m3_double_f_minus_4psi_neg", double_f_psi, 10, 14),
    ]
    for nm, seq, rk10_exp, rk14_exp in expected_ew:
        b_seq, _ = euler_witt_mobius_sympy(seq, 32)
        rk10 = hankel_sp(b_seq, 10).rank()
        rk14 = hankel_sp(b_seq, 14).rank()
        must(rk10 == rk10_exp and rk14 == rk14_exp, f"EW rank mismatch {nm}: ({rk10},{rk14}) vs ({rk10_exp},{rk14_exp})")

    # Unseen-seed CS-11 null shuffle of theta3 breaks saturation (3 -> non-saturating!)
    rng_u = random.Random(999888777)
    shuf_th3 = [theta3_c[0]] + rng_u.sample(theta3_c[1:40], 39) + theta3_c[40:]
    b_shuf, _ = euler_witt_mobius_sympy(shuf_th3, 32)
    rk_shuf_10, rk_shuf_14 = hankel_sp(b_shuf, 10).rank(), hankel_sp(b_shuf, 14).rank()
    must(rk_shuf_14 > rk_shuf_10 and rk_shuf_14 > 3, f"Unseen shuffle failed to break theta3: {rk_shuf_10}->{rk_shuf_14}")

    # Tier 3: Independent H_8(c)^2 R_opt vs R_H4 on E4, E2, m3_f, partial_theta + Ramanujan ODE
    e2_c = [1] + [int(-24 * sp.divisor_sigma(k, 1)) for k in range(1, N)]
    e4_c = [1] + [int(240 * sp.divisor_sigma(k, 3)) for k in range(1, N)]
    e6_c = [1] + [int(-504 * sp.divisor_sigma(k, 5)) for k in range(1, N)]
    t3_by_name = {r["name"]: r for r in p2["tier3_log_deriv_r_opt_vs_r_h4"]}
    for nm, seq in [("E4", e4_c), ("E6", e6_c), ("E2", e2_c), ("m3_f", f_c), ("m5_f0", f0_c), ("partial_theta", pt_c)]:
        _, c_seq = euler_witt_mobius_sympy(seq, 20)
        Hc = hankel_sp(c_seq, 8)
        G = Hc * Hc
        G2 = G * G
        t1, t2, t3, t4 = G.trace(), G2.trace(), (G2 * G).trace(), (G2 * G2).trace()
        r_opt = t1**2 / t2
        det2 = t2 * t4 - t3**2
        r_h4 = (t1**2 * t4 - 2 * t1 * t2 * t3 + t2**3) / det2 if det2 > 0 else r_opt
        must(sp.ceiling(r_opt) == t3_by_name[nm]["r_opt_ceil"], f"Tier3 R_opt ceil mismatch {nm}")
        must(sp.ceiling(r_h4) == t3_by_name[nm]["r_h4_ceil"], f"Tier3 R_H4 ceil mismatch {nm}")
        must(int(sp.floor(r_h4 * 10000)) == t3_by_name[nm]["r_h4_x10000"], f"Tier3 R_H4 x10000 mismatch {nm}")

    # Ramanujan 1916 ODE closure via ring_series
    E2r = sum(e2_c[k] * qr**k for k in range(N))
    E4r = sum(e4_c[k] * qr**k for k in range(N))
    E6r = sum(e6_c[k] * qr**k for k in range(N))
    must(to_list_qq(12 * qr * rs_diff(E2r, qr) - (rs_mul(E2r, E2r, qr, N) - E4r), N) == [0] * N, "ODE1 failed")
    must(to_list_qq(3 * qr * rs_diff(E4r, qr) - (rs_mul(E2r, E4r, qr, N) - E6r), N) == [0] * N, "ODE2 failed")
    must(to_list_qq(2 * qr * rs_diff(E6r, qr) - (rs_mul(E2r, E6r, qr, N) - rs_mul(E4r, E4r, qr, N)), N) == [0] * N, "ODE3 failed")

    return {
        "part1_watson_and_appell_lerch_verified": True,
        "part2_law3_refutation_and_mobius_ew_verified": True,
        "unseen_seed_cs11_theta3_shuffle_ranks": [rk_shuf_10, rk_shuf_14],
        "tier3_rh4_and_ramanujan_ode_verified": True,
        "m7_series_for_hickerson": (F0_c, F1_c, F2_c),
    }


def literal_partitions(n: int, max_part: int | None = None):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for first in range(min(n, max_part), 0, -1):
        for rest in literal_partitions(n - first, first):
            yield (first,) + rest


def verify_part3(p3: dict[str, Any], m7_tuple: tuple[list[int], list[int], list[int]]) -> dict[str, Any]:
    # 1. TRUE INDEPENDENT LITERAL COMBINATORIAL PARTITION ENUMERATION for n = 2..25!
    #    Directly verifies Dyson rank & Andrews-Garvan crank equidistribution & mod-11 rank defect!
    for n in range(2, 26):
        parts = list(literal_partitions(n))
        must(len(parts) == int(sp.partition(n)), f"Partition count mismatch at n={n}")
        for p_mod, cong_r in [(5, 4), (7, 5), (11, 6)]:
            if n % p_mod != cong_r:
                continue
            r_cnt = [0] * p_mod
            c_cnt = [0] * p_mod
            for pt in parts:
                rk = pt[0] - len(pt)
                ones = pt.count(1)
                cr = pt[0] if ones == 0 else (sum(1 for x in pt if x > ones) - ones)
                r_cnt[rk % p_mod] += 1
                c_cnt[cr % p_mod] += 1
            pn = len(parts)
            d_rank = p_mod * sum(x * x for x in r_cnt) - pn * pn
            d_crank = p_mod * sum(x * x for x in c_cnt) - pn * pn
            must(d_crank == 0, f"Literal crank failed equidistribution at p={p_mod}, n={n}")
            if p_mod in (5, 7):
                must(d_rank == 0, f"Literal rank failed equidistribution at p={p_mod}, n={n}")
            else:
                must(d_rank > 0, f"Literal mod-11 rank defect should be > 0 at n={n}")
                # Cross-check exact defect value against JSON!
                for entry in p3["by_prime"]["p=11"]["congruence_parseval_defects_first_8"]:
                    if entry["n"] == n:
                        must(entry["parseval_defect_rank"] == d_rank, f"Literal mod-11 defect mismatch at n={n}")

    # 2. Verify S_shadow(11, 6) certificate matrix via SymPy exact leading minors, Descartes inertia,
    #    R_opt, R_H4, AND FRESH UNSEEN O(5, Q) Householder invariance!
    m11 = p3["mod11_class6_shadow_certificate"]
    S11 = sp.Matrix(m11["S_shadow_matrix_int"])
    must(S11 == S11.T and S11.rows == 5, "S11 not 5x5 symmetric")
    must(symmetric_inertia_descartes(S11) == (5, 0, 0), "S11 not strictly PD")
    minors = [int(S11[:k, :k].det()) for k in range(1, 6)]
    must(all(mv > 0 for mv in minors), "S11 leading minor not positive")
    must([mv.bit_length() for mv in minors] == m11["leading_minor_bit_lengths"], "S11 minor bit-lengths mismatch")

    def spec_bounds(M: sp.Matrix) -> tuple[sp.Rational, sp.Rational]:
        M2 = M * M
        t1, t2, t3, t4 = M.trace(), M2.trace(), (M2 * M).trace(), (M2 * M2).trace()
        ro = t1**2 / t2
        rh = (t1**2 * t4 - 2 * t1 * t2 * t3 + t2**3) / (t2 * t4 - t3**2)
        return ro, rh

    ro, rh = spec_bounds(S11)
    must(ro == sp.Rational(m11["r_opt_str"]) and rh == sp.Rational(m11["r_h4_str"]), "S11 R_opt/R_H4 string mismatch")
    must(sp.ceiling(ro) == 2 and sp.ceiling(rh) == 3, "S11 R_opt/R_H4 ceil mismatch")

    # Fresh UNSEEN O(5, Q) Householder vector u = [2, -1, -3, 4, -2]
    u = sp.Matrix([2, -1, -3, 4, -2])
    Q_fresh = sp.eye(5) - sp.Rational(2) * (u * u.T) / (u.T * u)[0]
    must(Q_fresh.T * Q_fresh == sp.eye(5), "Q_fresh not orthogonal")
    S11_rot = Q_fresh * S11 * Q_fresh.T
    ro_r, rh_r = spec_bounds(S11_rot)
    must(ro_r == ro and rh_r == rh and symmetric_inertia_descartes(S11_rot) == (5, 0, 0), "Fresh O(5,Q) invariance failed")

    # 3. Verify literal combinatorial Hickerson 7th-order mock theta matches for n=0..25!
    F0_c, F1_c, F2_c = m7_tuple
    for k in range(4):  # 7*3 + 6 = 27 -> check k=0..2 (up to n=20)
        for rem, expected, formula in [
            (0, F0_c[k], lambda cnt: cnt[0] - cnt[2]),
            (2, F2_c[k], lambda cnt: cnt[1] - cnt[2]),
            (6, F1_c[k + 1], lambda cnt: 2 * cnt[2] - cnt[1] - cnt[0]),
        ]:
            n = 7 * k + rem
            if n == 0:
                cnt = [1, 0, 0, 0, 0, 0, 0]
            else:
                cnt = [0] * 7
                for pt in literal_partitions(n):
                    cnt[(pt[0] - len(pt)) % 7] += 1
            must(formula(cnt) == expected, f"Literal Hickerson 7th-order mismatch at n={n}: {formula(cnt)} vs {expected}")

    # 4. Verify exact Legendre selection pattern for p=5, 7 via sp.legendre_symbol
    for p_val, expected_ranks in [(5, [1, 0, 0, 1, 0]), (7, [1, 0, 1, 0, 0, 0, 1])]:
        leg = [1 if sp.legendre_symbol(1 - 24 * r, p_val) == 1 else 0 for r in range(p_val)]
        must(leg == expected_ranks == p3["by_prime"][f"p={p_val}"]["S_shadow_ranks_by_rem"], f"Legendre mismatch p={p_val}")

    return {
        "literal_partition_enumeration_n2_to_25_rank_crank_verified": True,
        "literal_hickerson_7th_order_verified": True,
        "s11_6_bareiss_minors_rh4_and_fresh_O5Q_verified": True,
    }


def verify_part4(p4_math: dict[str, Any], p4_lean: dict[str, Any]) -> dict[str, Any]:
    # 1. Independent SymPy ring_series tau(1..500)
    m_tau = 500
    R, qr = ring("q", sp.ZZ)
    phi = R.one
    k = 1
    while True:
        e1, e2 = k * (3 * k - 1) // 2, k * (3 * k + 1) // 2
        if e1 >= m_tau:
            break
        s = -1 if (k & 1) else 1
        phi = phi + s * qr**e1
        if e2 < m_tau:
            phi = phi + s * qr**e2
        k += 1
    phi24 = rs_pow(phi, 24, qr, m_tau)
    d = phi24.to_dict()
    tau = [0] + [int(d.get((n - 1,), 0)) for n in range(1, m_tau + 1)]
    must(tau[1:13] == p4_math["tau"]["first_12"], "tau first 12 mismatch")
    must(all(tau[n] != 0 for n in range(1, m_tau + 1)), "Lehmer failed")
    # Verify all 7 congruences & max Sato-Tate at p=103
    primes = list(sp.primerange(2, m_tau + 1))
    must(all((tau[n] - int(sp.divisor_sigma(n, 11))) % 691 == 0 for n in range(1, m_tau + 1)), "mod 691 failed")
    kol2 = {1: 1, 3: 1217, 5: 1537, 7: 705}
    must(all((tau[n] - kol2[n & 7] * int(sp.divisor_sigma(n, 11))) % 2048 == 0 for n in range(1, m_tau + 1, 2)), "mod 2048 failed")
    must(all((tau[n] - pow(n, 135, 729) * int(sp.divisor_sigma(n, 227))) % 729 == 0 for n in range(1, m_tau + 1) if n % 3 != 0), "mod 729 failed")
    must(all((tau[n] - pow(n, 41, 125) * int(sp.divisor_sigma(n, 29))) % 125 == 0 for n in range(1, m_tau + 1) if n % 5 != 0), "mod 125 failed")
    must(all((tau[n] - n * int(sp.divisor_sigma(n, 3))) % 7 == 0 for n in range(1, m_tau + 1)), "mod 7 failed")
    must(all(tau[p] % 23 == 0 for p in primes if p != 23 and sp.legendre_symbol(p, 23) == -1), "mod 23 inert failed")
    must(all((tau[p] % 23) in (2, 22) for p in primes if p != 23 and sp.legendre_symbol(p, 23) == 1), "mod 23 split failed")
    max_p = max(primes, key=lambda p: sp.Rational(tau[p] ** 2, 4 * p**11))
    max_rat = sp.Rational(tau[max_p] ** 2, 4 * max_p**11)
    must(max_p == 103 == p4_math["tau"]["max_sato_tate_ratio_prime"], f"Max Sato-Tate prime mismatch: {max_p}")
    must(max_rat == sp.Rational(p4_math["tau"]["max_sato_tate_ratio_exact"]), "Max Sato-Tate exact fraction mismatch")

    # 2. Cubic theta AGM mod q^50 via ring_series
    M = 50
    lim = 12
    a_c, b_2, ct_c = [0] * M, [0] * M, [0] * M
    for m in range(-lim, lim + 1):
        for n in range(-lim, lim + 1):
            e = m * m + m * n + n * n
            if e < M:
                a_c[e] += 1
                b_2[e] += 2 if (m - n) % 3 == 0 else -1
            ec = e + m + n
            if 0 <= ec < M:
                ct_c[ec] += 1
    b_c = [x // 2 for x in b_2]
    Ar = sum(a_c[i] * qr**i for i in range(M))
    Br = sum(b_c[i] * qr**i for i in range(M))
    Cr = sum(ct_c[i] * qr**i for i in range(M))
    must(rs_trunc(rs_pow(Ar, 3, qr, M) - rs_pow(Br, 3, qr, M) - qr * rs_pow(Cr, 3, qr, M), qr, M) == R.zero, "a^3 != b^3 + c^3")
    must(a_c[:10] == p4_math["cubic_theta_agm"]["a_first_10"] and b_c[:10] == p4_math["cubic_theta_agm"]["b_first_10"], "Cubic AGM first 10 mismatch")

    # 3. Verify 3 pinned read-only repo SHAs & verbatim RamanujanTau.lean L60!
    for rn, expected_sha in p4_lean["pinned_repo_commits"].items():
        actual_sha = subprocess.check_output(["git", "-C", str(REPOS_ROOT / rn), "rev-parse", "HEAD"], text=True).strip()
        must(actual_sha == expected_sha, f"Repo {rn} SHA mismatch: {actual_sha}")
    tau_lean = (REPOS_ROOT / "dm-math-formal-conjectures/FormalConjectures/Wikipedia/RamanujanTau.lean").read_text(encoding="utf-8")
    lines = tau_lean.splitlines()
    must("public import" in tau_lean and "sorry" in lines[59] and "τ_two" in lines[58], f"RamanujanTau.lean L59-60 mismatch: {lines[58:61]}")

    return {
        "sympy_tau_500_all_7_congruences_and_sato_tate_p103_verified": True,
        "sympy_cubic_theta_agm_verified": True,
        "three_lab_pinned_shas_and_tau_two_sorry_verified": True,
    }


def main() -> None:
    data = json.loads(CERT_PATH.read_text(encoding="utf-8"))
    must(not has_any_float(data), "Float detected in ramanujan_mock_shadows_certificate.json!")
    must(data["honest_novelty_claim"] == "N1", "Unexpected honest_novelty_claim")
    must(data["part5_r3_negative_controls"]["controls_passed"] == 11, "Expected 11 R3 controls")

    r12 = verify_part1_and_part2(
        data["part1_mock_theta_and_appell_lerch"],
        data["part2_four_tier_hankel_euler_witt_filtration"],
    )
    m7_tuple = r12.pop("m7_series_for_hickerson")
    r3 = verify_part3(data["part3_rank_crank_schur_obstruction"], m7_tuple)
    r4 = verify_part4(data["part4_tau_and_cubic_theta_agm"], data["part4_three_lab_lean4_forensics"])

    print(json.dumps({
        "audit": "AUDIT-045",
        "zero_floats_in_json": True,
        "parts_1_2": r12,
        "part_3": r3,
        "part_4": r4,
        "verdict": "ALL_INDEPENDENT_CHECKS_PASSED",
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

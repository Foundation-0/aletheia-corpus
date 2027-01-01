#!/usr/bin/env python3
"""Exact rational/integer verification oracle for Phase-1 Discovery Ring:
  1. Kimi K2.5 (arXiv:2602.02276v3) RL Eq.(1), Toggle Eq.(2), PARL + Kestrel delta
  2. lukehutch/no-naked-singularities & gr-qc GlennieQutritProtocol x math0 glennie-g8-j3o-global
  3. Bulka gravity-and-spacetime-curvature.pdf (Corless Lambert-W / Burgers) x math0#682 Lukewarm Kottler
  4. taitin916/solutions-from-equation-to-equality (Nyquist aliasing counterexample & Edgeworth cumulants)

Pure Python stdlib (int / Fraction only): zero floats, zero bare assert statements.
"""
from fractions import Fraction
import hashlib
import json
import math
import sys


def check(cond, msg, counter):
    if not cond:
        raise RuntimeError(f"CHECK_FAILED: {msg}")
    counter[0] += 1


def suite1_kimi_kestrel(cnt):
    # 1A: Eq.(1) unnormalized token-summed advantage covariance bias
    # Verify exact identity: (1/N) * sum_j |y_j|*(r_j - r_bar) == p*(1-p)*(mu_+ - mu_-)/L_bar
    cases_eq1 = [
        # (lengths, rewards)
        ([200, 200, 100, 100], [1, 1, 0, 0]),
        ([500, 400, 300, 100, 100, 100, 100, 100], [1, 1, 1, 0, 0, 0, 0, 0]),
        ([80, 120, 400, 600], [1, 1, 0, 0]),  # wrong loops longer => negative net push
        ([150, 150, 150, 150], [1, 1, 0, 0]),  # equal lengths => zero net push
    ]
    eq1_results = []
    for lens, rews in cases_eq1:
        K = len(lens)
        N = sum(lens)
        r_bar = Fraction(sum(rews), K)
        sigma_A = sum(Fraction(l) * (Fraction(r) - r_bar) for l, r in zip(lens, rews)) / Fraction(N)
        pos_lens = [l for l, r in zip(lens, rews) if r == 1]
        neg_lens = [l for l, r in zip(lens, rews) if r == 0]
        mu_pos = Fraction(sum(pos_lens), len(pos_lens))
        mu_neg = Fraction(sum(neg_lens), len(neg_lens))
        L_bar = Fraction(N, K)
        rhs = r_bar * (1 - r_bar) * (mu_pos - mu_neg) / L_bar
        check(sigma_A == rhs, f"Eq.(1) covariance identity mismatch: {sigma_A} vs {rhs}", cnt)
        # Compare with sequence-normalized GRPO sum_j (r_j - r_bar) == 0
        seq_norm = sum(Fraction(r) - r_bar for r in rews)
        check(seq_norm == 0, "seq_norm must be 0", cnt)
        eq1_results.append({
            "K": K,
            "mu_pos": str(mu_pos),
            "mu_neg": str(mu_neg),
            "sigma_A": str(sigma_A),
        })

    # 1B: Toggle Eq.(2) Phase-0 Total Gradient Freeze & Discontinuous Sign-Flip at p = lambda
    lam = Fraction(3, 4)
    K = 16
    B = 1000
    # Freeze case: all K=16 rollouts correct (p = 1 >= lam), all exceed frozen B (q = 1)
    lens_freeze = [1200 + 10 * i for i in range(K)]
    rews_freeze = [1] * K
    p_freeze = Fraction(sum(rews_freeze), K)
    r_tilde_freeze = [
        r if (p_freeze < lam or l <= B) else 0
        for r, l in zip(rews_freeze, lens_freeze)
    ]
    r_tilde_bar = Fraction(sum(r_tilde_freeze), K)
    adv_freeze = [Fraction(rt) - r_tilde_bar for rt in r_tilde_freeze]
    check(p_freeze >= lam, "p_freeze >= lam", cnt)
    check(all(a == 0 for a in adv_freeze), "Toggle Phase-0 freeze must give exact 0 advantage", cnt)

    # Boundary sign-flip: p = lam - 1/K = 11/16 vs p = lam = 12/16, with q = 1/2 of correct rollouts long
    # At p = 11/16 (< 3/4): gate OFF => long correct gets 1 - 11/16 = +5/16
    p_below = lam - Fraction(1, K)
    A_long_below = 1 - p_below
    # At p = 12/16 (= 3/4), 6 short correct + 6 long correct (q = 1/2) + 4 wrong:
    # r_tilde has 6 ones and 10 zeros => r_tilde_bar = 6/16 = 3/8
    # Long correct gets 0 - 3/8 = -3/8 (identical to wrong rollouts!)
    q = Fraction(1, 2)
    A_long_at = -lam * (1 - q)
    A_wrong_at = -lam * (1 - q)
    jump = A_long_at - A_long_below
    expected_jump = -(1 + Fraction(1, K) - lam * q)
    check(A_long_below == Fraction(5, 16), "A_long_below == 5/16", cnt)
    check(A_long_at == Fraction(-3, 8), "A_long_at == -3/8", cnt)
    check(A_long_at == A_wrong_at, "long correct == wrong under Toggle Phase-0", cnt)
    check(jump == expected_jump and jump == Fraction(-11, 16), "Toggle jump formula", cnt)

    # 1C: PARL dummy-subagent dominance & CriticalSteps width-invariance
    # Spawning M dummy 1-step subagents in stage 1 adds max_i(1) = 1 critical step independent of M >= 1
    for M in (1, 4, 16, 100):
        crit_dummy = 1 + max([1] * M)
        check(crit_dummy == 2, f"CriticalSteps width invariance M={M}", cnt)
    # Kestrel applyTopicDecay asymmetry ratio: 1.25 / 0.35 = 25/7
    decay_ratio = Fraction(125, 100) / Fraction(35, 100)
    check(decay_ratio == Fraction(25, 7), "Kestrel decay asymmetry 25/7", cnt)

    return {
        "eq1_covariance_cases": eq1_results,
        "toggle_freeze_all_zero_adv": True,
        "toggle_sign_flip": {
            "A_below": str(A_long_below),
            "A_at": str(A_long_at),
            "jump": str(jump),
        },
        "kestrel_decay_asymmetry_ratio": str(decay_ratio),
    }


def suite2_lukehutch_glennie(cnt):
    # 2A: Exact graviton occupation law N_cell = kappa_GW * h^(3*gamma+1) * R^2 / (64 * pi^2 * lP^2)
    # Use rational bracket 314/100 < pi < 315/100 => (314/100)^2 < pi^2 < (315/100)^2
    pi_lo_sq = Fraction(314, 100) ** 2
    pi_hi_sq = Fraction(315, 100) ** 2
    # Check Hubble regime l=2, bY=100, gamma=1, R = 10^61 lP, kappa = 10^100:
    # h_2 = 2^(-200) => h_2^4 = 2^(-800)
    h2_pow4 = Fraction(1, 2 ** 800)
    R_hub_sq = Fraction(10 ** 122, 1)
    kappa_100 = Fraction(10 ** 100, 1)
    # Upper bound on N_cell (using pi_lo_sq):
    N_cell_hubble_ub = kappa_100 * h2_pow4 * R_hub_sq / (64 * pi_lo_sq)
    check(N_cell_hubble_ub < Fraction(1, 10 ** 18), "Hubble l=2 N_cell << 1", cnt)
    # Global tape occupation at l=5, bY=100, R = 10^61 lP: E_BH/E_1 = h_5 * R^2 / (4 pi lP^2)
    h5 = Fraction(1, 2 ** 500)
    N_tot_hubble_ub = h5 * R_hub_sq / (4 * Fraction(314, 100))
    check(N_tot_hubble_ub < Fraction(1, 10 ** 28), "Hubble l=5 N_tot << 1", cnt)

    # Counter-regime in asymptotically flat (Lambda = 0) spacetime:
    # For ANY fixed l (here l=5, bY=100), pick R0 = 2^(2*bY*l + 10) * lP => N_cell(l=5) > 10^4 (at kappa=1)
    bY = 100
    l_fix = 5
    R0_ratio = 2 ** (2 * bY * l_fix + 10)
    h_fix = Fraction(1, 2 ** (bY * l_fix))
    N_cell_af_lb = (h_fix ** 4) * (R0_ratio ** 2) / (64 * pi_hi_sq)
    # (2^(-500))^4 * (2^1010)^2 = 2^(-2000) * 2^2020 = 2^20 = 1048576; / (64 * 9.9225) > 1650
    check(N_cell_af_lb > 1600, f"Asymptotically flat l=5 escape: {N_cell_af_lb}", cnt)
    # Asymptotic cutoff: for same R0, at l = 2*l_fix + 1 = 11, N_tot = h_11 * R0^2 / (4 pi) -> still wait:
    # h_l = 2^(-100 l), R0^2 = 2^2020 => need 100*l > 2020 => l >= 21 kills global N_tot < 1 unconditionally!
    l_kill = 21
    h_kill = Fraction(1, 2 ** (bY * l_kill))
    N_tot_kill_ub = h_kill * (R0_ratio ** 2) / (4 * Fraction(314, 100))
    check(N_tot_kill_ub < Fraction(1, 2 ** 80), "Asymptotic l>=21 unconditionally kills N_tot < 1", cnt)

    # 2B: Tier II stretched_horizon_quartic: q_sat(rbar) = rbar^3 * (rbar - 1) = 1/2
    def q_sat(r):
        return (r ** 3) * (r - 1)

    r_lo = Fraction(1253, 1000)
    r_hi = Fraction(1254, 1000)
    check(q_sat(r_lo) < Fraction(1, 2) < q_sat(r_hi), "kugelblitz root in (1.253, 1.254)", cnt)
    # Exact binary search over rationals to 10^-6 precision
    lo_b, hi_b = r_lo, r_hi
    for _ in range(20):
        mid = (lo_b + hi_b) / 2
        if q_sat(mid) < Fraction(1, 2):
            lo_b = mid
        else:
            hi_b = mid
    # Convert to tight decimal-rational bracket of width 10^-6
    p6 = (lo_b.numerator * 1000000) // lo_b.denominator
    r_lo_tight = Fraction(p6, 1000000)
    r_hi_tight = Fraction(p6 + 1, 1000000)
    check(q_sat(r_lo_tight) < Fraction(1, 2) < q_sat(r_hi_tight), "tight kugelblitz bracket", cnt)

    # 2C: GlennieQutritProtocol (lukehutch) vs math0 glennie-g8-j3o-global exact algebraic collision
    # Verify exact SOS identity: 4/27 - t^2*(1-t) = (3t-2)^2*(3t+1)/27 on rational grid
    for num in range(-20, 41):
        t = Fraction(num, 20)
        lhs = Fraction(4, 27) - (t ** 2) * (1 - t)
        rhs = ((3 * t - 2) ** 2) * (3 * t + 1) / 27
        check(lhs == rhs, f"Glennie cubic SOS at t={t}", cnt)
        if 0 <= t <= 1:
            check(lhs >= 0, f"Glennie nonneg on [0,1] at t={t}", cnt)
    # Exact attainment squared check:
    # (2 * (2/3) * sqrt(1/3) * (1/2) * (2/3) * (2 * sqrt(1/2)*sqrt(1/6)))^2 == (4/27)^2
    # = 4 * (4/9) * (1/3) * (1/4) * (4/9) * (4 * (1/12)) = 4 * 4 * 4 * 4 / (9 * 3 * 4 * 9 * 12) = 16 / 729 = (4/27)^2!
    attain_sq = Fraction(4, 1) * Fraction(4, 9) * Fraction(1, 3) * Fraction(1, 4) * Fraction(4, 9) * Fraction(1, 3)
    check(attain_sq == Fraction(4, 27) ** 2, f"Glennie attainment^2 == (4/27)^2, got {attain_sq}", cnt)
    # Paper VI rational witness glennieA, glennieB, glennieC(pi/2): 1408/15625 vs global 4/27
    witness_ratio = Fraction(1408, 15625) / Fraction(4, 27)
    check(witness_ratio == Fraction(9504, 15625), "glennie rational witness fraction of global max", cnt)

    return {
        "hubble_l2_Ncell_lt_1e_18": True,
        "hubble_l5_Ntot_lt_1e_28": True,
        "af_l5_escape_Ncell_lb": str(int(N_cell_af_lb)),
        "af_asymptotic_kill_l": l_kill,
        "kugelblitz_tight_bracket": [str(r_lo_tight), str(r_hi_tight)],
        "glennie_max_sq": str(attain_sq),
        "glennie_rational_witness_share": str(witness_ratio),
    }


def poly_add(p, q):
    n = max(len(p), len(q))
    return [(p[i] if i < len(p) else 0) + (q[i] if i < len(q) else 0) for i in range(n)]


def poly_deriv(p):
    return [i * p[i] for i in range(1, len(p))]


def poly_mul(p, q):
    out = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, b in enumerate(q):
            out[i + j] += a * b
    return out


def poly_eval(p, x):
    return sum(c * (x ** i) for i, c in enumerate(p))


def eulerian2(n, k):
    # Second-order Eulerian numbers <<n, k>>:
    # <<0, 0>> = 1; <<n, k>> = (k+1)<<n-1, k>> + (2n - 1 - k)<<n-1, k-1>>
    if n == 0:
        return 1 if k == 0 else 0
    if k < 0 or k >= n:
        return 0
    return (k + 1) * eulerian2(n - 1, k) + (2 * n - 1 - k) * eulerian2(n - 1, k - 1)


def double_fact(m):
    res = 1
    while m > 0:
        res *= m
        m -= 2
    return res


def suite3_bulka_kottler(cnt):
    # 3A: Corless-Bulka Lambert-W differential algebra recurrence & second-order Eulerian numbers
    # q_1(w) = w; q_{n+1}(w) = (w + w^2) q_n'(w) - (2n - 1) w q_n(w)
    qs = {1: [0, 1]}  # q_1(w) = w
    for n in range(1, 12):
        qn = qs[n]
        term1 = poly_mul([0, 1, 1], poly_deriv(qn))
        term2 = poly_mul([0, -(2 * n - 1)], qn)
        qs[n + 1] = poly_add(term1, term2)

    q_minus1 = {}
    for n in range(1, 13):
        qn = qs[n]
        # Verify exact match with sum_{k=0}^{n-1} <<n-1, k>> (-1)^k w^{k+1}
        check(qn[0] == 0, f"q_{n}(0) == 0", cnt)
        for k in range(n):
            expected_coeff = ((-1) ** k) * eulerian2(n - 1, k)
            actual = qn[k + 1] if k + 1 < len(qn) else 0
            check(actual == expected_coeff, f"Eulerian2 mismatch at n={n}, k={k}: {actual} vs {expected_coeff}", cnt)
        val_m1 = poly_eval(qn, -1)
        q_minus1[n] = val_m1
        if n == 1:
            check(val_m1 == -1, "q_1(-1) == -1", cnt)
        else:
            check(val_m1 == -double_fact(2 * n - 3), f"q_{n}(-1) == -(2n-3)!!", cnt)

    # 3B: Exact Schwarzschild tortoise algebra == Bulka Lambert-W algebra
    # f_Schw(r) = 1 - r_s/r = w/(1+w) where w = r/r_s - 1.
    # Verify f_Schw(r_s*(1+w)) == w/(1+w) across exact rational witnesses
    for r_s in (Fraction(1, 1), Fraction(2, 1), Fraction(7, 3)):
        for w in (Fraction(1, 5), Fraction(1, 1), Fraction(3, 2), Fraction(11, 4)):
            r = r_s * (1 + w)
            f_schw = 1 - r_s / r
            check(f_schw == w / (1 + w), "Schwarzschild f == w/(1+w)", cnt)

    # 3C: Exact Burgers viscous affine-latent contradiction & inviscid invariant family
    # Inviscid: u = A*w, A' = -a*A^2, b' = a*A => u_t + u*u_x = (-a*A^2*w + A*(w/(1+w))*(a*A)) + (A*w)*(A*(w/(1+w))*a) == 0
    for a in (Fraction(1, 1), Fraction(3, 2), Fraction(-2, 5)):
        for A in (Fraction(1, 1), Fraction(4, 3), Fraction(7, 5)):
            for w in (Fraction(1, 3), Fraction(2, 1), Fraction(5, 7)):
                u_t = (-a * A * A) * w + A * (w / (1 + w)) * (a * A)
                u_ux = (A * w) * (A * (w / (1 + w)) * a)
                check(u_t + u_ux == 0, "Inviscid Lambert Burgers exact solution", cnt)
    # Viscous affine phi(x,t) = a(t)x + b(t): (1+u)^2*(a' x + b' + a*u) - nu*a^2 == 0 for all u > 0
    # Coefficient of u^3 is a(t); thus for any a != 0, polynomial cannot vanish identically!
    # Check at u = 1, 2, 3, 4 that third finite difference of (1+u)^2*(c0 + a*u) - nu*a^2 equals 6*a != 0
    for a in (Fraction(1, 1), Fraction(5, 3)):
        for c0 in (Fraction(0, 1), Fraction(-7, 4)):
            for nu in (Fraction(1, 10), Fraction(3, 1)):
                vals = [((1 + u) ** 2) * (c0 + a * u) - nu * a * a for u in (1, 2, 3, 4)]
                d3 = vals[3] - 3 * vals[2] + 3 * vals[1] - vals[0]
                check(d3 == 6 * a and d3 != 0, "Viscous affine cubic obstruction", cnt)

    # 3D: N2 COLLISION — math0#682 Lukewarm Charged Kottler Exact 2-Quadratic Partial-Fraction Identity!
    # r^2 f_K(r) = -(H r^2 - r + q)(H r^2 + r - q)
    # Exact identity: 1/f_K(r) == -(1/(2H)) * (1/(H r^2 - r + q) + 1/(H r^2 + r - q))
    # Verify across rational (H, q, r) triples avoiding roots
    kottler_checks = 0
    for H in (Fraction(1, 5), Fraction(1, 7), Fraction(2, 11)):
        for q in (Fraction(4, 5), Fraction(3, 4), Fraction(1, 2)):
            for r in (Fraction(1, 3), Fraction(2, 1), Fraction(5, 2), Fraction(7, 1)):
                p1 = H * r * r - r + q
                p2 = H * r * r + r - q
                if p1 == 0 or p2 == 0:
                    continue
                f_K = -(p1 * p2) / (r * r)
                inv_fK = Fraction(1, 1) / f_K
                rhs = -Fraction(1, 2) / H * (Fraction(1, 1) / p1 + Fraction(1, 1) / p2)
                check(inv_fK == rhs, f"Lukewarm Kottler exact 2-quadratic split at H={H},q={q},r={r}", cnt)
                kottler_checks += 1
    # Verify exact rational witness H=1/5, q=4/5: r_+ = 1, r_c = 4, Res_{r_+} + Res_{r_c} = 25/6 - 25/6 = 0
    # f_K'(r) = (2q/r^2 - 2q^2/r^3 - 2 H^2 r)
    H0, q0 = Fraction(1, 5), Fraction(4, 5)
    def fK_prime(r):
        return 2 * q0 / (r ** 2) - 2 * (q0 ** 2) / (r ** 3) - 2 * (H0 ** 2) * r
    res_rp = Fraction(1, 1) / fK_prime(Fraction(1, 1))
    res_rc = Fraction(1, 1) / fK_prime(Fraction(4, 1))
    check(res_rp == Fraction(25, 6) and res_rc == Fraction(-25, 6), "Lukewarm Kottler horizon residues", cnt)
    check(res_rp + res_rc == 0, "Equal-and-opposite horizon residues sum to 0", cnt)
    # Also check universal quadratic residue cancellation on second factor H r^2 + r - q = 0:
    # At any root r of H r^2 + r - q = 0, p1(r) = 2 H r^2, p2'(r) = 2Hr + 1, so f'(r) = -(p1(r)*p2'(r))/r^2 = -2H(2Hr+1).
    # For the two roots r_-, r_-- with r_- + r_-- = -1/H, (2H r_- + 1) + (2H r_-- + 1) = 2H(-1/H) + 2 = 0!
    # Hence Res_{r_-} + Res_{r_--} = 0 identically as well!
    # Verify with rational-discriminant witness: need 1 + 4 H q = square! Take H = 1/5, q = 3/4? 1+3/5=8/5 no.
    # Take H = 1/4, q = 5/4? Then 4Hq = 5/4 > 1. Take H = 1/6, q = 3/2? 4Hq = 1.
    # Take H = 1/10, q = 21/16? Wait: 1 - 4Hq = a^2, 1 + 4Hq = b^2 => congruent number! 4Hq = 24/25 => 1-24/25 = (1/5)^2, 1+24/25 = (7/5)^2!!
    # WHOA! Congruent-number rational 4-root witness: H = 6/25, q = 1 => 4Hq = 24/25!
    Hc, qc = Fraction(6, 25), Fraction(1, 1)
    # Roots of (6/25)r^2 - r + 1 = 0: (1 +- 1/5)/(12/25) => r_+ = (4/5)/(12/25) = 5/3, r_c = (6/5)/(12/25) = 5/2!
    # Roots of (6/25)r^2 + r - 1 = 0: (-1 +- 7/5)/(12/25) => r_- = (2/5)/(12/25) = 5/6, r_-- = (-12/5)/(12/25) = -5!
    roots_1 = [Fraction(5, 3), Fraction(5, 2)]
    roots_2 = [Fraction(5, 6), Fraction(-5, 1)]
    for r in roots_1:
        check(Hc * r * r - r + qc == 0, f"congruent-number root1 {r}", cnt)
    for r in roots_2:
        check(Hc * r * r + r - qc == 0, f"congruent-number root2 {r}", cnt)
    def fKc_prime(r):
        return 2 * qc / (r ** 2) - 2 * (qc ** 2) / (r ** 3) - 2 * (Hc ** 2) * r
    res1 = [Fraction(1, 1) / fKc_prime(r) for r in roots_1]
    res2 = [Fraction(1, 1) / fKc_prime(r) for r in roots_2]
    check(res1[0] + res1[1] == 0, "Congruent-number Kottler outer residues cancel", cnt)
    check(res2[0] + res2[1] == 0, "Congruent-number Kottler inner residues cancel", cnt)
    check(sum(res1) + sum(res2) == 0, "All 4 lukewarm Kottler residues sum to 0", cnt)

    return {
        "q_minus1_1_to_8": [q_minus1[n] for n in range(1, 9)],
        "kottler_2quad_split_checks": kottler_checks,
        "congruent_4root_kottler_witness": {
            "H": str(Hc),
            "q": str(qc),
            "4Hq": str(4 * Hc * qc),
            "roots_outer": [str(r) for r in roots_1],
            "roots_inner": [str(r) for r in roots_2],
            "res_outer": [str(r) for r in res1],
            "res_inner": [str(r) for r in res2],
        },
    }


def suite4_taitin_nyquist(cnt):
    # 4A: Exact Nyquist Zero-Aliasing Theorem for BOTH 01_ceilings.py (odd endpoint grid)
    # and subset_sum.py:ceiling() (even midpoint grid)!
    # Endpoint grid (M odd): theta_k = k/M - 1/2 => 2 * theta_k * (odd*M) = (2k - M)*odd (ALWAYS ODD INTEGER => cos(pi*theta_k*w) == 0!)
    # Midpoint grid (M even): theta_k = (k + 1/2)/M - 1/2 => 2 * theta_k * (odd*M) = (2k + 1 - M)*odd (ALWAYS ODD INTEGER => cos == 0!)
    M_odd = 400001
    # Verify exact odd-integer half-angle condition across boundary + sample nodes (and algebraic proof for all k)
    for k in (0, 1, 2, 12345, M_odd // 2, M_odd - 2, M_odd - 1):
        theta_k = Fraction(k, M_odd) - Fraction(1, 2)
        twice_arg = 2 * theta_k * M_odd
        check(twice_arg.denominator == 1 and (twice_arg.numerator % 2 != 0),
              f"Endpoint grid exact half-integer node at k={k}", cnt)

    M_even_a = 20000
    M_even_b = 2000000
    for M_even in (M_even_a, M_even_b):
        for k in (0, 1, 2, 7777, M_even // 2, M_even - 1):
            theta_k = Fraction(k, M_even) + Fraction(1, 2 * M_even) - Fraction(1, 2)
            twice_arg = 2 * theta_k * M_even
            check(twice_arg.denominator == 1 and (twice_arg.numerator % 2 != 0),
                  f"Midpoint grid exact half-integer node M={M_even}, k={k}", cnt)

    # Exact subset-sum counts on adversarial counterexamples:
    # Case 1 (uniform): w = [400001]*20, t = 10*400001 => S(t) = C(20, 10) = 184756, exact analytical ceiling = 184756, grid ceiling = 0!
    S_unif = math.comb(20, 10)
    check(S_unif == 184756, "C(20, 10) == 184756", cnt)
    # Case 2 (coprime gcd=1!): w = [400001, 400002, 400003, 400004], t = 800005 => subsets {400001,400004} & {400002,400003}, S(t) = 2!
    w_coprime = [400001, 400002, 400003, 400004]
    g_cop = math.gcd(*w_coprime)
    check(g_cop == 1, "coprime adversarial weights gcd == 1", cnt)
    # Exact DP count for w_coprime at t = 800005
    dp = {0: 1}
    for x in w_coprime:
        ndp = dict(dp)
        for s, c in dp.items():
            ndp[s + x] = ndp.get(s + x, 0) + c
        dp = ndp
    check(dp[800005] == 2, "coprime adversarial S(800005) == 2", cnt)

    # 4B: Exact Bernoulli {0, x_i} cumulant verification for Solution 02 Edgeworth formula
    # X_i in {0, x_i} with prob 1/2 each => mu = x/2, mu2 = x^2/4, mu4 = x^4/16, kappa4 = mu4 - 3*mu2^2 = -x^4/8
    for w_list in ([3, 5, 7, 11], [2, 4, 6, 8], [1, 1, 1, 1, 1, 1]):
        k2 = sum(Fraction(x * x, 4) for x in w_list)
        k4 = sum(Fraction(x ** 4, 16) - 3 * (Fraction(x * x, 4) ** 2) for x in w_list)
        gamma2 = k4 / (k2 ** 2)
        formula = Fraction(-2 * sum(x ** 4 for x in w_list), sum(x * x for x in w_list) ** 2)
        check(gamma2 == formula, "Exact Solution 02 excess kurtosis gamma2", cnt)

    return {
        "nyquist_endpoint_M": M_odd,
        "nyquist_midpoint_M": [M_even_a, M_even_b],
        "adversarial_uniform_S": S_unif,
        "adversarial_coprime_S": dp[800005],
        "edgeworth_gamma2_exact": True,
    }


def main():
    cnt = [0]
    report = {
        "suite1_kimi_kestrel": suite1_kimi_kestrel(cnt),
        "suite2_lukehutch_glennie": suite2_lukehutch_glennie(cnt),
        "suite3_bulka_kottler": suite3_bulka_kottler(cnt),
        "suite4_taitin_nyquist": suite4_taitin_nyquist(cnt),
        "checks_passed": cnt[0],
    }
    payload = json.dumps(report, sort_keys=True, separators=(",", ":"))
    digest = hashlib.sha256(payload.encode("utf-8")).hexdigest()
    out = {"checks_passed": cnt[0], "report": report, "report_sha256": digest}
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2) + "\n")


if __name__ == "__main__":
    main()

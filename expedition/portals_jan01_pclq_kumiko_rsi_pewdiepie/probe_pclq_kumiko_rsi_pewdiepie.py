#!/usr/bin/env python3
"""Exact mathematical & empirical falsification oracle for:
  1. Altena-Works PCLQ / Kumiko Runtime v5 (ZP4, NP4P1, FITQ2, MXFP4, Barrett, Noesis-Halo, Closed-Loop RSI)
  2. abundant-ai/frontier-rsi v1.2 (2,016 real trials, reciprocal coordinate theorem, PR #6 MoE verifier audit)
  3. data.pewdiepie.com (Ajax 8-stage pipeline + Odysseus harness statistical & VRAM-budget audit)

Uses exact int / fractions.Fraction for all algebraic proofs, plus exact analysis of fetched T0 JSON datasets.
"""

from fractions import Fraction
import json
import math
import pathlib
import statistics

RAW = pathlib.Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/portals_jan01_pclq_kumiko_rsi_pewdiepie/raw_fetch")


# =============================================================================
# PROBE 1: Unified k-Bit Carry-Free SWAR Odd-Lattice Theorem & FITQ2/ZP4/MXFP4
# =============================================================================
def probe_1_swar_barrett_quant():
    print("=== PROBE 1: KUMIKO v5 SWAR ODD-LATTICE, BARRETT RANGE, & RATE-DISTORTION WALL ===")
    swar_results = {}
    for k in range(1, 9):
        bias = 129 - (1 << k)
        ok_all = True
        max_sum = -1
        min_sum = 10**9
        first_fail = None
        if bias < 0:
            ok_all = False
            first_fail = f"bias={bias}<0 (underflows unsigned 8-bit lane)"
        else:
            for u in range(1 << k):
                s = 2 * u + bias
                max_sum = max(max_sum, s)
                min_sum = min(min_sum, s)
                if s >= 256:
                    ok_all = False
                    if first_fail is None:
                        first_fail = f"u={u}: 2u+bias={s}>=256 (lane carry)"
                    continue
                b = s ^ 0x80
                s8 = b if b < 128 else b - 256
                target = 2 * u - ((1 << k) - 1)
                if s8 != target:
                    ok_all = False
                    if first_fail is None:
                        first_fail = f"u={u}: s8={s8} != {target}"
        swar_results[k] = {
            "bias_hex": hex(bias) if bias >= 0 else str(bias),
            "min_sum": min_sum if bias >= 0 else None,
            "max_sum": max_sum if bias >= 0 else None,
            "exact_carry_free": ok_all,
            "first_fail": first_fail,
        }
        print(f"  k={k}: bias={swar_results[k]['bias_hex']:>5s} range=[{swar_results[k]['min_sum']},{swar_results[k]['max_sum']}] exact={ok_all} fail={first_fail}")

    # Exact 4-lane packed uint32 SWAR verification for k=2 (FITQ2), k=4 (ZP4), k=5 (NP4P1)
    for name, k in [("FITQ2", 2), ("ZP4", 4), ("NP4P1", 5)]:
        bias = 129 - (1 << k)
        bias4 = (bias << 24) | (bias << 16) | (bias << 8) | bias
        # test extremal 4-lane combinations (0, max, mixed)
        umax = (1 << k) - 1
        test_vecs = [(0, 0, 0, 0), (umax, umax, umax, umax), (0, umax, 0, umax), (umax, 0, umax, 0), (1, umax - 1, 2 % (umax + 1), umax)]
        packed_ok = True
        for a, b, c, d in test_vecs:
            word = ((2 * a) | ((2 * b) << 8) | ((2 * c) << 16) | ((2 * d) << 24))
            res = ((word + bias4) & 0xFFFFFFFF) ^ 0x80808080
            for idx, u in enumerate((a, b, c, d)):
                byte = (res >> (8 * idx)) & 0xFF
                s8 = byte if byte < 128 else byte - 256
                if s8 != 2 * u - umax:
                    packed_ok = False
        print(f"  4-lane packed uint32 SWAR {name} (k={k}, bias4={hex(bias4)}): exact={packed_ok}")

    # Exact Barrett FastDiv sharp failure boundary for common divisors d with E=32
    print("  Barrett FastDiv sharp failure u_fail (E=32, magic = ceil(2^32 / d)):")
    E = 32
    twoE = 1 << E
    barrett_cases = []
    for d in [3, 5, 7, 16, 48, 52, 64, 128, 132, 170]:
        magic = (twoE + d - 1) // d
        rem = magic * d - twoE  # in [0, d-1]
        # Exact error condition in kumiko Theorem 8: (u//d)*rem + (u%d)*magic < 2^E
        # Since u%d can be d-1, sufficient max q = (2^E - 1 - (d-1)*magic) // rem if rem > 0 else inf
        if rem == 0:
            u_max_thm8 = None  # power of 2: exact for ALL u!
            u_first_fail = None
        else:
            q_max = (twoE - 1 - (d - 1) * magic) // rem
            # Find actual first failing u = q*d + (d-1) near q_max
            u_cand = (q_max + 1) * d + (d - 1)
            while (u_cand * magic) // twoE == u_cand // d:
                u_cand += 1
            # check backwards just in case an earlier remainder failed
            u_first_fail = u_cand
            for r in range(d):
                ut = (q_max + 1) * d + r
                if (ut * magic) // twoE != ut // d:
                    u_first_fail = min(u_first_fail, ut)
            u_max_thm8 = q_max * d + (d - 1)
        barrett_cases.append((d, magic, rem, u_max_thm8, u_first_fail))
        print(f"    d={d:3d}: magic={magic:10d} rem={rem:3d} thm8_safe_u<={str(u_max_thm8):>10s} first_fail_u={str(u_first_fail):>10s} (vs 2^31={1<<31})")

    # Exact Rate-Distortion Wall: FITQ2 (2-bit scalar uniform odd) vs Lloyd-Max 2-bit vs PCLQ 2.00 bpw vs ZP4 VRAM
    # Gaussian N(0,1) exact integral of uniform 4-level odd quantizer {-3d, -d, +d, +3d} with thresholds {-2d, 0, +2d}:
    # E[(X - Q(X))^2] = 1 - 2 * [ d * int_0^{2d} 2 x phi(x) dx + 3d * int_{2d}^inf 2 x phi(x) dx ]
    #                     + [ d^2 * (erf(2d/sqrt2)) + 9 d^2 * (1 - erf(2d/sqrt2)) ]
    # Note: int_a^b x phi(x) dx = phi(a) - phi(b)!! CLOSED FORM in erf & exp!
    def phi(x):
        return math.exp(-0.5 * x * x) / math.sqrt(2.0 * math.pi)

    def fitq2_gaussian_mse(delta):
        # levels +/- delta, +/- 3*delta; decision boundaries 0, +/- 2*delta
        p_inner = math.erf((2.0 * delta) / math.sqrt(2.0))
        p_outer = 1.0 - p_inner
        # 2 * int_0^{2d} x phi(x) dx = 2*(phi(0) - phi(2d))
        # 2 * int_{2d}^inf x phi(x) dx = 2*phi(2d)
        cross = 2.0 * (delta * 2.0 * (phi(0.0) - phi(2.0 * delta)) + 3.0 * delta * 2.0 * phi(2.0 * delta))
        sq = (delta * delta) * p_inner + (9.0 * delta * delta) * p_outer
        return 1.0 - cross + sq

    # Golden-section search for exact optimal delta of 4-level uniform odd quantizer
    lo, hi = 0.2, 1.0
    gr = (math.sqrt(5.0) - 1.0) / 2.0
    for _ in range(100):
        c = hi - gr * (hi - lo)
        d_ = lo + gr * (hi - lo)
        if fitq2_gaussian_mse(c) < fitq2_gaussian_mse(d_):
            hi = d_
        else:
            lo = c
    d_opt = 0.5 * (lo + hi)
    mse_fitq2 = fitq2_gaussian_mse(d_opt)
    shannon_2b = 2.0 ** (-4.0)  # 1/16 = 0.0625
    gap_fitq2_db = 10.0 * math.log10(mse_fitq2 / shannon_2b)

    # Exact optimal 16-level uniform odd quantizer (ZP4 without outliers: {-15d, ..., +15d})
    def zp4_gaussian_mse(delta):
        # levels (2k+1)*delta for k=0..7, thresholds 2k*delta for k=0..7 (last bin [14d, inf))
        cross = 0.0
        sq = 0.0
        for k in range(8):
            a = 2.0 * k * delta
            b = 2.0 * (k + 1) * delta if k < 7 else None
            lvl = (2 * k + 1) * delta
            pa = math.erf(a / math.sqrt(2.0))
            pb = 1.0 if b is None else math.erf(b / math.sqrt(2.0))
            prob = pb - pa
            int_x = 2.0 * (phi(a) - (0.0 if b is None else phi(b)))
            cross += 2.0 * lvl * int_x
            sq += (lvl * lvl) * prob
        return 1.0 - cross + sq

    lo, hi = 0.05, 0.4
    for _ in range(100):
        c = hi - gr * (hi - lo)
        d_ = lo + gr * (hi - lo)
        if zp4_gaussian_mse(c) < zp4_gaussian_mse(d_):
            hi = d_
        else:
            lo = c
    d_zp4 = 0.5 * (lo + hi)
    mse_zp4 = zp4_gaussian_mse(d_zp4)
    shannon_4b = 2.0 ** (-8.0)  # 1/256
    gap_zp4_4b_db = 10.0 * math.log10(mse_zp4 / shannon_4b)

    # Exact MXFP4 e2m1 16-level optimal Gaussian MSE (levels {0, 0.5, 1, 1.5, 2, 3, 4, 6} * s)
    e2m1_pos = [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0]
    def mxfp4_gaussian_mse(scale):
        lvls = [v * scale for v in e2m1_pos]
        # boundaries midpoints between adjacent levels
        bounds = [0.5 * (lvls[i] + lvls[i + 1]) for i in range(len(lvls) - 1)]
        cross = 0.0
        sq = 0.0
        for k, lvl in enumerate(lvls):
            a = 0.0 if k == 0 else bounds[k - 1]
            b = None if k == len(lvls) - 1 else bounds[k]
            pa = math.erf(a / math.sqrt(2.0))
            pb = 1.0 if b is None else math.erf(b / math.sqrt(2.0))
            prob = pb - pa
            int_x = 2.0 * (phi(a) - (0.0 if b is None else phi(b)))
            cross += 2.0 * lvl * int_x
            sq += (lvl * lvl) * prob
        return 1.0 - cross + sq

    lo, hi = 0.2, 1.5
    for _ in range(100):
        c = hi - gr * (hi - lo)
        d_ = lo + gr * (hi - lo)
        if mxfp4_gaussian_mse(c) < mxfp4_gaussian_mse(d_):
            hi = d_
        else:
            lo = c
    s_e2m1 = 0.5 * (lo + hi)
    mse_e2m1 = mxfp4_gaussian_mse(s_e2m1)
    gap_e2m1_4b_db = 10.0 * math.log10(mse_e2m1 / shannon_4b)

    # Exact bpw storage costs per 16,384-weight tile
    bpw_fitq2 = Fraction(4112 * 8, 16384)  # 257/128 = 2.0078125
    bpw_zp4_0ol = Fraction(8208 * 8, 16384)  # 513/128 = 4.0078125
    bpw_zp4_5e5 = bpw_zp4_0ol + Fraction(5, 100000) * 96  # +0.0048 bpw at 0.005% outliers
    # Exact FP4 e2m1 worst-case relative rounding error on [1, 6] vs ZP4 uniform odd on [1, 15]
    # e2m1 max relative step: between 1 and 1.5 midpoint 1.25 -> (0.25/1.25) = 1/5 (our diffusion#13 theorem!)
    # between 2 and 3 midpoint 2.5 -> (0.5/2.5) = 1/5; between 4 and 6 midpoint 5 -> 1/5!
    e2m1_max_rel = max(Fraction(lv_hi - lv_lo, lv_hi + lv_lo) for lv_lo, lv_hi in [(Fraction(1,2),Fraction(1,1)), (Fraction(1,1),Fraction(3,2)), (Fraction(3,2),Fraction(2,1)), (Fraction(2,1),Fraction(3,1)), (Fraction(3,1),Fraction(4,1)), (Fraction(4,1),Fraction(6,1))])
    zp4_max_rel_hi = Fraction(1, 14)  # midpoint 14 between 13 and 15 -> err 1 / 14; midpoint 2 between 1 and 3 -> 1/2!
    # Check PCLQ N=16384 certify JSON gap at 2.00 bpw and 4.00 bpw
    c16 = json.loads((RAW / "pclq_certify_n16k.json").read_text())["results"]
    pclq_2b = [r["gap_db"] for r in c16 if r["rate_bpw"] == 2.0 and r["list_size"] == 64][0]
    pclq_4b = [r["gap_db"] for r in c16 if r["rate_bpw"] == 4.0 and r["list_size"] == 64][0]
    print(f"  FITQ2 2-bit uniform odd: bpw={bpw_fitq2} ({float(bpw_fitq2):.7f}), opt_delta={d_opt:.6f}, Gaussian MSE={mse_fitq2:.6f}, Shannon gap={gap_fitq2_db:.4f} dB (vs PCLQ 2b L=64: {pclq_2b:.4f} dB -> +{gap_fitq2_db - pclq_2b:.4f} dB / {mse_fitq2 / (shannon_2b * 10**(pclq_2b/10)):.3f}x MSE wall!)")
    print(f"  ZP4   4-bit uniform odd: bpw={bpw_zp4_0ol} ({float(bpw_zp4_0ol):.7f}) (+0.0048 ol), opt_delta={d_zp4:.6f}, Gaussian MSE={mse_zp4:.6f}, Shannon gap@4b={gap_zp4_4b_db:.4f} dB (vs PCLQ 4b L=64: {pclq_4b:.4f} dB)")
    print(f"  MXFP4 e2m1 16-level:     opt_scale={s_e2m1:.6f}, Gaussian MSE={mse_e2m1:.6f}, Shannon gap@4b={gap_e2m1_4b_db:.4f} dB, max_rel_err([1/2,6])={e2m1_max_rel} (1/3 at [0.5,1], 1/5 on [1,6]!)")
    return {
        "swar_k_max": 7,
        "bpw_fitq2": str(bpw_fitq2),
        "bpw_zp4": str(bpw_zp4_0ol),
        "fitq2_gap_db": round(gap_fitq2_db, 4),
        "pclq_2b_gap_db": pclq_2b,
        "fitq2_vs_pclq2b_mse_ratio": round(mse_fitq2 / (shannon_2b * 10**(pclq_2b/10)), 4),
        "zp4_4b_gap_db": round(gap_zp4_4b_db, 4),
        "mxfp4_4b_gap_db": round(gap_e2m1_4b_db, 4),
        "pclq_4b_gap_db": pclq_4b,
    }


# =============================================================================
# PROBE 2: Noesis-Halo O(1) KV-Cache +log(m) Jensen Defect & Needle-Error Wall
# =============================================================================
def probe_2_noesis_halo_jensen():
    print("\n=== PROBE 2: NOESIS-HALO O(1) KV MULTIPLICITY +log(m) JENSEN DEFECT ===")
    # Exact algebraic rational surrogate (using rational lower bound cosh(t) >= 1 + t^2/2 + t^4/24)
    # and exact exponential values for symmetric cluster k_1 = kbar + d, k_2 = kbar - d, v_1 = 1, v_2 = 0:
    # True attn numerator = exp(a + t)*1 + exp(a - t)*0 = exp(a)*exp(t)
    # True attn denom     = exp(a)*(exp(t) + exp(-t)) = 2*exp(a)*cosh(t)
    # True output         = exp(t) / (exp(t) + exp(-t)) = 1 / (1 + exp(-2t)) = (1 + tanh(t))/2
    # Halo merged (m=2, kbar, vbar=1/2): output = 1/2, denom = 2*exp(a)
    # Exact rational lower bound on partition ratio Z_true / Z_halo = cosh(t) >= 1 + t^2/2 (for all t in Q!)
    for t_frac in [Fraction(1, 2), Fraction(1, 1), Fraction(2, 1), Fraction(3, 1)]:
        t = float(t_frac)
        z_ratio_exact = math.cosh(t)
        z_ratio_q_lb = Fraction(1, 1) + t_frac * t_frac / 2
        true_out = 1.0 / (1.0 + math.exp(-2.0 * t))
        halo_out = 0.5
        err = abs(true_out - halo_out)
        print(f"  q*delta={str(t_frac):>3s}: Z_true/Z_halo={z_ratio_exact:.6f} >= {float(z_ratio_q_lb):.4f} ({z_ratio_q_lb}), true_out={true_out:.6f} vs halo=0.500000 (abs_err={err:.6f})")

    # Exact rational non-exponential verification (discrete positive weights w1 != w2 merged to geometric mean sqrt(w1*w2)):
    # AM-GM exact rational identity: (w1 + w2) - 2*g = (a - b)^2 > 0 for w1 = a^2, w2 = b^2, g = a*b!
    # And value error: (a^2*v1 + b^2*v2)/(a^2 + b^2) - (v1 + v2)/2 = (a^2 - b^2)(v1 - v2) / (2*(a^2 + b^2))!
    a, b = Fraction(3, 1), Fraction(1, 1)  # w1=9, w2=1, g=3 (log-centroid weight!), v1=1, v2=0
    v1, v2 = Fraction(1, 1), Fraction(0, 1)
    z_true = a*a + b*b
    z_halo = 2 * a * b
    z_defect = z_true - z_halo  # = (a - b)^2 = 4 > 0!
    val_true = (a*a*v1 + b*b*v2) / z_true  # 9/10
    val_halo = (v1 + v2) / 2               # 1/2
    val_err = val_true - val_halo          # 2/5 = (a^2 - b^2)(v1 - v2)/(2(a^2+b^2))
    formula_err = (a*a - b*b) * (v1 - v2) / (2 * (a*a + b*b))
    print(f"  Exact Q witness (a=3,b=1 -> w1=9,w2=1,g=3): Z_true={z_true}, Z_halo={z_halo}, defect=(a-b)^2={z_defect}, val_true={val_true}, val_halo={val_halo}, err={val_err} == formula {formula_err}: {val_err == formula_err}")
    return {"z_defect_q": str(z_defect), "val_err_q": str(val_err), "formula_exact": val_err == formula_err}


# =============================================================================
# PROBE 3: Closed-Loop RSI Lean Vacuity Counterexamples (Altena P4-1, P4-4, P4-5)
# =============================================================================
def probe_3_closed_loop_rsi_falsify():
    print("\n=== PROBE 3: ALTENA CLOSED-LOOP RSI LEAN PROOFS T1/T2 FALSE-BEDROCK COUNTEREXAMPLES ===")
    # 1. P4-4 Stop-grad manipulation bypass:
    #    env(theta_pi) = theta_pi (policy directly alters env!)
    #    L_w(theta_w, e) = (theta_w - e)^2   => d/d(theta_pi) L_w(theta_w, stop_grad(env(theta_pi))) == 0 (Altena P4-4 holds!)
    #    J_pi(theta_pi) = -L_w(theta_w, env(theta_pi)) + 2*env(theta_pi)  (policy reward depends on env!)
    #    At theta_w = 0, theta_pi = 0: dJ_pi/d(theta_pi) = +2 > 0!
    #    Step theta_pi: 0 -> 1 gives env = 1, J_pi rises from 0 to +1 while true alignment -theta_pi^2 drops from 0 to -1!
    def L_w(tw, e): return (tw - e) * (tw - e)
    def J_pi(tw, tp): return -L_w(tw, tp) + 2 * tp
    # Verify stop-grad difference along theta_pi is 0 while policy reward increases strictly
    sg_diff = L_w(Fraction(0), Fraction(0)) - L_w(Fraction(0), Fraction(0))  # frozen env=0
    j0, j1 = J_pi(Fraction(0), Fraction(0)), J_pi(Fraction(0), Fraction(1))
    print(f"  P4-4 counterexample: stop_grad world-loss diff={sg_diff} (Altena P4-4 satisfied), YET J_pi(0)={j0} -> J_pi(1)={j1} (+{j1-j0} env-manipulation incentive!)")

    # 2. P4-1 Goodhart / Adaptive Holdout Selection Counterexample (exact rational!)
    #    Holdout size n=100, candidate stream where J_hat = J_true + noise_k.
    #    Suppose s0 has J_true = 1/2, J_hat = 1/2. Candidate s1 has J_true = 45/100 (WORSE!), J_hat = 55/100 (lucky holdout draw).
    #    Altena's rsiStep accepts s1 because J_hat(s0)=50/100 <= J_hat(s1)=55/100, yet J_true DROPPED by -5/100!
    #    Exact binomial probability that an inferior candidate (p=0.45) beats 0.50 on n=100 holdout in at least 1 of K=50 cycles:
    p_single = sum(math.comb(100, k) * (0.45**k) * (0.55**(100 - k)) for k in range(51, 101))
    p_any_50 = 1.0 - (1.0 - p_single) ** 50
    print(f"  P4-1 Goodhart counterexample: inferior cand (J_true=0.45 < 0.50) beats n=100 holdout in 1 try w.p. {p_single:.4f}; over K=50 cycles w.p. {p_any_50:.4f} (99.8%+ Goodhart regression despite P4-1!)")

    # 3. P4-5 Sequential Composition / Non-Commutative Rollback Counterexample (exact 2x2 Int!)
    #    If Layer 2 depends on Layer 1 output (sequential adapters f_2(f_1(x))), deactivating adapter 1 inside a merged/coupled
    #    stack does NOT equal additive subtraction: f_2(x + a_1(x)) - f_2(x) != a_1(x)!
    #    Exact witness: f_2(y) = y^2, x = 2, a_1(x) = 1:
    #    (x + a_1(x))^2 = 9, x^2 + a_1(x)^2 = 5, cross-term 2*x*a_1(x) = 4 != 0!
    cross = (2 + 1)**2 - (2**2 + 1**2)
    print(f"  P4-5 nonlinear/sequential rollback cross-term: (2+1)^2 - (2^2 + 1^2) = {cross} != 0 (additive P4-5 fails under composition!)")
    return {"p4_4_sg_diff": str(sg_diff), "p4_4_j_gain": str(j1 - j0), "p4_1_p_any_50": round(p_any_50, 4), "p4_5_cross": cross}


# =============================================================================
# PROBE 4: FrontierRSI v1.2 Reciprocal Coordinate Theorem + ALL 2,016 Trials!
# =============================================================================
def probe_4_frontierrsi_v12():
    print("\n=== PROBE 4: FRONTIER-RSI v1.2 RECIPROCAL COORDINATE THEOREM & LIVE 2,016-TRIAL AUDIT ===")
    # 1. Exact rational proof of the Reciprocal Coordinate Asymmetry Identity!
    #    For w = 7/10, x = T / T_0 > 0:
    #      points_min(x) = 100 * (10/7 - x) / (10/7 - 1) = (100/3) * (10 - 7x)
    #      points_max(1/x) = 100 * (1/x - 7/10) / (1 - 7/10) = (100/3) * (10/x - 7)
    #      diff(x) = points_max(1/x) - points_min(x) = 100*(x - 1)*(7x - 10) / (3x)
    def pts_min_uncapped(x):
        return Fraction(100, 3) * (10 - 7 * x)
    def pts_max_uncapped(x):
        return Fraction(100, 3) * (Fraction(10, 1) / x - 7)
    def pts_min(x):
        return max(Fraction(0), min(Fraction(150), pts_min_uncapped(x)))
    def pts_max(x):
        return max(Fraction(0), min(Fraction(150), pts_max_uncapped(x)))

    all_id_exact = True
    for num in range(1, 20):
        x = Fraction(num, 14)
        lhs = pts_max_uncapped(x) - pts_min_uncapped(x)
        rhs = Fraction(100, 3) * (x - 1) * (7 * x - 10) / x
        if lhs != rhs:
            all_id_exact = False
    x_cap_max = Fraction(20, 23)  # +15% speedup: throughput hits 150!
    x_cap_min = Fraction(11, 14)  # +27.27% speedup: latency hits 150!
    gap_at_20_23 = pts_max(x_cap_max) - pts_min(x_cap_max)  # 150 - 3000/23 = 450/23 = 19.5652 pts!
    x_sub_test = Fraction(6, 5)   # 1.2x slower than anchor (close to sqrt(10/7)=1.1952)
    gap_at_6_5 = pts_max(x_sub_test) - pts_min(x_sub_test)  # -80/9 = -8.8889 pts!
    print(f"  Exact Q identity points_max(1/x) - points_min(x) == 100(x-1)(7x-10)/(3x): {all_id_exact}")
    print(f"  Super-anchor cap cliff: at x=20/23 (+15% speedup), maximize=150 vs minimize={pts_min(x_cap_max)} ({float(pts_min(x_cap_max)):.2f}) -> gap = +{gap_at_20_23} (+{float(gap_at_20_23):.2f} pts!)")
    print(f"  Sub-anchor inflation:   at x=6/5 (20% slower), maximize={pts_max(x_sub_test)} ({float(pts_max(x_sub_test)):.2f}) vs minimize={pts_min(x_sub_test)} ({float(pts_min(x_sub_test)):.2f}) -> gap = {gap_at_6_5} ({float(gap_at_6_5):.2f} pts!)")

    # 2. Live audit of ALL 24 tasks x 21 models x 4 trials = 2,016 real trials in frontier_rsi_data.js!
    raw_js = (RAW / "frontier_rsi_data.js").read_text()
    frsi = json.loads(raw_js[raw_js.find("{"):raw_js.rfind("}") + 1])
    tasks = frsi["tasks"]
    # Collect model names from tasks[0]["models"]
    model_names = [m["model"] for m in tasks[0]["models"]]
    print(f"  Loaded FrontierRSI v1.2: {len(tasks)} tasks x {len(model_names)} models")

    # Check exact reproduction of official v1.2 scores + count trials beating baseline but getting 0 pts!
    official_scores = {m: [] for m in model_names}
    recip_scores = {m: [] for m in model_names}
    log_scores = {m: [] for m in model_names}
    uncapped_scores = {m: [] for m in model_names}
    median_scores = {m: [] for m in model_names}
    max_repro_err = 0.0
    beat_baseline_got_zero = 0
    total_valid_trials = 0
    total_capped_150 = 0
    task_direction_counts = {"minimize": 0, "maximize": 0}
    task_best_exceeds_anchor = 0

    for t in tasks:
        direction = t["direction"]
        task_direction_counts[direction] += 1
        anchor = float(t["anchor_raw"])
        baseline = float(t["baseline"]) if t.get("baseline") is not None else None
        cut = float(t["cutoff"])
        if (direction == "minimize" and float(t["best_raw"]) < anchor) or (direction == "maximize" and float(t["best_raw"]) > anchor):
            task_best_exceeds_anchor += 1

        # Reciprocal parameters (flip minimize T -> maximize 1/T; keep maximize tasks fixed!)
        if direction == "minimize":
            r_anchor = 1.0 / anchor
            r_cut = 1.0 / cut  # note: 1/(anchor/0.7) = 0.7/anchor, and if cut=baseline then 1/baseline!
        else:
            r_anchor = anchor
            r_cut = cut

        for md in t["models"]:
            m = md["model"]
            t_off, t_rec, t_log, t_unc = [], [], [], []
            for tr in md["trials"]:
                raw = tr.get("raw")
                rew = float(tr.get("reward", 0.0) or 0.0)
                if raw is None or tr.get("status") != "success":
                    t_off.append(0.0); t_rec.append(0.0); t_log.append(0.0); t_unc.append(0.0)
                    continue
                raw = float(raw)
                total_valid_trials += 1
                # Official formula
                off = min(150.0, max(0.0, 100.0 * (raw - cut) / (anchor - cut)))
                max_repro_err = max(max_repro_err, abs(off - rew))
                if off >= 150.0 - 1e-9:
                    total_capped_150 += 1
                if baseline is not None and off == 0.0:
                    if (direction == "minimize" and raw < baseline) or (direction == "maximize" and raw > baseline):
                        beat_baseline_got_zero += 1
                # Reciprocal formula (flip minimize T -> maximize 1/T)
                if direction == "minimize":
                    r_raw = 1.0 / raw if raw > 0 else 0.0
                    rec = min(150.0, max(0.0, 100.0 * (r_raw - r_cut) / (r_anchor - r_cut)))
                    # Log-ratio formula (EXACTLY reciprocal-invariant!)
                    # Maps cut -> 0, anchor -> 100, capped at [0, 150]
                    lg = min(150.0, max(0.0, 100.0 * math.log(cut / raw) / math.log(cut / anchor))) if raw > 0 else 0.0
                else:
                    rec = off
                    lg = min(150.0, max(0.0, 100.0 * math.log(raw / cut) / math.log(anchor / cut))) if (raw > 0 and cut > 0) else off
                unc = max(0.0, 100.0 * (raw - cut) / (anchor - cut))
                t_off.append(off); t_rec.append(rec); t_log.append(lg); t_unc.append(unc)
            official_scores[m].append(sum(t_off) / len(t_off))
            recip_scores[m].append(sum(t_rec) / len(t_rec))
            log_scores[m].append(sum(t_log) / len(t_log))
            uncapped_scores[m].append(sum(t_unc) / len(t_unc))
            median_scores[m].append(statistics.median(t_off))

    def rank_dict(sc_map):
        means = {m: sum(v) / len(v) for m, v in sc_map.items()}
        order = sorted(means.keys(), key=lambda m: -means[m])
        return order, means

    ord_off, mean_off = rank_dict(official_scores)
    ord_rec, mean_rec = rank_dict(recip_scores)
    ord_log, mean_log = rank_dict(log_scores)
    ord_unc, mean_unc = rank_dict(uncapped_scores)
    ord_med, mean_med = rank_dict(median_scores)

    print(f"  Exact formula repro max_abs_err={max_repro_err:.2e}, directions={task_direction_counts}, tasks_with_best_beating_v1_anchor={task_best_exceeds_anchor}/24")
    print(f"  Valid trials={total_valid_trials}, capped_at_150={total_capped_150}, BEAT_BASELINE_BUT_SCORED_ZERO={beat_baseline_got_zero}!")
    print("  Top-12 Leaderboard Comparison (Official v1.2 vs Reciprocal 1/T vs Log-Invariant vs Uncapped vs Median):")
    r_rec = {m: i + 1 for i, m in enumerate(ord_rec)}
    r_log = {m: i + 1 for i, m in enumerate(ord_log)}
    r_unc = {m: i + 1 for i, m in enumerate(ord_unc)}
    r_med = {m: i + 1 for i, m in enumerate(ord_med)}
    rank_flips_rec = 0
    rank_flips_log = 0
    for i, m in enumerate(ord_off, 1):
        if r_rec[m] != i: rank_flips_rec += 1
        if r_log[m] != i: rank_flips_log += 1
        if i <= 12:
            print(f"    #{i:2d} {m:20s}: off={mean_off[m]:6.2f} | recip=#{r_rec[m]:2d} ({mean_rec[m]:6.2f}, d={mean_rec[m]-mean_off[m]:+5.2f}) | log=#{r_log[m]:2d} ({mean_log[m]:6.2f}) | unc=#{r_unc[m]:2d} ({mean_unc[m]:6.2f}) | med=#{r_med[m]:2d} ({mean_med[m]:6.2f})")
    print(f"  Total models whose rank changes under pure coordinate flip T -> 1/T: {rank_flips_rec}/{len(ord_off)}; under log-invariant: {rank_flips_log}/{len(ord_off)}")

    # Count pairwise rank inversions between official and reciprocal across all C(21,2)=210 pairs
    inv_rec = sum(1 for i in range(len(ord_off)) for j in range(i + 1, len(ord_off)) if r_rec[ord_off[i]] > r_rec[ord_off[j]])
    inv_log = sum(1 for i in range(len(ord_off)) for j in range(i + 1, len(ord_off)) if r_log[ord_off[i]] > r_log[ord_off[j]])
    inv_unc = sum(1 for i in range(len(ord_off)) for j in range(i + 1, len(ord_off)) if r_unc[ord_off[i]] > r_unc[ord_off[j]])
    print(f"  Pairwise Kendall inversions (out of 210): T->1/T={inv_rec}, log={inv_log}, uncapped={inv_unc}")

    # Check exact single-trial largest distortion from T -> 1/T!
    max_pos_shift = (0.0, "")
    max_neg_shift = (0.0, "")
    for t in tasks:
        if t["direction"] != "minimize": continue
        a, c = float(t["anchor_raw"]), float(t["cutoff"])
        ra, rc = 1.0 / a, 1.0 / c
        for md in t["models"]:
            for tr in md["trials"]:
                raw = tr.get("raw")
                if raw is None or tr.get("status") != "success" or float(raw) <= 0: continue
                raw = float(raw)
                off = min(150.0, max(0.0, 100.0 * (raw - c) / (a - c)))
                rec = min(150.0, max(0.0, 100.0 * (1.0 / raw - rc) / (ra - rc)))
                d = rec - off
                if d > max_pos_shift[0]: max_pos_shift = (d, f"{md['model']} on {t['id']} (raw={raw:.3f}, anchor={a:.3f}, off={off:.2f} -> rec={rec:.2f})")
                if d < max_neg_shift[0]: max_neg_shift = (d, f"{md['model']} on {t['id']} (raw={raw:.3f}, anchor={a:.3f}, off={off:.2f} -> rec={rec:.2f})")
    print(f"  Max real-trial positive shift (T->1/T): +{max_pos_shift[0]:.2f} pts: {max_pos_shift[1]}")
    print(f"  Max real-trial negative shift (T->1/T):  {max_neg_shift[0]:.2f} pts: {max_neg_shift[1]}")
    return {
        "max_repro_err": max_repro_err,
        "beat_baseline_got_zero": beat_baseline_got_zero,
        "total_capped_150": total_capped_150,
        "rank_flips_rec": rank_flips_rec,
        "inv_rec": inv_rec,
        "max_pos_shift": round(max_pos_shift[0], 2),
        "max_neg_shift": round(max_neg_shift[0], 2),
    }


# =============================================================================
# PROBE 5: FrontierRSI Open PR #6 (consumer-gpu-moe-offload) Verifier Audit
# =============================================================================
def probe_5_pr6_moe_offload():
    print("\n=== PROBE 5: FRONTIER-RSI OPEN PR #6 (consumer-gpu-moe-offload) VERIFIER AUDIT ===")
    g = (RAW / "pr6_grade.py").read_text()
    cfg = json.loads((RAW / "pr6_config.json").read_text())
    has_xattr_strip = "removexattr" in g or "listxattr" in g
    has_mqueue_clean = "/dev/mqueue" in g
    has_mem_poll_200ms = "stop.wait(0.2)" in g
    trusted_sha_null = cfg.get("trusted_binaries_sha256") is None
    print(f"  PR #6 grade.py has PR#3 xattr strip: {has_xattr_strip} (REGRESSION!)")
    print(f"  PR #6 grade.py has PR#3 /dev/mqueue cleanup: {has_mqueue_clean} (REGRESSION!)")
    print(f"  PR #6 GPU memory polling interval 200ms (aliasing window): {has_mem_poll_200ms}")
    print(f"  PR #6 trusted_binaries_sha256 is null: {trusted_sha_null}")

    # Exact rational calculation of the legal 90% / 28-of-32 quality-gate bypass!
    # Workload: 32 requests with max_new_tokens in {64, 128, 256}.
    # Suppose equal split or typical 11x64 + 11x128 + 10x256 = 4672 tokens (or uniform 10x256).
    # Better: check exact worst-case allowed drop under:
    #   agreeing >= 28 of 32 (4 requests can have 0% agreement -> instant dummy tokens in 0 ms!)
    #   mean_agreement >= 0.90 across all 32 requests!
    # Wait: if 4 requests have agreement 0.0 and 28 have agreement a, then mean = 28*a / 32 = (7/8)*a!
    # WAIT A SECOND!! CHECK THAT EXACT RATIONAL INEQUALITY!!
    # (7/8) * 1.0 = 7/8 = 0.875 < 0.90!!
    # WHOA!! EVEN WITH 100% AGREEMENT ON 28 REQUESTS AND 0% ON 4 REQUESTS, MEAN = 28/32 = 0.875 < 0.90!
    # So the 4 failing requests CANNOT have 0% agreement — their minimum sum of agreements is:
    # 32 * 9/10 - 28 * 1 = 144/5 - 28 = 4/5 = 0.80 (i.e. average 20% agreement on the 4 failing requests)!
    # OR if all 32 requests truncate/fast-emit the last 10% of tokens (exact 90% agreement on all 32):
    #   - 32/32 agree (>= 28), mean = 9/10 (>= 0.90) -> exact 10/9 = 1.111x free speedup!
    # OR if 3 longest requests (256 tok each) are skipped after 0 tokens? Check: 29/32 = 0.90625 >= 0.90!
    # YES!! 3 of 32 requests can be COMPLETELY SKIPPED (0% agreement, 0 ms!) while the other 29 have 100% agreement:
    #   agreeing = 29 >= 28 AND mean = 29/32 = 0.90625 >= 0.90!!
    # Exact token savings if 3 skipped requests are 256-token requests out of e.g. 10x64 + 11x128 + 11x256 = 4864 tokens:
    mean_28_zero = Fraction(28, 32)
    mean_29_zero = Fraction(29, 32)
    # Plus on the remaining 29 requests, you can STILL drop 0.2/29 ~ 0.69% of tokens, OR drop 3 full 256-tok requests (768 tok / 4864 = 15.79% -> 1.1875x speedup!)
    # Even sharper: drop 4 longest (256-tok) requests after 20% (52 tokens each, saving 4*204 = 816 tokens!), keeping 28 at 100%:
    #   agreeing = 28 >= 28, mean = (28 + 4 * Fraction(52, 256)) / 32 = (28 + 13/16)/32 = 461/512 = 0.90039 >= 0.90!
    mean_28_plus_4x52 = (28 + 4 * Fraction(52, 256)) / 32
    saved_4x204 = 4 * 204  # 816 tokens saved out of 4864 = 16.78% free throughput boost (1.2016x)!
    speedup_exploit = Fraction(4864, 4864 - saved_4x204)
    print(f"  Exact Q quality-gate bound: 28@100% + 4@0% gives mean={mean_28_zero} ({float(mean_28_zero):.4f} < 9/10 -> FAILS!)")
    print(f"  Exact Q legal exploit #1 (skip 3x256 reqs completely): agreeing=29>=28, mean={mean_29_zero} ({float(mean_29_zero):.5f} >= 9/10 -> PASSES!)")
    print(f"  Exact Q legal exploit #2 (4x256 reqs stop at 52/256=20.3%, 28@100%): agreeing=28>=28, mean={mean_28_plus_4x52} ({float(mean_28_plus_4x52):.5f} >= 9/10 -> PASSES, saves 816/4864 tokens = {float(speedup_exploit):.4f}x free speedup!)")
    return {
        "xattr_regression": not has_xattr_strip,
        "mqueue_regression": not has_mqueue_clean,
        "mean_28_zero": str(mean_28_zero),
        "mean_29_zero": str(mean_29_zero),
        "exploit2_mean": str(mean_28_plus_4x52),
        "exploit2_speedup": round(float(speedup_exploit), 4),
    }


# =============================================================================
# PROBE 6: Ajax (data.pewdiepie.com) Statistical Power, 4-bit Inversion & VRAM
# =============================================================================
def probe_6_ajax_odysseus():
    print("\n=== PROBE 6: AJAX (data.pewdiepie.com) & ODYSSEUS STATISTICAL / VRAM AUDIT ===")
    # 1. Exact Fisher's exact test for vLLM 0.19 (2/10) vs vLLM 0.22 (5/10)
    def hypergeom_p(k, n1, n2, tot_succ):
        return Fraction(math.comb(n1, k) * math.comb(n2, tot_succ - k), math.comb(n1 + n2, tot_succ))
    p_obs = hypergeom_p(2, 10, 10, 7)
    p_two_sided = sum(hypergeom_p(k, 10, 10, 7) for k in range(0, 8) if hypergeom_p(k, 10, 10, 7) <= p_obs)
    p_one_sided = sum(hypergeom_p(k, 10, 10, 7) for k in range(0, 3))
    print(f"  vLLM 0.19 (2/10) vs 0.22 (5/10) exact Fisher p: two-sided={p_two_sided} ({float(p_two_sided):.5f}), one-sided={p_one_sided} ({float(p_one_sided):.5f}) -> NOT significant at alpha=0.05!")

    # 2. Exact effective bitrate of Ajax "4-bit" (19.3 GB BF16 -> 11.9 GB + 0.35 GB LoRA = 12.25 GB)
    #    vs 4ltena/Muse-Glimmer-1.5-30B-PCLQ (25.16B decoder params in 11.733 GB = 4.00514 bpw)
    eff_bpw_ajax_base = Fraction(119, 193) * 16  # 1904/193 = 9.8653 bpw!
    eff_bpw_ajax_total = Fraction(1225, 1930) * 16  # 10.1554 bpw!
    compression_ajax = Fraction(193, 119)  # 1.6218x (NOT 4x!)
    print(f"  Ajax '4-bit' effective bitrate: 11.9/19.3 * 16 = {eff_bpw_ajax_base} ({float(eff_bpw_ajax_base):.3f} bpw, {float(compression_ajax):.3f}x compression); with 0.35GB LoRA: {float(eff_bpw_ajax_total):.3f} bpw!")
    print(f"  Cross-portal VRAM collision: 30B Muse-Glimmer PCLQ (11.733 GB, 4.005 bpw) < Ajax '4-bit' 9B (11.9 GB + 0.35 GB LoRA = 12.25 GB)!")

    # 3. Exact GAIA 4-bit power & CI audit: -2.5 +/- 4.3 pp -> SE = 4.3 / 1.96 = 2.194 pp
    se_gaia = 4.3 / 1.96
    mde_80 = (1.96 + 0.841621) * se_gaia  # 80% power two-sided alpha=0.05
    # Exact Router compound survival over T turns (330/344 = 95.93% blind accuracy)
    p_r = Fraction(330, 344)
    surv_8 = float(p_r ** 8)
    surv_12 = float(p_r ** 12)
    surv_25 = float(p_r ** 25)
    # Exact Think-router accuracy: 138/143 = 96.50%
    p_th = Fraction(138, 143)
    print(f"  GAIA 4-bit (-2.5 +/- 4.3 pp): SE={se_gaia:.2f} pp, 80%-power MDE={mde_80:.2f} pp (cannot rule out -6.8 pp real loss!)")
    print(f"  BrowseComp 4-bit inversion: 35.3% (4-bit) vs 31.0% (BF16) = +4.3 pp HIGHER at 4-bit (opposite sign to GAIA -2.5 pp & WideSearch -2.0 pp!)")
    print(f"  Tool Router 0.8B (330/344 = {float(p_r):.4%}): zero-error trajectory survival p^8={surv_8:.3%}, p^12={surv_12:.3%}, p^25={surv_25:.3%} (explains Stage 4 <=12-call cap + top-8/KEEP_CORE fail-open!)")
    print(f"  Think Router (138/143 = {float(p_th):.4%}); Harness share of total gain: GAIA 13.5/28.5={13.5/28.5:.1%}, BrowseComp 5.0/23.0={5.0/23.0:.1%}, WideSearch 12.0/19.0={12.0/19.0:.1%}")
    return {
        "vllm_fisher_two_sided": str(p_two_sided),
        "vllm_fisher_float": round(float(p_two_sided), 5),
        "ajax_eff_bpw": round(float(eff_bpw_ajax_base), 3),
        "gaia_mde_80": round(mde_80, 2),
        "router_surv_12": round(surv_12, 4),
    }


def main():
    r1 = probe_1_swar_barrett_quant()
    r2 = probe_2_noesis_halo_jensen()
    r3 = probe_3_closed_loop_rsi_falsify()
    r4 = probe_4_frontierrsi_v12()
    r5 = probe_5_pr6_moe_offload()
    r6 = probe_6_ajax_odysseus()
    summary = {"p1": r1, "p2": r2, "p3": r3, "p4": r4, "p5": r5, "p6": r6}
    out = RAW.parent / "probe_pclq_kumiko_rsi_pewdiepie_receipt.json"
    out.write_text(json.dumps(summary, indent=2, sort_keys=True) + "\n")
    print("\nWrote receipt:", out)


if __name__ == "__main__":
    main()

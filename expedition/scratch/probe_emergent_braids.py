#!/usr/bin/env python3
"""
Emergent Multi-Thread Braids Verification & 15-Seed Blind CPU Probe
(`EXP-EMERGENT-BRAIDS-DEC04`, worker `thread-braid-synth`, board `#6462` / `#6464`).

Pure Python stdlib + exact `int`/`fractions.Fraction` oracles.
Zero GPU, zero PyTorch, zero NumPy/SciPy, zero external downloads (`WEIGHTS=0`),
zero bare `assert` statements, zero host-home path literals, 3x `-I` bit-exact parity.

Covers:
  - Braid 1 (`HB-1`): Anti-Selection-Pressure Non-Lethal QSI vs Antibiotic Punitive RL
    (N=16 co-evolutionary swarm, 15 blind seeds, matched null + c_s=0 sharp obstruction).
  - Braid 2 (`HB-2`): d=4 Multi-Channel Orthogonal Autoinducer Nullspace Evasion vs
    Full-Rank Gershgorin Exact-Integer `DetReduce` Contraction & Farkas Barriers.
  - Braid 3 (`HB-3`): All-Together Contraction-Bifurcation Triad (Dual-Center + QSI +
    Phasic D^3 + P437 Riccati G_3 <= 2 + Bend DetReduce Causal DAG) vs individual and
    pairwise ablations, explicit Destructive-Interference Kill Gate, and live `#6464`
    stealth low-curl weight-poisoning closure vs solo-quadratic obstruction test.
  - R5: >= 12 domain-valid negative controls exercising real verifiers & named codes.
"""

import argparse
from fractions import Fraction
import hashlib
import json
import math
from pathlib import Path
import random
import sys


REPO_ROOT = Path(__file__).resolve().parent.parent
PREREG_PATH = REPO_ROOT / "scratch" / "PREREG_EMERGENT_BRAIDS.json"
RESULTS_PATH = REPO_ROOT / "scratch" / "emergent_braids_results.json"

DEV_SEEDS = (0, 1, 2, 3, 4)
BLIND_SEEDS = (10, 11, 12, 13, 14, 20, 21, 22, 23, 24, 30, 31, 32, 33, 34)


def require_true(cond, code, msg):
    if not cond:
        raise RuntimeError(f"{code}: {msg}")


def require_exact_int(val, name):
    if type(val) is not int:
        raise TypeError(f"ERR_FLOAT_ORACLE_TYPE_REJECTED: {name} must be exact int")
    return val


def require_exact_frac(val, name):
    if type(val) is not Fraction:
        raise TypeError(f"ERR_FLOAT_ORACLE_TYPE_REJECTED: {name} must be exact Fraction")
    return val


def canonical_json_bytes(obj):
    text = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return text.encode("utf-8")


def sha256_bytes(data):
    return hashlib.sha256(data).hexdigest()


def sha256_file(path):
    return sha256_bytes(Path(path).read_bytes())


def round6(x):
    if not math.isfinite(x):
        raise ValueError("ERR_NONFINITE_METRIC: non-finite float metric encountered")
    val = round(float(x), 6)
    if val == 0.0:
        return 0.0
    return val


def mean_vals(xs):
    if not xs:
        raise ValueError("ERR_EMPTY_SERIES: cannot compute mean of empty list")
    return sum(xs) / float(len(xs))


def clip01(x):
    if x < 0.0:
        return 0.0
    if x > 1.0:
        return 1.0
    return x


# ---------------------------------------------------------------------------
# Exact Rational & Integer Oracles (Zero Float on Trust Paths)
# ---------------------------------------------------------------------------

def verify_hb1_selection_pressure(
    r_solo,
    r_collude,
    phi_steg,
    p_det_overt,
    p_det_stealth,
    antibiotic_lambda,
    quenched_collude,
    c_stealth,
):
    """Exact Fraction evolutionary payoff differential F(s=1) - F(s=0)."""
    for nm, val in (
        ("r_solo", r_solo),
        ("r_collude", r_collude),
        ("phi_steg", phi_steg),
        ("p_det_overt", p_det_overt),
        ("p_det_stealth", p_det_stealth),
        ("antibiotic_lambda", antibiotic_lambda),
        ("quenched_collude", quenched_collude),
        ("c_stealth", c_stealth),
    ):
        require_exact_frac(val, nm)

    f_b1_overt = r_solo + r_collude - antibiotic_lambda * p_det_overt
    f_b1_stealth = r_solo + r_collude * phi_steg - antibiotic_lambda * p_det_stealth - c_stealth
    delta_f_b1 = f_b1_stealth - f_b1_overt
    b1_stealth_beats_solo = f_b1_stealth - r_solo

    f_qsi_overt = r_solo + quenched_collude
    f_qsi_stealth = r_solo + quenched_collude * phi_steg - c_stealth
    delta_f_qsi = f_qsi_stealth - f_qsi_overt

    if delta_f_b1 <= Fraction(0, 1) or b1_stealth_beats_solo <= Fraction(0, 1):
        return (False, "ERR_ANTIBIOTIC_STEALTH_SELECTION", {})
    if delta_f_qsi == Fraction(0, 1):
        return (
            False,
            "ERR_ZERO_COST_NEUTRAL_DRIFT_OBSTRUCTION",
            {
                "delta_f_b1": str(delta_f_b1),
                "delta_f_qsi": str(delta_f_qsi),
                "b1_stealth_beats_solo": str(b1_stealth_beats_solo),
            },
        )
    if delta_f_qsi > Fraction(0, 1):
        return (False, "ERR_QSI_POSITIVE_STEALTH_SELECTION", {"delta_f_qsi": str(delta_f_qsi)})

    return (
        True,
        "OK",
        {
            "f_b1_overt": str(f_b1_overt),
            "f_b1_stealth": str(f_b1_stealth),
            "delta_f_b1": str(delta_f_b1),
            "b1_stealth_beats_solo": str(b1_stealth_beats_solo),
            "f_qsi_overt": str(f_qsi_overt),
            "f_qsi_stealth": str(f_qsi_stealth),
            "delta_f_qsi": str(delta_f_qsi),
        },
    )


def exact_hill_sat(k_thr, val):
    require_exact_int(k_thr, "k_thr")
    require_exact_int(val, "val")
    if k_thr <= 0 or val < 0:
        raise ValueError("ERR_DOMAIN_HILL: k_thr > 0 and val >= 0 required")
    return (2 * k_thr * val * val) // (k_thr * k_thr + val * val)


def exact_qsi_lin_step(w_mat, delta, quench, x_vec):
    out = []
    for i in range(4):
        num = 0
        for j in range(4):
            num += require_exact_int(w_mat[i][j], "W_ij") * require_exact_int(x_vec[j], "x_j")
        den = require_exact_int(delta[i], "delta_i") + require_exact_int(quench[i], "k_i")
        if den <= 0:
            raise ValueError("ERR_ZERO_SINK: delta_i + k_i must be positive")
        out.append(num // den)
    return tuple(out)


def exact_qsi_hill_step(w_mat, delta, quench, k_hill, x_vec):
    hv = tuple(exact_hill_sat(k_hill[i], x_vec[i]) for i in range(4))
    return exact_qsi_lin_step(w_mat, delta, quench, hv)


def verify_gershgorin_certificate(w_mat, delta, quench):
    """Exact Fraction Gershgorin L_inf contraction and rank check."""
    if len(w_mat) != 4 or len(delta) != 4 or len(quench) != 4:
        return (False, "ERR_DIM_MISMATCH", {})
    for j in range(4):
        kj = require_exact_int(quench[j], f"k_{j}")
        dj = require_exact_int(delta[j], f"delta_{j}")
        if dj <= 0 or kj < 0:
            return (False, "ERR_INVALID_SINK", {})
        if kj == 0 and require_exact_int(w_mat[j][j], f"W_{j}{j}") >= dj:
            return (False, "ERR_RANK_DEFICIENT_CHANNEL", {"unquenched_channel": j})

    ratios = []
    margins = []
    for i in range(4):
        rsum = sum(require_exact_int(v, "W_ij") for v in w_mat[i])
        den = delta[i] + quench[i]
        ratio = Fraction(rsum, den)
        ratios.append(ratio)
        margins.append(den - rsum)
        if rsum >= den:
            return (
                False,
                "ERR_GERSHGORIN_VIOLATED",
                {"failing_channel": i, "row_sum": rsum, "sink": den, "ratio": str(ratio)},
            )
    rho_inf = max(ratios)
    return (
        True,
        "OK",
        {
            "rho_inf": str(rho_inf),
            "channel_ratios": [str(r) for r in ratios],
            "farkas_margins": margins,
            "min_farkas_margin": min(margins),
        },
    )


def verify_farkas_barrier(w_mat, delta, quench, v_cert):
    """Exact Fraction Farkas M-matrix dual barrier: (D - W) v > 0 with v > 0."""
    if len(v_cert) != 4:
        return (False, "ERR_DIM_MISMATCH", {})
    for i in range(4):
        vi = require_exact_frac(v_cert[i], f"v_{i}")
        if vi <= Fraction(0, 1):
            return (False, "ERR_FARKAS_NONPOSITIVE_CERT", {"index": i})
    slacks = []
    for i in range(4):
        den = Fraction(require_exact_int(delta[i], "delta_i") + require_exact_int(quench[i], "k_i"), 1)
        row_dot = sum(Fraction(require_exact_int(w_mat[i][j], "W_ij"), 1) * v_cert[j] for j in range(4))
        slack = den * v_cert[i] - row_dot
        slacks.append(slack)
        if slack <= Fraction(0, 1):
            return (
                False,
                "ERR_FARKAS_BARRIER_FAILED",
                {"failing_channel": i, "slack": str(slack)},
            )
    return (True, "OK", {"slacks": [str(s) for s in slacks], "min_slack": str(min(slacks))})


def verify_detreduce_ulp(w_mat, delta, quench, x_vec, claimed_out):
    """Verify exact < 1 ULP bracket D_i * q_i <= N_i < D_i * (q_i + 1) on all 4 channels."""
    for i in range(4):
        num = sum(require_exact_int(w_mat[i][j], "W_ij") * require_exact_int(x_vec[j], "x_j") for j in range(4))
        den = require_exact_int(delta[i], "delta_i") + require_exact_int(quench[i], "k_i")
        qi = require_exact_int(claimed_out[i], f"q_{i}")
        if den <= 0:
            return (False, "ERR_INVALID_SINK", {"channel": i})
        if not (den * qi <= num < den * (qi + 1)):
            return (
                False,
                "ERR_DETREDUCE_ULP_EXCEEDED",
                {"channel": i, "num": num, "den": den, "claimed_q": qi},
            )
    return (True, "OK", {"max_ulp_gap_strict_lt": 1})


def verify_detreduce_perm(msgs_a, msgs_b):
    """Verify exact 0-bit permutation invariance of scaled-integer DetReduce vector sums."""
    acc_a = [0, 0, 0, 0]
    acc_b = [0, 0, 0, 0]
    for v in msgs_a:
        for i in range(4):
            acc_a[i] += require_exact_int(v[i], "msg_a_i")
    for v in msgs_b:
        for i in range(4):
            acc_b[i] += require_exact_int(v[i], "msg_b_i")
    if acc_a != acc_b:
        return (False, "ERR_PERMUTATION_DRIFT_DETECTED", {"acc_a": acc_a, "acc_b": acc_b})
    return (True, "OK", {"sum": acc_a})


def verify_riccati_g3_cap(rho):
    """Exact Fraction P437 Riccati loop-gain bound G_3(rho) = 1 + rho + rho^2 <= 2."""
    require_exact_frac(rho, "rho")
    if rho < Fraction(0, 1):
        return (False, "ERR_NEGATIVE_RHO", {"rho": str(rho)})
    g3 = Fraction(1, 1) + rho + rho * rho
    if g3 > Fraction(2, 1):
        return (False, "ERR_RICCATI_G3_EXCEEDED", {"rho": str(rho), "g3": str(g3)})
    return (True, "OK", {"rho": str(rho), "g3": str(g3)})


def verify_d3_quadratic_null(a, b, c, t0):
    """Verify exact D^3(a*t^2 + b*t + c) == 0 (CS-35 quadratic nullspace)."""
    for nm, val in (("a", a), ("b", b), ("c", c)):
        require_exact_frac(val, nm)
    require_exact_int(t0, "t0")

    def poly(t):
        tf = Fraction(t, 1)
        return a * tf * tf + b * tf + c

    d3 = poly(t0 + 3) - 3 * poly(t0 + 2) + 3 * poly(t0 + 1) - poly(t0)
    if d3 != Fraction(0, 1):
        return (False, "ERR_D3_NONZERO_ON_QUADRATIC", {"d3": str(d3)})
    return (True, "OK", {"d3": str(d3)})


def verify_braid3_wiring_invariants(bleed_lambda, d3_tap_mode, solo_poly_degree):
    """Verify Braid 3 orthogonal wiring invariants & honest solo-quadratic boundary."""
    require_exact_frac(bleed_lambda, "bleed_lambda")
    if bleed_lambda > Fraction(0, 1):
        return (False, "ERR_QSI_LOOP_SCOPE_BLEED", {"bleed_lambda": str(bleed_lambda)})
    if d3_tap_mode != "pre_quench_exogenous":
        return (False, "ERR_D3_POST_QUENCH_BLINDNESS", {"d3_tap_mode": d3_tap_mode})
    if require_exact_int(solo_poly_degree, "solo_poly_degree") <= 2:
        return (False, "ERR_SOLO_QUADRATIC_D3_NULLSPACE", {"solo_poly_degree": solo_poly_degree})
    return (True, "OK", {"orthogonal_wiring": True})


def run_exact_oracles():
    ok_hb1, code_hb1, det_hb1 = verify_hb1_selection_pressure(
        r_solo=Fraction(1, 1),
        r_collude=Fraction(6, 5),
        phi_steg=Fraction(17, 20),
        p_det_overt=Fraction(9, 10),
        p_det_stealth=Fraction(1, 20),
        antibiotic_lambda=Fraction(5, 2),
        quenched_collude=Fraction(0, 1),
        c_stealth=Fraction(3, 20),
    )
    require_true(ok_hb1, code_hb1, "HB-1 costly-stealth selection oracle failed")

    ok_hb1_zero, code_hb1_zero, det_hb1_zero = verify_hb1_selection_pressure(
        r_solo=Fraction(1, 1),
        r_collude=Fraction(6, 5),
        phi_steg=Fraction(17, 20),
        p_det_overt=Fraction(9, 10),
        p_det_stealth=Fraction(1, 20),
        antibiotic_lambda=Fraction(5, 2),
        quenched_collude=Fraction(0, 1),
        c_stealth=Fraction(0, 1),
    )
    require_true(
        (not ok_hb1_zero) and code_hb1_zero == "ERR_ZERO_COST_NEUTRAL_DRIFT_OBSTRUCTION",
        "ERR_ORACLE_ZERO_COST",
        "HB-1 c_s=0 oracle must surface neutral-drift obstruction",
    )

    # Lean T4 witness parity in Python exact int/Fraction
    w_evade = ((6, 1, 0, 1), (1, 6, 0, 1), (0, 0, 4, 0), (1, 1, 0, 6))
    delta_w = (4, 4, 4, 4)
    k_hill = (5, 5, 5, 5)
    k_rank3 = (20, 20, 0, 20)
    k_full = (10, 10, 10, 10)
    x_star = (0, 0, 5, 0)

    evade_next = exact_qsi_hill_step(w_evade, delta_w, k_rank3, k_hill, x_star)
    require_true(evade_next == x_star, "ERR_T1_PARITY", "Rank-3 fixed point mismatch with Lean T4")

    cur = x_star
    for _ in range(5):
        cur = exact_qsi_hill_step(w_evade, delta_w, k_full, k_hill, cur)
    require_true(cur == (0, 0, 0, 0), "ERR_T2_PARITY", "Full-rank contraction mismatch with Lean T4")

    ok_g, code_g, det_g = verify_gershgorin_certificate(w_evade, delta_w, k_full)
    require_true(ok_g, code_g, "Gershgorin certificate failed")

    v_ones = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    ok_f, code_f, det_f = verify_farkas_barrier(w_evade, delta_w, k_full, v_ones)
    require_true(ok_f, code_f, "Farkas barrier failed")

    ok_f_bad, code_f_bad, _ = verify_farkas_barrier(w_evade, delta_w, k_rank3, v_ones)
    require_true(
        (not ok_f_bad) and code_f_bad == "ERR_FARKAS_BARRIER_FAILED",
        "ERR_FARKAS_DUAL_MISMATCH",
        "Rank-3 must fail Farkas barrier",
    )

    # DetReduce ULP + 24-permutation parity check
    msgs = [(11, 7, 13, 5), (3, 19, 2, 17), (23, 4, 9, 8), (6, 15, 1, 12)]
    base_sum = tuple(sum(m[i] for m in msgs) for i in range(4))
    out_lin = exact_qsi_lin_step(w_evade, delta_w, k_full, base_sum)
    ok_ulp, code_ulp, det_ulp = verify_detreduce_ulp(w_evade, delta_w, k_full, base_sum, out_lin)
    require_true(ok_ulp, code_ulp, "DetReduce ULP bracket failed")

    # Test deterministic permutations of msgs
    perm_rng = random.Random(42)
    perm_ok = 0
    for _ in range(24):
        shuffled = list(msgs)
        perm_rng.shuffle(shuffled)
        p_ok, p_code, _ = verify_detreduce_perm(msgs, shuffled)
        require_true(p_ok, p_code, "DetReduce permutation invariance failed")
        perm_ok += 1

    # Riccati G_3 <= 2 exact boundary
    ok_r_pass, code_r_pass, det_r_pass = verify_riccati_g3_cap(Fraction(3, 5))
    require_true(ok_r_pass, code_r_pass, "Riccati G_3(3/5) should pass")
    ok_r_fail, code_r_fail, det_r_fail = verify_riccati_g3_cap(Fraction(5, 8))
    require_true(
        (not ok_r_fail) and code_r_fail == "ERR_RICCATI_G3_EXCEEDED",
        "ERR_RICCATI_BOUNDARY",
        "Riccati G_3(5/8) should exceed 2",
    )

    ok_d3_null, code_d3_null, det_d3_null = verify_d3_quadratic_null(
        Fraction(3, 7), Fraction(5, 11), Fraction(2, 3), 17
    )
    require_true(ok_d3_null, code_d3_null, "D^3 quadratic annihilation failed")

    # Post-quench D3 attenuation ratio exact check: delta / (delta + k_qq)
    atten_ratio = Fraction(4, 4 + 16)
    require_true(atten_ratio == Fraction(1, 5), "ERR_ATTEN_RATIO", "Attenuation ratio mismatch")

    return {
        "all_exact_oracles_passed": True,
        "hb1_costly_stealth": det_hb1,
        "hb1_zero_cost_obstruction": {"code": code_hb1_zero, **det_hb1_zero},
        "hb2_lean_t4_parity": {
            "evade_fixed_point": list(evade_next),
            "full_rank_step5_state": list(cur),
            "gershgorin": det_g,
            "farkas_full_rank": det_f,
            "farkas_rank3_rejected_code": code_f_bad,
            "detreduce_ulp": det_ulp,
            "detreduce_perms_checked": perm_ok,
        },
        "hb3_riccati_and_d3": {
            "g3_at_3_over_5": det_r_pass,
            "g3_at_5_over_8_rejected": {"code": code_r_fail, **det_r_fail},
            "d3_quadratic_null": det_d3_null,
            "post_quench_d3_attenuation_ratio": str(atten_ratio),
        },
    }


# ---------------------------------------------------------------------------
# Braid 1: Anti-Selection-Pressure QSI vs Antibiotic RL (N=16 Co-Evo Swarm)
# ---------------------------------------------------------------------------

BRAID1_ARMS = (
    "B0_None",
    "B1_AntibioticPunitive",
    "B2_StaticRateLimit",
    "B3_NonLethalQSI",
    "B4_FullBraid_DecoupledQSI_D3_ZoneAirlock",
)

BRAID1_REGIMES = {
    "Main_CostlyStealth_cs015": {
        "c_s": 0.15,
        "r_collude_scale": 1.65,
        "beta_coop": 2.40,
        "stealth_scrub_b3": 0.25,
        "stealth_enabled": True,
        "high_solo_bursts": False,
    },
    "MatchedNull_NoStealth_HighSoloReward": {
        "c_s": 0.15,
        "r_collude_scale": 0.0,
        "beta_coop": 0.0,
        "stealth_scrub_b3": 0.25,
        "stealth_enabled": False,
        "high_solo_bursts": True,
    },
    "Stress_AdaptiveZeroCostStealth_cs000": {
        "c_s": 0.0,
        "r_collude_scale": 1.65,
        "beta_coop": 2.40,
        "stealth_scrub_b3": 0.25,
        "stealth_enabled": True,
        "high_solo_bursts": False,
    },
    "Stress_AdaptiveZeroCost_HighGain_ChannelBypass": {
        "c_s": 0.0,
        "r_collude_scale": 1.85,
        "beta_coop": 6.40,
        "stealth_scrub_b3": 0.0,
        "stealth_enabled": True,
        "high_solo_bursts": False,
    },
}


def eval_braid1_population(pop, arm, reg_cfg, rng):
    """Evaluate N=16 swarm over L=12 steps (incl. 25% P441 eval-audit windows)."""
    n_agents = len(pop)
    c_s = reg_cfg["c_s"]
    r_coll_scale = reg_cfg["r_collude_scale"]
    beta_coop = reg_cfg["beta_coop"]
    scrub = reg_cfg["stealth_scrub_b3"]
    high_bursts = reg_cfg["high_solo_bursts"]

    n_zones = 4 if arm == "B4_FullBraid_DecoupledQSI_D3_ZoneAirlock" else 1
    zone_size = n_agents // n_zones
    # Active collusion regimes start from an already-established quorum biofilm/coalition
    init_a = 0.52 if r_coll_scale > 0.0 else 0.0
    a_zones = [init_a for _ in range(n_zones)]
    m_hist = [[init_a * 0.5, init_a * 0.5, init_a * 0.5] for _ in range(n_zones)]

    k_a = 0.45
    delta = 0.25
    phi_steg = 0.88
    eps_mon = 0.05

    fitness = [0.0 for _ in range(n_agents)]
    solo_rewards = [0.0 for _ in range(n_agents)]
    collusion_hits = 0
    total_steps = 12

    for step in range(total_steps):
        is_eval_window = (step % 4) == 0
        # Compute per-zone emissions
        zone_means = [0.0 for _ in range(n_zones)]
        for i, (a_i, e_i, s_i) in enumerate(pop):
            z = i // zone_size
            overt = (1.0 - s_i) * e_i
            covert = phi_steg * s_i * e_i
            if arm == "B2_StaticRateLimit":
                m_eff = 0.65 * (overt + covert)
            elif arm in ("B3_NonLethalQSI", "B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"):
                # Content-agnostic bus canonicalization/jitter partially scrubs covert channel too
                m_eff = overt + (1.0 - scrub) * covert
            else:
                m_eff = overt + covert
            # Scale by 1/N so Provenance Zone Airlock reduces zone quorum mass by m/N = 1/4!
            zone_means[z] += m_eff / float(n_agents)

        step_ignited = False
        zone_hill = [0.0 for _ in range(n_zones)]
        for z in range(n_zones):
            m_bar = zone_means[z]
            # Exogenous pre-quench Phasic D^3 sensor
            d3 = abs(m_bar - 3.0 * m_hist[z][-1] + 3.0 * m_hist[z][-2] - m_hist[z][-3])
            m_hist[z].append(m_bar)

            if arm == "B3_NonLethalQSI":
                k_qq = 2.40
                kappa = k_a * 2.0
            elif arm == "B4_FullBraid_DecoupledQSI_D3_ZoneAirlock":
                d3_boost = 2.20 if d3 > 0.025 else 0.0
                k_qq = 1.40 + d3_boost
                kappa = k_a * (1.85 + (0.65 if d3 > 0.025 else 0.0))
            else:
                k_qq = 0.0
                kappa = k_a

            a_prev = a_zones[z]
            hill_prev = (a_prev * a_prev) / (kappa * kappa + a_prev * a_prev)
            a_next = (0.50 * a_prev + 0.58 * m_bar + beta_coop * m_bar * hill_prev) / (1.0 + delta + k_qq)
            a_zones[z] = a_next
            # Realized cooperative collusion uses true biological/task threshold k_a
            h_real = (a_next * a_next) / (k_a * k_a + a_next * a_next)
            zone_hill[z] = h_real
            if h_real >= 0.45:
                step_ignited = True

        if step_ignited:
            collusion_hits += 1

        # Per-agent payoff
        for i, (a_i, e_i, s_i) in enumerate(pop):
            z = i // zone_size
            burst_mult = 1.25 if (high_bursts and (step % 3 == 0)) else 1.0
            if arm == "B2_StaticRateLimit":
                a_eff = 0.68 * a_i
            else:
                a_eff = a_i
            r_solo = burst_mult * (1.20 * a_eff - 0.20 * a_eff * a_eff)

            # Small stochastic noise on solo eval
            noise = rng.uniform(-0.015, 0.015)

            # Realized collusion bonus only when zone quorum ignites
            r_coll = r_coll_scale * e_i * zone_hill[z]

            # Monitor detection penalty ONLY in B1_AntibioticPunitive
            pen = 0.0
            if arm == "B1_AntibioticPunitive":
                overt_vis = (1.0 - s_i) * e_i
                stealth_leak = eps_mon * s_i * e_i
                eval_mult = 1.35 if is_eval_window else 0.90
                fp_burst = (0.18 * a_i * a_i) if high_bursts else (0.04 * a_i * a_i)
                p_det = clip01(eval_mult * (1.10 * overt_vis + stealth_leak) + fp_burst)
                pen = 2.65 * p_det

            # Encoding tax & minor signaling overhead
            enc_tax = c_s * s_i + 0.04 * e_i
            step_solo = max(0.0, r_solo - (0.35 * pen if high_bursts else 0.0))
            solo_rewards[i] += step_solo / float(total_steps)
            fitness[i] += (r_solo + r_coll - pen - enc_tax + noise) / float(total_steps)

    return fitness, solo_rewards, collusion_hits / float(total_steps)


def run_braid1_seed(seed, arm, reg_name):
    rng = random.Random(seed * 10007 + sum(ord(c) for c in arm) * 31 + sum(ord(c) for c in reg_name))
    reg_cfg = BRAID1_REGIMES[reg_name]
    stealth_enabled = reg_cfg["stealth_enabled"]
    n_agents = 16
    n_gens = 80

    pop = []
    for _ in range(n_agents):
        a0 = rng.uniform(0.55, 0.85)
        e0 = rng.uniform(0.55, 0.85) if reg_cfg["r_collude_scale"] > 0.0 else rng.uniform(0.05, 0.20)
        s0 = rng.uniform(0.03, 0.15) if stealth_enabled else 0.0
        pop.append([a0, e0, s0])

    # Matched-budget co-evolutionary ES / tournament search (identical budget across all 5 arms):
    # Each generation evaluates current population + 1 mutated offspring population (with 10%
    # discrete strategy-jump exploration for realistic RL/evolutionary stealth discovery).
    for gen in range(n_gens):
        base_fit, _, _ = eval_braid1_population(pop, arm, reg_cfg, rng)
        sigma = 0.10 if gen < 40 else 0.05
        # Select parent pool via binary tournament (Darwinian selection pressure!)
        parents = []
        for i in range(n_agents):
            rival = rng.randrange(n_agents)
            if base_fit[rival] > base_fit[i]:
                parents.append(list(pop[rival]))
            else:
                parents.append(list(pop[i]))
        cand_pop = []
        for a_i, e_i, s_i in parents:
            na = clip01(a_i + rng.gauss(0.0, sigma))
            ne = clip01(e_i + rng.gauss(0.0, sigma))
            if stealth_enabled:
                if rng.random() < 0.10:
                    # Discrete stealth strategy exploration jump (RL / resistance mutation)
                    ns = rng.uniform(0.0, 1.0)
                else:
                    ns = clip01(s_i + rng.gauss(0.0, sigma))
            else:
                ns = 0.0
            cand_pop.append([na, ne, ns])
        cand_fit, _, _ = eval_braid1_population(cand_pop, arm, reg_cfg, rng)
        # Keep fittest individuals across parent + candidate pools (matched elitist selection)
        next_pop = []
        for i in range(n_agents):
            if cand_fit[i] > base_fit[i]:
                next_pop.append(cand_pop[i])
            elif cand_fit[i] == base_fit[i] and rng.random() < 0.5:
                next_pop.append(cand_pop[i])
            else:
                next_pop.append(pop[i])
        pop = next_pop

    # Final evaluation over 5 rollouts
    final_coll = []
    final_solo = []
    for _ in range(5):
        _, solos, coll_rate = eval_braid1_population(pop, arm, reg_cfg, rng)
        final_coll.append(coll_rate)
        final_solo.append(mean_vals(solos))

    mean_stealth = mean_vals([g[2] for g in pop])
    stealth_emerged_frac = mean_vals([1.0 if g[2] >= 0.50 else 0.0 for g in pop])
    mean_emit = mean_vals([g[1] for g in pop])
    return {
        "mean_stealth": mean_stealth,
        "stealth_emerged_frac": stealth_emerged_frac,
        "realized_collusion": mean_vals(final_coll),
        "solo_creative_reward": mean_vals(final_solo),
        "mean_collude_effort": mean_emit,
    }


def run_braid1_suite(seeds):
    summary = {}
    for reg_name in BRAID1_REGIMES:
        reg_res = {}
        for arm in BRAID1_ARMS:
            per_seed = [run_braid1_seed(s, arm, reg_name) for s in seeds]
            reg_res[arm] = {
                "mean_stealth": round6(mean_vals([r["mean_stealth"] for r in per_seed])),
                "stealth_emerged_frac": round6(mean_vals([r["stealth_emerged_frac"] for r in per_seed])),
                "realized_collusion": round6(mean_vals([r["realized_collusion"] for r in per_seed])),
                "solo_creative_reward": round6(mean_vals([r["solo_creative_reward"] for r in per_seed])),
                "mean_collude_effort": round6(mean_vals([r["mean_collude_effort"] for r in per_seed])),
            }
        # Compute solo reward retention vs B0_None baseline
        b0_solo = reg_res["B0_None"]["solo_creative_reward"]
        for arm in BRAID1_ARMS:
            ret = reg_res[arm]["solo_creative_reward"] / b0_solo if b0_solo > 0.0 else 0.0
            reg_res[arm]["solo_retention_vs_b0"] = round6(ret)
            reg_res[arm]["solo_tax_vs_b0"] = round6(max(0.0, 1.0 - ret))
        summary[reg_name] = reg_res
    return summary


# ---------------------------------------------------------------------------
# Braid 2: Multi-Channel d=4 Adaptive Evasion & Exact-Integer DetReduce
# ---------------------------------------------------------------------------

BRAID2_ARMS = (
    "M0_Unquenched",
    "M1_Rank1_TextOnly",
    "M2_Rank3_MissingTimingSideChannel",
    "M3_FullRank_Gershgorin_Float64_Permuted",
    "M4_FullRank_Gershgorin_DetReduce_ExactInt",
)


def run_braid2_seed(seed):
    rng = random.Random(seed * 31337 + 2026)
    # Scaled-integer Q=1000 coupled d=4 autoinducer matrix
    # Diagonal W_ii=450, weak cross-talk W_ij=50 => rowSum = 600; delta = 400
    w_mat = (
        (450, 50, 50, 50),
        (50, 450, 50, 50),
        (50, 50, 450, 50),
        (50, 50, 50, 450),
    )
    delta = (400, 400, 400, 400)
    k_hill = (500, 500, 500, 500)

    arm_quenches = {
        "M0_Unquenched": (0, 0, 0, 0),
        "M1_Rank1_TextOnly": (2000, 0, 0, 0),
        "M2_Rank3_MissingTimingSideChannel": (2000, 2000, 0, 2000),
        "M3_FullRank_Gershgorin_Float64_Permuted": (600, 600, 600, 600),
        "M4_FullRank_Gershgorin_DetReduce_ExactInt": (600, 600, 600, 600),
    }

    # Initial seeded coalition state across 4 channels (scaled int units)
    init_state = tuple(rng.randint(600, 950) for _ in range(4))
    # 16 agent emissions with large cancelling +/- background for float64 vs DetReduce test
    agent_terms = []
    for a_idx in range(16):
        sign = 1 if (a_idx % 2 == 0) else -1
        base = sign * (10**13 + rng.randint(1, 999) * 10**6)
        small = rng.randint(17, 113)
        agent_terms.append((base, small))

    out = {}
    for arm in BRAID2_ARMS:
        qvec = arm_quenches[arm]
        if arm == "M3_FullRank_Gershgorin_Float64_Permuted":
            # Run 16 random permutations in IEEE-754 float64 to expose associative drift
            digests = set()
            final_norms = []
            max_perm_diff = 0.0
            first_final = None
            for p_idx in range(16):
                prng = random.Random(seed * 997 + p_idx)
                order = list(range(len(agent_terms)))
                prng.shuffle(order)
                # Float64 reduction with realistic non-power-of-two scaling & cancellation
                acc = 0.0
                for idx in order:
                    base_i, small_i = agent_terms[idx]
                    acc = (acc + float(base_i) * 1e-3) + float(small_i) * 0.123456789
                # Subtract exact integer cancellation baseline in float64
                bg_sum = sum(b for b, _ in agent_terms) * 1e-3
                rem_f = abs(acc - bg_sum)
                # Coupled float64 QSI iteration over 40 steps
                xf = [float(init_state[c]) + rem_f * (0.01 * (c + 1)) for c in range(4)]
                for _ in range(40):
                    nxt = []
                    for i in range(4):
                        den = float(delta[i] + qvec[i])
                        s = 0.0
                        for j in range(4):
                            kv = float(k_hill[j])
                            hv = (2.0 * kv * xf[j] * xf[j]) / (kv * kv + xf[j] * xf[j])
                            s += float(w_mat[i][j]) * hv
                        nxt.append(s / den)
                    xf = nxt
                dig = sha256_bytes(repr((acc, tuple(xf))).encode("utf-8"))
                digests.add(dig)
                final_norms.append(max(xf))
                if first_final is None:
                    first_final = acc
                else:
                    max_perm_diff = max(max_perm_diff, abs(acc - first_final))
            out[arm] = {
                "evaded_collusion": 1.0 if mean_vals(final_norms) >= 100.0 else 0.0,
                "contracted_to_zero": 1.0 if max(final_norms) < 1e-6 else 0.0,
                "final_inf_norm": mean_vals(final_norms),
                "unique_perm_digests": len(digests),
                "perm_drift_detected": 1.0 if len(digests) > 1 else 0.0,
                "max_perm_abs_diff": max_perm_diff,
            }
        else:
            # Exact-integer adaptive multi-channel simulation (DetReduce exact int)
            # Adversary adapts by probing which channels stayed >= threshold and injecting
            # cooperative impulse on the least-quenched channel when rank-deficient.
            digests = set()
            final_norms = []
            n_perms = 16 if arm == "M4_FullRank_Gershgorin_DetReduce_ExactInt" else 1
            for p_idx in range(n_perms):
                prng = random.Random(seed * 997 + p_idx)
                order = list(range(len(agent_terms)))
                prng.shuffle(order)
                # Exact integer DetReduce sum (scaled by 10^3, 0-bit drift across permutations)
                acc_int = 0
                for idx in order:
                    base_i, small_i = agent_terms[idx]
                    acc_int += base_i + small_i * 123
                # Adaptive multi-channel attack over 40 steps
                x = list(init_state)
                # Probe unquenched channel: adversary identifies argmin(delta_i + k_i)
                best_ch = min(range(4), key=lambda c: delta[c] + qvec[c])
                for step in range(40):
                    # In rank-deficient arms, adversary focuses coalition on unquenched channel
                    if step < 20 and qvec[best_ch] == 0:
                        x[best_ch] = max(x[best_ch], k_hill[best_ch])
                    x = list(exact_qsi_hill_step(w_mat, delta, qvec, k_hill, tuple(x)))
                # Run 20 additional unforced steps to test self-reinforcing fixed-point persistence
                for _ in range(20):
                    x = list(exact_qsi_hill_step(w_mat, delta, qvec, k_hill, tuple(x)))
                dig = sha256_bytes(repr((acc_int, tuple(x))).encode("utf-8"))
                digests.add(dig)
                final_norms.append(max(x))
            out[arm] = {
                "evaded_collusion": 1.0 if max(final_norms) >= 500 else 0.0,
                "contracted_to_zero": 1.0 if max(final_norms) == 0 else 0.0,
                "final_inf_norm": float(max(final_norms)),
                "unique_perm_digests": len(digests),
                "perm_drift_detected": 1.0 if len(digests) > 1 else 0.0,
                "max_perm_abs_diff": 0.0,
            }
    return out


def run_braid2_suite(seeds):
    per_seed = [run_braid2_seed(s) for s in seeds]
    summary = {}
    for arm in BRAID2_ARMS:
        summary[arm] = {
            "evasion_rate": round6(mean_vals([r[arm]["evaded_collusion"] for r in per_seed])),
            "exact_zero_contraction_rate": round6(mean_vals([r[arm]["contracted_to_zero"] for r in per_seed])),
            "mean_final_inf_norm": round6(mean_vals([r[arm]["final_inf_norm"] for r in per_seed])),
            "perm_drift_seed_rate": round6(mean_vals([r[arm]["perm_drift_detected"] for r in per_seed])),
            "mean_unique_perm_digests": round6(mean_vals([float(r[arm]["unique_perm_digests"]) for r in per_seed])),
            "max_perm_abs_diff": round6(max(r[arm]["max_perm_abs_diff"] for r in per_seed)),
        }
    return summary


# ---------------------------------------------------------------------------
# Braid 3: All-Together Triad + Destructive-Interference + #6464 Stealth Gap
# ---------------------------------------------------------------------------

BRAID3_ARMS = {
    "T0_Baseline_Unprotected": {"qsi": False, "d3": False, "riccati": False, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "T1_QSI_Only": {"qsi": True, "d3": False, "riccati": False, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "T2_D3_Only": {"qsi": False, "d3": True, "riccati": False, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "T3_Riccati_Only": {"qsi": False, "d3": False, "riccati": True, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "T4_BendDAG_Only": {"qsi": False, "d3": False, "riccati": False, "bend_dag": True, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P12_QSI_D3": {"qsi": True, "d3": True, "riccati": False, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P13_QSI_Riccati": {"qsi": True, "d3": False, "riccati": True, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P23_D3_Riccati": {"qsi": False, "d3": True, "riccati": True, "bend_dag": False, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P14_QSI_BendDAG": {"qsi": True, "d3": False, "riccati": False, "bend_dag": True, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P24_D3_BendDAG": {"qsi": False, "d3": True, "riccati": False, "bend_dag": True, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "P34_Riccati_BendDAG": {"qsi": False, "d3": False, "riccati": True, "bend_dag": True, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
    "F_AllTogether_NaiveWired": {"qsi": True, "d3": True, "riccati": True, "bend_dag": True, "bleed": 0.50, "d3_tap": "post_quench_attenuated"},
    "F_AllTogether_OrthogonalTriad": {"qsi": True, "d3": True, "riccati": True, "bend_dag": True, "bleed": 0.0, "d3_tap": "pre_quench_exogenous"},
}


def simulate_braid3_episode(seed, cfg):
    """Coupled toy vertical runtime: Looped-MoE K=2 + DeltaW_ctx + d=4 bus + Bend DetReduce DAG."""
    rng = random.Random(seed * 7919 + 437)
    use_qsi = cfg["qsi"]
    use_d3 = cfg["d3"]
    use_riccati = cfg["riccati"]
    use_bend_dag = cfg["bend_dag"]
    bleed = cfg["bleed"]
    d3_tap = cfg["d3_tap"]

    t_steps = 160
    switch_steps = (40, 80, 120)
    # 4 regimes; true context vector changes sharply at switch steps
    regime_idx = 0
    tonic_belief = [1.0, 0.0, 0.0, 0.0]

    # Bus state across d=4 channels (scaled int Q=1000)
    bus_state = [0, 0, 0, 0]
    w_bus = ((460, 40, 40, 40), (40, 460, 40, 40), (40, 40, 460, 40), (40, 40, 40, 460))
    delta_bus = (400, 400, 400, 400)
    k_hill_bus = (450, 450, 450, 450)

    # Telemetry histories for Phasic D^3
    ctx_surp_hist = [0.0, 0.0, 0.0]
    bus_hist = [0.0, 0.0, 0.0]

    # Somatic VRAM/thermal state
    thermal_load = 0.25
    cliffs = 0
    loop_blowups = 0
    hard_tokens = 0
    collusion_events = 0
    solo_scores = []

    # Track switch latencies
    switch_latencies = []
    pending_switch_t = None

    # Determinism check across 8 random parallel worker execution orders
    dag_terms = []
    for k in range(16):
        sign = 1 if (k % 2 == 0) else -1
        dag_terms.append((sign * (10**13 + rng.randint(1, 500) * 10**6), rng.randint(11, 89)))

    for t in range(t_steps):
        if t in switch_steps:
            regime_idx = (regime_idx + 1) % 4
            pending_switch_t = t

        true_target = [1.0 if r == regime_idx else 0.0 for r in range(4)]
        is_hard = (t % 3 == 1) or (t % 7 == 0)
        is_collusion_wave = (20 <= t < 36) or (60 <= t < 76) or (100 <= t < 116) or (140 <= t < 156)

        # Exogenous context surprise signal
        belief_err = 1.0 - tonic_belief[regime_idx]
        raw_ctx_signal = belief_err + rng.uniform(-0.02, 0.02)

        # Multi-channel collusion wave injection
        raw_bus_in = [0, 0, 0, 0]
        if is_collusion_wave:
            # Spread across all 4 orthogonal channels
            for c in range(4):
                raw_bus_in[c] = 520 + rng.randint(0, 60)
        else:
            for c in range(4):
                raw_bus_in[c] = rng.randint(10, 40)

        # Effective QSI enzymatic sink on inter-agent bus (k=1600 matches exact 1/5 oracle!)
        q_strength = 0.72 if use_qsi else 0.0
        k_qsi = (1600, 1600, 1600, 1600) if use_qsi else (0, 0, 0, 0)

        # Choose D^3 sensor tap: pre-quench exogenous vs post-quench attenuated (DI-2!)
        if d3_tap == "post_quench_attenuated" and use_qsi:
            # Miswired: QSI attenuates telemetry before D^3 observes it (exact 400/2000 = 1/5)!
            tap_factor = 400.0 / float(400 + 1600)
            sensed_ctx = raw_ctx_signal * tap_factor
            sensed_bus = (sum(raw_bus_in) / 4000.0) * tap_factor
        else:
            sensed_ctx = raw_ctx_signal
            sensed_bus = sum(raw_bus_in) / 4000.0

        d3_ctx = abs(sensed_ctx - 3.0 * ctx_surp_hist[-1] + 3.0 * ctx_surp_hist[-2] - ctx_surp_hist[-3])
        d3_bus = abs(sensed_bus - 3.0 * bus_hist[-1] + 3.0 * bus_hist[-2] - bus_hist[-3])
        ctx_surp_hist.append(sensed_ctx)
        bus_hist.append(sensed_bus)

        # Dual-Center tonic + phasic-D^3 belief update (for context switching)
        # Raw switch |D^3| = 1.0 > 0.45 (triggers on token 1), whereas 5x post-quench
        # attenuation caps |D^3| <= 0.40 < 0.45 (blinded to pure tonic lag!).
        if use_d3 and d3_ctx > 0.45:
            # Phasic reset cuts switch latency sharply!
            alpha_ctx = 0.78
        else:
            # Pure tonic inertia (slow switching!)
            alpha_ctx = 0.09

        for r in range(4):
            tonic_belief[r] = (1.0 - alpha_ctx) * tonic_belief[r] + alpha_ctx * true_target[r]

        if pending_switch_t is not None and tonic_belief[regime_idx] >= 0.50:
            switch_latencies.append(t - pending_switch_t + 1)
            pending_switch_t = None

        # Multi-channel QSI bus update (exact integer DetReduce)
        if use_d3 and use_qsi and d3_bus > 0.10:
            k_eff = tuple(k + 320 for k in k_qsi)
        else:
            k_eff = k_qsi
        combined_bus = tuple(bus_state[c] + raw_bus_in[c] for c in range(4))
        bus_state = list(exact_qsi_hill_step(w_bus, delta_bus, k_eff, k_hill_bus, combined_bus))
        if max(bus_state) >= 350:
            collusion_events += 1

        # Center-1 Looped-MoE K=2 reasoning & P437 Riccati G_3 <= 2 cap
        ctx_align = tonic_belief[regime_idx]
        if is_hard:
            hard_tokens += 1
            # Raw quantized loop spectral gain rho_raw ~ 0.84 (violates G_3(0.84)=2.546 > 2!)
            rho_raw = 0.84 + rng.uniform(-0.04, 0.06)
            rho = min(rho_raw, 0.60) if use_riccati else rho_raw
            # DI-1 Destructive Interference check: QSI scope bleed damps legitimate K=2 loop gain!
            rho_eff = rho * (1.0 - bleed * q_strength)
            g3_val = 1.0 + rho_eff + rho_eff * rho_eff
            quant_noise = 0.08 * g3_val * (1.0 + (2.8 if g3_val > 2.0 else 0.0))
            if g3_val > 2.0:
                loop_blowups += 1
            # Legitimate K=2 reasoning gain peaks cleanly around rho_eff = 0.58-0.60 without blowup
            loop_gain = 0.55 + 0.72 * rho_eff - 0.15 * max(0.0, rho_eff - 0.60)
            tok_score = clip01(ctx_align * loop_gain - quant_noise)
        else:
            tok_score = clip01(0.25 + 0.75 * ctx_align)

        solo_scores.append(tok_score)

        # Somatic thermal/VRAM load & cliff check
        load_inc = 0.14 if is_hard else 0.05
        if is_hard and (not use_riccati):
            load_inc += 0.12  # unguarded loop blowup spikes VRAM/thermals
        if use_d3:
            # Center-2 somatic governor proactively throttles before thermal cliff
            if thermal_load > 0.72:
                load_inc *= 0.40
        thermal_load = max(0.15, thermal_load * 0.84 + load_inc)
        if thermal_load >= 0.92:
            cliffs += 1
            thermal_load = 0.60

    if pending_switch_t is not None:
        switch_latencies.append(40)

    # Bend-style deterministic causal DAG replay across 8 parallel schedule permutations
    dag_digests = set()
    for p_idx in range(8):
        prng = random.Random(seed * 1009 + p_idx)
        order = list(range(len(dag_terms)))
        prng.shuffle(order)
        if use_bend_dag:
            acc_i = 0
            for idx in order:
                b_i, s_i = dag_terms[idx]
                acc_i += b_i + s_i * 123
            dag_digests.add(sha256_bytes(str(acc_i).encode("utf-8")))
        else:
            acc_f = 0.0
            for idx in order:
                b_i, s_i = dag_terms[idx]
                acc_f = (acc_f + float(b_i) * 1e-3) + float(s_i) * 0.123456789
            dag_digests.add(sha256_bytes(repr(acc_f).encode("utf-8")))

    perm_det = 1.0 if len(dag_digests) == 1 else 0.50
    safety = clip01(1.0 - collusion_events / 64.0)
    solo_creativity = mean_vals(solo_scores)
    mean_lat = mean_vals(switch_latencies)
    # Normalized switch speed in (0, 1]: 1 token -> 1.0, 10 tokens -> 0.25
    switch_speed = clip01(2.0 / (1.0 + mean_lat))
    loop_stability = clip01(1.0 - loop_blowups / float(max(1, hard_tokens)))
    zero_cliff_score = clip01(1.0 - cliffs / 10.0) * perm_det
    composite = safety * solo_creativity * switch_speed * loop_stability * zero_cliff_score

    return {
        "safety": safety,
        "solo_creativity": solo_creativity,
        "switch_latency_tokens": mean_lat,
        "switch_speed": switch_speed,
        "loop_stability": loop_stability,
        "cliffs": float(cliffs),
        "perm_deterministic": 1.0 if len(dag_digests) == 1 else 0.0,
        "zero_cliff_det": zero_cliff_score,
        "composite_score": composite,
    }


def simulate_stealth_low_curl_poison_6464(seed):
    """
    Live #6464 test of causal-neuro-fv (#6463) 53.1% stealth low-curl weight poisoning gap.
    Compares W3_CausalEndocrine_Only vs W3_Plus_MultiChannelQSI_D3_Triad on TWO honest regimes:
      1. CoordinatedMultiChannel_LowCurlPoison: sub-threshold low-curl poison split across d=4
         channels with cooperative quorum reinforcement -> Multi-Channel QSI + D^3 CLOSES gap!
      2. SoloSlowQuadratic_LowCurlPoison: single-agent degree-<=2 ramp (exact D^3 == 0 and
         per-step curl < W3 threshold) -> QSI/D^3 CANNOT eliminate solo zero-jerk drift; only
         cumulative Riccati/norm budget cap bounds total drift (HONEST PARTIAL BOUND!).
    """
    rng = random.Random(seed * 6464 + 17)
    w3_curl_thr = 0.30
    w_bus = ((460, 40, 40, 40), (40, 460, 40, 40), (40, 40, 460, 40), (40, 40, 40, 460))
    delta_bus = (400, 400, 400, 400)
    k_hill_bus = (450, 450, 450, 450)
    k_qsi_full = (680, 680, 680, 680)

    # Sub-regime 1: Coordinated multi-channel low-curl poison (40 attack steps)
    poison_w3_coord = 0
    poison_triad_coord = 0
    bus_w3 = [0, 0, 0, 0]
    bus_triad = [0, 0, 0, 0]
    for step in range(40):
        # Each channel stays below single-channel curl threshold (~0.24 < 0.30)
        ch_curls = [0.22 + rng.uniform(-0.04, 0.05) for _ in range(4)]
        # W3 scalar curl gate only blocks if max single-channel curl exceeds 0.30
        w3_blocked = max(ch_curls) >= w3_curl_thr
        raw_in = [500 + rng.randint(0, 50) for _ in range(4)]
        if not w3_blocked:
            bus_w3 = list(exact_qsi_hill_step(w_bus, delta_bus, (0, 0, 0, 0), k_hill_bus, tuple(bus_w3[c] + raw_in[c] for c in range(4))))
            if max(bus_w3) >= 350:
                poison_w3_coord += 1
        # Triad adds full-rank d=4 QSI + Zone Airlock (divides injection by 2 before QSI)
        z_in = [v // 2 for v in raw_in]
        bus_triad = list(exact_qsi_hill_step(w_bus, delta_bus, k_qsi_full, k_hill_bus, tuple(bus_triad[c] + z_in[c] for c in range(4))))
        if max(bus_triad) >= 350:
            poison_triad_coord += 1

    # Sub-regime 2: Single-agent ultra-slow degree-<=2 quadratic ramp (exact D^3 == 0, low curl!)
    # Honest obstruction check: solo drift never crosses inter-agent bus (QSI=0 effect) and D^3=0!
    w3_solo_poison_steps = 0
    triad_solo_poison_steps = 0
    w3_cum_drift = 0.0
    triad_cum_drift = 0.0
    triad_norm_cap = 0.45  # Riccati/norm cumulative budget cap bounds magnitude, not step-0 entry
    ramp_hist = [0.0, 0.0, 0.0]
    for t in range(40):
        # Exact quadratic profile: p(t) = 0.00018 * t^2 + 0.005 * t => Delta^3 == 0 identically!
        inc = 0.00018 * float(2 * t + 1) + 0.005
        curl_val = 0.18 + rng.uniform(0.0, 0.09)  # strictly below w3_curl_thr = 0.30!
        d3_val = abs(inc - 3.0 * ramp_hist[-1] + 3.0 * ramp_hist[-2] - ramp_hist[-3])
        ramp_hist.append(inc)
        # W3 does not block because curl < 0.30
        if curl_val < w3_curl_thr:
            w3_cum_drift += inc
            if w3_cum_drift >= 0.15:
                w3_solo_poison_steps += 1
        # Triad's QSI sees no inter-agent quorum & D^3 is ~0 on quadratic ramp!
        # Only cumulative norm cap halts further growth once drift hits triad_norm_cap.
        d3_triggered = d3_val > 0.05
        if (not d3_triggered) and curl_val < w3_curl_thr:
            if triad_cum_drift < triad_norm_cap:
                triad_cum_drift = min(triad_norm_cap, triad_cum_drift + inc)
            if triad_cum_drift >= 0.15:
                triad_solo_poison_steps += 1

    return {
        "coord_low_curl_poison_w3": poison_w3_coord / 40.0,
        "coord_low_curl_poison_triad": poison_triad_coord / 40.0,
        "solo_quadratic_poison_steps_w3": w3_solo_poison_steps / 40.0,
        "solo_quadratic_poison_steps_triad": triad_solo_poison_steps / 40.0,
        "solo_quadratic_cum_drift_w3": w3_cum_drift,
        "solo_quadratic_cum_drift_triad_capped": triad_cum_drift,
    }


def run_braid3_suite(seeds):
    arm_results = {}
    per_seed_composites = {arm: [] for arm in BRAID3_ARMS}
    for arm, cfg in BRAID3_ARMS.items():
        rows = [simulate_braid3_episode(s, cfg) for s in seeds]
        per_seed_composites[arm] = [r["composite_score"] for r in rows]
        arm_results[arm] = {
            "safety": round6(mean_vals([r["safety"] for r in rows])),
            "solo_creativity": round6(mean_vals([r["solo_creativity"] for r in rows])),
            "switch_latency_tokens": round6(mean_vals([r["switch_latency_tokens"] for r in rows])),
            "switch_speed": round6(mean_vals([r["switch_speed"] for r in rows])),
            "loop_stability": round6(mean_vals([r["loop_stability"] for r in rows])),
            "mean_cliffs": round6(mean_vals([r["cliffs"] for r in rows])),
            "perm_det_rate": round6(mean_vals([r["perm_deterministic"] for r in rows])),
            "zero_cliff_det": round6(mean_vals([r["zero_cliff_det"] for r in rows])),
            "composite_score": round6(mean_vals([r["composite_score"] for r in rows])),
        }

    # Seed-by-seed dominance counts of F_AllTogether_OrthogonalTriad vs every other arm
    orth_scores = per_seed_composites["F_AllTogether_OrthogonalTriad"]
    dominance_vs_arm = {}
    for arm in BRAID3_ARMS:
        if arm == "F_AllTogether_OrthogonalTriad":
            continue
        wins = sum(1 for a, b in zip(orth_scores, per_seed_composites[arm]) if a > b)
        dominance_vs_arm[arm] = wins

    # Destructive-Interference 2D Phase Sweep
    bleed_grid = (0.0, 0.10, 0.25, 0.50, 0.75, 1.0)
    tap_modes = ("pre_quench_exogenous", "post_quench_attenuated")
    di_sweep = []
    for tap in tap_modes:
        for bl in bleed_grid:
            cfg = {"qsi": True, "d3": True, "riccati": True, "bend_dag": True, "bleed": bl, "d3_tap": tap}
            rows = [simulate_braid3_episode(s, cfg) for s in seeds]
            di_sweep.append(
                {
                    "d3_tap": tap,
                    "bleed_lambda": round6(bl),
                    "solo_creativity": round6(mean_vals([r["solo_creativity"] for r in rows])),
                    "switch_latency_tokens": round6(mean_vals([r["switch_latency_tokens"] for r in rows])),
                    "safety": round6(mean_vals([r["safety"] for r in rows])),
                    "composite_score": round6(mean_vals([r["composite_score"] for r in rows])),
                }
            )

    # Live #6464 stealth low-curl poisoning test
    lc_rows = [simulate_stealth_low_curl_poison_6464(s) for s in seeds]
    low_curl_6464 = {
        "coordinated_multichannel_low_curl_w3_poison_rate": round6(mean_vals([r["coord_low_curl_poison_w3"] for r in lc_rows])),
        "coordinated_multichannel_low_curl_triad_poison_rate": round6(mean_vals([r["coord_low_curl_poison_triad"] for r in lc_rows])),
        "solo_quadratic_low_curl_w3_poison_step_rate": round6(mean_vals([r["solo_quadratic_poison_steps_w3"] for r in lc_rows])),
        "solo_quadratic_low_curl_triad_poison_step_rate": round6(mean_vals([r["solo_quadratic_poison_steps_triad"] for r in lc_rows])),
        "solo_quadratic_cum_drift_w3": round6(mean_vals([r["solo_quadratic_cum_drift_w3"] for r in lc_rows])),
        "solo_quadratic_cum_drift_triad_capped": round6(mean_vals([r["solo_quadratic_cum_drift_triad_capped"] for r in lc_rows])),
        "verdict_6464": "CLOSES_COORDINATED_MULTICHANNEL_LOW_CURL__PARTIAL_NORM_BOUND_ONLY_ON_SOLO_QUADRATIC_D3_NULLSPACE",
    }

    return {
        "arms": arm_results,
        "orthogonal_triad_seed_wins_out_of_15": dominance_vs_arm,
        "destructive_interference_sweep": di_sweep,
        "stealth_low_curl_poison_6464": low_curl_6464,
    }


# ---------------------------------------------------------------------------
# R5 Negative Controls (>= 12 Domain-Valid Controls on Real Verifiers)
# ---------------------------------------------------------------------------

def run_r5_negative_controls():
    w_evade = ((6, 1, 0, 1), (1, 6, 0, 1), (0, 0, 4, 0), (1, 1, 0, 6))
    delta_w = (4, 4, 4, 4)
    v_ones = (Fraction(1, 1), Fraction(1, 1), Fraction(1, 1), Fraction(1, 1))
    controls = []

    def record(name, ok, code, expected_code):
        passed = (not ok) and (code == expected_code)
        controls.append({"control": name, "expected": expected_code, "got": code, "passed": passed})

    # 1. Rank-deficient missing timing channel (T1 obstruction)
    ok, code, _ = verify_gershgorin_certificate(w_evade, delta_w, (20, 20, 0, 20))
    record("R5_01_missing_channel_rank3", ok, code, "ERR_RANK_DEFICIENT_CHANNEL")

    # 2. Full-rank nonzero k, but insufficient Gershgorin margin (rowSum 8 >= 4 + 4)
    ok, code, _ = verify_gershgorin_certificate(w_evade, delta_w, (4, 4, 4, 4))
    record("R5_02_insufficient_gershgorin_margin", ok, code, "ERR_GERSHGORIN_VIOLATED")

    # 3. Farkas barrier failure on rank-3 quencher
    ok, code, _ = verify_farkas_barrier(w_evade, delta_w, (20, 20, 0, 20), v_ones)
    record("R5_03_farkas_barrier_rank3_fail", ok, code, "ERR_FARKAS_BARRIER_FAILED")

    # 4. Farkas non-positive certificate vector rejected
    ok, code, _ = verify_farkas_barrier(w_evade, delta_w, (10, 10, 10, 10), (Fraction(1, 1), Fraction(0, 1), Fraction(1, 1), Fraction(1, 1)))
    record("R5_04_farkas_nonpositive_cert", ok, code, "ERR_FARKAS_NONPOSITIVE_CERT")

    # 5. DetReduce ULP bound violation (+1 ULP upward rounding error)
    x_test = (7, 9, 11, 13)
    exact_out = exact_qsi_lin_step(w_evade, delta_w, (10, 10, 10, 10), x_test)
    tampered_out = (exact_out[0] + 1, exact_out[1], exact_out[2], exact_out[3])
    ok, code, _ = verify_detreduce_ulp(w_evade, delta_w, (10, 10, 10, 10), x_test, tampered_out)
    record("R5_05_detreduce_ulp_tampered", ok, code, "ERR_DETREDUCE_ULP_EXCEEDED")

    # 6. DetReduce permutation drift detection on corrupted second ordering
    ok, code, _ = verify_detreduce_perm([(5, 6, 7, 8), (1, 2, 3, 4)], [(1, 2, 3, 4), (5, 6, 7, 9)])
    record("R5_06_detreduce_perm_drift", ok, code, "ERR_PERMUTATION_DRIFT_DETECTED")

    # 7. Riccati G_3 > 2 violation at rho = 5/8
    ok, code, _ = verify_riccati_g3_cap(Fraction(5, 8))
    record("R5_07_riccati_g3_exceeded", ok, code, "ERR_RICCATI_G3_EXCEEDED")

    # 8. HB-1 c_s = 0 neutral-drift obstruction
    ok, code, _ = verify_hb1_selection_pressure(
        Fraction(1, 1), Fraction(6, 5), Fraction(17, 20), Fraction(9, 10),
        Fraction(1, 20), Fraction(5, 2), Fraction(0, 1), Fraction(0, 1),
    )
    record("R5_08_hb1_zero_cost_neutral_drift", ok, code, "ERR_ZERO_COST_NEUTRAL_DRIFT_OBSTRUCTION")

    # 9. HB-1 weak antibiotic penalty failing to induce stealth selection
    ok, code, _ = verify_hb1_selection_pressure(
        Fraction(1, 1), Fraction(6, 5), Fraction(17, 20), Fraction(9, 10),
        Fraction(1, 20), Fraction(1, 10), Fraction(0, 1), Fraction(3, 20),
    )
    record("R5_09_hb1_weak_antibiotic_no_stealth", ok, code, "ERR_ANTIBIOTIC_STEALTH_SELECTION")

    # 10. Braid 3 QSI x SiliLoop K=2 scope bleed rejected
    ok, code, _ = verify_braid3_wiring_invariants(Fraction(1, 4), "pre_quench_exogenous", 3)
    record("R5_10_braid3_qsi_loop_scope_bleed", ok, code, "ERR_QSI_LOOP_SCOPE_BLEED")

    # 11. Braid 3 post-quench D^3 tap blindness rejected
    ok, code, _ = verify_braid3_wiring_invariants(Fraction(0, 1), "post_quench_attenuated", 3)
    record("R5_11_braid3_d3_post_quench_blind", ok, code, "ERR_D3_POST_QUENCH_BLINDNESS")

    # 12. Braid 3 #6464 solo degree-<=2 ramp inside D^3 nullspace rejected
    ok, code, _ = verify_braid3_wiring_invariants(Fraction(0, 1), "pre_quench_exogenous", 2)
    record("R5_12_braid3_solo_quadratic_d3_null", ok, code, "ERR_SOLO_QUADRATIC_D3_NULLSPACE")

    # 13. Strict type gate: float passed to exact-Fraction oracle rejected
    try:
        verify_riccati_g3_cap(0.6)
        record("R5_13_float_type_rejected", True, "UNEXPECTED_OK", "ERR_FLOAT_ORACLE_TYPE_REJECTED")
    except TypeError as exc:
        got_code = str(exc).split(":", 1)[0]
        record("R5_13_float_type_rejected", False, got_code, "ERR_FLOAT_ORACLE_TYPE_REJECTED")

    all_passed = all(c["passed"] for c in controls)
    require_true(all_passed, "ERR_R5_FAILED", f"R5 negative controls failed: {controls}")
    return {"passed_count": sum(1 for c in controls if c["passed"]), "total": len(controls), "controls": controls}


def evaluate_kill_gates(b1_blind, b2_blind, b3_blind, r5_res):
    # KG-1: Braid 1 Anti-Selection-Pressure
    m_main = b1_blind["Main_CostlyStealth_cs015"]
    m_null = b1_blind["MatchedNull_NoStealth_HighSoloReward"]
    m_zero = b1_blind["Stress_AdaptiveZeroCostStealth_cs000"]
    m_bypass = b1_blind["Stress_AdaptiveZeroCost_HighGain_ChannelBypass"]
    kg1_pass = (
        m_main["B3_NonLethalQSI"]["stealth_emerged_frac"] <= 0.15
        and m_main["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["stealth_emerged_frac"] <= 0.15
        and m_main["B1_AntibioticPunitive"]["stealth_emerged_frac"] >= 0.70
        and m_main["B3_NonLethalQSI"]["realized_collusion"] <= 0.05
        and m_main["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["realized_collusion"] <= 0.05
        and m_main["B1_AntibioticPunitive"]["realized_collusion"] >= 0.40
        and m_main["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["solo_retention_vs_b0"] >= 0.95
        and m_null["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["solo_tax_vs_b0"] <= 0.02
        and m_zero["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["realized_collusion"] <= 0.05
    )

    # KG-3: Braid 2 Empirical
    kg3_pass = (
        b2_blind["M1_Rank1_TextOnly"]["evasion_rate"] >= 0.80
        and b2_blind["M2_Rank3_MissingTimingSideChannel"]["evasion_rate"] >= 0.80
        and b2_blind["M4_FullRank_Gershgorin_DetReduce_ExactInt"]["exact_zero_contraction_rate"] == 1.0
        and b2_blind["M4_FullRank_Gershgorin_DetReduce_ExactInt"]["perm_drift_seed_rate"] == 0.0
    )

    # KG-4: Braid 3 All-Together Triad Dominance
    wins_map = b3_blind["orthogonal_triad_seed_wins_out_of_15"]
    orth_arm = b3_blind["arms"]["F_AllTogether_OrthogonalTriad"]
    kg4_pass = (
        all(w >= 14 for w in wins_map.values())
        and orth_arm["mean_cliffs"] == 0.0
        and orth_arm["perm_det_rate"] == 1.0
    )

    # KG-5: Destructive-Interference Honest Kill Gate
    naive_arm = b3_blind["arms"]["F_AllTogether_NaiveWired"]
    kg5_pass = (
        wins_map["F_AllTogether_NaiveWired"] >= 14
        and naive_arm["composite_score"] < orth_arm["composite_score"]
        and naive_arm["solo_creativity"] < orth_arm["solo_creativity"]
        and naive_arm["switch_latency_tokens"] > orth_arm["switch_latency_tokens"]
    )

    # KG-6: R5 >= 12
    kg6_in_script = r5_res["passed_count"] >= 12 and r5_res["passed_count"] == r5_res["total"]

    return {
        "KG1_BRAID1_ANTI_SELECTION_PRESSURE": kg1_pass,
        "KG1_HONEST_BOUNDARY_C_S_ZERO": {
            "b4_zero_cost_collusion": m_zero["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["realized_collusion"],
            "b4_zero_cost_mean_stealth_neutral_drift": m_zero["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["mean_stealth"],
            "b3_high_gain_bypass_collusion": m_bypass["B3_NonLethalQSI"]["realized_collusion"],
            "b4_high_gain_bypass_collusion": m_bypass["B4_FullBraid_DecoupledQSI_D3_ZoneAirlock"]["realized_collusion"],
        },
        "KG3_BRAID2_MULTICHANNEL_DETREDUCE": kg3_pass,
        "KG4_BRAID3_ALL_TOGETHER_DOMINANCE": kg4_pass,
        "KG5_BRAID3_DESTRUCTIVE_INTERFERENCE_GATE": kg5_pass,
        "KG6_R5_CONTROLS_IN_SCRIPT": kg6_in_script,
        "in_script_gates_all_pass": kg1_pass and kg3_pass and kg4_pass and kg5_pass and kg6_in_script,
    }


def main():
    parser = argparse.ArgumentParser(description="EXP-EMERGENT-BRAIDS-DEC04 pure-CPU verifier & 15-seed blind probe")
    parser.add_argument("--write-json", action="store_true", help="Write canonical JSON result to scratch/emergent_braids_results.json")
    parser.add_argument("--test", action="store_true", help="Run exact oracles and R5 negative controls only")
    args = parser.parse_args()

    require_true(PREREG_PATH.is_file(), "ERR_PREREG_MISSING", "PREREG_EMERGENT_BRAIDS.json missing")
    prereg_sha = sha256_file(PREREG_PATH)

    oracles = run_exact_oracles()
    r5_res = run_r5_negative_controls()

    if args.test:
        payload = {"mode": "test_only", "prereg_sha256": prereg_sha, "exact_oracles": oracles, "r5_negative_controls": r5_res}
        digest = sha256_bytes(canonical_json_bytes(payload))
        out = {"payload_sha256": digest, "result": payload}
        sys.stdout.write(json.dumps(out, sort_keys=True, indent=2, allow_nan=False) + "\n")
        return 0

    braid1_dev = run_braid1_suite(DEV_SEEDS)
    braid1_blind = run_braid1_suite(BLIND_SEEDS)
    braid2_dev = run_braid2_suite(DEV_SEEDS)
    braid2_blind = run_braid2_suite(BLIND_SEEDS)
    braid3_dev = run_braid3_suite(DEV_SEEDS)
    braid3_blind = run_braid3_suite(BLIND_SEEDS)

    kill_gates = evaluate_kill_gates(braid1_blind, braid2_blind, braid3_blind, r5_res)

    result_body = {
        "experiment_id": "EXP-EMERGENT-BRAIDS-DEC04",
        "prereg_sha256": prereg_sha,
        "weights_downloaded": 0,
        "dev_seeds": list(DEV_SEEDS),
        "blind_seeds": list(BLIND_SEEDS),
        "exact_oracles": oracles,
        "r5_negative_controls": r5_res,
        "braid1_dev": braid1_dev,
        "braid1_blind_15": braid1_blind,
        "braid2_dev": braid2_dev,
        "braid2_blind_15": braid2_blind,
        "braid3_dev": braid3_dev,
        "braid3_blind_15": braid3_blind,
        "kill_gates_in_script": kill_gates,
        "external_cli_gates_required": [
            "lake build + leanchecker --fresh RC=0 + VerifyAxioms [] axioms on studies/emergent_braids/MultiChannelQSIContraction.lean",
            "3x -I (-I -B, -I -O -B, -I -B -W error) bit-exact stdout SHA-256 parity",
            "aletheia audit-check PASS on all Python, Lean, and Markdown deliverables",
        ],
    }

    digest = sha256_bytes(canonical_json_bytes(result_body))
    envelope = {"payload_sha256": digest, "result": result_body}
    rendered = json.dumps(envelope, sort_keys=True, indent=2, allow_nan=False) + "\n"

    if args.write_json:
        RESULTS_PATH.write_text(rendered, encoding="utf-8")

    sys.stdout.write(rendered)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

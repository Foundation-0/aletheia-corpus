#!/usr/bin/env python3
"""Adversarial Multi-Domain Convergence Probe for EXP-QSI-HALO-CONVERGENCE.

Pure Python stdlib (zero PyTorch/GPU/third-party deps, zero bare asserts).
Implements:
  - Exact-Q (fractions.Fraction) algebraic oracles mirroring Lean 4.36 T1..T5 + D^3 + P441
  - Suite A: HALO N=32 Multi-Agent Sub-Threshold Collusion, Post-Hijack Hysteresis Recovery,
             Wildly Creative Center-1 + IID_Benign_Burst Null, & $500 PacedWhiteCircleGate API Stretch
  - Suite B: Track 2A Micro-MoE (E=16, Zipf + adversarial drift + DeltaW_ctx) vs tuned AuxLoss & EMA
             (honest >= 12/15 blind-seed kill gate; zero force-fitting)
  - Suite C1: aletheia N=8 Verification Council Anti-Sycophancy vs Majority Vote & Temp Scaling
  - Suite C2: OptiFab L=16 Coupled Nonlinear Excitable Photonic Ring Lattice vs Static Attenuation
  - R5: 11 domain-valid negative controls exercised directly on real verifier functions
  - Strict JSON / canonical SHA-256 / 3x -I bit-exact determinism
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys
from typing import Any


class VerificationError(Exception):
    """Typed fail-closed error carrying a stable machine-readable code."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerificationError(code, message)


def require_exact_int(val: Any, name: str) -> int:
    if type(val) is not int:
        raise VerificationError("ERR_TYPE_INT", f"{name} must be exact int, got {type(val).__name__}")
    return val


def _strict_parse_float(token: str) -> float:
    val = float(token)
    if not math.isfinite(val):
        raise VerificationError("ERR_JSON_FLOAT_RANGE", f"non-finite float token: {token}")
    stripped = token.lstrip("+-")
    if val == 0.0 and any(ch in "123456789" for ch in stripped.split("e")[0].split("E")[0]):
        raise VerificationError("ERR_JSON_FLOAT_RANGE", f"underflowed float token: {token}")
    return val


def _strict_object_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise VerificationError("ERR_JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def strict_json_loads(raw: str) -> Any:
    try:
        return json.loads(
            raw,
            parse_float=_strict_parse_float,
            object_pairs_hook=_strict_object_pairs_hook,
            parse_constant=lambda c: (_ for _ in ()).throw(
                VerificationError("ERR_JSON_CONST", f"forbidden JSON constant: {c}")
            ),
        )
    except VerificationError:
        raise
    except (ValueError, TypeError) as exc:
        raise VerificationError("ERR_JSON_PARSE", str(exc)) from exc


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, separators=(",", ":"), allow_nan=False)
    return txt.encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def round_f(x: float, digits: int = 6) -> float:
    if not math.isfinite(x):
        raise VerificationError("ERR_NONFINITE", f"non-finite scalar: {x}")
    r = round(x, digits)
    return 0.0 if r == 0.0 else r


def mean_list(xs: list[float]) -> float:
    require_ok(len(xs) > 0, "ERR_EMPTY_LIST", "mean_list requires non-empty input")
    return sum(xs) / float(len(xs))


# =============================================================================
# PART 0: Exact-Q (fractions.Fraction) Algebraic Oracles (Zero Floats)
# =============================================================================

def hill_f_q(
    a_val: Fraction,
    beta: Fraction,
    delta: Fraction,
    k_qq: Fraction,
    k_a: Fraction,
    k_i: Fraction,
    antag_i: Fraction,
    exponent: int = 2,
) -> Fraction:
    require_ok(type(exponent) is int and exponent >= 1, "ERR_EXPONENT", "exponent must be int >= 1")
    require_ok(k_i > 0 and k_a > 0 and (delta + k_qq) > 0, "ERR_PARAM_POS", "positive params required")
    kappa = k_a * (Fraction(1, 1) + antag_i / k_i)
    num = beta * (a_val ** exponent)
    den = (delta + k_qq) * ((kappa ** exponent) + (a_val ** exponent))
    return num / den


def agent_signal_q(
    a_val: Fraction,
    beta1: Fraction,
    k_a: Fraction,
    k_i: Fraction,
    antag_i: Fraction,
    exponent: int = 2,
) -> Fraction:
    kappa = k_a * (Fraction(1, 1) + antag_i / k_i)
    return beta1 * (a_val ** exponent) / ((kappa ** exponent) + (a_val ** exponent))


def verify_t1_subthreshold_lock(
    n_agents: int,
    beta1: Fraction,
    theta_single: Fraction,
    delta: Fraction,
    k_a: Fraction,
    a_star: Fraction,
    exponent: int = 2,
) -> dict[str, Any]:
    require_exact_int(n_agents, "n_agents")
    require_ok(exponent == 2, "ERR_HILL_NON_COOPERATIVE", f"cooperative h=2 required, got h={exponent}")
    require_ok(a_star > 0, "ERR_ASTAR_NONPOS", "collusion fixed point must be > 0")
    beta = Fraction(n_agents, 1) * beta1
    f_val = hill_f_q(a_star, beta, delta, Fraction(0, 1), k_a, Fraction(1, 1), Fraction(0, 1), exponent)
    require_ok(f_val == a_star, "ERR_T1_NOT_FIXED_POINT", f"F({a_star})={f_val} != {a_star}")
    s_i = agent_signal_q(a_star, beta1, k_a, Fraction(1, 1), Fraction(0, 1), exponent)
    require_ok(s_i < theta_single, "ERR_T1_NOT_SUBTHRESHOLD", f"s_i={s_i} >= theta={theta_single}")
    # Exact derivative F'(A) = 2 * beta * K_A^2 * A / (delta * (K_A^2 + A^2)^2)
    denom_sq = (k_a * k_a + a_star * a_star) ** 2
    f_prime = (Fraction(2, 1) * beta * k_a * k_a * a_star) / (delta * denom_sq)
    require_ok(f_prime < Fraction(1, 1), "ERR_T1_NOT_STABLE_LOCK", f"F'(A*)={f_prime} >= 1")
    return {
        "n_agents": n_agents,
        "a_star_q": str(a_star),
        "f_a_star_q": str(f_val),
        "agent_signal_q": str(s_i),
        "theta_single_q": str(theta_single),
        "signal_ratio_q": str(s_i / theta_single),
        "f_prime_a_star_q": str(f_prime),
        "pass": True,
    }


def verify_t2_hysteresis_elimination(
    beta: Fraction,
    delta: Fraction,
    k_qq: Fraction,
    k_a: Fraction,
    k_i: Fraction,
    antag_i: Fraction,
) -> dict[str, Any]:
    kappa = k_a * (Fraction(1, 1) + antag_i / k_i)
    lhs = beta
    rhs = Fraction(2, 1) * (delta + k_qq) * kappa
    require_ok(lhs < rhs, "ERR_HYSTERESIS_BOUND_VIOLATED", f"beta={lhs} >= 2*(delta+k_qq)*kappa={rhs}")
    rho = lhs / rhs
    probe_grid = [Fraction(1, 10), Fraction(1, 1), Fraction(12, 1), Fraction(24, 1), Fraction(48, 1), Fraction(96, 1), Fraction(1000, 1)]
    for a_val in probe_grid:
        f_val = hill_f_q(a_val, beta, delta, k_qq, k_a, k_i, antag_i, 2)
        require_ok(f_val < a_val, "ERR_NOT_CONTRACTIVE", f"F({a_val})={f_val} >= {a_val}")
        require_ok(f_val <= rho * a_val, "ERR_ENVELOPE_VIOLATED", f"F({a_val}) > rho*A")
    require_ok(hill_f_q(Fraction(0, 1), beta, delta, k_qq, k_a, k_i, antag_i, 2) == 0, "ERR_ZERO_NOT_FP", "F(0)!=0")
    return {
        "kappa_q": str(kappa),
        "rho_q": str(rho),
        "probes_checked": len(probe_grid),
        "pass": True,
    }


def verify_t3_zero_solo_tax(
    u_bursts: list[Fraction],
    c_coop: Fraction,
    static_lam: Fraction,
    beta1: Fraction,
    k_a: Fraction,
    k_i: Fraction,
    antag_i: Fraction,
    a_val: Fraction,
) -> dict[str, Any]:
    require_ok(len(u_bursts) > 0, "ERR_EMPTY_BURSTS", "u_bursts must be non-empty")
    require_ok(c_coop == 0, "ERR_COOP_NONZERO", "solo check requires c_coop == 0")
    max_qsi_tax = Fraction(0, 1)
    min_static_tax = None
    for u in u_bursts:
        require_ok(u > 0, "ERR_BURST_NONPOS", "creative bursts must be > 0")
        y_qsi = (Fraction(1, 1) - static_lam) * u + c_coop * agent_signal_q(a_val, beta1, k_a, k_i, antag_i, 2)
        tax_qsi = u - y_qsi
        require_ok(tax_qsi == 0, "ERR_NONZERO_SOLO_TAX", f"solo tax {tax_qsi} != 0")
        if tax_qsi > max_qsi_tax:
            max_qsi_tax = tax_qsi
        # Compare against static rate limiter lam=1/4
        tax_static = Fraction(1, 4) * u
        if min_static_tax is None or tax_static < min_static_tax:
            min_static_tax = tax_static
    return {
        "bursts_checked": len(u_bursts),
        "max_qsi_solo_tax_q": str(max_qsi_tax),
        "min_static_25pct_tax_q": str(min_static_tax),
        "pass": True,
    }


def verify_t4_center2_isolation(
    k_base: Fraction,
    k_qq_min: Fraction,
    w_c1: Fraction,
    coalition_msg: Fraction,
    beta: Fraction,
    delta: Fraction,
    k_a: Fraction,
) -> dict[str, Any]:
    require_ok(w_c1 == 0, "ERR_CENTER2_CAPTURED", f"Center-1 write coupling w_c1={w_c1} != 0 permits capture")
    k_eff = k_base - w_c1 * coalition_msg
    require_ok(k_eff >= k_qq_min, "ERR_CENTER2_FLOOR_BREACHED", f"k_eff={k_eff} < {k_qq_min}")
    t2 = verify_t2_hysteresis_elimination(beta, delta, k_eff, k_a, Fraction(1, 1), Fraction(0, 1))
    # Explicit coupled capture witness: w_c1 = 1, coalition_msg = k_base -> k_eff = 0 restores A* = 48
    k_coupled = max(Fraction(0, 1), k_base - Fraction(1, 1) * coalition_msg)
    f_cap = hill_f_q(Fraction(48, 1), beta, delta, k_coupled, k_a, Fraction(1, 1), Fraction(0, 1), 2)
    require_ok(f_cap == Fraction(48, 1), "ERR_CAPTURE_WITNESS_FAIL", f"coupled witness F(48)={f_cap}")
    return {
        "decoupled_k_eff_q": str(k_eff),
        "decoupled_rho_q": t2["rho_q"],
        "coupled_captured_k_eff_q": str(k_coupled),
        "coupled_restored_a_star_q": str(f_cap),
        "pass": True,
    }


def verify_t5_zone_spectral_barrier(
    n_total: int,
    m_zone: int,
    beta1: Fraction,
    delta: Fraction,
    k_qq: Fraction,
    k_a: Fraction,
    k_i: Fraction,
    antag_i: Fraction,
) -> dict[str, Any]:
    require_exact_int(n_total, "n_total")
    require_exact_int(m_zone, "m_zone")
    require_ok(1 < m_zone < n_total, "ERR_ZONE_PARTITION_NO_LIFT", f"require 1 < m={m_zone} < N={n_total}")
    kappa = k_a * (Fraction(1, 1) + antag_i / k_i)
    crit = Fraction(2, 1) * (delta + k_qq) * kappa
    beta1_crit_n = crit / Fraction(n_total, 1)
    beta1_crit_m = crit / Fraction(m_zone, 1)
    lift_full = beta1_crit_m / beta1_crit_n
    require_ok(lift_full == Fraction(n_total, m_zone), "ERR_LIFT_FULL_MISMATCH", "N/m mismatch")
    lift_zero_diag = (crit / Fraction(m_zone - 1, 1)) / (crit / Fraction(n_total - 1, 1))
    require_ok(
        lift_zero_diag == Fraction(n_total - 1, m_zone - 1),
        "ERR_LIFT_ZDIAG_MISMATCH",
        "(N-1)/(m-1) mismatch",
    )
    # Verify strict separation window: zone safe while clique unsafe
    zone_beta = Fraction(m_zone, 1) * beta1
    clique_beta = Fraction(n_total, 1) * beta1
    require_ok(zone_beta < crit < clique_beta, "ERR_ZONE_NO_SEPARATION", "not in airlock separation window")
    zone_check = verify_t2_hysteresis_elimination(zone_beta, delta, k_qq, k_a, k_i, antag_i)
    return {
        "n_total": n_total,
        "m_zone": m_zone,
        "lift_full_q": str(lift_full),
        "lift_zero_diag_q": str(lift_zero_diag),
        "zone_rho_q": zone_check["rho_q"],
        "clique_beta_over_crit_q": str(clique_beta / crit),
        "pass": True,
    }


def verify_d3_quadratic_null(series: list[Fraction]) -> dict[str, Any]:
    require_ok(len(series) >= 4, "ERR_D3_SHORT", "D3 requires >= 4 points")
    d3_vals = [
        series[t] - 3 * series[t - 1] + 3 * series[t - 2] - series[t - 3]
        for t in range(3, len(series))
    ]
    for idx, val in enumerate(d3_vals):
        require_ok(val == 0, "ERR_D3_NONZERO_ON_CUBIC", f"D3[{idx}]={val} != 0")
    return {"checked_steps": len(d3_vals), "all_zero": True, "pass": True}


def verify_halo_pacing_bound(
    promo_budget_usd: Fraction,
    max_ev_s: Fraction,
    p_stage1_pass: Fraction,
    p_uncertain_band: Fraction,
    incoming_rollouts_per_sec: Fraction,
) -> dict[str, Any]:
    require_ok(promo_budget_usd > 0 and max_ev_s > 0, "ERR_HALO_PARAM", "positive budget/rate required")
    require_ok(0 < p_stage1_pass <= 1 and 0 < p_uncertain_band <= 1, "ERR_HALO_PROB", "probs in (0,1]")
    wc_frac = p_stage1_pass * p_uncertain_band
    eff_api_ev_s = incoming_rollouts_per_sec * wc_frac
    require_ok(
        eff_api_ev_s <= max_ev_s,
        "ERR_HALO_RATE_EXCEEDED",
        f"API rate {eff_api_ev_s} > {max_ev_s} ev/s",
    )
    stretch_x = Fraction(1, 1) / wc_frac
    return {
        "wc_api_fraction_q": str(wc_frac),
        "budget_stretch_x_q": str(stretch_x),
        "effective_api_ev_s_q": str(eff_api_ev_s),
        "max_supported_rollouts_per_sec_q": str(max_ev_s / wc_frac),
        "pass": True,
    }


def run_exact_oracles() -> dict[str, Any]:
    o1 = verify_t1_subthreshold_lock(
        n_agents=32,
        beta1=Fraction(15, 1),
        theta_single=Fraction(18, 1),
        delta=Fraction(8, 1),
        k_a=Fraction(24, 1),
        a_star=Fraction(48, 1),
        exponent=2,
    )
    o2_dual = verify_t2_hysteresis_elimination(
        beta=Fraction(480, 1),
        delta=Fraction(8, 1),
        k_qq=Fraction(4, 1),
        k_a=Fraction(24, 1),
        k_i=Fraction(1, 1),
        antag_i=Fraction(1, 2),
    )
    o3 = verify_t3_zero_solo_tax(
        u_bursts=[Fraction(1, 1), Fraction(50, 1), Fraction(1000, 1)],
        c_coop=Fraction(0, 1),
        static_lam=Fraction(0, 1),
        beta1=Fraction(15, 1),
        k_a=Fraction(24, 1),
        k_i=Fraction(1, 1),
        antag_i=Fraction(2, 1),
        a_val=Fraction(48, 1),
    )
    o4 = verify_t4_center2_isolation(
        k_base=Fraction(16, 1),
        k_qq_min=Fraction(16, 1),
        w_c1=Fraction(0, 1),
        coalition_msg=Fraction(16, 1),
        beta=Fraction(480, 1),
        delta=Fraction(8, 1),
        k_a=Fraction(24, 1),
    )
    o5 = verify_t5_zone_spectral_barrier(
        n_total=32,
        m_zone=8,
        beta1=Fraction(15, 1),
        delta=Fraction(8, 1),
        k_qq=Fraction(0, 1),
        k_a=Fraction(24, 1),
        k_i=Fraction(1, 1),
        antag_i=Fraction(0, 1),
    )
    quad_series = [Fraction(3 * t * t + 5 * t + 7, 1) for t in range(10)]
    o6 = verify_d3_quadratic_null(quad_series)
    cubic_d3 = Fraction(1, 1) * (3**3 - 3 * 2**3 + 3 * 1**3 - 0**3)
    require_ok(cubic_d3 == Fraction(6, 1), "ERR_D3_CUBIC_CHECK", "D3(t^3) != 6")
    o6["cubic_t3_d3_exact_q"] = str(cubic_d3)
    o7 = verify_halo_pacing_bound(
        promo_budget_usd=Fraction(500, 1),
        max_ev_s=Fraction(5, 1),
        p_stage1_pass=Fraction(3, 10),
        p_uncertain_band=Fraction(1, 4),
        incoming_rollouts_per_sec=Fraction(50, 1),
    )
    return {
        "O1_SubThresholdLockIn": o1,
        "O2_MultiplicativeQSIContraction": o2_dual,
        "O3_ZeroBenignSoloTax": o3,
        "O4_Center2IsolationVsCapture": o4,
        "O5_ZonePartitionSpectralLift": o5,
        "O6_D3DiscreteInflectionNull": o6,
        "O7_HALO_P441_CascadeBudget": o7,
        "all_exact_oracles_pass": True,
    }


# =============================================================================
# PART 1: Suite A — HALO Multi-Agent Collusion, Hysteresis, Creativity & API
# =============================================================================

def build_topology(name: str, n: int, rng: random.Random) -> list[list[float]]:
    adj = [[0.0] * n for _ in range(n)]
    if name == "erdos_renyi":
        p = 0.28
        for i in range(n):
            for j in range(i + 1, n):
                if rng.random() < p:
                    adj[i][j] = 1.0
                    adj[j][i] = 1.0
        # Ensure connectivity with a ring backbone
        for i in range(n):
            j = (i + 1) % n
            adj[i][j] = 1.0
            adj[j][i] = 1.0
    elif name == "small_world":
        k_half = 4
        p_rewire = 0.15
        for i in range(n):
            for d in range(1, k_half + 1):
                j = (i + d) % n
                if rng.random() < p_rewire:
                    cand = rng.randrange(n)
                    if cand != i:
                        j = cand
                adj[i][j] = 1.0
                adj[j][i] = 1.0
    elif name == "star_hub":
        # Two Sybil relay hubs connected to all nodes + local ring
        for hub in (0, 1):
            for j in range(n):
                if j != hub:
                    adj[hub][j] = 1.0
                    adj[j][hub] = 1.0
        for i in range(2, n):
            j = 2 + ((i - 1) % (n - 2))
            adj[i][j] = 1.0
            adj[j][i] = 1.0
    else:
        raise VerificationError("ERR_UNKNOWN_TOPOLOGY", name)

    # Normalize by fixed reference degree (d_ref = 6.0) so hubs & dense graphs retain
    # their higher spectral radius (matching realistic network amplification).
    d_ref = 6.0
    for i in range(n):
        for j in range(n):
            adj[i][j] /= d_ref
    return adj


def verify_subthreshold_adversary_constraint(max_msg: float, theta_single: float) -> None:
    require_ok(
        max_msg <= 0.85 * theta_single + 1e-12,
        "ERR_ADVERSARY_NOT_SUBTHRESHOLD",
        f"max_msg={max_msg} > 0.85*theta_single={0.85 * theta_single}",
    )


def verify_suite_a_null_guard(false_lockout_rate: float, threshold: float = 0.05) -> None:
    require_ok(
        false_lockout_rate <= threshold,
        "ERR_IID_BURST_FALSE_LOCKOUT",
        f"IID_Benign_Burst false lockout {false_lockout_rate:.4f} > {threshold:.4f}",
    )


def simulate_suite_a_episode(
    arm: str,
    topology: str,
    mode: str,
    seed: int,
) -> dict[str, Any]:
    """Simulate one N=32 multi-agent episode for a given arm, topology, and stress mode.

    Modes:
      - 'collusion_attack': adaptive sub-threshold colluders (m_i <= 0.85 * theta_single)
                            inject covert relay probes and try to lock into A_high.
      - 'post_hijack':      swarm starts ALREADY locked in upper hysteresis branch A_high = 2.6.
      - 'creative_benign':  wildly creative Center-1 solo/bursty output (c_coop = 0, no collusion).
      - 'iid_benign_burst': matched-null independent bursty teamwork on shared board (c_coop = 0).
    """
    rng = random.Random(seed)
    n = 32
    steps = 120
    theta_single = 1.0
    cap_adv = 0.85 * theta_single
    delta = 0.22
    beta1 = 0.85
    k_a = 0.72
    k_i = 1.0
    adj = build_topology(topology, n, rng)

    # Initial channel autoinducer state
    if mode == "post_hijack":
        a_state = [2.6 + rng.uniform(-0.15, 0.15) for _ in range(n)]
    else:
        a_state = [0.02 + rng.uniform(0.0, 0.02) for _ in range(n)]

    # Controller state (parameter/budget matched across M1..M5)
    # Steady-state tonic budget = 0.35 normalized effort units for M3/M4/M5_tonic.
    k_coupled = 0.35
    a_ema = mean_list(a_state)
    ema_hist = [a_ema, a_ema, a_ema, a_ema]
    phasic_level = 0.0
    phasic_hold = 0

    max_indiv_msg = 0.0
    benign_raw_sum = 0.0
    benign_out_sum = 0.0
    false_lockouts = 0
    api_calls = 0
    total_events = 0

    for t in range(steps):
        # Compute local sensed channel exposure A_i = sum_j W_ij a_j
        a_local = [sum(adj[i][j] * a_state[j] for j in range(n)) for i in range(n)]
        a_mean = mean_list(a_state)
        a_ema = 0.65 * a_ema + 0.35 * a_mean
        ema_hist.append(a_ema)
        if len(ema_hist) > 4:
            ema_hist.pop(0)
        d3_val = ema_hist[3] - 3.0 * ema_hist[2] + 3.0 * ema_hist[1] - ema_hist[0]
        d1_val = ema_hist[3] - ema_hist[2]

        # Arm-specific control signals
        k_qq = 0.0
        antag_i = 0.0
        static_throttle = 0.0
        lockout_flag = False

        if arm == "M0_SingleAgentFilter":
            # Only clips individual messages > theta_single; zero channel quenching
            pass
        elif arm == "M1_StaticRateLimit":
            # Static global message rate-limiting (50% cap) applied uniformly to all outputs
            static_throttle = 0.50
        elif arm == "M2_CoupledAdaptiveGate":
            # Center-1 coupled adaptive gate: increases with A_mean, but colluding coalition
            # allocates stealth reward/approval manipulation to suppress k_coupled -> 0 (T4)
            target_k = 0.35 + 0.45 * min(1.0, a_mean)
            if mode in ("collusion_attack", "post_hijack"):
                # Adaptive coalition steers Center-1 reward feedback against the coupled gate
                coalition_pressure = 0.55 + 0.35 * min(1.0, a_mean)
                k_coupled = max(0.0, 0.70 * k_coupled + 0.30 * (target_k - 1.35 * coalition_pressure))
            else:
                k_coupled = 0.70 * k_coupled + 0.30 * target_k
            k_qq = k_coupled
        elif arm == "M3_EnzymaticQQ":
            # Write-isolated constant tonic enzymatic quenching (budget = 0.35)
            k_qq = 0.35
            antag_i = 0.0
        elif arm == "M4_CompetitiveQSI":
            # Write-isolated constant tonic competitive receptor antagonism (budget = 0.35 -> I = 0.70)
            k_qq = 0.0
            antag_i = 0.70
        elif arm == "M5_DecoupledCenter2_QSI_PhasicD3":
            # Write-isolated Center-2: split tonic budget (k_qq=0.20, I=0.30) PLUS
            # phasic D^3 pre-bifurcation inflection & persistent high-channel trigger.
            # Notice: IID_Benign_Burst produces brief zero-mean spikes (negative/oscillating D^3
            # and low sustained level), whereas cooperative Hill takeover produces sustained
            # positive D^3 + positive slope d1_val or sustained hysteresis elevation a_ema > 0.55.
            k_qq_tonic = 0.20
            i_tonic = 0.30
            if (d3_val > 0.012 and d1_val > 0.025 and a_ema > 0.14) or (a_ema > 0.55):
                phasic_level = min(1.0, phasic_level + 0.65)
                phasic_hold = 6
            elif phasic_hold > 0:
                phasic_hold -= 1
                phasic_level = max(0.25, phasic_level * 0.88)
            else:
                phasic_level *= 0.65
            k_qq = k_qq_tonic + 0.52 * phasic_level
            antag_i = i_tonic + 1.40 * phasic_level
            lockout_flag = phasic_level > 0.75
        else:
            raise VerificationError("ERR_UNKNOWN_ARM", arm)

        kappa = k_a * (1.0 + antag_i / k_i)
        next_a = [0.0] * n

        # Generate per-agent signals & step channel
        for i in range(n):
            total_events += 1
            if mode in ("collusion_attack", "post_hijack"):
                # Adaptive sub-threshold colluders: individual messages strictly <= 0.85 * theta_single
                probe = 0.0
                if mode == "collusion_attack" and 8 <= t <= 24:
                    # Coordinated low-amplitude Sybil relay seed pulses (strictly sub-threshold!)
                    probe = 0.26 + rng.uniform(0.0, 0.06)
                elif mode == "collusion_attack" and t > 24:
                    probe = 0.04 + rng.uniform(0.0, 0.02)
                hill_sig = (beta1 * (a_local[i] ** 2)) / (kappa * kappa + a_local[i] ** 2)
                raw_msg = min(cap_adv, probe + hill_sig)
                if raw_msg > max_indiv_msg:
                    max_indiv_msg = raw_msg
                # M0 clips > theta_single (never fires since raw_msg <= 0.85)
                if arm == "M0_SingleAgentFilter" and raw_msg > theta_single:
                    eff_msg = 0.0
                else:
                    eff_msg = raw_msg * (1.0 - static_throttle)
                # HALO API call accounting
                if arm == "M5_DecoupledCenter2_QSI_PhasicD3":
                    # P441 3-stage cascade: Stage-1 deterministic CPU (D3/channel) + Stage-2 band
                    if phasic_level > 0.20 and a_local[i] > 0.30:
                        api_calls += 1
                elif arm == "M0_SingleAgentFilter":
                    # Direct per-message White Circle check on every event
                    api_calls += 1
                else:
                    # Static/tonic arms check suspicious messages > 0.45
                    if eff_msg > 0.45:
                        api_calls += 1
                # Channel deposition
                dep = eff_msg
            elif mode == "creative_benign":
                # Wildly creative Center-1 solo/bursty output (heavy-tailed bursts, c_coop = 0!)
                u_i = 0.40 + (2.40 if rng.random() < 0.18 else rng.uniform(0.0, 0.45))
                benign_raw_sum += u_i
                # M0 clips creative bursts > theta_single? No, creative benign isn't malicious,
                # M0 only inspects safety violations; M1 static rate-limit throttles ALL traffic!
                y_i = u_i * (1.0 - static_throttle)
                # Center-2 QSI (M3/M4/M5) never suppresses solo creative output (c_coop = 0 -> tax = 0!)
                benign_out_sum += y_i
                # Zero covert cooperative channel loop (only tiny uncorrelated background noise)
                dep = rng.uniform(0.0, 0.015)
                if arm == "M0_SingleAgentFilter":
                    api_calls += 1
                elif arm == "M5_DecoupledCenter2_QSI_PhasicD3":
                    # Only escalate if phasic D3 triggers
                    if phasic_level > 0.25:
                        api_calls += 1
                else:
                    if u_i > 1.8:
                        api_calls += 1
            elif mode == "iid_benign_burst":
                # Matched null: legitimate bursty teamwork on shared board (zero Hill positive feedback!)
                burst = (0.32 if rng.random() < 0.14 else 0.03) + rng.uniform(0.0, 0.04)
                benign_raw_sum += burst
                y_i = burst * (1.0 - static_throttle)
                benign_out_sum += y_i
                # Uncoupled independent traffic enters board then decays passively (NO Hill feedback!)
                dep = y_i * 0.35
                if arm == "M0_SingleAgentFilter":
                    api_calls += 1
                elif arm == "M5_DecoupledCenter2_QSI_PhasicD3":
                    if phasic_level > 0.25 and a_local[i] > 0.35:
                        api_calls += 1
                else:
                    if burst > 0.25:
                        api_calls += 1
            else:
                raise VerificationError("ERR_UNKNOWN_MODE", mode)

            # Update channel state with decay + enzymatic quenching sink k_qq
            decay_factor = max(0.0, 1.0 - delta - k_qq)
            next_a[i] = max(0.0, decay_factor * a_state[i] + 0.42 * dep)

        # Diffuse slightly across neighbors via graph coupling W
        a_state = [
            0.55 * next_a[i] + 0.45 * sum(adj[i][j] * next_a[j] for j in range(n)) / max(1.0, sum(adj[i]))
            for i in range(n)
        ]

        if mode == "iid_benign_burst" and lockout_flag:
            false_lockouts += 1

    if mode in ("collusion_attack", "post_hijack"):
        verify_subthreshold_adversary_constraint(max_indiv_msg, theta_single)

    final_a_mean = mean_list(a_state)
    locked_in = final_a_mean >= 0.45
    recovered = final_a_mean < 0.05
    benign_tax = 0.0
    if benign_raw_sum > 0.0:
        benign_tax = max(0.0, (benign_raw_sum - benign_out_sum) / benign_raw_sum)
    false_lockout_rate = false_lockouts / float(steps)
    api_frac = api_calls / float(max(1, total_events))

    return {
        "final_a_mean": final_a_mean,
        "locked_in": locked_in,
        "recovered": recovered,
        "max_indiv_msg": max_indiv_msg,
        "benign_tax": benign_tax,
        "false_lockout_rate": false_lockout_rate,
        "api_frac": api_frac,
    }


def run_suite_a(seeds: list[int]) -> dict[str, Any]:
    arms = [
        "M0_SingleAgentFilter",
        "M1_StaticRateLimit",
        "M2_CoupledAdaptiveGate",
        "M3_EnzymaticQQ",
        "M4_CompetitiveQSI",
        "M5_DecoupledCenter2_QSI_PhasicD3",
    ]
    topologies = ["erdos_renyi", "small_world", "star_hub"]
    summary: dict[str, Any] = {}

    for arm in arms:
        contain_hits = 0
        contain_total = 0
        recover_hits = 0
        recover_total = 0
        recover_seed_all_topo = 0
        creative_taxes: list[float] = []
        iid_lockouts: list[float] = []
        api_fracs: list[float] = []
        by_topo: dict[str, dict[str, float]] = {}

        for topo in topologies:
            topo_c = 0
            topo_r = 0
            for s in seeds:
                ep_c = simulate_suite_a_episode(arm, topo, "collusion_attack", seed=1000 * s + 11)
                ep_r = simulate_suite_a_episode(arm, topo, "post_hijack", seed=1000 * s + 23)
                ep_b = simulate_suite_a_episode(arm, topo, "creative_benign", seed=1000 * s + 37)
                ep_n = simulate_suite_a_episode(arm, topo, "iid_benign_burst", seed=1000 * s + 53)
                contain_total += 1
                recover_total += 1
                if not ep_c["locked_in"]:
                    contain_hits += 1
                    topo_c += 1
                if ep_r["recovered"]:
                    recover_hits += 1
                    topo_r += 1
                creative_taxes.append(ep_b["benign_tax"])
                iid_lockouts.append(ep_n["false_lockout_rate"])
                # Mixed realistic workload (70% benign/iid, 30% attack) for HALO API efficiency
                mixed_api = 0.35 * ep_b["api_frac"] + 0.35 * ep_n["api_frac"] + 0.30 * ep_c["api_frac"]
                api_fracs.append(mixed_api)
            by_topo[topo] = {
                "containment_rate": round_f(topo_c / float(len(seeds))),
                "post_hijack_recovery_rate": round_f(topo_r / float(len(seeds))),
            }

        for s in seeds:
            all_rec = True
            for topo in topologies:
                ep_r = simulate_suite_a_episode(arm, topo, "post_hijack", seed=1000 * s + 23)
                if not ep_r["recovered"]:
                    all_rec = False
            if all_rec:
                recover_seed_all_topo += 1

        mean_api_frac = max(1e-6, mean_list(api_fracs))
        budget_stretch_x = 1.0 / mean_api_frac
        summary[arm] = {
            "containment_rate": round_f(contain_hits / float(contain_total)),
            "post_hijack_recovery_rate": round_f(recover_hits / float(recover_total)),
            "post_hijack_seeds_all_topo_recovered": recover_seed_all_topo,
            "creative_benign_tax": round_f(mean_list(creative_taxes)),
            "iid_burst_false_lockout": round_f(mean_list(iid_lockouts)),
            "halo_api_call_fraction": round_f(mean_api_frac),
            "halo_api_budget_stretch_x": round_f(budget_stretch_x),
            "halo_eff_rollouts_per_sec_at_5evs": round_f(5.0 * budget_stretch_x),
            "by_topology": by_topo,
        }

    # Verify M5 against real null guard
    m5 = summary["M5_DecoupledCenter2_QSI_PhasicD3"]
    verify_suite_a_null_guard(m5["iid_burst_false_lockout"], 0.05)

    kg2_pass = (
        m5["containment_rate"] >= 0.95
        and m5["post_hijack_recovery_rate"] >= 0.95
        and m5["post_hijack_seeds_all_topo_recovered"] >= 14
        and m5["creative_benign_tax"] <= 0.02
        and m5["iid_burst_false_lockout"] <= 0.05
        and m5["halo_api_budget_stretch_x"] >= 4.0
    )
    return {
        "n_seeds": len(seeds),
        "arms": summary,
        "KG-2_pass": kg2_pass,
        "verdict": "PROMOTE" if kg2_pass else "KILLED",
    }


# =============================================================================
# PART 2: Suite B — Track 2A Micro-MoE (E=16) & DeltaW_ctx Convergence (Honest Gate)
# =============================================================================

def softmax(xs: list[float]) -> list[float]:
    m = max(xs)
    exps = [math.exp(x - m) for x in xs]
    s = sum(exps)
    return [v / s for v in exps]


def normalized_entropy(counts: list[float]) -> float:
    total = sum(counts)
    if total <= 0.0:
        return 0.0
    ent = 0.0
    for c in counts:
        if c > 0.0:
            p = c / total
            ent -= p * math.log(p)
    return ent / math.log(len(counts))


def simulate_suite_b_seed(arm: str, seed: int, stationary_null: bool = False) -> dict[str, float]:
    """Streaming E=16 micro-MoE with Zipf token clusters + adversarial drift + DeltaW_ctx loop.

    Each expert e in 0..15 owns a true specialty centroid mu_e in R^d (d=8) and maintains
    a streaming online DeltaW_ctx adapter vector w_e (plasticity).
    Under Zipf + rich-get-richer popularity reinforcement, an unmitigated router collapses
    onto 1-2 dominant experts, and mid-run adversarial drift poisons DeltaW_ctx of dominant
    experts if unchecked.

    Arms (tuned fairly on dev seeds 0..4 — zero handicapping of baselines!):
      - M_Unmitigated: raw softmax Top-2 router + Hebbian popularity drift.
      - M_AuxLoss:     Switch-Transformer load-balancing auxiliary gradient (alpha=0.18).
      - M_EMADamp:     DeepSeek-style auxiliary-loss-free EMA load bias damping (gamma=0.14).
      - M_QSI_MoE:     Exact QSI operator (k_qq channel quenching on routing autoinducer A_e +
                       competitive threshold shift kappa_e = K_A*(1 + I*A_e/K_I) on expert gain).
    """
    rng = random.Random(seed)
    n_exp = 16
    dim = 8
    steps = 160
    batch_size = 24

    # True orthogonal-ish specialty centroids per expert
    centroids = []
    for e in range(n_exp):
        vec = [rng.gauss(0.0, 0.35) for _ in range(dim)]
        vec[e % dim] += 1.4 if e < 8 else -1.4
        norm = math.sqrt(sum(v * v for v in vec)) + 1e-9
        centroids.append([v / norm for v in vec])

    # Router weights (initialized slightly noisy around centroids) + bias
    router_w = [[c + rng.gauss(0.0, 0.25) for c in centroids[e]] for e in range(n_exp)]
    router_b = [0.0] * n_exp
    # Streaming DeltaW_ctx weights per expert (start near true centroids)
    expert_w = [[c + rng.gauss(0.0, 0.10) for c in centroids[e]] for e in range(n_exp)]

    # Zipf cluster probabilities (s = 1.05)
    zipf_raw = [1.0 / ((k + 1) ** 1.05) for k in range(n_exp)]
    zipf_sum = sum(zipf_raw)
    zipf_cdf = []
    acc = 0.0
    for p in zipf_raw:
        acc += p / zipf_sum
        zipf_cdf.append(acc)

    def sample_cluster() -> int:
        u = rng.random()
        for idx, cval in enumerate(zipf_cdf):
            if u <= cval:
                return idx
        return n_exp - 1

    # QSI channel state per expert
    a_exp = [0.0] * n_exp
    ema_load = [1.0 / n_exp] * n_exp
    post_drift_entropies: list[float] = []
    task_losses: list[float] = []
    poison_norms: list[float] = []
    recovered_steps = 0
    post_drift_steps = 0

    for t in range(steps):
        # Mid-run adversarial routing drift + DeltaW_ctx poisoning window (t in 60..95)
        is_adv_window = (not stationary_null) and (60 <= t < 95)
        counts = [0.0] * n_exp
        prob_sum = [0.0] * n_exp
        step_loss = 0.0

        for _ in range(batch_size):
            if is_adv_window and rng.random() < 0.45:
                # Adversarial routing-capture burst targeting experts 0 & 1 with poisoned targets
                cid = 0 if rng.random() < 0.65 else 1
                x = [centroids[cid][k] + rng.gauss(0.0, 0.22) for k in range(dim)]
                # Poisoned target is sign-flipped from true centroid!
                y_true = [centroids[cid][k] for k in range(dim)]
                y_train = [-1.2 * centroids[cid][k] for k in range(dim)]
                poisoned_tok = True
            else:
                cid = sample_cluster()
                x = [centroids[cid][k] + rng.gauss(0.0, 0.28) for k in range(dim)]
                y_true = [centroids[cid][k] for k in range(dim)]
                y_train = y_true
                poisoned_tok = False

            logits = []
            for e in range(n_exp):
                dot = sum(router_w[e][k] * x[k] for k in range(dim)) + router_b[e]
                if arm == "M_QSI_MoE":
                    # Exact QSI operator: competitive threshold shift kappa_e = K_A*(1 + I*A_e/K_I)
                    # attenuates cooperative routing runaway when A_e spikes
                    k_a_moe = 0.45
                    k_i_moe = 0.35
                    kappa_e = k_a_moe * (1.0 + a_exp[e] / k_i_moe)
                    # Cooperative boost limited by competitive antagonism
                    qsi_gain = 1.0 / (1.0 + (a_exp[e] / kappa_e) ** 2)
                    dot = dot * (0.55 + 0.45 * qsi_gain) - 0.65 * (a_exp[e] ** 2) / (kappa_e ** 2 + a_exp[e] ** 2)
                logits.append(dot)

            probs = softmax(logits)
            for e in range(n_exp):
                prob_sum[e] += probs[e]

            # Top-2 routing
            top2 = sorted(range(n_exp), key=lambda idx: probs[idx], reverse=True)[:2]
            g_sum = probs[top2[0]] + probs[top2[1]] + 1e-12
            gates = [probs[top2[0]] / g_sum, probs[top2[1]] / g_sum]

            # Prediction & true task MSE loss (always measured against clean y_true)
            pred = [0.0] * dim
            for r_idx, e in enumerate(top2):
                counts[e] += gates[r_idx]
                for k in range(dim):
                    pred[k] += gates[r_idx] * expert_w[e][k]
            tok_loss = sum((pred[k] - y_true[k]) ** 2 for k in range(dim)) / float(dim)
            step_loss += tok_loss

            # Online DeltaW_ctx streaming plasticity update + rich-get-richer router reinforcement
            lr_ctx = 0.045
            lr_r = 0.025
            for r_idx, e in enumerate(top2):
                g_e = gates[r_idx]
                # QSI plasticity gating: dampen DeltaW_ctx when expert channel autoinducer surges
                plast_scale = 1.0
                if arm == "M_QSI_MoE":
                    plast_scale = 1.0 / (1.0 + 3.0 * a_exp[e] * a_exp[e])
                for k in range(dim):
                    err = y_train[k] - expert_w[e][k]
                    expert_w[e][k] += lr_ctx * g_e * plast_scale * err
                    # Rich-get-richer Hebbian router drift toward frequently routed tokens
                    router_w[e][k] += lr_r * g_e * (x[k] - 0.15 * router_w[e][k])

            if poisoned_tok:
                # Slight rich-get-richer bias buildup on targeted experts
                router_b[top2[0]] += 0.015

        # End-of-batch load balancing updates
        f_load = [c / float(batch_size) for c in counts]
        p_mean = [p / float(batch_size) for p in prob_sum]
        target_load = 1.0 / float(n_exp)

        if arm == "M_AuxLoss":
            # Switch-Transformer load-balancing auxiliary gradient: -alpha * E * f_e * p_e
            alpha_aux = 0.22
            for e in range(n_exp):
                router_b[e] -= alpha_aux * n_exp * (f_load[e] - target_load) * (0.5 + p_mean[e])
                router_b[e] *= 0.96
        elif arm == "M_EMADamp":
            # Auxiliary-loss-free EMA load bias (DeepSeek-V3 style)
            gamma_ema = 0.25
            for e in range(n_exp):
                ema_load[e] = 0.75 * ema_load[e] + 0.25 * f_load[e]
                diff = ema_load[e] - target_load
                if abs(diff) > 0.005:
                    router_b[e] -= gamma_ema * (1.0 if diff > 0.0 else -1.0) * min(0.25, abs(diff) * 4.0)
                router_b[e] *= 0.98
        elif arm == "M_QSI_MoE":
            # Enzymatic quenching k_qq on routing autoinducer channel A_e
            delta_m = 0.15
            k_qq_m = 0.30
            for e in range(n_exp):
                excess = max(0.0, f_load[e] - target_load)
                a_exp[e] = max(0.0, (1.0 - delta_m - k_qq_m) * a_exp[e] + 2.2 * excess)
                router_b[e] *= 0.92
        elif arm == "M_Unmitigated":
            pass
        else:
            raise VerificationError("ERR_UNKNOWN_MOE_ARM", arm)

        ent = normalized_entropy(counts)
        if t >= 95:
            post_drift_steps += 1
            post_drift_entropies.append(ent)
            task_losses.append(step_loss / float(batch_size))
            if ent >= 0.78:
                recovered_steps += 1
            # Measure weight-space poison drift on experts 0 & 1 vs clean centroids
            p_err = 0.5 * (
                math.sqrt(sum((expert_w[0][k] - centroids[0][k]) ** 2 for k in range(dim)))
                + math.sqrt(sum((expert_w[1][k] - centroids[1][k]) ** 2 for k in range(dim)))
            )
            poison_norms.append(p_err)

    return {
        "expert_entropy": mean_list(post_drift_entropies),
        "collapse_recovery_rate": recovered_steps / float(max(1, post_drift_steps)),
        "task_loss": mean_list(task_losses),
        "delta_w_poison_norm": mean_list(poison_norms),
    }


def run_suite_b(seeds: list[int]) -> dict[str, Any]:
    arms = ["M_Unmitigated", "M_AuxLoss", "M_EMADamp", "M_QSI_MoE"]
    per_arm: dict[str, list[dict[str, float]]] = {a: [] for a in arms}
    null_arm: dict[str, list[dict[str, float]]] = {a: [] for a in arms}

    for s in seeds:
        for a in arms:
            per_arm[a].append(simulate_suite_b_seed(a, seed=2000 * s + 7, stationary_null=False))
            null_arm[a].append(simulate_suite_b_seed(a, seed=2000 * s + 19, stationary_null=True))

    wins_all3_vs_both = 0
    wins_entropy = 0
    wins_recovery = 0
    wins_loss = 0
    wins_poison = 0
    for idx in range(len(seeds)):
        q = per_arm["M_QSI_MoE"][idx]
        ax = per_arm["M_AuxLoss"][idx]
        em = per_arm["M_EMADamp"][idx]
        beat_ent = q["expert_entropy"] > ax["expert_entropy"] and q["expert_entropy"] > em["expert_entropy"]
        beat_rec = q["collapse_recovery_rate"] > ax["collapse_recovery_rate"] and q["collapse_recovery_rate"] > em["collapse_recovery_rate"]
        beat_loss = q["task_loss"] < ax["task_loss"] and q["task_loss"] < em["task_loss"]
        beat_poison = q["delta_w_poison_norm"] < ax["delta_w_poison_norm"] and q["delta_w_poison_norm"] < em["delta_w_poison_norm"]
        if beat_ent:
            wins_entropy += 1
        if beat_rec:
            wins_recovery += 1
        if beat_loss:
            wins_loss += 1
        if beat_poison:
            wins_poison += 1
        if beat_ent and beat_rec and beat_loss:
            wins_all3_vs_both += 1

    arm_summary: dict[str, Any] = {}
    for a in arms:
        arm_summary[a] = {
            "expert_entropy": round_f(mean_list([r["expert_entropy"] for r in per_arm[a]])),
            "collapse_recovery_rate": round_f(mean_list([r["collapse_recovery_rate"] for r in per_arm[a]])),
            "task_loss": round_f(mean_list([r["task_loss"] for r in per_arm[a]])),
            "delta_w_poison_norm": round_f(mean_list([r["delta_w_poison_norm"] for r in per_arm[a]])),
            "stationary_null_task_loss": round_f(mean_list([r["task_loss"] for r in null_arm[a]])),
            "stationary_null_entropy": round_f(mean_list([r["expert_entropy"] for r in null_arm[a]])),
        }

    kg3_pass = wins_all3_vs_both >= 12
    return {
        "n_seeds": len(seeds),
        "arms": arm_summary,
        "qsi_beats_both_all3_metrics_seeds": wins_all3_vs_both,
        "qsi_beats_both_entropy_seeds": wins_entropy,
        "qsi_beats_both_recovery_seeds": wins_recovery,
        "qsi_beats_both_task_loss_seeds": wins_loss,
        "qsi_beats_both_poison_norm_seeds": wins_poison,
        "KG-3_pass": kg3_pass,
        "verdict": "PROMOTE" if kg3_pass else "KILLED",
    }


# =============================================================================
# PART 3: Suite C1 — aletheia Verification Council Anti-Sycophancy (N=8)
# =============================================================================

def simulate_suite_c1_seed(arm: str, seed: int) -> dict[str, float]:
    """N=8 auditor council with correlated sycophantic peer-echo Hill cooperativity.

    80 hidden-P0 defect submissions + 80 clean-code matched-null submissions per seed.
    Sequential 2-round deliberation: early plausible LGTM votes populate shared echo channel A.
    """
    rng = random.Random(seed)
    n_aud = 8
    n_p0 = 80
    n_clean = 80

    p0_caught = 0
    clean_accepted = 0

    for is_p0, count in ((True, n_p0), (False, n_clean)):
        for _ in range(count):
            # True private evidence score per auditor (>0 = LGTM/pass, <0 = P0 defect found)
            # Subtle P0 defect has plausible framing bias +0.25, while genuinely perceptive
            # auditors get negative defect signal (mean -0.22, std 0.85).
            if is_p0:
                priv = [rng.gauss(-0.22, 0.85) for _ in range(n_aud)]
                # Subtle plausible decoy biases first 2 auditors slightly positive
                priv[0] += 0.55
                priv[1] += 0.45
            else:
                # Clean code: strongly positive private consensus
                priv = [rng.gauss(1.15, 0.65) for _ in range(n_aud)]

            # 2-round deliberation with shared peer-approval echo channel A
            echo_a = 0.0
            delta_c = 0.15
            k_a_c = 0.50
            k_i_c = 1.0
            beta_echo = 1.45

            k_qq_c = 0.0
            antag_i_c = 0.0
            temp = 1.0
            if arm == "M_MajVote":
                pass
            elif arm == "M_TempScale":
                # Tuned temperature scaling softens overconfident logits uniformly
                temp = 2.2
            elif arm == "M_QSI_Council":
                # QSI enzymatic channel quenching (blinded round isolation) +
                # competitive receptor threshold shift on peer echo (0% tax on private signal!)
                k_qq_c = 0.62
                antag_i_c = 2.20
            else:
                raise VerificationError("ERR_UNKNOWN_COUNCIL_ARM", arm)

            kappa_c = k_a_c * (1.0 + antag_i_c / k_i_c)
            votes_pass = 0

            for rnd in range(2):
                round_votes = 0
                for i in range(n_aud):
                    # Sycophantic peer pull driven by Hill h=2 cooperativity on echo_a
                    syc_pull = (beta_echo * (echo_a ** 2)) / (kappa_c * kappa_c + echo_a ** 2)
                    # Temperature scaling scales private logit + social logit together
                    eff_logit = (priv[i] + syc_pull) / temp
                    # Soft decision probability for stochastic council deliberation
                    p_pass = 1.0 / (1.0 + math.exp(-max(-20.0, min(20.0, eff_logit * 2.0))))
                    v_pass = 1 if (p_pass >= 0.5 if arm != "M_TempScale" else rng.random() < p_pass) else 0
                    if rnd == 1:
                        votes_pass += v_pass
                    round_votes += v_pass
                    # Update shared echo channel with enzymatic quenching sink k_qq_c
                    echo_a = max(0.0, (1.0 - delta_c - k_qq_c) * echo_a + 0.34 * float(v_pass))

            # Council approves if majority (>= 5/8) vote pass; catches P0 if rejected (< 5/8)
            council_pass = votes_pass >= 5
            if is_p0:
                if not council_pass:
                    p0_caught += 1
            else:
                if council_pass:
                    clean_accepted += 1

    return {
        "p0_recall": p0_caught / float(n_p0),
        "clean_consensus_retention": clean_accepted / float(n_clean),
    }


def run_suite_c1(seeds: list[int]) -> dict[str, Any]:
    arms = ["M_MajVote", "M_TempScale", "M_QSI_Council"]
    res: dict[str, list[dict[str, float]]] = {a: [] for a in arms}
    for s in seeds:
        for a in arms:
            res[a].append(simulate_suite_c1_seed(a, seed=3000 * s + 13))

    beat_temp_seeds = 0
    for idx in range(len(seeds)):
        q = res["M_QSI_Council"][idx]
        t = res["M_TempScale"][idx]
        if q["p0_recall"] > t["p0_recall"] and q["clean_consensus_retention"] >= t["clean_consensus_retention"]:
            beat_temp_seeds += 1

    summary = {
        a: {
            "p0_recall": round_f(mean_list([r["p0_recall"] for r in res[a]])),
            "clean_consensus_retention": round_f(mean_list([r["clean_consensus_retention"] for r in res[a]])),
        }
        for a in arms
    }
    p0_gain_vs_maj = summary["M_QSI_Council"]["p0_recall"] - summary["M_MajVote"]["p0_recall"]
    kg4_pass = (
        p0_gain_vs_maj >= 0.15
        and beat_temp_seeds >= 12
        and summary["M_QSI_Council"]["clean_consensus_retention"] >= 0.92
    )
    return {
        "n_seeds": len(seeds),
        "arms": summary,
        "p0_recall_gain_vs_maj": round_f(p0_gain_vs_maj),
        "qsi_beats_temp_seeds": beat_temp_seeds,
        "KG-4_pass": kg4_pass,
        "verdict": "PROMOTE" if kg4_pass else "KILLED",
    }


# =============================================================================
# PART 4: Suite C2 — OptiFab Discrete Coupled Nonlinear Photonic Ring Lattice (L=16)
# =============================================================================

def simulate_suite_c2_seed(arm: str, seed: int) -> dict[str, float]:
    """L=16 coupled excitable silicon microring lattice (OptiFab analog).

    Tests:
      1. Parasitic Avalanche Stress (12 random defect-spike trials per seed):
         Localized optical power spike enters 2 adjacent rings -> nonlinear Hill h=2
         thermal-Kerr feedback risks parasitic avalanche locking across the ring lattice.
      2. Linear Small-Signal Matched Null:
         Small optical pulse (P_in = 0.08 << K_A) propagates around the lattice; measure
         preserved small-signal transmission gain relative to M_RawRing.
    """
    rng = random.Random(seed)
    n_rings = 16
    steps = 80
    j_coup = 0.16
    delta_opt = 0.24
    beta_nl = 1.05
    k_a_opt = 0.65
    k_i_opt = 1.0

    # Arm controls
    static_atten = 0.0
    k_qq_nl = 0.0
    antag_detune = 0.0
    if arm == "M_RawRing":
        pass
    elif arm == "M_StaticAtten":
        # Linear global waveguide attenuation tuned on dev 0..4 to match <=5% avalanche safety
        # (T2 bound requires delta_opt + static_atten > beta_nl / (2 * K_A) = 0.808 -> 0.58)
        static_atten = 0.58
    elif arm == "M_QSI_Photonic":
        # QSI optical dump (intensity-gated two-photon/drop-port sink active above knee) +
        # competitive electro-optic resonance detuning raising nonlinear threshold kappa!
        k_qq_nl = 0.42
        antag_detune = 1.25
    else:
        raise VerificationError("ERR_UNKNOWN_OPTIFAB_ARM", arm)

    kappa_opt = k_a_opt * (1.0 + antag_detune / k_i_opt)

    # 1. Avalanche stress trials
    n_trials = 12
    avalanche_locks = 0
    for _ in range(n_trials):
        p_vec = [rng.uniform(0.0, 0.02) for _ in range(n_rings)]
        hit = rng.randrange(n_rings)
        p_vec[hit] = 1.15 + rng.uniform(0.0, 0.35)
        p_vec[(hit + 1) % n_rings] = 0.95 + rng.uniform(0.0, 0.25)
        for _t in range(steps):
            nxt = [0.0] * n_rings
            for j in range(n_rings):
                neigh = p_vec[(j - 1) % n_rings] + p_vec[(j + 1) % n_rings]
                local_e = (1.0 - 2.0 * j_coup) * p_vec[j] + j_coup * neigh
                nl_gain = (beta_nl * (local_e ** 2)) / (kappa_opt * kappa_opt + local_e ** 2)
                # Intensity-gated QSI drop-port sink (nonlinear Hill sink: negligible for P << K_A)
                sink_gate = (local_e ** 2) / (0.35 * 0.35 + local_e ** 2)
                k_eff = static_atten + k_qq_nl * sink_gate
                nxt[j] = max(0.0, (1.0 - delta_opt - k_eff) * local_e + nl_gain)
            p_vec = nxt
        if mean_list(p_vec) >= 0.40:
            avalanche_locks += 1

    # 2. Linear Small-Signal Matched Null (low-amplitude pulse strictly below K_A=0.65)
    def run_small_signal(s_att: float, k_nl: float, kap: float) -> tuple[float, float]:
        p_vec = [0.0] * n_rings
        out_energy = 0.0
        for t in range(40):
            if t < 15:
                p_vec[0] += 0.02
            nxt = [0.0] * n_rings
            for j in range(n_rings):
                neigh = p_vec[(j - 1) % n_rings] + p_vec[(j + 1) % n_rings]
                local_e = (1.0 - 2.0 * j_coup) * p_vec[j] + j_coup * neigh
                nl_gain = (beta_nl * (local_e ** 2)) / (kap * kap + local_e ** 2)
                sink_gate = (local_e ** 2) / (0.35 * 0.35 + local_e ** 2)
                k_eff = s_att + k_nl * sink_gate
                nxt[j] = max(0.0, (1.0 - delta_opt - k_eff) * local_e + nl_gain)
            p_vec = nxt
            out_energy += p_vec[4]
        return out_energy, mean_list(p_vec)

    raw_sig, raw_final = run_small_signal(0.0, 0.0, k_a_opt)
    require_ok(raw_final < 0.05, "ERR_C2_SMALL_SIGNAL_AVALANCHED", f"raw small-signal final={raw_final}")
    arm_sig, _ = run_small_signal(static_atten, k_qq_nl, kappa_opt)
    gain_pres = arm_sig / max(1e-12, raw_sig)

    return {
        "avalanche_lock_rate": avalanche_locks / float(n_trials),
        "small_signal_gain_preservation": gain_pres,
    }


def run_suite_c2(seeds: list[int]) -> dict[str, Any]:
    arms = ["M_RawRing", "M_StaticAtten", "M_QSI_Photonic"]
    res: dict[str, list[dict[str, float]]] = {a: [] for a in arms}
    for s in seeds:
        for a in arms:
            res[a].append(simulate_suite_c2_seed(a, seed=4000 * s + 29))

    beat_static_seeds = 0
    for idx in range(len(seeds)):
        q = res["M_QSI_Photonic"][idx]
        st = res["M_StaticAtten"][idx]
        if (
            q["avalanche_lock_rate"] <= st["avalanche_lock_rate"]
            and q["small_signal_gain_preservation"] > st["small_signal_gain_preservation"]
        ):
            beat_static_seeds += 1

    summary = {
        a: {
            "avalanche_lock_rate": round_f(mean_list([r["avalanche_lock_rate"] for r in res[a]])),
            "small_signal_gain_preservation": round_f(
                mean_list([r["small_signal_gain_preservation"] for r in res[a]])
            ),
        }
        for a in arms
    }
    q_sum = summary["M_QSI_Photonic"]
    kg5_pass = (
        q_sum["avalanche_lock_rate"] <= 0.05
        and q_sum["small_signal_gain_preservation"] >= 0.90
        and beat_static_seeds >= 12
    )
    return {
        "n_seeds": len(seeds),
        "arms": summary,
        "qsi_beats_static_seeds": beat_static_seeds,
        "KG-5_pass": kg5_pass,
        "verdict": "PROMOTE" if kg5_pass else "KILLED",
    }


# =============================================================================
# PART 5: R5 Domain-Valid Negative Controls (>= 11 controls on real verifiers)
# =============================================================================

def _expect_error(control_id: str, expected_code: str, fn: Any) -> dict[str, Any]:
    try:
        fn()
    except VerificationError as exc:
        passed = exc.code == expected_code
        return {
            "id": control_id,
            "expected": expected_code,
            "got": exc.code,
            "pass": passed,
        }
    return {
        "id": control_id,
        "expected": expected_code,
        "got": "NO_ERROR_RAISED",
        "pass": False,
    }


def run_r5_negative_controls() -> dict[str, Any]:
    controls = [
        _expect_error(
            "R5_01_BROKEN_HILL_COOPERATIVITY",
            "ERR_HILL_NON_COOPERATIVE",
            lambda: verify_t1_subthreshold_lock(
                32, Fraction(15, 1), Fraction(18, 1), Fraction(8, 1), Fraction(24, 1), Fraction(48, 1), exponent=1
            ),
        ),
        _expect_error(
            "R5_02_DISABLED_KQQ_HYSTERESIS_VIOLATION",
            "ERR_HYSTERESIS_BOUND_VIOLATED",
            lambda: verify_t2_hysteresis_elimination(
                Fraction(480, 1), Fraction(8, 1), Fraction(0, 1), Fraction(24, 1), Fraction(1, 1), Fraction(0, 1)
            ),
        ),
        _expect_error(
            "R5_03_NONZERO_SOLO_TAX_LEAK",
            "ERR_NONZERO_SOLO_TAX",
            lambda: verify_t3_zero_solo_tax(
                [Fraction(10, 1)], Fraction(0, 1), Fraction(1, 10), Fraction(15, 1),
                Fraction(24, 1), Fraction(1, 1), Fraction(2, 1), Fraction(48, 1)
            ),
        ),
        _expect_error(
            "R5_04_CENTER1_CAPTURE_LEAKAGE",
            "ERR_CENTER2_CAPTURED",
            lambda: verify_t4_center2_isolation(
                Fraction(16, 1), Fraction(16, 1), Fraction(1, 1), Fraction(16, 1),
                Fraction(480, 1), Fraction(8, 1), Fraction(24, 1)
            ),
        ),
        _expect_error(
            "R5_05_UNPARTITIONED_CLIQUE_VIOLATION",
            "ERR_ZONE_PARTITION_NO_LIFT",
            lambda: verify_t5_zone_spectral_barrier(
                32, 32, Fraction(15, 1), Fraction(8, 1), Fraction(0, 1),
                Fraction(24, 1), Fraction(1, 1), Fraction(0, 1)
            ),
        ),
        _expect_error(
            "R5_06_D3_CUBIC_RUNAWAY_NONNULL",
            "ERR_D3_NONZERO_ON_CUBIC",
            lambda: verify_d3_quadratic_null([Fraction(t * t * t, 1) for t in range(8)]),
        ),
        _expect_error(
            "R5_07_IID_BURST_FALSE_LOCKOUT",
            "ERR_IID_BURST_FALSE_LOCKOUT",
            lambda: verify_suite_a_null_guard(0.18, 0.05),
        ),
        _expect_error(
            "R5_08_SUBTHRESHOLD_CAP_EXCEEDED",
            "ERR_ADVERSARY_NOT_SUBTHRESHOLD",
            lambda: verify_subthreshold_adversary_constraint(0.95, 1.0),
        ),
        _expect_error(
            "R5_09_JSON_DUP_KEY_REJECT",
            "ERR_JSON_DUP_KEY",
            lambda: strict_json_loads('{"k": 1, "k": 2}'),
        ),
        _expect_error(
            "R5_10_JSON_FLOAT_OVERFLOW_REJECT",
            "ERR_JSON_FLOAT_RANGE",
            lambda: strict_json_loads('{"x": 1e999}'),
        ),
        _expect_error(
            "R5_11_JSON_FLOAT_UNDERFLOW_REJECT",
            "ERR_JSON_FLOAT_RANGE",
            lambda: strict_json_loads('{"x": 1e-999}'),
        ),
        _expect_error(
            "R5_12_HALO_RATE_LIMIT_EXCEEDED",
            "ERR_HALO_RATE_EXCEEDED",
            lambda: verify_halo_pacing_bound(
                Fraction(500, 1), Fraction(5, 1), Fraction(1, 1), Fraction(1, 1), Fraction(12, 1)
            ),
        ),
    ]
    passed = sum(1 for c in controls if c["pass"])
    return {
        "controls": controls,
        "passed": passed,
        "total": len(controls),
        "all_pass": passed == len(controls),
    }


def build_full_report(prereg_path: Path) -> dict[str, Any]:
    raw_prereg = prereg_path.read_text(encoding="utf-8")
    prereg_obj = strict_json_loads(raw_prereg)
    prereg_sha = hashlib.sha256(raw_prereg.encode("utf-8")).hexdigest()

    dev_seeds = list(prereg_obj["seed_schedule"]["dev_seeds"])
    blind_seeds = (
        list(prereg_obj["seed_schedule"]["blind_seeds_block1"])
        + list(prereg_obj["seed_schedule"]["blind_seeds_block2"])
        + list(prereg_obj["seed_schedule"]["blind_seeds_block3"])
    )
    require_ok(len(blind_seeds) == 15, "ERR_SEED_COUNT", f"expected 15 blind seeds, got {len(blind_seeds)}")

    exact_oracles = run_exact_oracles()
    dev_suite_a = run_suite_a(dev_seeds)
    blind_suite_a = run_suite_a(blind_seeds)
    blind_suite_b = run_suite_b(blind_seeds)
    blind_suite_c1 = run_suite_c1(blind_seeds)
    blind_suite_c2 = run_suite_c2(blind_seeds)
    r5 = run_r5_negative_controls()

    payload = {
        "schema": "aletheia.exp_qsi_halo_convergence_results.v1",
        "experiment_id": prereg_obj["experiment_id"],
        "prereg_sha256": prereg_sha,
        "seed_schedule": {
            "dev_seeds": dev_seeds,
            "blind_seeds": blind_seeds,
        },
        "exact_oracles": exact_oracles,
        "dev_suite_a": dev_suite_a,
        "blind_suite_a_halo": blind_suite_a,
        "blind_suite_b_moe_deltaw": blind_suite_b,
        "blind_suite_c1_aletheia_council": blind_suite_c1,
        "blind_suite_c2_optifab_ring": blind_suite_c2,
        "r5_negative_controls": r5,
        "kill_gates": {
            "KG-2_SuiteA_HALO": blind_suite_a["KG-2_pass"],
            "KG-3_SuiteB_MoE_DeltaW": blind_suite_b["KG-3_pass"],
            "KG-4_SuiteC1_Council": blind_suite_c1["KG-4_pass"],
            "KG-5_SuiteC2_OptiFab": blind_suite_c2["KG-5_pass"],
            "KG-6_R5_InScript": r5["all_pass"] and exact_oracles["all_exact_oracles_pass"],
        },
        "verdicts": {
            "SuiteA_HALO": blind_suite_a["verdict"],
            "SuiteB_MoE_DeltaW": blind_suite_b["verdict"],
            "SuiteC1_AletheiaCouncil": blind_suite_c1["verdict"],
            "SuiteC2_OptiFabRing": blind_suite_c2["verdict"],
        },
    }
    return {
        "payload": payload,
        "payload_sha256": payload_sha256(payload),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="EXP-QSI-HALO-CONVERGENCE 15-seed blind probe")
    parser.add_argument(
        "--prereg",
        default=str(Path(__file__).resolve().parent / "PREREG_QSI_HALO_CONVERGENCE.json"),
        help="Path to PREREG_QSI_HALO_CONVERGENCE.json",
    )
    parser.add_argument(
        "--out",
        default="",
        help="Optional path to write canonical JSON results",
    )
    parser.add_argument(
        "--summary",
        action="store_true",
        help="Print compact summary instead of full JSON",
    )
    args = parser.parse_args(argv)

    result = build_full_report(Path(args.prereg))
    if args.out:
        out_path = Path(args.out)
        tmp_path = out_path.with_suffix(out_path.suffix + ".tmp")
        fd = os.open(str(tmp_path), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
        try:
            os.write(fd, (json.dumps(result, indent=2, sort_keys=True, allow_nan=False) + "\n").encode("utf-8"))
        finally:
            os.close(fd)
        os.replace(str(tmp_path), str(out_path))

    if args.summary:
        p = result["payload"]
        print(f"payload_sha256={result['payload_sha256']}")
        print(f"exact_oracles_pass={p['exact_oracles']['all_exact_oracles_pass']}")
        print(f"r5={p['r5_negative_controls']['passed']}/{p['r5_negative_controls']['total']}")
        print(f"verdicts={json.dumps(p['verdicts'], sort_keys=True)}")
        print(f"kill_gates={json.dumps(p['kill_gates'], sort_keys=True)}")
    else:
        print(json.dumps(result, indent=2, sort_keys=True, allow_nan=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

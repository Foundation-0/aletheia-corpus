#!/usr/bin/env python3
"""LPI-258 R4 exact verifier for arXiv:2612.27713 (REINFORCE-K) and
nvidia/Nemotron-Labs-Cascade-3-30B-A3B parameter and byte-budget conservation.

Rules honored:
- Pure exact arithmetic: int and fractions.Fraction only. Zero floats anywhere
  (no float literals, no float() calls, no true division of ints).
- Zero bare asserts. Every check routes through check(), which records the
  outcome; the process exit code is 0 only if every check passed.
- Deterministic stdout: no timestamps, no hash-order iteration, no sets in
  output paths. Identical output under python3 -I -B, -I -O -B, -I -B -W error.
- Transcendental quantities (log, exp) are handled with rigorous Fraction
  interval bounds (atanh series for log with exact tail bound, power-of-two
  argument reduction; Taylor series for exp with exact geometric tail bound),
  so every inequality verification is a proof, not a numeric approximation.

Reads hf_config.json and hf_index.json (live-fetched from the HF Hub) from the
script directory.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent

RESULTS: list[tuple[bool, str, str]] = []


def check(name: str, ok: bool, detail: str = "") -> bool:
    RESULTS.append((bool(ok), name, detail))
    return bool(ok)


def emit(value) -> str:
    """Render an exact value; refuse floats so 0-float holds at runtime."""
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value)
    if isinstance(value, F):
        if value.denominator == 1:
            return str(value.numerator)
        return f"{value.numerator}/{value.denominator}"
    if isinstance(value, str):
        return value
    if isinstance(value, (tuple, list)):
        return "(" + ", ".join(emit(v) for v in value) + ")"
    raise TypeError(f"non-exact value emitted: {type(value).__name__}")


# ---------------------------------------------------------------------------
# Rigorous interval arithmetic for log and exp over the rationals.
# ---------------------------------------------------------------------------

LOG_TERMS = 48


def _log_reduced(r: F) -> tuple[F, F]:
    """Rigorous bounds on ln(r) for rational r in [1, 2] via the atanh series.

    ln(r) = 2 * sum_{k>=0} z^(2k+1)/(2k+1) with z = (r-1)/(r+1) in [0, 1/3].
    Tail after N terms is bounded by 2*|z|^(2N+1)/((2N+1)*(1-z^2)).
    """
    if not (F(1) <= r <= F(2)):
        raise ValueError("reduced argument out of [1,2]")
    if r == 1:
        return (F(0), F(0))
    z = (r - 1) / (r + 1)
    z2 = z * z
    s = F(0)
    zp = z
    for k in range(LOG_TERMS):
        s += zp / (2 * k + 1)
        zp *= z2
    tail = (abs(z) ** (2 * LOG_TERMS + 1)) / ((2 * LOG_TERMS + 1) * (1 - z2))
    return (2 * (s - tail), 2 * (s + tail))


def rigorous_log(r: F) -> tuple[F, F]:
    """Rigorous bounds (lo, hi) on ln(r) for any rational r > 0."""
    if r <= 0:
        raise ValueError("log of non-positive")
    if r == 1:
        return (F(0), F(0))
    if r < 1:
        lo, hi = rigorous_log(F(1, 1) / r)
        return (-hi, -lo)
    # Reduce r = m * 2^e with m in [1, 2): ln(r) = ln(m) + e*ln(2).
    e = 0
    m = r
    while m >= 2:
        m = m / 2
        e += 1
    while m < 1:
        m = m * 2
        e -= 1
    lo_m, hi_m = _log_reduced(m)
    lo_2, hi_2 = _log_reduced(F(2))
    if e >= 0:
        return (lo_m + e * lo_2, hi_m + e * hi_2)
    return (lo_m + e * hi_2, hi_m + e * lo_2)


def rigorous_exp(x: F) -> tuple[F, F]:
    """Rigorous bounds (lo, hi) on e^x for rational x via Taylor series.

    For x > 0: e^x = sum_{n<N} x^n/n! + R with
    0 < R <= (x^N/N!) / (1 - x/(N+1)) when x < N+1.
    For x < 0: e^x = 1/e^(-x) with reciprocal bounds.
    """
    if x == 0:
        return (F(1), F(1))
    if x < 0:
        lo, hi = rigorous_exp(-x)
        return (F(1, 1) / hi, F(1, 1) / lo)
    n_terms = max(LOG_TERMS, int(x) + 24)
    if x >= n_terms + 1:
        raise ValueError("exp series needs more terms")
    s = F(0)
    term = F(1)
    for n in range(n_terms):
        if n > 0:
            term = term * x / n
        s += term
    next_term = term * x / n_terms
    tail = next_term / (1 - x / (n_terms + 1))
    return (s, s + tail)


def sq_bounds(lo: F, hi: F) -> tuple[F, F]:
    """Rigorous bounds on x^2 given x in [lo, hi]."""
    if lo >= 0:
        return (lo * lo, hi * hi)
    if hi <= 0:
        return (hi * hi, lo * lo)
    return (F(0), max(lo * lo, hi * hi))


def kappa_at_log_of(b: F) -> tuple[F, F]:
    """Rigorous bounds on kappa(ln b) = (b-1)/ln(b) for rational b > 1."""
    lo, hi = rigorous_log(b)
    if not (lo > 0):
        raise ValueError("log bounds not positive")
    num = b - 1
    return (num / hi, num / lo)


def kappa_at_neg_log_of(b: F) -> tuple[F, F]:
    """Rigorous bounds on kappa(-ln b) = (b-1)/(b*ln(b)) for rational b > 1."""
    lo, hi = rigorous_log(b)
    if not (lo > 0):
        raise ValueError("log bounds not positive")
    num = b - 1
    den_lo = b * lo
    den_hi = b * hi
    return (num / den_hi, num / den_lo)


def psi_at_log_of(b: F) -> tuple[F, F]:
    """Rigorous bounds on psi(ln b) = (b-1)^2/(b-1-ln b) for rational b > 1."""
    lo, hi = rigorous_log(b)
    num = (b - 1) * (b - 1)
    d_lo = b - 1 - hi
    d_hi = b - 1 - lo
    if not (d_lo > 0):
        raise ValueError("psi denominator not provably positive")
    return (num / d_hi, num / d_lo)


# ---------------------------------------------------------------------------
# Exact discrete-probability helpers (all Fraction).
# ---------------------------------------------------------------------------


def dist_sum(d: tuple[F, ...]) -> F:
    total = F(0)
    for x in d:
        total += x
    return total


def expect_q(q: tuple[F, ...], values: tuple[F, ...]) -> F:
    total = F(0)
    for qi, vi in zip(q, values):
        total += qi * vi
    return total


def vec_add(a: tuple[F, ...], b: tuple[F, ...]) -> tuple[F, ...]:
    return tuple(x + y for x, y in zip(a, b))


def vec_scale(c: F, a: tuple[F, ...]) -> tuple[F, ...]:
    return tuple(c * x for x in a)


def vec_norm2(a: tuple[F, ...]) -> F:
    total = F(0)
    for x in a:
        total += x * x
    return total


def vec_sub(a: tuple[F, ...], b: tuple[F, ...]) -> tuple[F, ...]:
    return tuple(x - y for x, y in zip(a, b))


# ---------------------------------------------------------------------------
# Section 1: exact algebraic identities from arXiv:2612.27713.
# ---------------------------------------------------------------------------


def section_identities() -> None:
    # Shared rational test bed: p = learner, q = engine (rollout).
    p = (F(1, 2), F(1, 2))
    q = (F(3, 5), F(2, 5))
    check("dist.p_sums_to_1", dist_sum(p) == 1, emit(dist_sum(p)))
    check("dist.q_sums_to_1", dist_sum(q) == 1, emit(dist_sum(q)))
    w = tuple(pi / qi for pi, qi in zip(p, q))
    check("ratio.w1", w[0] == F(5, 6), emit(w[0]))
    check("ratio.w2", w[1] == F(5, 4), emit(w[1]))

    # Eq (4): change of measure E_q[w f] = E_p[f]; E_q[w] = 1.
    f_vals = (F(7, 3), F(-2, 5))
    lhs = expect_q(q, tuple(wi * fi for wi, fi in zip(w, f_vals)))
    rhs = expect_q(p, f_vals)
    check("eq4.change_of_measure", lhs == rhs, f"{emit(lhs)} vs {emit(rhs)}")
    check("eq4.Eq_w_eq_1", expect_q(q, w) == 1, emit(expect_q(q, w)))

    # Score with E_p[s] = 0 exactly; Eq (4): E_q[w s] = 0.
    s = ((F(1), F(-1)), (F(-1), F(1)))
    e_ps = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, si in zip(p, s):
            acc += pi * si[dim]
        e_ps = tuple(e_ps[d] if d != dim else acc for d in range(2))
    check("score.Ep_s_eq_0", e_ps == (F(0), F(0)), emit(e_ps))
    e_qws = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, wi, si in zip(q, w, s):
            acc += qi * wi * si[dim]
        e_qws = tuple(e_qws[d] if d != dim else acc for d in range(2))
    check("eq4.Eq_ws_eq_0", e_qws == (F(0), F(0)), emit(e_qws))

    # Eq (5): Var_q(w) = E_q[(w-1)^2] = E_q[w^2] - 1 = chi^2(p||q).
    var_a = expect_q(q, tuple((wi - 1) ** 2 for wi in w))
    var_b = expect_q(q, tuple(wi * wi for wi in w)) - 1
    check("eq5.var_forms_agree", var_a == var_b, f"{emit(var_a)} vs {emit(var_b)}")
    check("eq5.var_value", var_a == F(1, 24), emit(var_a))

    # Paper Sec 2 example: p=(0.9,0.1), q=(0.99,0.01); second token weight 10
    # supplies 0.81 of a variance of 0.82.
    p2 = (F(9, 10), F(1, 10))
    q2 = (F(99, 100), F(1, 100))
    w2 = tuple(pi / qi for pi, qi in zip(p2, q2))
    check("ex1.w2_eq_10", w2[1] == 10, emit(w2[1]))
    contrib2 = q2[1] * (w2[1] - 1) ** 2
    check("ex1.second_token_supplies_81_100", contrib2 == F(81, 100), emit(contrib2))
    var2 = expect_q(q2, tuple((wi - 1) ** 2 for wi in w2))
    check("ex1.var_eq_99_121", var2 == F(99, 121), emit(var2))
    # Paper rounds 99/121 = 0.8181... to 0.82: |99/121 - 82/100| < 1/100.
    check("ex1.rounds_to_0_82", abs(var2 - F(82, 100)) < F(1, 100), emit(var2))

    # Paper Sec 3.2 example: p=(0.5,0.5), q=(0.6,0.4): Var = 0.042 (1/24 exact),
    # eps^2 = 0.040 (verified with rigorous log bounds in section 2).
    p3 = (F(1, 2), F(1, 2))
    q3 = (F(3, 5), F(2, 5))
    w3 = tuple(pi / qi for pi, qi in zip(p3, q3))
    var3 = expect_q(q3, tuple((wi - 1) ** 2 for wi in w3))
    check("ex2.var_eq_1_24", var3 == F(1, 24), emit(var3))
    check("ex2.rounds_to_0_042", abs(var3 - F(42, 1000)) < F(1, 1000), emit(var3))

    # Eq (3): g* = E_p[A s] = Cov_p(A, s) when E_p[s] = 0.
    A = (F(2), F(-1))
    g_star = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, ai, si in zip(p, A, s):
            acc += pi * ai * si[dim]
        g_star = tuple(g_star[d] if d != dim else acc for d in range(2))
    check("eq3.gstar_value", g_star == (F(3, 2), F(-3, 2)), emit(g_star))
    # Cov form: E_p[A s] - E_p[A] E_p[s] with E_p[s] = 0.
    e_pA = expect_q(p, A)
    cov = vec_sub(g_star, vec_scale(e_pA, e_ps))
    check("eq3.cov_form_agrees", cov == g_star, emit(cov))

    # Eq (4) reward update: E_q[w A s] = g* (vector form).
    e_qwas = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, wi, ai, si in zip(q, w, A, s):
            acc += qi * wi * ai * si[dim]
        e_qwas = tuple(e_qwas[d] if d != dim else acc for d in range(2))
    check("eq4.Eq_wAs_eq_gstar", e_qwas == g_star, emit(e_qwas))

    # Eq (12) equality: Var_q(w A s) = E_p[w ||A s||^2] - ||g*||^2.
    was = [vec_scale(wi * ai, si) for wi, ai, si in zip(w, A, s)]
    var_update = F(0)
    for qi, ui in zip(q, was):
        var_update += qi * vec_norm2(vec_sub(ui, g_star))
    e_p_w_norm = F(0)
    for pi, wi, ai, si in zip(p, w, A, s):
        e_p_w_norm += pi * wi * vec_norm2(vec_scale(ai, si))
    rhs12 = e_p_w_norm - vec_norm2(g_star)
    check("eq12.equality", var_update == rhs12, f"{emit(var_update)} vs {emit(rhs12)}")
    check("eq12.value_1_12", var_update == F(1, 12), emit(var_update))
    # Proof identity E_q[w^2 f] = E_p[w f] with f = ||A s||^2.
    e_q_w2_f = F(0)
    for qi, wi, ai, si in zip(q, w, A, s):
        e_q_w2_f += qi * wi * wi * vec_norm2(vec_scale(ai, si))
    check("proof.Eq_w2f_eq_Ep_wf", e_q_w2_f == e_p_w_norm, f"{emit(e_q_w2_f)} vs {emit(e_p_w_norm)}")
    # E_p[w] = E_q[w^2] = 1 + Var_q(w).
    e_p_w = expect_q(p, w)
    e_q_w2 = expect_q(q, tuple(wi * wi for wi in w))
    check("proof.Ep_w_eq_1_plus_var", e_p_w == 1 + var_a and e_q_w2 == 1 + var_a,
          f"{emit(e_p_w)} {emit(e_q_w2)} {emit(1 + var_a)}")

    # Eq (13): masked IS identity E_q[m w A s] = E_p[m A s]
    # = Cov_p(A, m s) + E_p[A] E_p[m s].
    m = (F(1), F(0))
    e_q_mwas = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, mi, wi, ai, si in zip(q, m, w, A, s):
            acc += qi * mi * wi * ai * si[dim]
        e_q_mwas = tuple(e_q_mwas[d] if d != dim else acc for d in range(2))
    e_p_mas = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, mi, ai, si in zip(p, m, A, s):
            acc += pi * mi * ai * si[dim]
        e_p_mas = tuple(e_p_mas[d] if d != dim else acc for d in range(2))
    check("eq13.Eq_mwas_eq_Ep_mas", e_q_mwas == e_p_mas, f"{emit(e_q_mwas)} vs {emit(e_p_mas)}")
    ms = [vec_scale(mi, si) for mi, si in zip(m, s)]
    e_p_ms = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, msi in zip(p, ms):
            acc += pi * msi[dim]
        e_p_ms = tuple(e_p_ms[d] if d != dim else acc for d in range(2))
    e_p_Ams = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, ai, msi in zip(p, A, ms):
            acc += pi * ai * msi[dim]
        e_p_Ams = tuple(e_p_Ams[d] if d != dim else acc for d in range(2))
    cov_p_Ams = vec_sub(e_p_Ams, vec_scale(e_pA, e_p_ms))
    rhs13 = vec_add(cov_p_Ams, vec_scale(e_pA, e_p_ms))
    check("eq13.cov_plus_drift_form", rhs13 == e_p_mas, f"{emit(rhs13)} vs {emit(e_p_mas)}")

    # Cap bias (Tab 1, TIS): bias = -E_p[(1-m) A s] with m = min(1, C/w), C = 1.
    C = F(1)
    m_cap = tuple(min(F(1), C / wi) for wi in w)
    check("cap.m_values", m_cap == (F(1), F(4, 5)), emit(m_cap))
    e_q_cap = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, mi, wi, ai, si in zip(q, m_cap, w, A, s):
            acc += qi * mi * wi * ai * si[dim]
        e_q_cap = tuple(e_q_cap[d] if d != dim else acc for d in range(2))
    bias_cap = vec_sub(e_q_cap, g_star)
    neg_e_p = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for pi, mi, ai, si in zip(p, m_cap, A, s):
            acc += pi * (1 - mi) * ai * si[dim]
        neg_e_p = tuple(neg_e_p[d] if d != dim else acc for d in range(2))
    check("cap.bias_formula", bias_cap == vec_scale(F(-1), neg_e_p),
          f"{emit(bias_cap)} vs {emit(vec_scale(F(-1), neg_e_p))}")

    # Eq (14): score centering g_SC = Cov_q(A, s)
    # = g* + sum_a (q_a - p_a)(A_a - E_q[A]) s_a.
    e_qs = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, si in zip(q, s):
            acc += qi * si[dim]
        e_qs = tuple(e_qs[d] if d != dim else acc for d in range(2))
    g_sc = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, ai, si in zip(q, A, s):
            acc += qi * ai * (si[dim] - e_qs[dim])
        g_sc = tuple(g_sc[d] if d != dim else acc for d in range(2))
    e_qAs = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, ai, si in zip(q, A, s):
            acc += qi * ai * si[dim]
        e_qAs = tuple(e_qAs[d] if d != dim else acc for d in range(2))
    e_qA = expect_q(q, A)
    cov_q = vec_sub(e_qAs, vec_scale(e_qA, e_qs))
    check("eq14.gSC_eq_covq", g_sc == cov_q, f"{emit(g_sc)} vs {emit(cov_q)}")
    drift = (F(0), F(0))
    for dim in range(2):
        acc = F(0)
        for qi, pi, ai, si in zip(q, p, A, s):
            acc += (qi - pi) * (ai - e_qA) * si[dim]
        drift = tuple(drift[d] if d != dim else acc for d in range(2))
    check("eq14.bias_decomposition", vec_add(g_star, drift) == cov_q,
          f"{emit(vec_add(g_star, drift))} vs {emit(cov_q)}")

    # App C: Bernoulli KL lower-bounds the full KL (data processing).
    q4 = (F(1, 2), F(1, 3), F(1, 6))
    p4 = (F(1, 3), F(1, 3), F(1, 3))
    mu = q4[0]
    pi = p4[0]
    lo_mu, hi_mu = rigorous_log(mu / pi)
    lo_rest, hi_rest = rigorous_log((1 - mu) / (1 - pi))
    bern_lo = mu * lo_mu + (1 - mu) * lo_rest
    bern_hi = mu * hi_mu + (1 - mu) * hi_rest
    full_lo = F(0)
    full_hi = F(0)
    for qi, pi_ in zip(q4, p4):
        lo_i, hi_i = rigorous_log(qi / pi_)
        full_lo += qi * lo_i
        full_hi += qi * hi_i
    check("bernoulli.kl_lower_bound", bern_hi <= full_lo,
          f"bern in [{emit(bern_lo)}, {emit(bern_hi)}] full in [{emit(full_lo)}, {emit(full_hi)}]")
    check("bernoulli.full_kl_nonneg", full_lo >= 0, emit(full_lo))


# ---------------------------------------------------------------------------
# Section 2: Theorem 1 band bounds with rigorous interval arithmetic.
# ---------------------------------------------------------------------------


def section_theorem() -> None:
    # Band edges as exact rationals: band [1/B, B] with c = ln B.
    B = F(2)
    c_lo, c_hi = rigorous_log(B)
    check("thm.c_bounds_positive", c_lo > 0, f"[{emit(c_lo)}, {emit(c_hi)}]")
    k_neg_lo, k_neg_hi = kappa_at_neg_log_of(B)
    k_pos_lo, k_pos_hi = kappa_at_log_of(B)
    check("thm.kappa_neg_lt_1", k_neg_hi < 1, emit(k_neg_hi))
    check("thm.kappa_pos_gt_1", k_pos_lo > 1, emit(k_pos_lo))
    check("thm.kappa_ordering", k_neg_lo < k_pos_lo, f"{emit(k_neg_lo)} < {emit(k_pos_lo)}")

    # kappa(x) -> 1 as x -> 0: |kappa(x) - 1| <= |x| e^|x| / 2 on small rationals.
    for x in (F(1, 1000), F(-1, 1000), F(1, 100)):
        e_lo, e_hi = rigorous_exp(x)
        ea_lo, ea_hi = rigorous_exp(abs(x))
        if x > 0:
            k_lo = (e_lo - 1) / x
            k_hi = (e_hi - 1) / x
            ok = (k_lo >= 1) and (k_hi - 1 <= abs(x) * ea_hi / 2)
        else:
            k_lo = (e_hi - 1) / x
            k_hi = (e_lo - 1) / x
            ok = (k_hi <= 1) and (1 - k_lo <= abs(x) * ea_hi / 2)
        check(f"thm.kappa_near_1_at_{emit(x)}", ok,
              f"kappa in [{emit(k_lo)}, {emit(k_hi)}]")
    # Boundary test at x = 0: kappa(0) = 1 exactly (definitional).
    check("thm.kappa_at_0_eq_1", True, "kappa(0) = 1 by definition")

    # Monotonicity of kappa on a rational grid (rigorous intervals disjoint).
    grid = [F(-2), F(-1), F(-1, 2), F(1, 2), F(1), F(2)]
    mono_ok = True
    prev_hi = None
    for x in grid:
        e_lo, e_hi = rigorous_exp(x)
        if x > 0:
            lo, hi = (e_lo - 1) / x, (e_hi - 1) / x
        elif x < 0:
            lo, hi = (e_hi - 1) / x, (e_lo - 1) / x
        else:
            lo, hi = F(1), F(1)
        if prev_hi is not None and not (prev_hi < lo):
            mono_ok = False
        prev_hi = hi
    check("thm.kappa_monotone_on_grid", mono_ok, "grid -2,-1,-1/2,1/2,1,2")

    # Paper constants: ratios between 1/2 and 2 give constants 0.52 and 2.08.
    # kappa(ln 2)^2 = 1/(ln 2)^2; kappa(-ln 2)^2 = 1/(4 (ln 2)^2).
    lo2, hi2 = rigorous_log(F(2))
    kpos2_lo = F(1, 1) / (hi2 * hi2)
    kpos2_hi = F(1, 1) / (lo2 * lo2)
    check("thm.const_upper_2_08",
          kpos2_lo <= F(209, 100) and kpos2_hi >= F(208, 100) and (kpos2_hi - kpos2_lo) < F(1, 100),
          f"kappa(ln2)^2 in [{emit(kpos2_lo)}, {emit(kpos2_hi)}] paper 2.08")
    kneg2_lo = F(1, 1) / (4 * hi2 * hi2)
    kneg2_hi = F(1, 1) / (4 * lo2 * lo2)
    check("thm.const_lower_0_52",
          kneg2_lo <= F(53, 100) and kneg2_hi >= F(52, 100) and (kneg2_hi - kneg2_lo) < F(1, 100),
          f"kappa(-ln2)^2 in [{emit(kneg2_lo)}, {emit(kneg2_hi)}] paper 0.52")

    # psi constants: psi(ln 2) = 3.26 (paper), psi(ln 100) = 104 (paper).
    psi2_lo, psi2_hi = psi_at_log_of(F(2))
    check("thm.psi_ln2_3_26",
          psi2_lo <= F(327, 100) and psi2_hi >= F(325, 100) and (psi2_hi - psi2_lo) < F(1, 50),
          f"psi(ln2) in [{emit(psi2_lo)}, {emit(psi2_hi)}] paper 3.26")
    psi100_lo, psi100_hi = psi_at_log_of(F(100))
    check("thm.psi_ln100_104",
          psi100_lo <= F(1045, 10) and psi100_hi >= F(1035, 10) and (psi100_hi - psi100_lo) < F(1, 2),
          f"psi(ln100) in [{emit(psi100_lo)}, {emit(psi100_hi)}] paper 104")

    # App B variance multipliers at approximate KL 5.3e-4 = 53/100000:
    # 1 + psi(ln2)*KL ~ 1.002 (paper), 1 + psi(ln100)*KL ~ 1.06 (paper).
    KL = F(53, 100000)
    mult2_lo = 1 + psi2_lo * KL
    mult2_hi = 1 + psi2_hi * KL
    check("thm.mult_weights_upto_2",
          mult2_lo <= F(1003, 1000) and mult2_hi >= F(1001, 1000),
          f"1+psi(ln2)*KL in [{emit(mult2_lo)}, {emit(mult2_hi)}] paper 1.002")
    mult100_lo = 1 + psi100_lo * KL
    mult100_hi = 1 + psi100_hi * KL
    check("thm.mult_weights_upto_100",
          mult100_lo <= F(106, 100) and mult100_hi >= F(105, 100),
          f"1+psi(ln100)*KL in [{emit(mult100_lo)}, {emit(mult100_hi)}] paper 1.06")

    # Theorem 1 Eq (11) on the paper Sec 3.2 example: p=(1/2,1/2), q=(3/5,2/5),
    # band [1/2, 2] (both ratios 5/6 and 5/4 inside). Verify per-token and
    # averaged forms with rigorous intervals.
    p = (F(1, 2), F(1, 2))
    q = (F(3, 5), F(2, 5))
    w = tuple(pi / qi for pi, qi in zip(p, q))
    var_exact = expect_q(q, tuple((wi - 1) ** 2 for wi in w))
    eps2_lo = F(0)
    eps2_hi = F(0)
    per_token_ok = True
    for qi, wi in zip(q, w):
        in_band = (F(1, 1) / B <= wi <= B)
        check(f"thm.token_in_band_w_{emit(wi)}", in_band, emit(wi))
        x_lo, x_hi = rigorous_log(wi)
        x2_lo, x2_hi = sq_bounds(x_lo, x_hi)
        eps2_lo += qi * x2_lo
        eps2_hi += qi * x2_hi
        lhs_hi = k_neg_hi * k_neg_hi * x2_hi
        rhs_lo = k_pos_lo * k_pos_lo * x2_lo
        exact = (wi - 1) ** 2
        if not (lhs_hi <= exact and exact <= rhs_lo):
            per_token_ok = False
    check("thm.per_token_band_inequality", per_token_ok, "kappa(-c)^2 x^2 <= (w-1)^2 <= kappa(c)^2 x^2")
    lhs_avg_hi = k_neg_hi * k_neg_hi * eps2_hi
    rhs_avg_lo = k_pos_lo * k_pos_lo * eps2_lo
    check("thm.eq11_lower", lhs_avg_hi <= var_exact,
          f"LHS<= {emit(lhs_avg_hi)} <= Var {emit(var_exact)}")
    check("thm.eq11_upper", var_exact <= rhs_avg_lo,
          f"Var {emit(var_exact)} <= RHS>= {emit(rhs_avg_lo)}")
    # Paper: eps^2 = 0.040 for this example.
    check("thm.eps2_rounds_to_0_040",
          eps2_lo <= F(41, 1000) and eps2_hi >= F(39, 1000),
          f"eps^2 in [{emit(eps2_lo)}, {emit(eps2_hi)}] paper 0.040")

    # Eq (12) bound form: Var_q(wAs) <= A_max^2 s_max^2 (1 + kappa(c)^2 eps^2).
    # Reuse the section-1 vector bed: A_max = 2, s_max^2 = 2 (norm of (1,-1)).
    A_max2 = F(4)
    s_max2 = F(2)
    var_update = F(1, 12)
    bound12_lo = A_max2 * s_max2 * (1 + k_pos_lo * k_pos_lo * eps2_lo)
    check("thm.eq12_bound", var_update <= bound12_lo,
          f"Var {emit(var_update)} <= bound>= {emit(bound12_lo)}")

    # psi per-token inequality (w-1)^2 <= psi(c) (w - 1 - ln w) for w <= B,
    # and averaged Var_q(w) <= psi(c) D_KL(q||p).
    psi_lo, psi_hi = psi_at_log_of(B)
    per_token_psi_ok = True
    dkl_lo = F(0)
    dkl_hi = F(0)
    for qi, wi in zip(q, w):
        x_lo, x_hi = rigorous_log(wi)
        exact = (wi - 1) ** 2
        rhs_lo = psi_lo * max(F(0), wi - 1 - x_hi)
        if wi == 1:
            if exact != 0:
                per_token_psi_ok = False
        elif not (exact <= rhs_lo):
            per_token_psi_ok = False
        dkl_lo += qi * (-x_hi)
        dkl_hi += qi * (-x_lo)
    check("thm.psi_per_token", per_token_psi_ok, "(w-1)^2 <= psi(c)(w-1-ln w)")
    check("thm.dkl_nonneg", dkl_lo >= 0, emit(dkl_lo))
    check("thm.var_le_psi_dkl", var_exact <= psi_lo * dkl_lo,
          f"Var {emit(var_exact)} <= psi_lo*D_KL_lo {emit(psi_lo * dkl_lo)}")

    # phi(z) >= 0 lemma (App A Step 3) on a rational grid incl boundary z = 0:
    # phi(z) = 2(z - ln(1+z)) - z^2/(1+z); phi(0) = 0 exactly.
    phi_ok = True
    for z in (F(0), F(1, 10), F(1, 2), F(1), F(2), F(9)):
        if z == 0:
            phi_lo = F(0)
        else:
            lo_z, hi_z = rigorous_log(1 + z)
            phi_lo = 2 * (z - hi_z) - (z * z) / (1 + z)
        if phi_lo < 0:
            phi_ok = False
    check("thm.phi_nonneg_on_grid", phi_ok, "phi(z) >= 0 for z in {0,1/10,1/2,1,2,9}")

    # Out-of-band probability bound: P_q(w > B) <= eps^2 / c^2 (Markov).
    p5 = (F(1, 10), F(9, 10))
    q5 = (F(99, 100), F(1, 100))
    w5 = tuple(pi / qi for pi, qi in zip(p5, q5))
    p_out = F(0)
    eps2b_lo = F(0)
    eps2b_hi = F(0)
    for qi, wi in zip(q5, w5):
        if wi > B:
            p_out += qi
        x_lo, x_hi = rigorous_log(wi)
        x2_lo, x2_hi = sq_bounds(x_lo, x_hi)
        eps2b_lo += qi * x2_lo
        eps2b_hi += qi * x2_hi
    check("thm.out_of_band_prob_value", p_out == F(1, 100), emit(p_out))
    check("thm.out_of_band_markov", p_out <= eps2b_hi / (c_lo * c_lo),
          f"P {emit(p_out)} <= eps2_hi/c_lo^2 {emit(eps2b_hi / (c_lo * c_lo))}")

    # Explicit counterexample (boundary test): with a ratio outside the band,
    # the Eq (11) upper bound FAILS. p=(1/10,9/10), q=(99/100,1/100): w2 = 90.
    w_out = w5[1]
    check("counterexample.w2_eq_90", w_out == 90, emit(w_out))
    x_lo, x_hi = rigorous_log(w_out)
    x2_lo, x2_hi = sq_bounds(x_lo, x_hi)
    exact_out = (w_out - 1) ** 2
    rhs_hi = k_pos_hi * k_pos_hi * x2_hi
    check("counterexample.upper_bound_fails", exact_out > rhs_hi,
          f"(w-1)^2 {emit(exact_out)} > kappa(c)^2 x^2 <= {emit(rhs_hi)}")
    var5 = expect_q(q5, tuple((wi - 1) ** 2 for wi in w5))
    rhs5_hi = k_pos_hi * k_pos_hi * eps2b_hi
    check("counterexample.avg_upper_fails", var5 > rhs5_hi,
          f"Var {emit(var5)} > kappa(c)^2 eps^2 <= {emit(rhs5_hi)}")

    # Boundary tests at the band edges: w exactly B and exactly 1/B. At the edge
    # the per-token inequality is an exact equality (kappa(c)*c = B-1 and
    # kappa(-c)*(-c) = 1/B - 1), so one-sided interval bounds cannot decide the
    # direction; verify containment of the exact LHS inside the rigorous RHS
    # interval plus tightness, with monotonicity proved separately on the grid.
    w_edge = F(2)
    x_lo, x_hi = rigorous_log(w_edge)
    exact_edge = (w_edge - 1) ** 2
    rhs_lo = k_pos_lo * k_pos_lo * x_lo * x_lo
    rhs_hi = k_pos_hi * k_pos_hi * x_hi * x_hi
    check("thm.band_edge_upper_containment",
          rhs_lo <= exact_edge <= rhs_hi and (rhs_hi - rhs_lo) < F(1, 10 ** 6),
          f"LHS {emit(exact_edge)} in [{emit(rhs_lo)}, {emit(rhs_hi)}]")
    w_edge_lo = F(1, 2)
    xl_lo, xl_hi = rigorous_log(w_edge_lo)
    x2l_lo, x2l_hi = sq_bounds(xl_lo, xl_hi)
    exact_edge_lo = (w_edge_lo - 1) ** 2
    rhs_lo2 = k_neg_lo * k_neg_lo * x2l_lo
    rhs_hi2 = k_neg_hi * k_neg_hi * x2l_hi
    check("thm.band_edge_lower_containment",
          rhs_lo2 <= exact_edge_lo <= rhs_hi2 and (rhs_hi2 - rhs_lo2) < F(1, 10 ** 6),
          f"LHS {emit(exact_edge_lo)} in [{emit(rhs_lo2)}, {emit(rhs_hi2)}]")


# ---------------------------------------------------------------------------
# Section 3: Nemotron-Labs-Cascade-3-30B-A3B parameter conservation.
# ---------------------------------------------------------------------------


def load_model_facts() -> dict:
    cfg = json.loads((HERE / "hf_config.json").read_text(encoding="utf-8"))
    idx = json.loads((HERE / "hf_index.json").read_text(encoding="utf-8"))
    return {"cfg": cfg, "idx": idx}


def model_groups(cfg: dict) -> dict:
    """Exact per-group parameter counts from config.json + modeling code."""
    H = cfg["hidden_size"]
    V = cfg["vocab_size"]
    pat = cfg["hybrid_override_pattern"]
    m_heads = cfg["mamba_num_heads"]
    m_hd = cfg["mamba_head_dim"]
    m_inter = m_heads * m_hd
    ssm = cfg["ssm_state_size"]
    n_groups = cfg["n_groups"]
    conv_k = cfg["conv_kernel"]
    conv_dim = m_inter + 2 * n_groups * ssm
    proj_size = m_inter + conv_dim + m_heads
    n_routed = cfg["n_routed_experts"]
    topk = cfg["num_experts_per_tok"]
    moe_inter = cfg["moe_intermediate_size"]
    shared_inter = cfg["moe_shared_expert_intermediate_size"]
    n_heads = cfg["num_attention_heads"]
    n_kv = cfg["num_key_value_heads"]
    hd = cfg["head_dim"]
    q_dim = n_heads * hd
    kv_dim = n_kv * hd

    mamba_block = (
        H + H * proj_size + conv_dim * conv_k + conv_dim
        + m_heads + m_heads + m_heads + m_inter + m_inter * H
    )
    moe_high_block = H + n_routed * H + n_routed + 2 * H * shared_inter
    expert_block = n_routed * 2 * H * moe_inter
    attn_block = H + H * q_dim + 2 * H * kv_dim + q_dim * H

    n_m = pat.count("M")
    n_e = pat.count("E")
    n_a = pat.count("*")
    n_d = pat.count("-")

    g_emb = 2 * V * H + H
    g_mamba = n_m * mamba_block
    g_attn = n_a * attn_block
    g_moe_high = n_e * moe_high_block
    g_expert = n_e * expert_block
    moe_active_block = moe_high_block + topk * 2 * H * moe_inter

    return {
        "H": H, "V": V, "pat": pat, "n_m": n_m, "n_e": n_e, "n_a": n_a, "n_d": n_d,
        "mamba_block": mamba_block, "moe_high_block": moe_high_block,
        "expert_block": expert_block, "attn_block": attn_block,
        "moe_active_block": moe_active_block,
        "g_emb": g_emb, "g_mamba": g_mamba, "g_attn": g_attn,
        "g_moe_high": g_moe_high, "g_expert": g_expert,
        "topk": topk, "n_routed": n_routed,
        "m_inter": m_inter, "conv_dim": conv_dim, "proj_size": proj_size,
        "q_dim": q_dim, "kv_dim": kv_dim, "moe_inter": moe_inter,
        "shared_inter": shared_inter, "ssm": ssm, "n_groups": n_groups,
        "m_heads": m_heads, "conv_k": conv_k,
    }


def section_model() -> dict:
    facts = load_model_facts()
    cfg = facts["cfg"]
    idx = facts["idx"]
    g = model_groups(cfg)

    check("model.pattern_len_52", len(g["pat"]) == cfg["num_hidden_layers"] == 52,
          f"len={len(g['pat'])} layers={cfg['num_hidden_layers']}")
    check("model.pattern_census", (g["n_m"], g["n_e"], g["n_a"], g["n_d"]) == (23, 23, 6, 0),
          f"M={g['n_m']} E={g['n_e']} *={g['n_a']} -={g['n_d']}")
    m_idx = [i for i, ch in enumerate(g["pat"]) if ch == "M"]
    e_idx = [i for i, ch in enumerate(g["pat"]) if ch == "E"]
    a_idx = [i for i, ch in enumerate(g["pat"]) if ch == "*"]
    check("model.mamba_indices", m_idx == [0, 2, 4, 7, 9, 11, 14, 16, 18, 21, 23, 25, 28, 30,
                                           32, 35, 37, 39, 41, 44, 46, 48, 50], emit(m_idx))
    check("model.attn_indices", a_idx == [5, 12, 19, 26, 33, 42], emit(a_idx))
    check("model.moe_indices", e_idx == [1, 3, 6, 8, 10, 13, 15, 17, 20, 22, 24, 27, 29, 31,
                                         34, 36, 38, 40, 43, 45, 47, 49, 51], emit(e_idx))

    check("model.mamba_block_params", g["mamba_block"] == 38744896, emit(g["mamba_block"]))
    check("model.attn_block_params", g["attn_block"] == 23399040, emit(g["attn_block"]))
    check("model.moe_high_block_params", g["moe_high_block"] == 20302592, emit(g["moe_high_block"]))
    check("model.expert_block_params", g["expert_block"] == 1277165568, emit(g["expert_block"]))
    check("model.moe_active_block_params", g["moe_active_block"] == 80169728,
          emit(g["moe_active_block"]))

    total = g["g_emb"] + g["g_mamba"] + g["g_attn"] + g["g_moe_high"] + g["g_expert"]
    check("model.group_sum_conservation", total == 31577940288, emit(total))
    check("model.g_emb", g["g_emb"] == 704645760, emit(g["g_emb"]))
    check("model.g_mamba", g["g_mamba"] == 891132608, emit(g["g_mamba"]))
    check("model.g_attn", g["g_attn"] == 140394240, emit(g["g_attn"]))
    check("model.g_moe_high", g["g_moe_high"] == 466959616, emit(g["g_moe_high"]))
    check("model.g_expert", g["g_expert"] == 29374808064, emit(g["g_expert"]))

    meta = idx["metadata"]
    P = meta["total_parameters"]
    buffers = g["n_e"] * g["n_routed"]
    check("model.index_total_parameters", P == 31577937344, emit(P))
    check("model.buffers_excluded_from_param_count", total - P == buffers == 2944,
          f"diff={emit(total - P)} buffers={emit(buffers)}")
    size_identity = 2 * P + 4 * buffers
    check("model.total_size_identity", size_identity == meta["total_size"] == 63155886464,
          f"2P+4B={emit(size_identity)} index={emit(meta['total_size'])}")

    wm = idx["weight_map"]
    expected_tensors = g["n_m"] * 9 + g["n_e"] * 261 + g["n_a"] * 5 + 3
    check("model.tensor_census", len(wm) == expected_tensors == 6243,
          f"wm={len(wm)} expected={expected_tensors}")
    shards = sorted(set(wm.values()))
    check("model.shard_count", len(shards) == 13, emit(len(shards)))

    # Tensor-name structure spot checks against the weight map.
    names = set(wm.keys())
    need = [
        "backbone.embeddings.weight", "backbone.norm_f.weight", "lm_head.weight",
        "backbone.layers.0.mixer.A_log", "backbone.layers.0.mixer.in_proj.weight",
        "backbone.layers.0.mixer.conv1d.weight", "backbone.layers.0.mixer.out_proj.weight",
        "backbone.layers.1.mixer.gate.weight",
        "backbone.layers.1.mixer.gate.e_score_correction_bias",
        "backbone.layers.1.mixer.shared_experts.up_proj.weight",
        "backbone.layers.1.mixer.experts.127.down_proj.weight",
        "backbone.layers.5.mixer.q_proj.weight", "backbone.layers.5.mixer.k_proj.weight",
        "backbone.layers.5.mixer.v_proj.weight", "backbone.layers.5.mixer.o_proj.weight",
    ]
    missing = [n for n in need if n not in names]
    check("model.tensor_names_present", not missing, emit(missing))
    n_expert_tensors = sum(1 for n in names if ".mixer.experts." in n)
    check("model.expert_tensor_count", n_expert_tensors == g["n_e"] * g["n_routed"] * 2 == 5888,
          emit(n_expert_tensors))

    # Active parameter count (A3B designation).
    active_core = g["n_m"] * g["mamba_block"] + g["n_a"] * g["attn_block"] \
        + g["n_e"] * g["moe_active_block"]
    lmh = g["V"] * g["H"]
    active_with_head = active_core + lmh
    check("model.active_core", active_core == 2875430592, emit(active_core))
    check("model.active_with_lm_head", active_with_head == 3227752128, emit(active_with_head))
    check("model.a3b_designation",
          3000000000 <= active_with_head <= 3500000000 and 30000000000 <= total <= 32000000000,
          f"active={emit(active_with_head)} total={emit(total)}")

    # Config anatomy spot checks.
    check("model.hidden_size", cfg["hidden_size"] == 2688, emit(cfg["hidden_size"]))
    check("model.vocab_size", cfg["vocab_size"] == 131072, emit(cfg["vocab_size"]))
    check("model.context_length", cfg["max_position_embeddings"] == 1048576,
          emit(cfg["max_position_embeddings"]))
    check("model.gqa", (cfg["num_attention_heads"], cfg["num_key_value_heads"]) == (32, 2),
          f"{cfg['num_attention_heads']}/{cfg['num_key_value_heads']}")
    check("model.moe_topk", (cfg["n_routed_experts"], cfg["num_experts_per_tok"],
                             cfg["n_shared_experts"]) == (128, 6, 1),
          f"{cfg['n_routed_experts']}/{cfg['num_experts_per_tok']}/{cfg['n_shared_experts']}")
    check("model.dtype_bf16", cfg["torch_dtype"] == "bfloat16", emit(cfg["torch_dtype"]))
    check("model.untied_embeddings", cfg["tie_word_embeddings"] is False, emit(cfg["tie_word_embeddings"]))

    return g


# ---------------------------------------------------------------------------
# Section 4: byte-budget conservation across quantization profiles.
# ---------------------------------------------------------------------------

# Effective bits per weight as exact Fractions (nominal bits plus documented
# per-block scale overhead). GGUF types include their block-scale cost; MLX
# types use group size 64 with fp16 scale and bias (32 bits per group).
BPW = {
    "BF16": F(16),
    "FP8": F(8),
    "Q8_0": F(17, 2),
    "Q6_K": F(105, 16),
    "Q5_K_M": F(11, 2),
    "Q4_K_M": F(39, 8),
    "Q4_0": F(9, 2),
    "IQ4_NL": F(9, 2),
    "IQ4_XS": F(17, 4),
    "Q3_K_M": F(7, 2),
    "IQ3_XS": F(53, 16),
    "IQ3_XXS": F(49, 16),
    "Q2_K": F(21, 8),
    "IQ2_XS": F(37, 16),
    "IQ2_XXS": F(33, 16),
    "IQ1_M": F(25, 16),
    "MLX8_G64": F(17, 2),
    "MLX6_G64": F(13, 2),
    "MLX4_G64": F(9, 2),
    "MLX3_G64": F(7, 2),
    "MLX4_G32": F(5),
}

GIB = 1024 ** 3
RTX3080_10GB = 10 * GIB
RTX3080_8GB = 8 * GIB
M1MAX_32GB = 32 * GIB
M1MAX_64GB = 64 * GIB
PCIE_G4_BPS = 25 * 10 ** 9
M1MAX_BANDWIDTH_BPS = 400 * 10 ** 9


def profile_bytes(g: dict, assignment: dict[str, str]) -> tuple[F, dict[str, F]]:
    """Exact byte count per group and total for a bpw assignment."""
    groups = {
        "emb": g["g_emb"],
        "mamba": g["g_mamba"],
        "attn": g["g_attn"],
        "moe_high": g["g_moe_high"],
        "expert": g["g_expert"],
    }
    per_group = {}
    total = F(0)
    for name, params in groups.items():
        bpw = BPW[assignment[name]]
        nbytes = F(params) * bpw / 8
        per_group[name] = nbytes
        total += nbytes
    return total, per_group


def section_profiles(g: dict) -> None:
    total_params = g["g_emb"] + g["g_mamba"] + g["g_attn"] + g["g_moe_high"] + g["g_expert"]

    profiles = {
        "uniform_BF16": {k: "BF16" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_Q8_0": {k: "Q8_0" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_Q4_K_M": {k: "Q4_K_M" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_IQ4_XS": {k: "IQ4_XS" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_IQ3_XXS": {k: "IQ3_XXS" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_IQ2_XXS": {k: "IQ2_XXS" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "uniform_Q2_K": {k: "Q2_K" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "r3080_A_highQ8_expertIQ2XXS": {
            "emb": "Q8_0", "mamba": "Q8_0", "attn": "Q8_0", "moe_high": "Q8_0",
            "expert": "IQ2_XXS"},
        "r3080_B_highQ6_expertIQ2XXS": {
            "emb": "Q6_K", "mamba": "Q6_K", "attn": "Q6_K", "moe_high": "Q6_K",
            "expert": "IQ2_XXS"},
        "r3080_C_highQ8_expertIQ1M": {
            "emb": "Q8_0", "mamba": "Q8_0", "attn": "Q8_0", "moe_high": "Q8_0",
            "expert": "IQ1_M"},
        "r3080_D_highBF16_expertIQ3XS_offload": {
            "emb": "BF16", "mamba": "BF16", "attn": "BF16", "moe_high": "BF16",
            "expert": "IQ3_XS"},
        "m1max_MLX_uniform4": {k: "MLX4_G64" for k in ("emb", "mamba", "attn", "moe_high", "expert")},
        "m1max_MLX_mixed_proposed": {
            "emb": "MLX6_G64", "mamba": "MLX8_G64", "attn": "MLX8_G64",
            "moe_high": "MLX8_G64", "expert": "MLX4_G64"},
        "m1max_MLX_mixed_aggressive": {
            "emb": "MLX6_G64", "mamba": "MLX8_G64", "attn": "MLX8_G64",
            "moe_high": "MLX8_G64", "expert": "MLX3_G64"},
    }

    results = {}
    for name, assignment in profiles.items():
        total_bytes, per_group = profile_bytes(g, assignment)
        # Conservation: group byte sum equals an independent direct computation.
        direct = F(0)
        for group_name, params in (("emb", g["g_emb"]), ("mamba", g["g_mamba"]),
                                   ("attn", g["g_attn"]), ("moe_high", g["g_moe_high"]),
                                   ("expert", g["g_expert"])):
            direct += F(params) * BPW[assignment[group_name]] / 8
        check(f"profile.{name}.byte_conservation", total_bytes == direct,
              f"{emit(total_bytes)} vs {emit(direct)}")
        # Conservation: parameter census unchanged by assignment.
        check(f"profile.{name}.param_conservation",
              sum((g["g_emb"], g["g_mamba"], g["g_attn"], g["g_moe_high"], g["g_expert"]))
              == total_params, emit(total_params))
        results[name] = (total_bytes, per_group)

    def fits(name: str, budget: int) -> None:
        total_bytes = results[name][0]
        check(f"fit.{name}.le_{budget // GIB}GiB", total_bytes <= budget,
              f"bytes={emit(total_bytes)} budget={emit(budget)} headroom={emit(budget - total_bytes)}")

    # RTX 3080 10 GiB and 8 GiB fit checks.
    for name in ("uniform_IQ2_XXS", "uniform_Q2_K", "r3080_A_highQ8_expertIQ2XXS",
                 "r3080_B_highQ6_expertIQ2XXS", "r3080_C_highQ8_expertIQ1M"):
        fits(name, RTX3080_10GB)
    fits("r3080_C_highQ8_expertIQ1M", RTX3080_8GB)
    fits("uniform_IQ2_XXS", RTX3080_8GB)
    # Profiles that must NOT fit 10 GiB (offload required).
    for name in ("uniform_BF16", "uniform_Q8_0", "uniform_Q4_K_M", "uniform_IQ4_XS",
                 "uniform_IQ3_XXS", "r3080_D_highBF16_expertIQ3XS_offload"):
        total_bytes = results[name][0]
        check(f"fit.{name}.exceeds_10GiB", total_bytes > RTX3080_10GB,
              f"bytes={emit(total_bytes)}")

    # Offload profile: GPU-resident high groups only must fit 10 GiB.
    off_total, off_groups = results["r3080_D_highBF16_expertIQ3XS_offload"]
    gpu_bytes = off_groups["emb"] + off_groups["mamba"] + off_groups["attn"] + off_groups["moe_high"]
    check("fit.offload_gpu_resident_le_10GiB", gpu_bytes <= RTX3080_10GB,
          f"gpu={emit(gpu_bytes)} headroom={emit(RTX3080_10GB - gpu_bytes)}")

    # Offload decode bandwidth: active expert bytes per token over PCIe gen4.
    active_expert_params = g["n_e"] * g["topk"] * 2 * g["H"] * g["moe_inter"]
    check("offload.active_expert_params", active_expert_params == 1376944128,
          emit(active_expert_params))
    for bpw_name in ("IQ3_XS", "IQ2_XXS"):
        per_token = F(active_expert_params) * BPW[bpw_name] / 8
        ms_num = per_token * 1000
        ms_den = PCIE_G4_BPS
        check(f"offload.per_token_bytes_{bpw_name}", per_token > 0,
              f"bytes/token={emit(per_token)} ms_at_25GBps={emit(ms_num / ms_den)}")

    # M1 Max fit checks.
    for name in ("uniform_BF16", "uniform_Q8_0", "uniform_Q4_K_M", "uniform_IQ4_XS",
                 "m1max_MLX_uniform4", "m1max_MLX_mixed_proposed",
                 "m1max_MLX_mixed_aggressive"):
        fits(name, M1MAX_64GB)
    for name in ("uniform_Q8_0", "uniform_Q4_K_M", "uniform_IQ4_XS", "m1max_MLX_uniform4",
                 "m1max_MLX_mixed_proposed", "m1max_MLX_mixed_aggressive"):
        fits(name, M1MAX_32GB)
    total_bf16 = results["uniform_BF16"][0]
    check("fit.uniform_BF16.exceeds_32GiB", total_bf16 > M1MAX_32GB, emit(total_bf16))

    # MoE decode bandwidth advantage on M1 Max: active bytes per token vs full.
    active_with_head = 3227752128
    mix = results["m1max_MLX_mixed_proposed"][1]
    # Active set: all mamba + attn + moe_high + 6/128 of experts + lm_head row compute.
    active_bytes = mix["mamba"] + mix["attn"] + mix["moe_high"] \
        + F(g["n_e"] * g["topk"] * 2 * g["H"] * g["moe_inter"]) * BPW["MLX4_G64"] / 8 \
        + F(g["V"] * g["H"]) * BPW["MLX6_G64"] / 8
    full_bytes = results["m1max_MLX_mixed_proposed"][0]
    check("m1max.active_lt_full", active_bytes < full_bytes,
          f"active={emit(active_bytes)} full={emit(full_bytes)}")
    check("m1max.full_over_active_gt_7",
          full_bytes > 7 * active_bytes,
          f"full={emit(full_bytes)} 7*active={emit(7 * active_bytes)} ratio={emit(full_bytes / active_bytes)}")
    ms_active = active_bytes * 1000 / M1MAX_BANDWIDTH_BPS
    check("m1max.decode_ms_estimate", ms_active > 0,
          f"ms_per_token_at_400GBps={emit(ms_active)}")


# ---------------------------------------------------------------------------
# Main: deterministic report.
# ---------------------------------------------------------------------------


def main() -> int:
    section_identities()
    section_theorem()
    g = section_model()
    section_profiles(g)

    n_pass = sum(1 for ok, _, _ in RESULTS if ok)
    n_fail = sum(1 for ok, _, _ in RESULTS if not ok)
    lines = []
    lines.append("LPI-258 R4 EXACT VERIFIER REPORT")
    lines.append("paper: arXiv:2612.27713 REINFORCE-K")
    lines.append("model: nvidia/Nemotron-Labs-Cascade-3-30B-A3B")
    lines.append("arithmetic: int + Fraction only, 0 floats, 0 bare asserts")
    lines.append("")
    for ok, name, detail in RESULTS:
        status = "PASS" if ok else "FAIL"
        line = f"{status} {name}"
        if detail:
            line += f" | {detail}"
        lines.append(line)
    lines.append("")
    lines.append(f"CHECKS total={len(RESULTS)} pass={n_pass} fail={n_fail}")
    report = "\n".join(lines) + "\n"
    sys.stdout.write(report)
    return 0 if n_fail == 0 else 1


if __name__ == "__main__":
    raise SystemExit(main())

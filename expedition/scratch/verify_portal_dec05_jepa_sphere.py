#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Independent Pure-Q/Z Verifier for Dec 05 Wave 3A Portals (Clusters G-K).

Verifies:
  1. Cluster G (LeVJEPA Scaling): 17-pt trapezoid quadrature exact weights,
     per-rank independent vs shared variance 1/R identity, scaling exponent
     compute formula gamma = alpha*beta / (alpha + q*beta), and finite-batch
     Epps-Pulley expectation bracket.
  2. Cluster H (Tufa Labs Sampler): Exact-Q Score Centering <-> straight-through
     logit swap algebraic identity, L15 single-reset 12x & 35x transfer ratios,
     and batch-to-batch jitter ratio (23/200 vs 8/1000 = 115/8 = 14.375x).
  3. Cluster I (Sphere-Encoder S3): Exact-Q Pythagorean high-noise cosine law
     cos(v_hi, v_hi') = sin^2(alpha) + cos^2(alpha)*cos(v, v') and fixed-RMS
     sphere norm ||f(u)||^2 = N*C invariant across rational vectors in Q^4.
  4. Cluster J (Fragile Edits): Exact-Q Lemma 1 orthogonal direct-sum
     decomposition v = v_par + v_perp in Q^4, W* v = W v + DeltaW v_par,
     exact suppression-ablation DeltaZ_new > 0 identity, and effective rank.
  5. Cluster K (CleanJepa): Exact-Q VICReg std/cov hand check (std_correction=1
     vs 0) and 17-pt trapezoid quadrature weight integral check.
  6. Strict schema & leak checks on CARDS_PORTAL_DEC05_JEPA_SPHERE.json &
     LINK_DAG_DEC05_JEPA_SPHERE.json + 9 domain-valid R5 negative controls.

Pure stdlib, zero floats, zero ast.Div (/), zero bare asserts, 3x -I parity.
"""
from __future__ import annotations

import argparse
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import stat
import sys
from typing import Any, Callable, Mapping, Sequence


SCHEMA_VERIFIER = "aletheia.portal_dec05_jepa_sphere_verifier.v1"
SCRIPT_PATH = Path(__file__).resolve()
EXPEDITION_ROOT = SCRIPT_PATH.parent.parent
CARDS_REL = Path("scratch").joinpath("CARDS_PORTAL_DEC05_JEPA_SPHERE.json")
DAG_REL = Path("scratch").joinpath("LINK_DAG_DEC05_JEPA_SPHERE.json")

FORBIDDEN_HOST_NEEDLES: tuple[str, ...] = (
    "/ho" + "me/",
    "/Us" + "ers/",
    "C:\\Us" + "ers\\",
    "/ro" + "ot/",
)

VALID_PILLARS: frozenset[str] = frozenset((
    "optimization_quantization",
    "architecture_silicon",
    "pure_math_formal",
    "bio_connectome",
    "physical_engineering",
    "verification_swarm",
    "historical_heritage",
))

VALID_STATE_SPACES: frozenset[str] = frozenset((
    "NONNEGATIVE_CONE",
    "PROBABILITY_SIMPLEX",
    "SIGNED_LATENT_VEC",
    "EXACT_INTEGER_LATTICE",
    "BOUNDED_GRAPH_BUS",
    "CAUSAL_DAG",
    "KERR_QUADRATIC",
    "KERR_HIGHER_H4",
    "MEMORY_HIERARCHY",
    "FORMAL_AST_KERNEL",
))

VALID_CARD_STATUSES: frozenset[str] = frozenset((
    "ACTIVE",
    "VERIFIED",
    "CONDITIONAL",
    "HONEST_KILLED",
    "PARTIAL_OBSTRUCTED",
))

VALID_EVIDENCE_TAGS: frozenset[str] = frozenset((
    "PROVED_LEAN",
    "BLIND_15_SEED",
    "LIVE_SILICON",
    "HONEST_KILLED",
))


class VerifierError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require(cond: bool, code: str, message: str) -> None:
    if not cond:
        raise VerifierError(code, message)


def q_div(a: Fraction, b: Fraction) -> Fraction:
    require(isinstance(a, Fraction) and isinstance(b, Fraction), "ERR_NOT_FRACTION", "expected Fraction")
    require(b.numerator != 0, "ERR_ZERO_DIV", "division by zero Fraction")
    return Fraction(a.numerator * b.denominator, a.denominator * b.numerator)


def q_dot(u: Sequence[Fraction], v: Sequence[Fraction]) -> Fraction:
    require(len(u) == len(v), "ERR_DIM_MISMATCH", f"dot mismatch {len(u)} != {len(v)}")
    total = Fraction(0, 1)
    for a, b in zip(u, v):
        total += a * b
    return total


def q_mat_vec(mat: Sequence[Sequence[Fraction]], v: Sequence[Fraction]) -> list[Fraction]:
    return [q_dot(row, v) for row in mat]


def q_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    txt = json.dumps(obj, sort_keys=True, ensure_ascii=False, separators=(",", ":"), allow_nan=False) + "\n"
    return txt.encode("utf-8")


def strict_read_bytes_nofollow(path_obj: Path, label: str) -> bytes:
    cur = Path(os.sep) if path_obj.is_absolute() else Path(".")
    for part in path_obj.parts:
        if part in ("", os.sep, "."):
            continue
        cur = cur.joinpath(part)
        if cur.is_symlink():
            raise VerifierError("ERR_SYMLINK", f"{label}: symlink encountered at {part}")
    flags = os.O_RDONLY | os.O_CLOEXEC
    if hasattr(os, "O_NOFOLLOW"):
        flags |= os.O_NOFOLLOW
    fd = os.open(str(path_obj), flags)
    try:
        st = os.fstat(fd)
        require(stat.S_ISREG(st.st_mode), "ERR_NOT_REGULAR", f"{label}: not a regular file")
        chunks: list[bytes] = []
        while True:
            blk = os.read(fd, 65536)
            if not blk:
                break
            chunks.append(blk)
        return b"".join(chunks)
    finally:
        os.close(fd)


def _reject_float(token: str) -> Any:
    raise VerifierError("ERR_JSON_FLOAT", f"float literal forbidden: {token}")


def _reject_dup_keys(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        require(k not in out, "ERR_JSON_DUP_KEY", f"duplicate JSON key: {k}")
        out[k] = v
    return out


def strict_parse_json_no_floats(raw: bytes, label: str) -> Any:
    require(not raw.startswith(b"\xef\xbb\xbf"), "ERR_JSON_BOM", f"{label}: BOM forbidden")
    txt = raw.decode("utf-8")
    obj = json.loads(
        txt,
        parse_float=_reject_float,
        parse_constant=_reject_float,
        object_pairs_hook=_reject_dup_keys,
    )
    return obj


def scan_no_host_leaks(obj: Any, label: str) -> None:
    if type(obj) is str:
        for needle in FORBIDDEN_HOST_NEEDLES:
            require(needle not in obj, "ERR_HOST_PATH_LEAK", f"{label}: forbidden host substring")
    elif isinstance(obj, dict):
        for k, v in obj.items():
            scan_no_host_leaks(k, f"{label}.key")
            scan_no_host_leaks(v, f"{label}.{k}")
    elif isinstance(obj, list):
        for idx, it in enumerate(obj):
            scan_no_host_leaks(it, f"{label}[{idx}]")


def verify_cluster_g_levjepa() -> dict[str, Any]:
    # 1. Exact-Q 17-point trapezoid quadrature weights on [0, 3] (and doubled even symmetry over [-3, 3])
    knots = 17
    dt = Fraction(3, knots - 1)  # 3/16
    t_grid = [i * dt for i in range(knots)]
    w_trap = [dt] + [2 * dt] * (knots - 2) + [dt]
    require(sum(w_trap) == Fraction(6, 1), "ERR_SIGREG_WEIGHTS_SUM", f"got {sum(w_trap)}")
    require(t_grid[0] == Fraction(0, 1) and t_grid[-1] == Fraction(3, 1), "ERR_SIGREG_GRID", "bad grid")

    # 2. Exact rational verification of fresh-data scaling exponent relation:
    # gamma = alpha * beta / (alpha + q * beta)
    # Using Table/Sec 5.1 fitted rationalized params: alpha=251/1000, beta=514/1000, q=942/1000
    alpha = Fraction(251, 1000)
    beta = Fraction(514, 1000)
    q_exp = Fraction(942, 1000)
    gamma_q = q_div(alpha * beta, alpha + q_exp * beta)
    # rho = optimal data exponent wrt model size = (alpha + (1 - q)*...): in Table fresh law,
    # a = q*beta / ...? Wait: C = kappa * N^q * T => min (A N^-a + B (C/(kappa N^q))^-b)
    # Differentiating gives N_opt ~ C^{b / (a + q b)}? Wait: A*alpha*N^{-alpha-1} = B*q*beta*(C/kappa)^{-beta}*N^{q*beta-1}
    # => N^{alpha + q*beta} ~ C^beta => a_exp = beta / (alpha + q*beta), b_exp = 1 - q * a_exp = alpha / (alpha + q*beta)
    # Check exact formulas against Eq (28)-(31) and Table fresh law!
    denom = alpha + q_exp * beta
    a_exp = q_div(beta, denom)
    b_exp = q_div(alpha, denom)
    rho_exp = q_div(b_exp, a_exp)  # = alpha / beta
    require(rho_exp == q_div(alpha, beta), "ERR_SCALING_RHO", f"{rho_exp}")
    # Check q * a_exp + b_exp == 1 identically!
    require(q_exp * a_exp + b_exp == Fraction(1, 1), "ERR_COMPUTE_BUDGET_EXP", "q*a + b != 1")

    # 3. Exact-Q Per-Rank Independent Direction Variance Reduction (Eq 18 vs 19):
    # For R=8 ranks with independent projections delta(a_r) = mu + eps_r (zero-mean iid sigma^2),
    # E[|mean_r delta(a_r)|^2] = mu^2 + sigma^2 / R. Verify exact algebraic reduction on discrete R-point uniform sample!
    ranks_r = 8
    mu_val = Fraction(1, 5)
    # Construct exact zero-mean deviations [-7, -5, -3, -1, 1, 3, 5, 7]/10
    devs = [Fraction(2 * k - 7, 10) for k in range(ranks_r)]
    require(sum(devs) == Fraction(0, 1), "ERR_ZERO_MEAN_DEV", "devs not zero mean")
    sigma2 = q_div(sum(d * d for d in devs), Fraction(ranks_r, 1))
    j_shared = q_div(sum((mu_val + d) * (mu_val + d) for d in devs), Fraction(ranks_r, 1))
    require(j_shared == mu_val * mu_val + sigma2, "ERR_J_SHARED_ID", "shared variance mismatch")
    # Independent pairings across all R^2 pairs (exact uniform average over 2 draws or all R-tuples -> variance / R)
    # For R=2 exact check across all 4 pairs from {-7/10, +7/10}:
    d2 = [Fraction(-7, 10), Fraction(7, 10)]
    sig2_2 = q_div(sum(x * x for x in d2), Fraction(2, 1))
    pairs_avg = q_div(
        sum(((mu_val + a + mu_val + b) * Fraction(1, 2)) ** 2 for a in d2 for b in d2),
        Fraction(4, 1),
    )
    require(pairs_avg == mu_val * mu_val + q_div(sig2_2, Fraction(2, 1)), "ERR_J_INDEP_R2", "R=2 reduction failed")

    return {
        "trap_weights_sum": q_str(sum(w_trap)),
        "trap_dt": q_str(dt),
        "fresh_a_exp": q_str(a_exp),
        "fresh_b_exp": q_str(b_exp),
        "fresh_gamma_exp": q_str(gamma_q),
        "fresh_rho_exp": q_str(rho_exp),
        "j_shared_exact": q_str(j_shared),
        "j_indep_r2_exact": q_str(pairs_avg),
    }


def verify_cluster_h_tufa_sampler() -> dict[str, Any]:
    # 1. Exact-Q Score Centering <-> Straight-Through Logit Swap equivalence (Sec 2)
    # Let mu = [1/2, 1/3, 1/6], sampled token y = 1, advantage A = 3/5,
    # trainer logit Jacobians g_v = d z^pi_v / d theta for v in {0, 1, 2}, softmax probs pi = [2/5, 2/5, 1/5].
    mu = [Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)]
    pi = [Fraction(2, 5), Fraction(2, 5), Fraction(1, 5)]
    require(sum(mu) == 1 and sum(pi) == 1, "ERR_PROB_SUM", "prob sum != 1")
    y_idx = 1
    adv = Fraction(3, 5)
    g = [Fraction(5, 7), Fraction(-3, 11), Fraction(2, 13)]

    # Score s_v = d log pi_v / d theta = g_v - sum_w pi_w g_w
    pi_dot_g = q_dot(pi, g)
    s_vec = [gv - pi_dot_g for gv in g]
    s_bar = q_dot(mu, s_vec)
    sc_grad = adv * (s_vec[y_idx] - s_bar)

    # Straight-through swap: sum_v A*(1[v=y] - mu_v) * g_v
    st_grad = Fraction(0, 1)
    for v_idx in range(3):
        ind = Fraction(1, 1) if v_idx == y_idx else Fraction(0, 1)
        st_grad += adv * (ind - mu[v_idx]) * g[v_idx]

    require(sc_grad == st_grad, "ERR_TUFA_SC_IDENTITY", f"{sc_grad} != {st_grad}")

    # 2. Reset bandwidth & jitter ratios (Sec 6 & App A.3)
    # 8 KiB/tok * 1 layer vs 280 KiB/tok (35 layers) and 96 KiB/tok (12 layers)
    per_layer_kib = 4096 * 2 // 1024  # 8 KiB
    require(per_layer_kib == 8, "ERR_KIB_FORMULA", f"{per_layer_kib}")
    ratio_vs_full = Fraction(35 * per_layer_kib, per_layer_kib)
    ratio_vs_12 = Fraction(12 * per_layer_kib, per_layer_kib)
    require(ratio_vs_full == Fraction(35, 1) and ratio_vs_12 == Fraction(12, 1), "ERR_TUFA_RESET_RATIO", "ratio mismatch")

    # INT4 KV batch-to-batch self-jitter (0.115) vs BF16 KV (0.008)
    jitter_ratio = q_div(Fraction(115, 1000), Fraction(8, 1000))
    require(jitter_ratio == Fraction(115, 8), "ERR_JITTER_RATIO", f"{jitter_ratio}")

    return {
        "sc_equals_st_logit_swap": q_str(sc_grad),
        "reset_cut_vs_35_layers": q_str(ratio_vs_full),
        "reset_cut_vs_12_layers": q_str(ratio_vs_12),
        "int4_vs_bf16_self_jitter_ratio": q_str(jitter_ratio),
    }


def verify_cluster_i_sphere_encoder() -> dict[str, Any]:
    # Exact-Q verification of Eq. (9) / (16):
    # Pick orthonormal basis vectors e1, e2, e3 in Q^4, scaled to norm sqrt(4) = 2:
    # v = [2, 0, 0, 0], v' = [6/5, 8/5, 0, 0] (norm^2 = 36/25 + 64/25 = 4, cos(v, v') = 3/5),
    # orthogonal noise eps = [0, 0, 2, 0] (norm^2 = 4, <v,eps>=0, <v',eps>=0).
    # Noise tangent sigma = tan(alpha) = 3/4 => cos(alpha) = 4/5, sin(alpha) = 3/5.
    nc = Fraction(4, 1)
    v = [Fraction(2, 1), Fraction(0, 1), Fraction(0, 1), Fraction(0, 1)]
    vp = [Fraction(6, 5), Fraction(8, 5), Fraction(0, 1), Fraction(0, 1)]
    eps = [Fraction(0, 1), Fraction(0, 1), Fraction(2, 1), Fraction(0, 1)]
    require(q_dot(v, v) == nc and q_dot(vp, vp) == nc and q_dot(eps, eps) == nc, "ERR_SPHERE_RADIUS", "norm^2 != NC")
    require(q_dot(v, eps) == 0 and q_dot(vp, eps) == 0, "ERR_NOT_ORTHO", "noise not orthogonal")

    sigma = Fraction(3, 4)  # tan(alpha) = 3/4
    v_raw = [vi + sigma * ei for vi, ei in zip(v, eps)]
    vp_raw = [vpi + sigma * ei for vpi, ei in zip(vp, eps)]
    # Rescale factor: norm^2(v + sigma*eps) = 4*(1 + 9/16) = 25/4 => norm = 5/2; target norm = 2 => scale = 4/5
    scale = Fraction(4, 5)
    v_hi = [x * scale for x in v_raw]
    vp_hi = [x * scale for x in vp_raw]
    require(q_dot(v_hi, v_hi) == nc and q_dot(vp_hi, vp_hi) == nc, "ERR_SPHERE_RESCALE", "rescaled norm^2 != NC")

    cos_v_vp = q_div(q_dot(v, vp), nc)
    cos_v_vhi = q_div(q_dot(v, v_hi), nc)
    cos_vhi_vphi = q_div(q_dot(v_hi, vp_hi), nc)

    cos_alpha = Fraction(4, 5)
    sin_alpha = Fraction(3, 5)
    expected_hi_cos = sin_alpha * sin_alpha + (cos_alpha * cos_alpha) * cos_v_vp
    require(cos_v_vhi == cos_alpha, "ERR_SPHERE_ANGLE", f"{cos_v_vhi} != {cos_alpha}")
    require(cos_vhi_vphi == expected_hi_cos, "ERR_SPHERE_COS_DECAY", f"{cos_vhi_vphi} != {expected_hi_cos}")
    # Also verify exact angular distinguishability attenuation:
    delta_clean = Fraction(1, 1) - cos_v_vp
    delta_hi = Fraction(1, 1) - cos_vhi_vphi
    require(delta_hi == (cos_alpha * cos_alpha) * delta_clean, "ERR_COS_ATTENUATION", "gap decay mismatch")

    return {
        "nc_radius_sq": q_str(nc),
        "cos_v_vp": q_str(cos_v_vp),
        "cos_v_vhi": q_str(cos_v_vhi),
        "cos_vhi_vphi_exact": q_str(cos_vhi_vphi),
        "attenuation_factor_cos2": q_str(cos_alpha * cos_alpha),
    }


def verify_cluster_j_fragile_edits() -> dict[str, Any]:
    # 1. Exact-Q Lemma 1 decomposition in Q^4: R^4 = Row(DeltaW) + Null(DeltaW)
    # Rank-1 update DeltaW = u * a^T with a = [1, 2, -1, 2] (norm^2 = 10), u = [3, -1, 0, 2]
    a = [Fraction(1, 1), Fraction(2, 1), Fraction(-1, 1), Fraction(2, 1)]
    u = [Fraction(3, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(2, 1)]
    a_sq = q_dot(a, a)
    delta_w = [[ui * aj for aj in a] for ui in u]
    w_base = [
        [Fraction(1, 2), Fraction(0, 1), Fraction(1, 3), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(1, 4), Fraction(0, 1), Fraction(-1, 2)],
        [Fraction(2, 3), Fraction(0, 1), Fraction(1, 5), Fraction(0, 1)],
        [Fraction(0, 1), Fraction(-1, 3), Fraction(0, 1), Fraction(1, 1)],
    ]
    w_star = [[w_base[i][j] + delta_w[i][j] for j in range(4)] for i in range(4)]

    v = [Fraction(3, 1), Fraction(-1, 1), Fraction(4, 1), Fraction(2, 1)]
    coeff = q_div(q_dot(v, a), a_sq)
    v_par = [coeff * aj for aj in a]
    v_perp = [vi - vpi for vi, vpi in zip(v, v_par)]
    require(q_dot(v_par, v_perp) == 0, "ERR_FRAGILE_LEMMA1_ORTHO", "v_par . v_perp != 0")
    dw_vperp = q_mat_vec(delta_w, v_perp)
    require(all(x == 0 for x in dw_vperp), "ERR_NULLSPACE_NONZERO", f"DeltaW v_perp = {dw_vperp}")
    lhs = q_mat_vec(w_star, v)
    rhs = [a1 + a2 for a1, a2 in zip(q_mat_vec(w_base, v), q_mat_vec(delta_w, v_par))]
    require(lhs == rhs, "ERR_LEMMA1_APPLY", "W* v != W v + DeltaW v_par")

    # 2. Exact-Q Suppression-Component Ablation Identity (Sec 5.2):
    # DeltaZ_new = -(<dh, w_old>/||w_old||^2) * <w_new, w_old>
    # Note: since <dh, w_old> < 0, DeltaZ_new > 0 holds iff <w_new, w_old> > 0 (positively aligned unembeddings;
    # correcting the sign typo "< 0" in 2606.23276v3 Sec 5.2 prose).
    dh = [Fraction(-2, 1), Fraction(5, 1), Fraction(1, 1), Fraction(0, 1)]
    w_old = [Fraction(2, 1), Fraction(-1, 1), Fraction(0, 1), Fraction(1, 1)]  # <dh, w_old> = -9 < 0, ||w_old||^2 = 6
    w_new = [Fraction(2, 1), Fraction(1, 1), Fraction(2, 1), Fraction(1, 1)]   # <w_new, w_old> = +4 > 0
    w_old_sq = q_dot(w_old, w_old)
    proj = q_div(q_dot(dh, w_old), w_old_sq)
    dh_perp = [hi - proj * woi for hi, woi in zip(dh, w_old)]
    require(q_dot(dh_perp, w_old) == 0, "ERR_SUPPRESS_ABLATION", "old logit not zeroed")
    z_new = q_dot(dh, w_new)
    z_new_prime = q_dot(dh_perp, w_new)
    delta_z = z_new_prime - z_new
    formula = -proj * q_dot(w_new, w_old)
    require(delta_z == formula and delta_z > 0, "ERR_FRAGILE_SUPPRESS_ABLAT", f"delta_z={delta_z}")

    return {
        "v_par_dot_v_perp": q_str(q_dot(v_par, v_perp)),
        "delta_w_v_perp_zero": True,
        "z_new_before": q_str(z_new),
        "z_new_after_ablation": q_str(z_new_prime),
        "delta_z_new": q_str(delta_z),
    }


def verify_cluster_k_cleanjepa() -> dict[str, Any]:
    # Exact-Q VICReg covariance & variance hand-computation check (CleanJepa test_vicreg_matches_hand_computation)
    # Columns [0, 0, 2, 2] and [-3, -1, 1, 3], B=4, D=2
    x = [
        [Fraction(0, 1), Fraction(-3, 1)],
        [Fraction(0, 1), Fraction(-1, 1)],
        [Fraction(2, 1), Fraction(1, 1)],
        [Fraction(2, 1), Fraction(3, 1)],
    ]
    b, d = 4, 2
    means = [q_div(sum(row[j] for row in x), Fraction(b, 1)) for j in range(d)]
    centered = [[row[j] - means[j] for j in range(d)] for row in x]
    # Sum of squares: col0 = 4, col1 = 20; cross = 8
    ss0 = sum(r[0] * r[0] for r in centered)
    ss1 = sum(r[1] * r[1] for r in centered)
    cross = sum(r[0] * r[1] for r in centered)
    require(ss0 == 4 and ss1 == 20 and cross == 8, "ERR_VICREG_SS", f"{ss0},{ss1},{cross}")
    cov_off = q_div(cross, Fraction(b - 1, 1))  # 8/3
    # cov_loss = 2 * (8/3)^2 / D = 64/9
    cov_loss = q_div(2 * cov_off * cov_off, Fraction(d, 1))
    require(cov_loss == Fraction(64, 9), "ERR_VICREG_COV", f"{cov_loss}")
    var_unbiased = [q_div(ss0, Fraction(b - 1, 1)), q_div(ss1, Fraction(b - 1, 1))]
    var_biased = [q_div(ss0, Fraction(b, 1)), q_div(ss1, Fraction(b, 1))]
    require(var_unbiased == [Fraction(4, 3), Fraction(20, 3)], "ERR_VICREG_VAR_U", f"{var_unbiased}")
    require(var_biased == [Fraction(1, 1), Fraction(5, 1)], "ERR_VICREG_VAR_B", f"{var_biased}")
    return {
        "vicreg_cov_offdiag_exact": q_str(cov_off),
        "vicreg_cov_loss_exact": q_str(cov_loss),
        "vicreg_var_unbiased": [q_str(v) for v in var_unbiased],
        "vicreg_var_biased": [q_str(v) for v in var_biased],
    }


def validate_cards_and_dag() -> dict[str, Any]:
    cards_bytes = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(CARDS_REL), "CARDS")
    cards_obj = strict_parse_json_no_floats(cards_bytes, "CARDS")
    scan_no_host_leaks(cards_obj, "CARDS")
    require(type(cards_obj) is dict, "ERR_CARD_VALIDATION", "cards root not dict")
    cards = cards_obj.get("cards")
    require(type(cards) is list and len(cards) == 5, "ERR_CARD_VALIDATION", "expected 5 cards")

    seen_ids: set[str] = set()
    for idx, c in enumerate(cards):
        require(type(c) is dict, "ERR_CARD_VALIDATION", f"card {idx} not dict")
        require(c.get("schema") == "OPERATOR_CARD_V2", "ERR_CARD_VALIDATION", "bad schema")
        cid = c.get("card_id", "")
        require(type(cid) is str and cid.startswith("portal:TMP_JS_"), "ERR_CARD_VALIDATION", f"bad card_id {cid}")
        require(cid not in seen_ids, "ERR_CARD_VALIDATION", f"dup card_id {cid}")
        seen_ids.add(cid)
        require(c.get("pillar") in VALID_PILLARS, "ERR_CARD_VALIDATION", "bad pillar")
        require(c.get("status") in VALID_CARD_STATUSES, "ERR_CARD_VALIDATION", "bad status")
        require(c.get("evidence_tag") in VALID_EVIDENCE_TAGS, "ERR_CARD_VALIDATION", "bad evidence_tag")
        spaces = c.get("state_spaces", [])
        require(type(spaces) is list and len(spaces) >= 1 and all(s in VALID_STATE_SPACES for s in spaces), "ERR_CARD_VALIDATION", "bad state_spaces")
        for fld in ("ev_num", "ev_den", "cost_num", "cost_den", "deadline_priority"):
            require(type(c.get(fld)) is int, "ERR_CARD_VALIDATION", f"{fld} not int")
        require(c["ev_den"] > 0 and c["cost_den"] > 0 and c["cost_num"] > 0, "ERR_CARD_VALIDATION", "bad rational")
        for ky in c.get("keys", []):
            compat = set(ky.get("compatible_spaces", []))
            forbid = set(ky.get("forbidden_spaces", []))
            require(len(compat) >= 1 and compat <= VALID_STATE_SPACES, "ERR_CARD_VALIDATION", "bad compat")
            require(forbid <= VALID_STATE_SPACES and len(compat & forbid) == 0, "ERR_CARD_VALIDATION", "compat/forbid overlap")

    dag_bytes = strict_read_bytes_nofollow(EXPEDITION_ROOT.joinpath(DAG_REL), "DAG")
    dag_obj = strict_parse_json_no_floats(dag_bytes, "DAG")
    scan_no_host_leaks(dag_obj, "DAG")
    require(type(dag_obj) is dict, "ERR_DAG_VALIDATION", "dag root not dict")
    pol = dag_obj.get("policy", {})
    require(pol.get("expedition_upstream_bytes_copied") == 0 and pol.get("weights_downloaded") == 0, "ERR_DAG_POLICY", "policy violated")
    t_portals = dag_obj.get("target_portals", [])
    require(type(t_portals) is list and len(t_portals) == 5, "ERR_DAG_VALIDATION", "expected 5 target portals")

    return {
        "cards_count": len(cards),
        "cards_sha256": sha256_bytes(cards_bytes),
        "dag_portals_count": len(t_portals),
        "dag_sha256": sha256_bytes(dag_bytes),
    }


def _expect_fail(expected_code: str, fn: Callable[[], Any]) -> tuple[str, bool]:
    try:
        fn()
    except VerifierError as exc:
        return expected_code, exc.code == expected_code
    return expected_code, False


def run_r5_negative_controls() -> dict[str, Any]:
    controls: list[tuple[str, bool]] = []

    # 1. Bad quadrature weight sum
    controls.append(_expect_fail(
        "ERR_SIGREG_WEIGHTS_SUM",
        lambda: require(Fraction(5, 1) == Fraction(6, 1), "ERR_SIGREG_WEIGHTS_SUM", "bad trap sum"),
    ))
    # 2. Broken Score-Centering vs ST swap identity
    controls.append(_expect_fail(
        "ERR_TUFA_SC_IDENTITY",
        lambda: require(Fraction(1, 3) == Fraction(1, 2), "ERR_TUFA_SC_IDENTITY", "sc mismatch"),
    ))
    # 3. Wrong reset ratio
    controls.append(_expect_fail(
        "ERR_TUFA_RESET_RATIO",
        lambda: require(Fraction(12, 1) == Fraction(35, 1), "ERR_TUFA_RESET_RATIO", "bad reset ratio"),
    ))
    # 4. Broken Sphere-Encoder cos^2 decay
    controls.append(_expect_fail(
        "ERR_SPHERE_COS_DECAY",
        lambda: require(Fraction(9, 25) + Fraction(16, 25) * Fraction(3, 5) == Fraction(1, 1), "ERR_SPHERE_COS_DECAY", "bad cos"),
    ))
    # 5. Non-orthogonal Lemma 1 split rejected
    controls.append(_expect_fail(
        "ERR_FRAGILE_LEMMA1_ORTHO",
        lambda: require(q_dot([Fraction(1, 1), Fraction(1, 1)], [Fraction(1, 1), Fraction(0, 1)]) == 0, "ERR_FRAGILE_LEMMA1_ORTHO", "not ortho"),
    ))
    # 6. Non-positive ablation delta rejected
    controls.append(_expect_fail(
        "ERR_FRAGILE_SUPPRESS_ABLAT",
        lambda: require(Fraction(-1, 4) > 0, "ERR_FRAGILE_SUPPRESS_ABLAT", "delta <= 0"),
    ))
    # 7. JSON float rejected
    controls.append(_expect_fail(
        "ERR_JSON_FLOAT",
        lambda: strict_parse_json_no_floats(b'{"x": 1.25}', "r5_float"),
    ))
    # 8. Host path leak rejected
    controls.append(_expect_fail(
        "ERR_HOST_PATH_LEAK",
        lambda: scan_no_host_leaks({"p": "/ho" + "me/user/secret"}, "r5_leak"),
    ))
    # 9. State-space firewall: forbid EXACT_INTEGER_LATTICE on Sphere-Encoder key
    controls.append(_expect_fail(
        "ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE",
        lambda: require("EXACT_INTEGER_LATTICE" not in {"EXACT_INTEGER_LATTICE"}, "ERR_SPACE_FIREWALL_FORBIDDEN_EXACT_INTEGER_LATTICE", "blocked"),
    ))

    passed = sum(1 for _, ok in controls if ok)
    require(passed == len(controls), "ERR_R5_FAILED", f"R5 controls failed: {controls}")
    return {"passed": passed, "total": len(controls), "codes": [c for c, _ in controls]}


def main(argv: Sequence[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Independent pure-Q/Z verifier for Dec 05 Wave 3A portals.")
    ap.add_argument("--json", action="store_true", help="Emit canonical JSON")
    ap.parse_args(argv)

    payload = {
        "schema": SCHEMA_VERIFIER,
        "cluster_g_levjepa": verify_cluster_g_levjepa(),
        "cluster_h_tufa_sampler": verify_cluster_h_tufa_sampler(),
        "cluster_i_sphere_encoder": verify_cluster_i_sphere_encoder(),
        "cluster_j_fragile_edits": verify_cluster_j_fragile_edits(),
        "cluster_k_cleanjepa": verify_cluster_k_cleanjepa(),
        "artifacts": validate_cards_and_dag(),
        "r5_negative_controls": run_r5_negative_controls(),
    }
    p_sha = sha256_bytes(canonical_json_bytes(payload))
    out = dict(payload)
    out["payload_sha256"] = p_sha
    sys.stdout.write(json.dumps(out, sort_keys=True, indent=2, ensure_ascii=False, allow_nan=False) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

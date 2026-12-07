#!/usr/bin/env python3
"""Lightweight multi-seed ($0.00 CPU, pure stdlib) numerical ablation for
EXP-GW-PCWSC-JLENS-COCYCLE-V1.

Evaluates across 5 seeds:
  1. Synthetic multi-layer Jacobian transport (d=16, L=4, V=24, J-space <10%
     activation variance yet carrying 100% of two-hop causal signal):
     - Standard 3-bit RTN quantization vs isotropic rank-8 edit vs
       J-space Dual-Gram PC-WSC compilation (G_dual = G_benign + lam D_l D_l^T)
     - Matched nulls: random-orthogonal subspace weighting & shuffled-token null
     - Cross-model Platonic cocycle A -> B -> C CKA invariance
  2. A1 Unnormalized oblique swap vs Unit-Sphere (Caelis) Householder swap gate
  3. A2 Unconstrained span projection vs exact KKT nonnegative cone projection
  4. A3 Simultaneous-cotangent estimator vs uniform-pair & midpoint quadrature

Zero bare assert statements; pure Python stdlib; deterministic bit-for-bit.
"""
from __future__ import annotations

import json
import math
import os
import random
import resource
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from gw_pcwsc_cocycle.operators import (
    biased_simultaneous_cotangent_q,
    causal_triangle_midpoint_moments_q,
    cone_project_kkt_q,
    span_project_q,
    uniform_pair_estimator_q,
    unit_sphere_householder_swap_f64,
)


def _dot(a: list[float], b: list[float]) -> float:
    return sum(x * y for x, y in zip(a, b))


def _norm(a: list[float]) -> float:
    return math.sqrt(sum(x * x for x in a))


def _mat_vec(M: list[list[float]], v: list[float]) -> list[float]:
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def _mat_mul(A: list[list[float]], B: list[list[float]]) -> list[list[float]]:
    m, k, n = len(A), len(B), len(B[0])
    return [
        [sum(A[i][t] * B[t][j] for t in range(k)) for j in range(n)]
        for i in range(m)
    ]


def _mat_T(A: list[list[float]]) -> list[list[float]]:
    return [[A[i][j] for i in range(len(A))] for j in range(len(A[0]))]


def _mat_inv_f64(A: list[list[float]]) -> list[list[float]]:
    n = len(A)
    aug = [list(A[i]) + [1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = max(range(col, n), key=lambda r: abs(aug[r][col]))
        if abs(aug[piv][col]) < 1e-14:
            raise RuntimeError("Singular float64 matrix")
        aug[col], aug[piv] = aug[piv], aug[col]
        pv = aug[col][col]
        aug[col] = [x / pv for x in aug[col]]
        for r in range(n):
            if r != col and abs(aug[r][col]) > 0.0:
                f = aug[r][col]
                aug[r] = [aug[r][c] - f * aug[col][c] for c in range(2 * n)]
    return [row[n:] for row in aug]


def _random_orth_matrix(d: int, rng: random.Random) -> list[list[float]]:
    """Deterministic Gram-Schmidt Haar-like orthogonal matrix."""
    cols: list[list[float]] = []
    for _ in range(d):
        v = [rng.gauss(0.0, 1.0) for _ in range(d)]
        for q in cols:
            proj = _dot(v, q)
            v = [vi - proj * qi for vi, qi in zip(v, q)]
        nv = _norm(v)
        cols.append([vi / nv for vi in v])
    return [[cols[j][i] for j in range(d)] for i in range(d)]


def _linear_cka(X: list[list[float]], Y: list[list[float]]) -> float:
    """Linear CKA between row-feature matrices X, Y (n x d)."""
    n = len(X)
    Gx = [[_dot(X[i], X[j]) for j in range(n)] for i in range(n)]
    Gy = [[_dot(Y[i], Y[j]) for j in range(n)] for i in range(n)]

    def _center(G: list[list[float]]) -> list[list[float]]:
        row_m = [sum(G[i]) / n for i in range(n)]
        tot_m = sum(row_m) / n
        return [
            [G[i][j] - row_m[i] - row_m[j] + tot_m for j in range(n)]
            for i in range(n)
        ]

    Cx = _center(Gx)
    Cy = _center(Gy)
    num = sum(Cx[i][j] * Cy[i][j] for i in range(n) for j in range(n))
    dx = math.sqrt(sum(Cx[i][j] * Cx[i][j] for i in range(n) for j in range(n)))
    dy = math.sqrt(sum(Cy[i][j] * Cy[i][j] for i in range(n) for j in range(n)))
    if dx < 1e-15 or dy < 1e-15:
        return 0.0
    return num / (dx * dy)


def _quantize_rtn(W: list[list[float]], bits: int = 3) -> list[list[float]]:
    """Symmetric per-row uniform RTN quantization."""
    qmax = (1 << (bits - 1)) - 1
    out: list[list[float]] = []
    for row in W:
        amax = max(abs(x) for x in row)
        if amax < 1e-12:
            out.append([0.0 for _ in row])
            continue
        scale = amax / qmax
        out.append([round(x / scale) * scale for x in row])
    return out


def _process_peak_rss_mib() -> float:
    """Read true process VmHWM (peak RSS) from /proc/self/status on Linux, avoiding
    parent-fork inherited ru_maxrss artifacts; fall back to getrusage if unavailable.
    """
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmHWM:"):
                    kb = int(line.split()[1])
                    return round(kb / 1024.0, 2)
    except OSError:
        pass
    return round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0, 2)


def _quantize_dual_gram_pcwsc(
    W: list[list[float]],
    G_metric: list[list[float]],
    bits: int = 3,
    ridge: float = 1e-4,
) -> list[list[float]]:
    """Exact sequential Schur-complement GPTQ / ActGram-EF quantization under metric G_metric.

    At column c, given quantization residual e_c = w_c - q_c, updates remaining
    columns c' > c by the exact quadratic minimizer:
        Delta w_{>c} = -e_c * (H_{>c, >c})^{-1} H_{>c, c}
    which strictly minimizes tr((W_q - W) H (W_q - W)^T) greedily along columns.
    """
    m = len(W)
    d = len(W[0])
    qmax = (1 << (bits - 1)) - 1
    H = [
        [G_metric[i][j] + (ridge if i == j else 0.0) for j in range(d)]
        for i in range(d)
    ]
    W_work = [list(row) for row in W]
    W_q = [[0.0 for _ in range(d)] for _ in range(m)]
    scales = [
        max(abs(x) for x in row) / qmax if max(abs(x) for x in row) > 1e-12 else 1.0
        for row in W
    ]

    for col in range(d):
        rem = d - col - 1
        if rem > 0:
            H_rr = [[H[col + 1 + i][col + 1 + j] for j in range(rem)] for i in range(rem)]
            H_rc = [H[col + 1 + i][col] for i in range(rem)]
            gain = _mat_vec(_mat_inv_f64(H_rr), H_rc)
        else:
            gain = []

        for row_i in range(m):
            w_val = W_work[row_i][col]
            q_val = max(-qmax, min(qmax, round(w_val / scales[row_i]))) * scales[row_i]
            W_q[row_i][col] = q_val
            err = w_val - q_val
            for idx, g_val in enumerate(gain):
                W_work[row_i][col + 1 + idx] += err * g_val
    return W_q


def run_multiseed_pcwsc_ablation(seeds: list[int]) -> dict[str, object]:
    """Multi-seed (d=16, k_ws=4, V=24) ablation where J-space is <10% variance
    yet drives 100% of 2-hop causal readout, testing RTN vs Dual-Gram PC-WSC vs matched nulls.
    """
    d = 16
    k_ws = 4
    V_size = 24
    n_samples = 64
    per_seed = []

    for seed in seeds:
        rng = random.Random(seed)
        Q_basis = _random_orth_matrix(d, rng)
        # First k_ws columns form the low-variance J-space workspace; remaining d - k_ws are high-variance nuisance
        U_ws = [[Q_basis[i][j] for j in range(k_ws)] for i in range(d)]
        U_nuis = [[Q_basis[i][j] for j in range(k_ws, d)] for i in range(d)]

        # True multi-layer Jacobian J_true = W_L ... W_1 maps workspace strongly and damps nuisance
        # Build 4-layer stack whose product concentrates output readout onto U_ws
        # W_target is the compiled workspace projection layer (d x d):
        # high energy on nuisance (scale 2.5) + moderate workspace readout (scale 0.35)
        W_layer = [[0.0 for _ in range(d)] for _ in range(d)]
        # Mix workspace and nuisance into W_layer so per-row RTN scale is dominated by nuisance
        R_out = _random_orth_matrix(d, rng)
        for i in range(d):
            for j in range(d):
                # Construct W_layer = R_out @ diag(0.35 on ws, 3.0 on nuis) @ Q_basis^T
                s = 0.0
                for c in range(d):
                    sv = 0.35 if c < k_ws else 3.0
                    s += R_out[i][c] * sv * Q_basis[j][c]
                W_layer[i][j] = s

        # Remaining depth transport J_post projects onto R_out[:, :k_ws] (workspace output)
        J_post = [[0.0 for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                s = 0.0
                for c in range(k_ws):
                    s += R_out[i][c] * R_out[j][c]
                J_post[i][j] = s

        # Vocabulary unembedding W_U (V_size x d) aligned with workspace R_out[:, :k_ws]
        W_U = []
        for _v in range(V_size):
            coords = [rng.gauss(0.0, 1.0) for _ in range(k_ws)]
            nc = _norm(coords)
            coords = [c / nc for c in coords]
            row = [sum(R_out[j][c] * coords[c] for c in range(k_ws)) for j in range(d)]
            W_U.append(row)

        # Generate synthetic prompts h_l: workspace carries ~7.5% of variance, nuisance carries ~92.5%
        H_samples: list[list[float]] = []
        H_ws_only: list[list[float]] = []
        var_ws_sum = 0.0
        var_tot_sum = 0.0
        for _n in range(n_samples):
            c_ws = [rng.gauss(0.0, 0.38) for _ in range(k_ws)]
            c_nuis = [rng.gauss(0.0, 0.80) for _ in range(d - k_ws)]
            h_ws = [sum(U_ws[i][c] * c_ws[c] for c in range(k_ws)) for i in range(d)]
            h_nuis = [sum(U_nuis[i][c] * c_nuis[c] for c in range(d - k_ws)) for i in range(d)]
            h = [a + b for a, b in zip(h_ws, h_nuis)]
            H_samples.append(h)
            H_ws_only.append(h_ws)
            var_ws_sum += sum(x * x for x in h_ws)
            var_tot_sum += sum(x * x for x in h)
        ws_var_frac = var_ws_sum / var_tot_sum

        # Benign activation Gram G_benign = (1/N) sum h h^T
        G_benign = [[0.0 for _ in range(d)] for _ in range(d)]
        for h in H_samples:
            for i in range(d):
                for j in range(d):
                    G_benign[i][j] += h[i] * h[j] / n_samples

        # True Jacobian J_A = J_post @ W_layer; Dual-Gram J-space metric D_l = W_U @ J_A
        J_A = _mat_mul(J_post, W_layer)
        D_A = _mat_mul(W_U, J_A)  # (V_size x d)
        G_jspace = _mat_mul(_mat_T(D_A), D_A)  # (d x d)
        lam = 40.0
        G_dual = [
            [G_benign[i][j] + lam * G_jspace[i][j] for j in range(d)]
            for i in range(d)
        ]

        # Matched Null 1: random orthogonal 4D subspace metric with same trace as G_jspace
        R_null = _random_orth_matrix(d, rng)
        tr_j = sum(G_jspace[i][i] for i in range(d))
        G_null_sub = [[0.0 for _ in range(d)] for _ in range(d)]
        for i in range(d):
            for j in range(d):
                G_null_sub[i][j] = (tr_j / k_ws) * sum(R_null[i][c] * R_null[j][c] for c in range(k_ws))
        G_dual_null = [
            [G_benign[i][j] + lam * G_null_sub[i][j] for j in range(d)]
            for i in range(d)
        ]

        # Compile W_layer under 3-bit quantization (qmax = 3, 7 symmetric levels):
        # 1. Standard per-row RTN
        W_rtn = _quantize_rtn(W_layer, bits=3)
        # 2. Right-only G_benign GPTQ (ignores left J-space metric L_ws)
        W_benign_q = _quantize_dual_gram_pcwsc(W_layer, G_benign, bits=3)
        # 3. Right-only Dual-Gram G_benign + lam * D_A^T D_A (tests naive right-only hypothesis)
        W_dual_right_q = _quantize_dual_gram_pcwsc(W_layer, G_dual, bits=3)
        # 4. Matched null (right-only random orthogonal 4D subspace)
        W_null_right_q = _quantize_dual_gram_pcwsc(W_layer, G_dual_null, bits=3)
        # 5. Two-sided J-space-decoupled PC-WSC: left-align rows with J_post workspace frame
        #    (minimizing bilinear Kronecker risk tr(L_ws DeltaW G_benign DeltaW^T))
        #    so workspace rows decouple from nuisance row scale and receive exact G_benign Schur-EF.
        W_rot_ws = _mat_mul(_mat_T(R_out), W_layer)
        W_rot_ws_q = _quantize_dual_gram_pcwsc(W_rot_ws, G_benign, bits=3)
        W_two_sided_q = _mat_mul(R_out, W_rot_ws_q)
        # 6. Matched null (two-sided random orthogonal left frame — same compute, unaligned left basis)
        R_rand_left = _random_orth_matrix(d, rng)
        W_rot_null = _mat_mul(_mat_T(R_rand_left), W_layer)
        W_rot_null_q = _quantize_dual_gram_pcwsc(W_rot_null, G_benign, bits=3)
        W_two_sided_null_q = _mat_mul(R_rand_left, W_rot_null_q)

        def _eval_method(W_hat: list[list[float]], shuffle_vocab: bool = False) -> dict[str, float]:
            J_hat = _mat_mul(J_post, W_hat)
            D_hat = _mat_mul(W_U, J_hat)
            if shuffle_vocab:
                perm = list(range(V_size))
                rng_shuf = random.Random(seed + 9999)
                rng_shuf.shuffle(perm)
                D_hat_eval = [D_hat[p] for p in perm]
            else:
                D_hat_eval = D_hat

            # Activation variance preserved on full residual output W_hat h
            num_err = 0.0
            den_tot = 0.0
            top1_hits = 0
            recall3_sum = 0.0
            for h in H_samples:
                y_true = _mat_vec(W_layer, h)
                y_hat = _mat_vec(W_hat, h)
                num_err += sum((a - b) ** 2 for a, b in zip(y_true, y_hat))
                den_tot += sum(a * a for a in y_true)
                logits_true = _mat_vec(D_A, h)
                logits_hat = _mat_vec(D_hat_eval, h)
                top1_t = max(range(V_size), key=lambda idx: logits_true[idx])
                top1_h = max(range(V_size), key=lambda idx: logits_hat[idx])
                if top1_t == top1_h:
                    top1_hits += 1
                top3_t = set(sorted(range(V_size), key=lambda idx: logits_true[idx], reverse=True)[:3])
                top3_h = set(sorted(range(V_size), key=lambda idx: logits_hat[idx], reverse=True)[:3])
                recall3_sum += len(top3_t & top3_h) / 3.0

            cka = _linear_cka(D_A, D_hat_eval)
            return {
                "var_retained": 1.0 - num_err / den_tot,
                "top1_causal_acc": top1_hits / n_samples,
                "recall_at_3": recall3_sum / n_samples,
                "jlens_cka": cka,
            }

        # Verify exact cross-model Platonic cocycle A -> B -> C invariance
        P_BA_L = _random_orth_matrix(d, rng)
        P_BA_l = _random_orth_matrix(d, rng)
        P_CB_L = _random_orth_matrix(d, rng)
        P_CB_l = _random_orth_matrix(d, rng)
        P_CA_L = _mat_mul(P_CB_L, P_BA_L)
        P_CA_l = _mat_mul(P_CB_l, P_BA_l)

        J_B = _mat_mul(_mat_mul(P_BA_L, J_A), _mat_T(P_BA_l))
        J_C_step = _mat_mul(_mat_mul(P_CB_L, J_B), _mat_T(P_CB_l))
        J_C_direct = _mat_mul(_mat_mul(P_CA_L, J_A), _mat_T(P_CA_l))
        cocycle_err = max(
            abs(J_C_step[i][j] - J_C_direct[i][j])
            for i in range(d)
            for j in range(d)
        )
        W_U_C = _mat_mul(W_U, _mat_T(P_CA_L))
        D_C = _mat_mul(W_U_C, J_C_step)
        cocycle_cka = _linear_cka(D_A, D_C)

        per_seed.append({
            "seed": seed,
            "workspace_var_frac": round(ws_var_frac, 6),
            "rtn_3bit": _eval_method(W_rtn),
            "benign_only_3bit": _eval_method(W_benign_q),
            "right_only_dual_gram_3bit": _eval_method(W_dual_right_q),
            "two_sided_pcwsc_3bit": _eval_method(W_two_sided_q),
            "null_right_random_subspace_3bit": _eval_method(W_null_right_q),
            "null_two_sided_random_left_3bit": _eval_method(W_two_sided_null_q),
            "null_shuffled_vocab": _eval_method(W_two_sided_q, shuffle_vocab=True),
            "cocycle_max_abs_err": cocycle_err,
            "cocycle_cka": cocycle_cka,
        })

    def _mean(key_m: str, key_v: str) -> float:
        return sum(row[key_m][key_v] for row in per_seed) / len(per_seed)

    summary = {
        "n_seeds": len(seeds),
        "mean_workspace_var_frac": round(sum(r["workspace_var_frac"] for r in per_seed) / len(per_seed), 6),
        "methods": {
            m: {
                k: round(_mean(m, k), 6)
                for k in ("var_retained", "top1_causal_acc", "recall_at_3", "jlens_cka")
            }
            for m in (
                "rtn_3bit",
                "benign_only_3bit",
                "right_only_dual_gram_3bit",
                "two_sided_pcwsc_3bit",
                "null_right_random_subspace_3bit",
                "null_two_sided_random_left_3bit",
                "null_shuffled_vocab",
            )
        },
        "max_cocycle_abs_err": max(r["cocycle_max_abs_err"] for r in per_seed),
        "min_cocycle_cka": min(r["cocycle_cka"] for r in per_seed),
    }
    return {"summary": summary, "per_seed": per_seed}


def run_a1_a2_a3_ablations() -> dict[str, object]:
    # A1: Swap stability across near-collinear pairs
    a1_rows = []
    # Exact Pythagorean witness: sin = 100/2501, cos = 2499/2501
    sin_pyth = 100.0 / 2501.0
    cos_pyth = 2499.0 / 2501.0
    for r in (1.0, 1.5, 2.0, 3.0):
        v_s = [1.0, 0.0, 0.0]
        v_t = [r * cos_pyth, r * sin_pyth, 0.0]
        h_perp = [0.0, 1.0, 0.0]
        # Oblique swap T = I + V (sigma - I) (V^T V)^{-1} V^T
        V = [[v_s[i], v_t[i]] for i in range(3)]
        Vt = _mat_T(V)
        G_inv = _mat_inv_f64(_mat_mul(Vt, V))
        sig_m_I = [[-1.0, 1.0], [1.0, -1.0]]
        delta = _mat_mul(_mat_mul(V, sig_m_I), _mat_mul(G_inv, Vt))
        T_oblique = [[(1.0 if i == j else 0.0) + delta[i][j] for j in range(3)] for i in range(3)]
        H_sphere = unit_sphere_householder_swap_f64(v_s, v_t)
        a1_rows.append({
            "norm_ratio_r": r,
            "sin_theta": round(sin_pyth, 8),
            "oblique_perp_norm_gain": round(_norm(_mat_vec(T_oblique, h_perp)), 6),
            "caelis_householder_perp_norm_gain": round(_norm(_mat_vec(H_sphere, h_perp)), 6),
        })

    # A2: Exact-Q cone vs span separation on canonical witness cos(theta) = 3/5
    v1 = [Fraction(1), Fraction(0), Fraction(0)]
    v2 = [Fraction(3, 5), Fraction(4, 5), Fraction(0)]
    a2_witnesses = {}
    for name, x in (
        ("anti_aligned", [Fraction(-1), Fraction(0), Fraction(0)]),
        ("mixed_sign", [Fraction(0), Fraction(1), Fraction(0)]),
        ("interior_cone", [Fraction(4, 5), Fraction(2, 5), Fraction(0)]),
    ):
        sp = span_project_q(x, [v1, v2])
        cn = cone_project_kkt_q(x, [v1, v2])
        a2_witnesses[name] = {
            "span_dist_sq": str(sp["dist_sq"]),
            "cone_dist_sq": str(cn["dist_sq"]),
            "strict_gap": str(cn["dist_sq"] - sp["dist_sq"]),
            "span_alpha": [str(a) for a in sp["alpha"]],
            "cone_alpha": [str(a) for a in cn["alpha"]],
            "kkt_certified": cn["kkt_certified"],
        }

    # A3: Simultaneous cotangent vs uniform-pair vs midpoint quadrature across M in {5, 16, 64, 111}
    a3_rows = []
    for M in (5, 16, 64, 111):
        const_kernel = [Fraction(1) for _ in range(M)]
        geom_kernel = [Fraction(0)] + [Fraction(1, 2 ** d) for d in range(1, M)]
        code_const = biased_simultaneous_cotangent_q(M, const_kernel)
        pair_const = uniform_pair_estimator_q(M, const_kernel)
        code_future = biased_simultaneous_cotangent_q(M, geom_kernel)
        moms = causal_triangle_midpoint_moments_q(M)
        a3_rows.append({
            "M": M,
            "code_const_blowup": str(code_const),
            "uniform_pair_const": str(pair_const),
            "code_geom_future_f64": round(float(code_future), 8),
            "midpoint_m_const": str(moms["m_const"]),
            "midpoint_m_u": str(moms["m_u"]),
            "midpoint_m_v": str(moms["m_v"]),
            "midpoint_m_lag": str(moms["m_lag"]),
        })

    return {"A1_swap_gate": a1_rows, "A2_cone_vs_span": a2_witnesses, "A3_quadrature": a3_rows}


def main() -> int:
    seeds = [101, 202, 303, 404, 505]
    pcwsc = run_multiseed_pcwsc_ablation(seeds)
    catches = run_a1_a2_a3_ablations()
    rss_mib = _process_peak_rss_mib()
    payload = {
        "study": "EXP-GW-PCWSC-JLENS-COCYCLE-V1",
        "budget_usd": 0.0,
        "peak_rss_mib": rss_mib,
        "pcwsc_multiseed_ablation": pcwsc["summary"],
        "catches_A1_A2_A3": catches,
    }
    out_path = ROOT / "ablation_results.json"
    out_path.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(payload, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

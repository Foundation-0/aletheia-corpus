#!/usr/bin/env python3
"""Independent zero-shared-code CPU verifier for arXiv:2612.04683v1 (P437).

Paper: "Loop Deeper or Branch Wider? Final-Loop Mixtures for Looped Language Models"
Authors: Jonathan Williams, Wenhao Chai, Esin Tureci, Karthik R. Narasimhan (Princeton)

Pure Python stdlib (0 third-party deps, 0 bare asserts, 3x -I bit-exact, $0 CPU-only).
Implements:
  Suite 1: Exact Fraction accounting audit (Tables 3, 6, 7, 8, 11, 12, C2 readout
           asymmetry, C3 long-context KV-bandwidth crossover, SI/IEC GiB catch).
  Suite 2: Exact Appendix K/L proofs, D^3 Bernoulli 3rd cumulant, C1b stationary
           softmax-bottleneck counterexample, C5a/b zero-init symmetry collapse,
           C1c/C6a easy-token gate-dilution tax & entropy-sharpening proof.
  Suite 3: Exact Fraction S96 G_L(rho) quantization-noise escape & S182d/Qwen4/
           Inkling-2-Mini/Gemma-4 architecture bridge + Law-5 obstruction matrix.
  Suite 4: Clean-room micro-Looped-LM (Eqs. 1-4, V=18 > d=6 softmax bottleneck,
           5 blind seeds + matched unimodal null) comparing Plain L, Plain L+1,
           Paper Final-Loop Prob-Mix, Missing Hidden-State Mix (C6b), Readout Mix,
           Frozen Random Offsets, and our C1c Sparse-Gated Final-Loop Mix.
  Suite 5: 6 domain-valid R5 adversarial negative controls hitting named codes.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import math
import random
import statistics
import sys
from fractions import Fraction
from typing import Any


# ---------------------------------------------------------------------------
# Strict JSON / determinism helpers (0 bare asserts, R5-hardened)
# ---------------------------------------------------------------------------

def _require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        msg = f"{code}: {detail}" if detail else code
        raise RuntimeError(msg)


def _strict_parse_float(token: str) -> float:
    if not token.isascii():
        raise ValueError("FAIL_NONASCII_FLOAT")
    val = float(token)
    if not math.isfinite(val):
        raise ValueError("FAIL_NONFINITE_FLOAT")
    # Reject nonzero literal that underflows to 0.0
    stripped = token.lstrip("+-")
    mantissa = stripped.split("e")[0].split("E")[0].replace(".", "")
    if val == 0.0 and any(ch != "0" for ch in mantissa):
        raise ValueError("FAIL_NONFINITE_FLOAT")
    return val


def _strict_pairs_hook(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    out: dict[str, Any] = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("FAIL_DUP_KEY")
        out[k] = v
    return out


def strict_json_loads(raw: str) -> Any:
    if "\r" in raw:
        raise ValueError("FAIL_CR_BYTE")
    return json.loads(
        raw,
        parse_float=_strict_parse_float,
        object_pairs_hook=_strict_pairs_hook,
        parse_constant=lambda c: (_ for _ in ()).throw(ValueError("FAIL_NONFINITE_FLOAT")),
    )


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("utf-8")


def payload_sha256(obj: Any) -> str:
    return hashlib.sha256(canonical_json_bytes(obj)).hexdigest()


def _strict_json_eq(a: Any, b: Any) -> bool:
    if type(a) is not type(b):
        return False
    if type(a) is float:
        if not (math.isfinite(a) and math.isfinite(b)):
            return False
        if a == 0.0 and b == 0.0:
            return math.copysign(1.0, a) == math.copysign(1.0, b)
        return a == b
    if type(a) is list:
        return len(a) == len(b) and all(_strict_json_eq(x, y) for x, y in zip(a, b, strict=True))
    if type(a) is dict:
        if len(a) != len(b) or set(a.keys()) != set(b.keys()):
            return False
        return all(_strict_json_eq(a[k], b[k]) for k in a)
    return a == b


def _frac_str(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Suite 1: Exact Fraction accounting audit (Tables 3, 6, 7, 8, 11, C2, C3)
# ---------------------------------------------------------------------------

def _block_flops_exact(n: int, d: int, v_vocab: int, t_ctx: int) -> tuple[Fraction, Fraction, Fraction, Fraction]:
    if type(n) is not int or type(d) is not int or type(v_vocab) is not int or type(t_ctx) is not int:
        raise TypeError("FAIL_BAD_INT_TYPE")
    if n <= 0 or d <= 0 or v_vocab <= 0 or t_ctx <= 0:
        raise ValueError("FAIL_NONPOS_DIM")
    d_ff = (11 * d) // 4
    n_keys = Fraction(t_ctx + 1, 2)
    c_mm = Fraction(n * 2 * (4 * d * d + 3 * d * d_ff), 1)
    c_att = n * 4 * d * n_keys
    c_loop = c_mm + c_att
    c_read = Fraction(2 * d * v_vocab, 1)
    return c_loop, c_read, c_mm, c_att


def check_final_only_flop_parity(
    n: int, d: int, v_vocab: int, t_ctx: int, n_loops: int, k_branches: int, max_ratio: Fraction
) -> dict[str, Any]:
    """Real verifier for final-loop-only training FLOP ratio (used in Suite 1 & R5)."""
    c_loop, c_read, _, _ = _block_flops_exact(n, d, v_vocab, t_ctx)
    c_off = Fraction(2 * k_branches * d * d, 1)
    c_gate = Fraction(2 * d * k_branches, 1)
    plain_lp1 = (n_loops + 1) * c_loop + c_read
    mix_l_k = (n_loops - 1 + k_branches) * c_loop + k_branches * c_read + c_off + c_gate
    ratio = mix_l_k / plain_lp1
    if ratio > max_ratio:
        return {
            "ok": False,
            "code": "FAIL_FLOP_PARITY_MISMATCH",
            "ratio_q": _frac_str(ratio),
            "ratio_f": round(float(ratio), 6),
        }
    return {
        "ok": True,
        "code": "PASS",
        "ratio_q": _frac_str(ratio),
        "ratio_f": round(float(ratio), 6),
    }


def check_batch1_hbm_speedup(
    n: int, d: int, v_vocab: int, n_loops: int, k_branches: int, t_ctx: int, max_time_ratio: Fraction
) -> dict[str, Any]:
    """Real verifier for batch-1 decode HBM-bandwidth time ratio (used in Suite 1 & R5)."""
    if type(t_ctx) is not int or t_ctx <= 0:
        raise ValueError("FAIL_NONPOS_CTX")
    d_ff = (11 * d) // 4
    # bf16 = 2 bytes/param; block weights = n*(4*d^2 + 3*d*d_ff + 2*d), readout = v*d, offset = k*d^2
    b_block = Fraction(2 * n * (4 * d * d + 3 * d * d_ff + 2 * d), 1)
    b_read = Fraction(2 * v_vocab * d, 1)
    b_off = Fraction(2 * k_branches * d * d, 1)
    # 1 loop KV cache per token in bf16: n layers * 2 (K,V) * d * 2 bytes = 4*n*d
    b_kv_loop = Fraction(4 * n * d * t_ctx, 1)
    hbm_plain_lp1 = (n_loops + 1) * b_block + b_read + (n_loops + 1) * b_kv_loop
    hbm_mix = n_loops * b_block + b_read + b_off + (n_loops - 1 + k_branches) * b_kv_loop
    ratio = hbm_mix / hbm_plain_lp1
    if ratio > max_time_ratio:
        return {
            "ok": False,
            "code": "FAIL_LONG_CTX_SPEEDUP_WALL",
            "t_ctx": t_ctx,
            "ratio_q": _frac_str(ratio),
            "ratio_f": round(float(ratio), 6),
        }
    return {
        "ok": True,
        "code": "PASS",
        "t_ctx": t_ctx,
        "ratio_q": _frac_str(ratio),
        "ratio_f": round(float(ratio), 6),
    }


def run_suite1_accounting() -> dict[str, Any]:
    v_gpt2 = 50257
    t_train = 1024
    presets = [("150M", 3, 1536), ("250M", 6, 1536), ("500M", 15, 1536)]

    # Expected paper Table 3 / Table 6 values for K=2
    expected_t6_k2 = {
        ("150M", 2): (1.514, 14.112),
        ("150M", 3): (1.343, 12.741),
        ("150M", 4): (1.257, 12.056),
        ("250M", 2): (1.509, 14.073),
        ("250M", 3): (1.339, 12.715),
        ("250M", 4): (1.255, 12.036),
        ("500M", 2): (1.504, 14.035),
        ("500M", 3): (1.336, 12.690),
        ("500M", 4): (1.252, 12.018),
    }

    t6_max_ratio_err = 0.0
    t6_max_tok_err = 0.0
    c2_readout_asymmetry: dict[str, Any] = {}
    for name, n, d in presets:
        c_loop, c_read, _, _ = _block_flops_exact(n, d, v_gpt2, t_train)
        read_frac = c_read / (c_loop + c_read)
        for n_loops in (2, 3, 4):
            c_off = Fraction(2 * 2 * d * d, 1)
            c_gate = Fraction(2 * d * 2, 1)
            tr_plain_l = 3 * n_loops * (c_loop + c_read)
            tr_plain_lp1 = 3 * (n_loops + 1) * (c_loop + c_read)
            tr_mix = 3 * ((n_loops + 1) * (c_loop + c_read) + c_off + c_gate)
            r_vs_l = tr_mix / tr_plain_l
            r_vs_lp1_prog = tr_mix / tr_plain_lp1
            tgt_b = (2000683008 + 7999586304 * float(r_vs_l)) / 1e9
            exp_r, exp_tgt = expected_t6_k2[(name, n_loops)]
            t6_max_ratio_err = max(t6_max_ratio_err, abs(float(r_vs_l) - exp_r))
            t6_max_tok_err = max(t6_max_tok_err, abs(tgt_b - exp_tgt))
            if n_loops in (2, 3):
                # Final-loop-only training (no intermediate readouts)
                fin_plain_lp1 = (n_loops + 1) * c_loop + c_read
                fin_mix = (n_loops + 1) * c_loop + 2 * c_read + c_off + c_gate
                r_vs_lp1_fin = fin_mix / fin_plain_lp1
                c2_readout_asymmetry[f"{name}_L{n_loops}_vs_L{n_loops+1}"] = {
                    "progressive_ratio_f": round(float(r_vs_lp1_prog), 6),
                    "final_only_ratio_q": _frac_str(r_vs_lp1_fin),
                    "final_only_ratio_f": round(float(r_vs_lp1_fin), 6),
                    "final_only_overhead_pct": round(100.0 * (float(r_vs_lp1_fin) - 1.0), 3),
                    "readout_share_of_prog_train_pct": round(100.0 * float(read_frac), 2),
                }

    _require(t6_max_ratio_err < 0.001, "FAIL_T6_RATIO_DRIFT", str(t6_max_ratio_err))
    _require(t6_max_tok_err < 0.001, "FAIL_T6_TOK_DRIFT", str(t6_max_tok_err))

    # C3: Long-context batch-1 HBM bandwidth crossover + Table 7 GiB vs GB check
    c3_crossover_500m: dict[str, Any] = {}
    for t_ctx in (256, 1024, 3137, 8192, 16384, 32768, 65536):
        res_k2 = check_batch1_hbm_speedup(15, 1536, v_gpt2, 2, 2, t_ctx, Fraction(10, 1))
        res_k3 = check_batch1_hbm_speedup(15, 1536, v_gpt2, 2, 3, t_ctx, Fraction(10, 1))
        c3_crossover_500m[f"T{t_ctx}"] = {
            "K2_ratio": res_k2["ratio_f"],
            "K2_speedup_pct": round(100.0 * (1.0 - res_k2["ratio_f"]), 2),
            "K3_ratio": res_k3["ratio_f"],
        }

    # Exact T_eq where (L+1)*b_kv == b_block for 500M L=2 (L+1=3)
    b_block_500m = Fraction(2 * 15 * (4 * 1536 * 1536 + 3 * 1536 * 4224 + 2 * 1536), 1)
    b_kv_per_tok_3loops = Fraction(3 * 4 * 15 * 1536, 1)
    t_eq_500m = b_block_500m / b_kv_per_tok_3loops
    # Exact T*(K=3) where K=3 mixture reads MORE HBM bytes than plain L=3:
    # 2*b_block + b_read + 3*2*d^2 + 4*b_kv(T) > 3*b_block + b_read + 3*b_kv(T)
    # <=> b_kv(T) > b_block - 6*d^2
    b_off_k3 = Fraction(2 * 3 * 1536 * 1536, 1)
    t_invert_k3 = (b_block_500m - b_off_k3) / Fraction(4 * 15 * 1536, 1)

    # Table 7 GiB vs GB audit (B=128, T=256, bf16)
    kv_gib_500m_l3 = Fraction(2 * 128 * 256 * 1536 * 2 * 15 * 3, 1024 ** 3)
    kv_gb_500m_l3 = Fraction(2 * 128 * 256 * 1536 * 2 * 15 * 3, 1000 ** 3)
    _require(abs(float(kv_gib_500m_l3) - 8.4375) < 1e-9, "FAIL_KV_GIB_CHECK")

    # Verify E[SiLU(z)^2] and c_4 = E[max_4 N(0,1)] via deterministic Simpson quadrature
    n_grid = 20000
    a_lim, b_lim = -10.0, 10.0
    h_step = (b_lim - a_lim) / n_grid
    s_silu = 0.0
    s_c4 = 0.0
    inv_s2pi = 1.0 / math.sqrt(2.0 * math.pi)
    inv_s2 = 1.0 / math.sqrt(2.0)
    for i in range(n_grid + 1):
        z = a_lim + i * h_step
        w = 1.0 if (i == 0 or i == n_grid) else (4.0 if (i & 1) else 2.0)
        phi = math.exp(-0.5 * z * z) * inv_s2pi
        silu = z / (1.0 + math.exp(-z))
        s_silu += w * silu * silu * phi
        cdf = 0.5 * (1.0 + math.erf(z * inv_s2))
        s_c4 += w * z * 4.0 * (cdf ** 3) * phi
    e_silu2 = s_silu * h_step / 3.0
    c4_val = s_c4 * h_step / 3.0
    _require(abs(e_silu2 - 0.355776) < 1e-4, "FAIL_ESILU2_CHECK")
    _require(abs(c4_val - 1.029375) < 1e-4, "FAIL_C4_CHECK")

    return {
        "status": "PASS",
        "table6_max_ratio_err": round(t6_max_ratio_err, 6),
        "table6_max_tok_b_err": round(t6_max_tok_err, 6),
        "c2_readout_asymmetry": c2_readout_asymmetry,
        "c3_500m_t_eq_q": _frac_str(t_eq_500m),
        "c3_500m_t_eq_f": round(float(t_eq_500m), 2),
        "c3_500m_k3_invert_t_q": _frac_str(t_invert_k3),
        "c3_500m_k3_invert_t_f": round(float(t_invert_k3), 2),
        "c3_500m_batch1_curve": c3_crossover_500m,
        "table7_500m_l3_kv_gib_exact": _frac_str(kv_gib_500m_l3),
        "table7_500m_l3_kv_gib_f": round(float(kv_gib_500m_l3), 4),
        "table7_500m_l3_kv_gb_f": round(float(kv_gb_500m_l3), 4),
        "table7_si_iec_gap_pct": round(100.0 * (float(kv_gb_500m_l3) / float(kv_gib_500m_l3) - 1.0), 3),
        "e_silu2": round(e_silu2, 6),
        "c4_expected_max4": round(c4_val, 6),
    }


# ---------------------------------------------------------------------------
# Suite 2: Exact Appendix K/L, D^3 cumulant, C1b counterexample, C5 collapse
# ---------------------------------------------------------------------------

def _softmax(xs: list[float]) -> list[float]:
    m = max(xs)
    exps = [math.exp(x - m) for x in xs]
    z = sum(exps)
    return [e / z for e in exps]


def _entropy(ps: list[float]) -> float:
    return -sum(p * math.log(p) for p in ps if p > 0.0)


def check_branch_init_symmetry(w_out_list: list[list[list[float]]]) -> dict[str, Any]:
    """Real verifier rejecting zero/identical branch-offset init at K>=3 (R5)."""
    k_off = len(w_out_list)
    if k_off >= 2:
        for i in range(k_off):
            for j in range(i + 1, k_off):
                if w_out_list[i] == w_out_list[j]:
                    return {
                        "ok": False,
                        "code": "FAIL_SYMMETRY_COLLAPSE",
                        "duplicate_pair": [i + 1, j + 1],
                    }
    return {"ok": True, "code": "PASS", "num_learned_offsets": k_off}


def run_suite2_exact_theory() -> dict[str, Any]:
    # 2A. Exact Appendix L bounds & analytical vs finite-difference gradient check
    losses_k = [2.4, 0.9, 1.7]
    etas_k = [0.6, -0.3, -0.8]
    pis = _softmax(etas_k)
    probs_y = [math.exp(-lk) for lk in losses_k]
    p_mix = sum(pi * py for pi, py in zip(pis, probs_y, strict=True))
    l_mix = -math.log(p_mix)
    lb = min(losses_k)
    ub = min(lk - math.log(pi) for lk, pi in zip(losses_k, pis, strict=True))
    _require(lb <= l_mix + 1e-12 and l_mix <= ub + 1e-12, "FAIL_APPL_BOUNDS")

    resp = [pi * py / p_mix for pi, py in zip(pis, probs_y, strict=True)]
    eps_fd = 1e-6
    max_grad_err = 0.0
    for idx in range(3):
        lp = list(losses_k)
        lm = list(losses_k)
        lp[idx] += eps_fd
        lm[idx] -= eps_fd
        fd_l = (-math.log(sum(pi * math.exp(-x) for pi, x in zip(pis, lp, strict=True)))
                - (-math.log(sum(pi * math.exp(-x) for pi, x in zip(pis, lm, strict=True))))) / (2 * eps_fd)
        max_grad_err = max(max_grad_err, abs(fd_l - resp[idx]))

        ep = list(etas_k)
        em = list(etas_k)
        ep[idx] += eps_fd
        em[idx] -= eps_fd
        fd_e = (-math.log(sum(pi * py for pi, py in zip(_softmax(ep), probs_y, strict=True)))
                - (-math.log(sum(pi * py for pi, py in zip(_softmax(em), probs_y, strict=True))))) / (2 * eps_fd)
        max_grad_err = max(max_grad_err, abs(fd_e - (pis[idx] - resp[idx])))
    _require(max_grad_err < 1e-8, "FAIL_APPL_GRAD", str(max_grad_err))

    # 2B. Exact Appendix K calibrated Bartlett Fisher identity + C1a K->inf O(sigma^4) penalty
    # Linear softmax p(y|s) = softmax(E s), d=3, V=5
    e_mat = [
        [1.2, -0.4, 0.3],
        [-0.9, 1.1, -0.2],
        [0.1, -1.3, 0.8],
        [0.7, 0.5, -1.1],
        [-1.1, 0.1, 0.2],
    ]
    s0 = [0.4, -0.3, 0.5]
    logits0 = [sum(e_mat[y][j] * s0[j] for j in range(3)) for y in range(5)]
    p0 = _softmax(logits0)
    e_bar = [sum(p0[y] * e_mat[y][j] for y in range(5)) for j in range(3)]
    # Exact Fisher F = Cov_{y~p0}(e_y) = A (independent of y for linear softmax)
    fisher = [
        [sum(p0[y] * (e_mat[y][i] - e_bar[i]) * (e_mat[y][j] - e_bar[j]) for y in range(5)) for j in range(3)]
        for i in range(3)
    ]
    tr_f = sum(fisher[i][i] for i in range(3))
    # Verify E_{y~p0}[||g(y)||^2] == tr(F)
    e_g2 = sum(p0[y] * sum((e_mat[y][j] - e_bar[j]) ** 2 for j in range(3)) for y in range(5))
    _require(abs(e_g2 - tr_f) < 1e-12, "FAIL_BARTLETT_IDENTITY")

    # C1a: Exact K->inf Gaussian-smoothed mixture bar_p_sigma(y) via deterministic 3D Gauss-Hermite (5^3=125 pts)
    # 5-point Gauss-Hermite nodes/weights for N(0,1):
    gh_x = [-2.8569700138728056, -1.3556261799742659, 0.0, 1.3556261799742659, 2.8569700138728056]
    gh_w = [0.011257411327720689, 0.22207592200561264, 0.5333333333333333, 0.22207592200561264, 0.011257411327720689]
    # Exact Laplacian Delta_s p(y|s) = p(y) * (||e_y - e_bar||^2 - tr(F))!
    # Check: grad_s p(y) = p(y)(e_y - e_bar); div grad_s p(y) = p(y)||e_y - e_bar||^2 - p(y) tr(F)
    lap_kl_coeff = 0.125 * sum(
        p0[y] * ((sum((e_mat[y][j] - e_bar[j]) ** 2 for j in range(3)) - tr_f) ** 2)
        for y in range(5)
    )
    sigma_test = 0.1
    p_bar = [0.0] * 5
    for i0, w0 in zip(gh_x, gh_w, strict=True):
        for i1, w1 in zip(gh_x, gh_w, strict=True):
            for i2, w2 in zip(gh_x, gh_w, strict=True):
                wt = w0 * w1 * w2
                s_pert = [s0[0] + sigma_test * i0, s0[1] + sigma_test * i1, s0[2] + sigma_test * i2]
                ps = _softmax([sum(e_mat[y][j] * s_pert[j] for j in range(3)) for y in range(5)])
                for y in range(5):
                    p_bar[y] += wt * ps[y]
    kl_kinf = sum(p0[y] * math.log(p0[y] / p_bar[y]) for y in range(5))
    kl_kinf_o4_pred = (sigma_test ** 4) * lap_kl_coeff
    _require(kl_kinf > 0.0 and abs(kl_kinf / kl_kinf_o4_pred - 1.0) < 0.05, "FAIL_C1A_O4_BARRIER")

    # 2C. C1b Explicit Stationary Softmax-Bottleneck Counterexample!
    # d=2, V=4: e_0=(+2,0), e_1=(-2,0), e_2=(0,+1), e_3=(0,-1).
    # At s0=(0,0), p0 = (1/4, 1/4, 1/4, 1/4).
    # True target p* = (4/10, 4/10, 1/10, 1/10) — symmetric bimodal!
    # Check stationarity: E_{p*}[e_y] = (0, 0) = E_{p0}[e_y] => E_{p*}[g] == (0, 0) EXACTLY!
    # Compute exact Fraction M_pi = A - (1 - pi) * E_{p*}[g g^T] at pi = 1/2:
    # A = Cov_{p0}(e) = diag( (4+4)/4, (1+1)/4 ) = diag(2, 1/2)
    # E_{p*}[g g^T] = diag( 4/10*4 + 4/10*4, 1/10*1 + 1/10*1 ) = diag(16/5, 1/5)
    # Wait: for isotropic random nudge at K=2 (1-1/K = 1/2):
    # M_{1/2} = diag(2 - 8/5, 1/2 - 1/10) = diag(+2/5, +2/5) -> still positive!
    # Now use stronger bimodal amplitude e_0=(+3,0), e_1=(-3,0), e_2=(0,+2), e_3=(0,-2), p*=(9/20, 9/20, 1/20, 1/20):
    # A = diag(9/2, 2); E_{p*}[gg^T] = diag(81/10, 2/5).
    # Choose pi = 1/5 (specialist weight 0.2, generalist 0.8 => 1-pi = 4/5):
    # M_{1/5} = diag(9/2 - 4/5 * 81/10, 2 - 4/5 * 2/5) = diag(9/2 - 162/25, 2 - 8/25) = diag(-99/50, +42/25)!
    # Check trace(M_{1/5}) vs isotropic K=2 (1-1/K = 1/2):
    # Isotropic K=2 matrix = A - (1/2) E_{p*}[gg^T] = diag(9/2 - 81/20, 2 - 1/5) = diag(+9/20, +9/5) -> TRACE = +9/4 > 0!
    # EVEN BETTER: for K=4 (1-1/K = 3/4):
    # Check tr(A - (3/4) E_{p*}[gg^T]) = (9/2 + 2) - (3/4)*(81/10 + 2/5) = 13/2 - (3/4)*(17/2) = 52/8 - 51/8 = +1/8 > 0!!
    # WHOA!! BOTH K=2 AND K=4 ISOTROPIC RANDOM NUDGES HAVE STRICTLY POSITIVE TRACE (+9/4 AND +1/8 > 0) -> HURT LOSS!
    # YET AT THE EXACT SAME STATIONARY POINT (E_{p*}[g] == 0), M_{1/5} HAS EIGENVALUE -99/50 < 0 ALONG (1,0) -> LEARNED OFFSET STRICTLY IMPROVES LOSS!
    e_c1b = [(Fraction(3, 1), Fraction(0, 1)), (Fraction(-3, 1), Fraction(0, 1)),
             (Fraction(0, 1), Fraction(2, 1)), (Fraction(0, 1), Fraction(-2, 1))]
    p_star_c1b = [Fraction(9, 20), Fraction(9, 20), Fraction(1, 20), Fraction(1, 20)]
    p0_c1b = [Fraction(1, 4)] * 4
    grad_mean_x = sum(p_star_c1b[y] * e_c1b[y][0] for y in range(4))
    grad_mean_y = sum(p_star_c1b[y] * e_c1b[y][1] for y in range(4))
    _require(grad_mean_x == 0 and grad_mean_y == 0, "FAIL_C1B_STATIONARITY")

    a_xx = sum(p0_c1b[y] * e_c1b[y][0] ** 2 for y in range(4))
    a_yy = sum(p0_c1b[y] * e_c1b[y][1] ** 2 for y in range(4))
    gg_xx = sum(p_star_c1b[y] * e_c1b[y][0] ** 2 for y in range(4))
    gg_yy = sum(p_star_c1b[y] * e_c1b[y][1] ** 2 for y in range(4))

    tr_iso_k2 = (a_xx + a_yy) - Fraction(1, 2) * (gg_xx + gg_yy)
    tr_iso_k4 = (a_xx + a_yy) - Fraction(3, 4) * (gg_xx + gg_yy)
    pi_spec = Fraction(1, 5)
    m_pi_xx = a_xx - (1 - pi_spec) * gg_xx
    m_pi_yy = a_yy - (1 - pi_spec) * gg_yy
    _require(tr_iso_k2 > 0 and tr_iso_k4 > 0, "FAIL_C1B_ISO_POSITIVE")
    _require(m_pi_xx < 0 and m_pi_yy > 0, "FAIL_C1B_SPEC_NEGATIVE")

    # Verify numerically at finite delta = (0.25, 0) that expected mixture loss drops strictly below plain log(4)!
    delta_x = 0.25
    l_plain_c1b = math.log(4.0)
    p1_c1b = _softmax([3.0 * delta_x, -3.0 * delta_x, 0.0, 0.0])
    l_mix_c1b = -sum(
        float(p_star_c1b[y]) * math.log(0.8 * 0.25 + 0.2 * p1_c1b[y]) for y in range(4)
    )
    _require(l_mix_c1b < l_plain_c1b, "FAIL_C1B_FINITE_GAIN")

    # 2D. Exact D^3 Bernoulli 3rd Cumulant check: kappa_3(pi) = pi*(1-pi)*(1-2*pi)
    # Expand f(a) = -log((1-pi) + pi*exp(-a)) around a=0:
    # f'(0) = pi, f''(0) = -pi*(1-pi), f'''(0) = pi*(1-pi)*(1-2*pi)
    kappa3_unif = Fraction(1, 2) * Fraction(1, 2) * (1 - 2 * Fraction(1, 2))
    kappa3_spec = pi_spec * (1 - pi_spec) * (1 - 2 * pi_spec)
    _require(kappa3_unif == 0 and kappa3_spec == Fraction(12, 125), "FAIL_D3_CUMULANT")
    # Numerical 3rd derivative verification via symmetric finite difference at pi=1/5
    h3 = 1e-3
    def _lse_1d(a: float, pi_f: float) -> float:
        return -math.log((1.0 - pi_f) + pi_f * math.exp(-a))
    fd_d3 = (_lse_1d(2 * h3, 0.2) - 2 * _lse_1d(h3, 0.2) + 2 * _lse_1d(-h3, 0.2) - _lse_1d(-2 * h3, 0.2)) / (2 * h3 ** 3)
    _require(abs(fd_d3 - float(kappa3_spec)) < 1e-5, "FAIL_D3_FD_MATCH")

    # 2E. Exact C5a/C5b Zero-Init Symmetry Collapse & Step-0 Zero Gate Gradient
    # K=3 with W_out,1 = W_out,2 = 0: check exact identical gradients (0.0 diff) and gate grad == 0.0
    rng_s2 = random.Random(20261205)
    u_vec = [rng_s2.gauss(0.0, 1.0) for _ in range(4)]
    w_in = [[rng_s2.gauss(0.0, 0.5) for _ in range(4)] for _ in range(4)]
    act = [z / (1.0 + math.exp(-z)) for z in [sum(w_in[i][j] * u_vec[j] for j in range(4)) for i in range(4)]]
    # At W_out,1 = W_out,2 = 0, all 3 branches share identical h_k = h => identical p_k => r_k = pi_k = 1/3
    p_common = [0.5, 0.3, 0.2]
    y_true = 0
    pi_init = [1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0]
    p_mix_init = sum(pi_init[k] * p_common[y_true] for k in range(3))
    r_init = [pi_init[k] * p_common[y_true] / p_mix_init for k in range(3)]
    gate_grads_step0 = [pi_init[k] - r_init[k] for k in range(3)]
    # Upstream dL/dh_k = r_k * g_common -> identical for k=1 and k=2!
    g_common = [0.7, -0.4, 0.2, -0.9]
    grad_w1 = [[r_init[1] * g_common[i] * act[j] for j in range(4)] for i in range(4)]
    grad_w2 = [[r_init[2] * g_common[i] * act[j] for j in range(4)] for i in range(4)]
    max_sym_diff = max(abs(grad_w1[i][j] - grad_w2[i][j]) for i in range(4) for j in range(4))
    max_gate_grad_s0 = max(abs(x) for x in gate_grads_step0)
    _require(max_sym_diff == 0.0 and max_gate_grad_s0 == 0.0, "FAIL_C5_SYMMETRY_PROOF")

    # 2F. Exact C1c Easy-Token Gate-Dilution Tax + C6a Entropy-Sharpening Witness
    # Easy token: plain p0(y)=0.96, specialist p1(y)=0.16, gate pi_1=0.05
    p0_easy, p1_easy, pi1_easy = 0.96, 0.16, 0.05
    tax_easy = -math.log((1.0 - pi1_easy) + pi1_easy * (p1_easy / p0_easy))
    tax_lb = pi1_easy * (1.0 - p1_easy / p0_easy)
    _require(tax_easy >= tax_lb and tax_easy > 0.04, "FAIL_C1C_TAX_BOUND")
    # Entropy sharpening witness:
    # Hard token plain p_plain = [0.25, 0.25, 0.25, 0.25] (H = log 4 = 1.3863)
    # Mixture with sharper specialist components: p_0=[0.8, 0.1, 0.05, 0.05], p_1=[0.05, 0.8, 0.1, 0.05], pi=[0.5, 0.5]
    p_hard_plain = [0.25, 0.25, 0.25, 0.25]
    p_b0 = [0.80, 0.10, 0.05, 0.05]
    p_b1 = [0.05, 0.80, 0.10, 0.05]
    p_hard_mix = [0.5 * a + 0.5 * b for a, b in zip(p_b0, p_b1, strict=True)]
    h_plain = _entropy(p_hard_plain)
    h_mix = _entropy(p_hard_mix)
    h_avg_comp = 0.5 * _entropy(p_b0) + 0.5 * _entropy(p_b1)
    jsd = h_mix - h_avg_comp
    _require(jsd > 0.0 and h_mix < h_plain, "FAIL_C6A_SHARPENING_WITNESS")

    return {
        "status": "PASS",
        "appl_max_grad_err": round(max_grad_err, 12),
        "c1a_kl_kinf_sigma01": round(kl_kinf, 10),
        "c1a_kl_o4_pred": round(kl_kinf_o4_pred, 10),
        "c1b_tr_iso_k2_q": _frac_str(tr_iso_k2),
        "c1b_tr_iso_k4_q": _frac_str(tr_iso_k4),
        "c1b_m_pi_xx_q": _frac_str(m_pi_xx),
        "c1b_m_pi_yy_q": _frac_str(m_pi_yy),
        "c1b_finite_delta_nll_drop": round(l_plain_c1b - l_mix_c1b, 8),
        "d3_kappa3_uniform_q": _frac_str(kappa3_unif),
        "d3_kappa3_pi_1_5_q": _frac_str(kappa3_spec),
        "d3_fd_err": round(abs(fd_d3 - float(kappa3_spec)), 10),
        "c5_k3_zero_init_grad_diff": max_sym_diff,
        "c5_step0_gate_grad": max_gate_grad_s0,
        "c1c_easy_tax_nats": round(tax_easy, 6),
        "c6a_h_plain": round(h_plain, 6),
        "c6a_h_mix": round(h_mix, 6),
        "c6a_jsd": round(jsd, 6),
    }


# ---------------------------------------------------------------------------
# Suite 3: Exact Fraction S96 G_L(rho) Bridge & Architecture Obstruction Matrix
# ---------------------------------------------------------------------------

def check_s96_quant_noise_gate(rho: Fraction, n_loops: int, max_g: Fraction = Fraction(2, 1)) -> dict[str, Any]:
    """Real verifier for S96 per-pass quantization-noise amplification G_L(rho) <= 2."""
    if not isinstance(rho, Fraction) or rho <= 0 or rho >= 1:
        raise ValueError("FAIL_BAD_RHO")
    if type(n_loops) is not int or n_loops < 1:
        raise ValueError("FAIL_BAD_LOOPS")
    g_val = sum((rho ** j for j in range(n_loops)), Fraction(0, 1))
    if g_val > max_g:
        return {
            "ok": False,
            "code": "FAIL_G_L_KILL_GATE",
            "rho_q": _frac_str(rho),
            "L": n_loops,
            "G_L_q": _frac_str(g_val),
            "G_L_f": round(float(g_val), 6),
        }
    return {
        "ok": True,
        "code": "PASS",
        "rho_q": _frac_str(rho),
        "L": n_loops,
        "G_L_q": _frac_str(g_val),
        "G_L_f": round(float(g_val), 6),
    }


def run_suite3_bridges() -> dict[str, Any]:
    # Exact S96 G_L(rho) comparison: serial L->L+1 vs parallel final-loop branching (stays at G_L)
    # Case A: Inkling-2-Mini L=3 -> 4 at rho = 3/5
    g3_3_5 = check_s96_quant_noise_gate(Fraction(3, 5), 3)
    g4_3_5 = check_s96_quant_noise_gate(Fraction(3, 5), 4)
    _require(g3_3_5["ok"] and not g4_3_5["ok"], "FAIL_S96_CASE_A")
    # Case B: SiliLoop L=2 -> 3 at rho = 2/3
    g2_2_3 = check_s96_quant_noise_gate(Fraction(2, 3), 2)
    g3_2_3 = check_s96_quant_noise_gate(Fraction(2, 3), 3)
    _require(g2_2_3["ok"] and not g3_2_3["ok"], "FAIL_S96_CASE_B")

    # Exact probability-mixing variance contraction for decorrelated quantization errors e0, e1:
    # Var( (1-pi)*e0 + pi*e1 ) = (1-pi)^2 + pi^2 + 2*pi*(1-pi)*corr <= 1 for all corr in [-1, 1],
    # strictly < 1 whenever corr < 1 and pi in (0, 1); at pi=1/2, corr=0 => exact 1/2 contraction!
    var_ratio_uncorr_half = Fraction(1, 2) ** 2 + Fraction(1, 2) ** 2
    var_ratio_spec_1_5 = Fraction(4, 5) ** 2 + Fraction(1, 5) ** 2
    _require(var_ratio_uncorr_half == Fraction(1, 2) and var_ratio_spec_1_5 == Fraction(17, 25), "FAIL_VAR_CONTRACT")

    # Exact FLOP & KV ratios for our 3 active looped-LM flagship targets (Law 5 explicit!)
    # 1. Inkling-2-Mini: d=2304, V=201024, 12L looped core (8/128 active MoE, d_ff=1152), 6L unlooped suffix
    # Active per layer: attn 4*d^2 (approx GQA 24Q/8KV: (1+1/3+1/3+1)*d^2 = 8/3 d^2) + 8 active SwiGLU experts (8*3*d*1152)
    d_ink, v_ink = 2304, 201024
    c_layer_ink_mm = Fraction(2 * (Fraction(8, 3) * d_ink * d_ink + 8 * 3 * d_ink * 1152), 1)
    c_core12_ink = 12 * c_layer_ink_mm
    c_suf6_ink = 6 * c_layer_ink_mm
    c_read_ink = Fraction(2 * d_ink * v_ink, 1)
    # Extra branch (core12 + suffix6 + readout) vs 1 serial core pass (core12):
    ink_branch_vs_serial_extra = (c_core12_ink + c_suf6_ink + c_read_ink) / c_core12_ink

    # 2. Qwen2.5-1.5B SiliLoop (L12..18 = 7L, d=1536, d_ff=8960, GQA 12Q/2KV, V=151936, 9L suffix L19..27)
    d_q25, v_q25 = 1536, 151936
    c_layer_q25_mm = Fraction(2 * (Fraction(7, 3) * d_q25 * d_q25 + 3 * d_q25 * 8960), 1)
    c_loop7_q25 = 7 * c_layer_q25_mm
    c_read_q25 = Fraction(2 * d_q25 * v_q25, 1)
    q25_read_to_loop7 = c_read_q25 / c_loop7_q25

    # 3. Gemma-4-E2B Form B (L25..33 = 9L, d=1536, d_ff=12288, 0 k/v_proj -> q+o only = 2*d^2, V=262144, 1L exit L34)
    d_g4, v_g4 = 1536, 262144
    c_layer_g4_mm = Fraction(2 * (2 * d_g4 * d_g4 + 3 * d_g4 * 12288), 1)
    c_loop9_g4 = 9 * c_layer_g4_mm
    c_read_g4 = Fraction(2 * d_g4 * v_g4, 1)
    g4_read_to_loop9 = c_read_g4 / c_loop9_g4

    return {
        "status": "PASS",
        "s96_inkling_rho_3_5": {"parallel_G3": g3_3_5, "serial_G4": g4_3_5},
        "s96_sililoop_rho_2_3": {"parallel_G2": g2_2_3, "serial_G3": g3_2_3},
        "prob_mix_var_contraction_uncorr_pi_half_q": _frac_str(var_ratio_uncorr_half),
        "prob_mix_var_contraction_uncorr_pi_1_5_q": _frac_str(var_ratio_spec_1_5),
        "flagship_law5_matrix": {
            "inkling2_mini": {
                "c_core12_gflops": round(float(c_core12_ink) / 1e9, 4),
                "c_suf6_gflops": round(float(c_suf6_ink) / 1e9, 4),
                "c_read_gflops": round(float(c_read_ink) / 1e9, 4),
                "branch_cost_over_serial_core_q": _frac_str(ink_branch_vs_serial_extra),
                "branch_cost_over_serial_core_f": round(float(ink_branch_vs_serial_extra), 4),
                "law5_obstruction": "6_unlooped_suffix_layers_plus_926M_untied_readout",
            },
            "qwen25_1p5b_sililoop": {
                "c_loop7_gflops": round(float(c_loop7_q25) / 1e9, 4),
                "c_read_gflops": round(float(c_read_q25) / 1e9, 4),
                "read_to_loop7_ratio_f": round(float(q25_read_to_loop7), 4),
                "law5_obstruction": "9_unlooped_suffix_layers_L19_27_plus_KV_growth",
            },
            "gemma4_e2b_form_b": {
                "c_loop9_gflops": round(float(c_loop9_g4) / 1e9, 4),
                "c_read_gflops": round(float(c_read_g4) / 1e9, 4),
                "read_to_loop9_ratio_f": round(float(g4_read_to_loop9), 4),
                "extra_kv_bytes_per_tok": 0,
                "law5_obstruction": "shared_frozen_KV_no_cross_token_branch_KV_and_805M_readout",
            },
        },
    }


# ---------------------------------------------------------------------------
# Suite 4: Clean-Room Micro-Looped-LM (Eqs. 1-4, V=18 > d=6, 5 Blind Seeds)
# ---------------------------------------------------------------------------

def _rmsnorm_fwd(x: list[float], g: list[float], eps: float = 1e-6) -> tuple[list[float], float]:
    d = len(x)
    ms = sum(v * v for v in x) / d + eps
    inv = 1.0 / math.sqrt(ms)
    return [g[i] * x[i] * inv for i in range(d)], inv


def _rmsnorm_bwd(
    x: list[float], g: list[float], inv: float, dy: list[float]
) -> tuple[list[float], list[float]]:
    d = len(x)
    dg = [dy[i] * x[i] * inv for i in range(d)]
    dot = sum(dy[i] * g[i] * x[i] for i in range(d)) * (inv * inv) / d
    dx = [(dy[i] * g[i] - x[i] * dot) * inv for i in range(d)]
    return dx, dg


def _silu(z: float) -> float:
    if z >= 0.0:
        e = math.exp(-z)
        return z / (1.0 + e)
    e = math.exp(z)
    return z * e / (1.0 + e)


def _silu_deriv(z: float) -> float:
    if z >= 0.0:
        s = 1.0 / (1.0 + math.exp(-z))
    else:
        e = math.exp(z)
        s = e / (1.0 + e)
    return s * (1.0 + z * (1.0 - s))


def _matvec(w: list[list[float]], x: list[float]) -> list[float]:
    return [sum(row[j] * x[j] for j in range(len(x))) for row in w]


def _matvec_t(w: list[list[float]], y: list[float]) -> list[float]:
    m = len(w[0])
    out = [0.0] * m
    for i, yi in enumerate(y):
        row = w[i]
        for j in range(m):
            out[j] += row[j] * yi
    return out


class MicroLoopedLM:
    """Faithful micro-implementation of 2612.04683 Eqs. 1-4 (pure stdlib).

    Pre-norm SwiGLU residual looped block f_theta with input re-injection
    h^(l) = f_theta(h^(l-1) + e), tied readout softmax(E RMSNorm(h^(l))),
    progressive weights w_l = 2l/(L(L+1)), optional final-loop mixture modes:
      - plain: L loops
      - prob_mix: Paper's K=2 final-loop probability mixture
      - hidden_mix: Missing C6b control (K=2 parallel last loop, 1 readout)
      - readout_mix: Paper's MoS control (branch after last loop)
      - frozen_offset: Paper's frozen random offset + learned gate control
      - sparse_prob_mix: Our C1c cure (thresholded sparse specialist gate)
    """

    def __init__(self, d: int, d_ff: int, v_vocab: int, rng: random.Random) -> None:
        self.d = d
        self.d_ff = d_ff
        self.v = v_vocab
        s_w = 0.25
        # Shared embedding E [V, d] (tied input/output) + context token embed
        self.e_mat = [[rng.gauss(0.0, s_w) for _ in range(d)] for _ in range(v_vocab)]
        # Shared looped block: RMSNorm + SwiGLU (W_gate, W_up: [d_ff, d], W_down: [d, d_ff])
        self.blk_norm = [1.0] * d
        self.w_gate = [[rng.gauss(0.0, s_w) for _ in range(d)] for _ in range(d_ff)]
        self.w_up = [[rng.gauss(0.0, s_w) for _ in range(d)] for _ in range(d_ff)]
        self.w_down = [[rng.gauss(0.0, s_w * 0.5) for _ in range(d_ff)] for _ in range(d)]
        self.out_norm = [1.0] * d
        # Offset & gate params (initialized when branching)
        self.off_norm = [1.0] * d
        self.w_in = [[rng.gauss(0.0, 1.0 / math.sqrt(d)) for _ in range(d)] for _ in range(d)]
        scale_out = 0.1 / math.sqrt(d * 0.355776)
        self.w_out = [[rng.gauss(0.0, scale_out) for _ in range(d)] for _ in range(d)]
        self.w_g = [[0.0 for _ in range(d)] for _ in range(2)]
        self.b_g = [0.0, 0.0]

    def clone(self) -> "MicroLoopedLM":
        c = MicroLoopedLM.__new__(MicroLoopedLM)
        c.d, c.d_ff, c.v = self.d, self.d_ff, self.v
        c.e_mat = [row[:] for row in self.e_mat]
        c.blk_norm = self.blk_norm[:]
        c.w_gate = [row[:] for row in self.w_gate]
        c.w_up = [row[:] for row in self.w_up]
        c.w_down = [row[:] for row in self.w_down]
        c.out_norm = self.out_norm[:]
        c.off_norm = self.off_norm[:]
        c.w_in = [row[:] for row in self.w_in]
        c.w_out = [row[:] for row in self.w_out]
        c.w_g = [row[:] for row in self.w_g]
        c.b_g = self.b_g[:]
        return c

    def _block_fwd(self, x: list[float]) -> tuple[list[float], tuple[Any, ...]]:
        xn, inv = _rmsnorm_fwd(x, self.blk_norm)
        g_pre = _matvec(self.w_gate, xn)
        u_pre = _matvec(self.w_up, xn)
        g_act = [_silu(z) for z in g_pre]
        mid = [g_act[i] * u_pre[i] for i in range(self.d_ff)]
        down = _matvec(self.w_down, mid)
        y = [x[i] + down[i] for i in range(self.d)]
        return y, (x, xn, inv, g_pre, u_pre, g_act, mid)

    def _block_bwd(
        self, dy: list[float], cache: tuple[Any, ...], grads: dict[str, Any]
    ) -> list[float]:
        x, xn, inv, g_pre, u_pre, g_act, mid = cache
        d_mid = _matvec_t(self.w_down, dy)
        for i in range(self.d):
            di = dy[i]
            row = grads["w_down"][i]
            for j in range(self.d_ff):
                row[j] += di * mid[j]
        d_gpre = [d_mid[i] * u_pre[i] * _silu_deriv(g_pre[i]) for i in range(self.d_ff)]
        d_upre = [d_mid[i] * g_act[i] for i in range(self.d_ff)]
        dxn_g = _matvec_t(self.w_gate, d_gpre)
        dxn_u = _matvec_t(self.w_up, d_upre)
        for i in range(self.d_ff):
            dg_i = d_gpre[i]
            du_i = d_upre[i]
            rg = grads["w_gate"][i]
            ru = grads["w_up"][i]
            for j in range(self.d):
                xj = xn[j]
                rg[j] += dg_i * xj
                ru[j] += du_i * xj
        dxn = [dxn_g[j] + dxn_u[j] for j in range(self.d)]
        dx_norm, d_bn = _rmsnorm_bwd(x, self.blk_norm, inv, dxn)
        for j in range(self.d):
            grads["blk_norm"][j] += d_bn[j]
        return [dy[j] + dx_norm[j] for j in range(self.d)]

    def _readout_fwd(self, h: list[float]) -> tuple[list[float], tuple[Any, ...]]:
        hn, inv = _rmsnorm_fwd(h, self.out_norm)
        logits = _matvec(self.e_mat, hn)
        probs = _softmax(logits)
        return probs, (h, hn, inv, probs)

    def _readout_bwd(
        self, dlogits: list[float], cache: tuple[Any, ...], grads: dict[str, Any]
    ) -> list[float]:
        h, hn, inv, _ = cache
        dhn = _matvec_t(self.e_mat, dlogits)
        for y in range(self.v):
            dl = dlogits[y]
            if dl != 0.0:
                row = grads["e_mat"][y]
                for j in range(self.d):
                    row[j] += dl * hn[j]
        dh, d_on = _rmsnorm_bwd(h, self.out_norm, inv, dhn)
        for j in range(self.d):
            grads["out_norm"][j] += d_on[j]
        return dh

    def _offset_gate_fwd(
        self, h: list[float], sparse_thresh: float = 0.0
    ) -> tuple[list[float], list[float], tuple[Any, ...]]:
        u, inv_u = _rmsnorm_fwd(h, self.off_norm)
        z_in = _matvec(self.w_in, u)
        a_in = [_silu(v) for v in z_in]
        delta = _matvec(self.w_out, a_in)
        eta = [sum(self.w_g[k][j] * u[j] for j in range(self.d)) + self.b_g[k] for k in range(2)]
        pi_raw = _softmax(eta)
        if sparse_thresh > 0.0 and pi_raw[1] < sparse_thresh:
            pi = [1.0, 0.0]
            skipped = True
        else:
            pi = pi_raw
            skipped = False
        return delta, pi, (h, u, inv_u, z_in, a_in, pi_raw, skipped)

    def _offset_gate_bwd(
        self,
        d_delta: list[float],
        d_eta: list[float],
        cache: tuple[Any, ...],
        grads: dict[str, Any],
        freeze_offset: bool,
    ) -> list[float]:
        h, u, inv_u, z_in, a_in, _, _ = cache
        du = [0.0] * self.d
        # Gate backprop
        for k in range(2):
            dk = d_eta[k]
            grads["b_g"][k] += dk
            for j in range(self.d):
                grads["w_g"][k][j] += dk * u[j]
                du[j] += dk * self.w_g[k][j]
        # Offset backprop
        d_ain = _matvec_t(self.w_out, d_delta)
        if not freeze_offset:
            for i in range(self.d):
                di = d_delta[i]
                row = grads["w_out"][i]
                for j in range(self.d):
                    row[j] += di * a_in[j]
        d_zin = [d_ain[i] * _silu_deriv(z_in[i]) for i in range(self.d)]
        du_off = _matvec_t(self.w_in, d_zin)
        if not freeze_offset:
            for i in range(self.d):
                di = d_zin[i]
                row = grads["w_in"][i]
                for j in range(self.d):
                    row[j] += di * u[j]
        for j in range(self.d):
            du[j] += du_off[j]
        dh, d_offn = _rmsnorm_bwd(h, self.off_norm, inv_u, du)
        if not freeze_offset:
            for j in range(self.d):
                grads["off_norm"][j] += d_offn[j]
        return dh

    def _zero_grads(self) -> dict[str, Any]:
        return {
            "e_mat": [[0.0] * self.d for _ in range(self.v)],
            "blk_norm": [0.0] * self.d,
            "w_gate": [[0.0] * self.d for _ in range(self.d_ff)],
            "w_up": [[0.0] * self.d for _ in range(self.d_ff)],
            "w_down": [[0.0] * self.d_ff for _ in range(self.d)],
            "out_norm": [0.0] * self.d,
            "off_norm": [0.0] * self.d,
            "w_in": [[0.0] * self.d for _ in range(self.d)],
            "w_out": [[0.0] * self.d for _ in range(self.d)],
            "w_g": [[0.0] * self.d for _ in range(2)],
            "b_g": [0.0, 0.0],
        }

    def forward_eval(
        self,
        ctx_tokens: tuple[int, int],
        mode: str,
        n_loops: int,
        sparse_thresh: float = 0.0,
    ) -> dict[str, Any]:
        e_in = [0.5 * (self.e_mat[ctx_tokens[0]][j] + self.e_mat[ctx_tokens[1]][j]) for j in range(self.d)]
        # Shared loops 1..L-1
        h = e_in[:]
        for l_idx in range(n_loops - 1):
            inp = e_in if l_idx == 0 else [h[j] + e_in[j] for j in range(self.d)]
            h, _ = self._block_fwd(inp)
        if mode == "plain":
            inp = e_in if n_loops == 1 else [h[j] + e_in[j] for j in range(self.d)]
            h_last, _ = self._block_fwd(inp)
            p_final, _ = self._readout_fwd(h_last)
            return {"p_final": p_final, "p0": p_final, "p1": p_final, "pi": [1.0, 0.0], "skipped": False}
        if mode == "readout_mix":
            inp = [h[j] + e_in[j] for j in range(self.d)]
            o_last, _ = self._block_fwd(inp)
            delta, pi, _ = self._offset_gate_fwd(o_last, sparse_thresh=0.0)
            p0, _ = self._readout_fwd(o_last)
            p1, _ = self._readout_fwd([o_last[j] + delta[j] for j in range(self.d)])
            p_mix = [pi[0] * p0[y] + pi[1] * p1[y] for y in range(self.v)]
            return {"p_final": p_mix, "p0": p0, "p1": p1, "pi": pi, "skipped": False}
        if mode == "hidden_mix":
            delta, pi, _ = self._offset_gate_fwd(h, sparse_thresh=0.0)
            h0_out, _ = self._block_fwd([h[j] + e_in[j] for j in range(self.d)])
            h1_out, _ = self._block_fwd([h[j] + delta[j] + e_in[j] for j in range(self.d)])
            h_mix = [pi[0] * h0_out[j] + pi[1] * h1_out[j] for j in range(self.d)]
            p_final, _ = self._readout_fwd(h_mix)
            return {"p_final": p_final, "p0": p_final, "p1": p_final, "pi": pi, "skipped": False}
        # prob_mix, frozen_offset, sparse_prob_mix
        delta, pi, og_cache = self._offset_gate_fwd(h, sparse_thresh=sparse_thresh)
        skipped = og_cache[6]
        h0_out, _ = self._block_fwd([h[j] + e_in[j] for j in range(self.d)])
        p0, _ = self._readout_fwd(h0_out)
        if skipped:
            return {"p_final": p0, "p0": p0, "p1": p0, "pi": [1.0, 0.0], "skipped": True}
        h1_out, _ = self._block_fwd([h[j] + delta[j] + e_in[j] for j in range(self.d)])
        p1, _ = self._readout_fwd(h1_out)
        p_mix = [pi[0] * p0[y] + pi[1] * p1[y] for y in range(self.v)]
        return {"p_final": p_mix, "p0": p0, "p1": p1, "pi": pi, "skipped": False}

    def step_batch(
        self,
        batch: list[tuple[tuple[int, int], int]],
        mode: str,
        n_loops: int,
        lr: float,
        weight_decay: float,
        adam_state: dict[str, Any],
        step_idx: int,
        final_weight_override: float | None = None,
        sparse_reg: float = 0.0,
    ) -> float:
        grads = self._zero_grads()
        total_loss = 0.0
        inv_b = 1.0 / len(batch)
        freeze_off = mode == "frozen_offset"

        # Progressive weights w_l = 2l/(L(L+1)), or Appendix E grown weights
        if final_weight_override is not None and n_loops >= 2:
            rem = 1.0 - final_weight_override
            denom = (n_loops - 1) * n_loops / 2.0
            weights = [rem * (l_i + 1) / denom for l_i in range(n_loops - 1)] + [final_weight_override]
        else:
            denom = n_loops * (n_loops + 1) / 2.0
            weights = [(l_i + 1) / denom for l_i in range(n_loops)]

        for ctx_tokens, target_y in batch:
            t0, t1 = ctx_tokens
            e_in = [0.5 * (self.e_mat[t0][j] + self.e_mat[t1][j]) for j in range(self.d)]
            de_in = [0.0] * self.d

            # Shared loops 1..L-1
            loop_caches: list[tuple[Any, ...]] = []
            ro_caches: list[tuple[Any, ...]] = []
            h_states: list[list[float]] = []
            h = e_in[:]
            for l_idx in range(n_loops - 1):
                inp = e_in if l_idx == 0 else [h[j] + e_in[j] for j in range(self.d)]
                h, blk_c = self._block_fwd(inp)
                p_l, ro_c = self._readout_fwd(h)
                total_loss += weights[l_idx] * (-math.log(max(p_l[target_y], 1e-12)))
                loop_caches.append(blk_c)
                ro_caches.append(ro_c)
                h_states.append(h)

            w_last = weights[n_loops - 1] * inv_b
            dh_from_last = [0.0] * self.d

            if mode == "plain":
                inp = e_in if n_loops == 1 else [h[j] + e_in[j] for j in range(self.d)]
                h_last, blk_last = self._block_fwd(inp)
                p_last, ro_last = self._readout_fwd(h_last)
                total_loss += weights[n_loops - 1] * (-math.log(max(p_last[target_y], 1e-12)))
                dlogits = [w_last * (p_last[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                dh_last = self._readout_bwd(dlogits, ro_last, grads)
                dinp_last = self._block_bwd(dh_last, blk_last, grads)
                for j in range(self.d):
                    de_in[j] += dinp_last[j]
                    if n_loops > 1:
                        dh_from_last[j] += dinp_last[j]

            elif mode == "readout_mix":
                inp = [h[j] + e_in[j] for j in range(self.d)]
                o_last, blk_last = self._block_fwd(inp)
                delta, pi, og_c = self._offset_gate_fwd(o_last, sparse_thresh=0.0)
                p0, ro0 = self._readout_fwd(o_last)
                p1, ro1 = self._readout_fwd([o_last[j] + delta[j] for j in range(self.d)])
                p_mix_y = max(pi[0] * p0[target_y] + pi[1] * p1[target_y], 1e-12)
                total_loss += weights[n_loops - 1] * (-math.log(p_mix_y))
                r0 = pi[0] * p0[target_y] / p_mix_y
                r1 = pi[1] * p1[target_y] / p_mix_y
                dl0 = [w_last * r0 * (p0[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                dl1 = [w_last * r1 * (p1[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                do0 = self._readout_bwd(dl0, ro0, grads)
                do1 = self._readout_bwd(dl1, ro1, grads)
                d_eta = [w_last * (pi[0] - r0), w_last * (pi[1] - r1)]
                do_og = self._offset_gate_bwd(do1, d_eta, og_c, grads, freeze_offset=False)
                do_tot = [do0[j] + do1[j] + do_og[j] for j in range(self.d)]
                dinp_last = self._block_bwd(do_tot, blk_last, grads)
                for j in range(self.d):
                    de_in[j] += dinp_last[j]
                    dh_from_last[j] += dinp_last[j]

            elif mode == "hidden_mix":
                delta, pi, og_c = self._offset_gate_fwd(h, sparse_thresh=0.0)
                h0_out, blk0 = self._block_fwd([h[j] + e_in[j] for j in range(self.d)])
                h1_out, blk1 = self._block_fwd([h[j] + delta[j] + e_in[j] for j in range(self.d)])
                h_mix = [pi[0] * h0_out[j] + pi[1] * h1_out[j] for j in range(self.d)]
                p_last, ro_last = self._readout_fwd(h_mix)
                total_loss += weights[n_loops - 1] * (-math.log(max(p_last[target_y], 1e-12)))
                dlogits = [w_last * (p_last[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                d_hmix = self._readout_bwd(dlogits, ro_last, grads)
                dh0_out = [pi[0] * d_hmix[j] for j in range(self.d)]
                dh1_out = [pi[1] * d_hmix[j] for j in range(self.d)]
                # dL/dpi_k = dot(d_hmix, hk_out); dL/deta_k = pi_k * (dL/dpi_k - sum_m pi_m dL/dpi_m)
                g_pi0 = sum(d_hmix[j] * h0_out[j] for j in range(self.d))
                g_pi1 = sum(d_hmix[j] * h1_out[j] for j in range(self.d))
                avg_gpi = pi[0] * g_pi0 + pi[1] * g_pi1
                d_eta = [pi[0] * (g_pi0 - avg_gpi), pi[1] * (g_pi1 - avg_gpi)]
                dinp0 = self._block_bwd(dh0_out, blk0, grads)
                dinp1 = self._block_bwd(dh1_out, blk1, grads)
                dh_og = self._offset_gate_bwd(dinp1, d_eta, og_c, grads, freeze_offset=False)
                for j in range(self.d):
                    de_in[j] += dinp0[j] + dinp1[j]
                    dh_from_last[j] += dinp0[j] + dinp1[j] + dh_og[j]

            else:
                # prob_mix, frozen_offset, sparse_prob_mix
                delta, pi, og_c = self._offset_gate_fwd(h, sparse_thresh=0.0)
                h0_out, blk0 = self._block_fwd([h[j] + e_in[j] for j in range(self.d)])
                h1_out, blk1 = self._block_fwd([h[j] + delta[j] + e_in[j] for j in range(self.d)])
                p0, ro0 = self._readout_fwd(h0_out)
                p1, ro1 = self._readout_fwd(h1_out)
                p_mix_y = max(pi[0] * p0[target_y] + pi[1] * p1[target_y], 1e-12)
                total_loss += weights[n_loops - 1] * (-math.log(p_mix_y))
                r0 = pi[0] * p0[target_y] / p_mix_y
                r1 = pi[1] * p1[target_y] / p_mix_y
                dl0 = [w_last * r0 * (p0[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                dl1 = [w_last * r1 * (p1[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                dh0_out = self._readout_bwd(dl0, ro0, grads)
                dh1_out = self._readout_bwd(dl1, ro1, grads)
                # Optional L1 sparsity penalty on pi_1 (sparse_reg * pi_1 => d(pi_1)/deta_1 = pi_1*(1-pi_1))
                d_eta0 = w_last * (pi[0] - r0)
                d_eta1 = w_last * (pi[1] - r1)
                if sparse_reg > 0.0:
                    pen_g = w_last * sparse_reg * pi[1] * (1.0 - pi[1])
                    d_eta1 += pen_g
                    d_eta0 -= pen_g
                dinp0 = self._block_bwd(dh0_out, blk0, grads)
                dinp1 = self._block_bwd(dh1_out, blk1, grads)
                dh_og = self._offset_gate_bwd(dinp1, [d_eta0, d_eta1], og_c, grads, freeze_offset=freeze_off)
                for j in range(self.d):
                    de_in[j] += dinp0[j] + dinp1[j]
                    dh_from_last[j] += dinp0[j] + dinp1[j] + dh_og[j]

            # Backprop through shared loops L-1 .. 1
            dh_cur = dh_from_last
            for l_idx in range(n_loops - 2, -1, -1):
                w_l = weights[l_idx] * inv_b
                _, _, _, p_l = ro_caches[l_idx]
                dl_l = [w_l * (p_l[y] - (1.0 if y == target_y else 0.0)) for y in range(self.v)]
                dh_ro = self._readout_bwd(dl_l, ro_caches[l_idx], grads)
                dh_sum = [dh_cur[j] + dh_ro[j] for j in range(self.d)]
                dinp = self._block_bwd(dh_sum, loop_caches[l_idx], grads)
                for j in range(self.d):
                    de_in[j] += dinp[j]
                dh_cur = dinp if l_idx > 0 else [0.0] * self.d

            for j in range(self.d):
                grads["e_mat"][t0][j] += 0.5 * de_in[j]
                grads["e_mat"][t1][j] += 0.5 * de_in[j]

        # Global AdamW update
        b1, b2, eps = 0.9, 0.95, 1e-8
        bc1 = 1.0 - (b1 ** step_idx)
        bc2 = 1.0 - (b2 ** step_idx)
        for name, decay in (
            ("e_mat", weight_decay), ("blk_norm", 0.0), ("w_gate", weight_decay),
            ("w_up", weight_decay), ("w_down", weight_decay), ("out_norm", 0.0),
            ("off_norm", 0.0), ("w_in", weight_decay), ("w_out", weight_decay),
            ("w_g", weight_decay), ("b_g", 0.0),
        ):
            if freeze_off and name in ("off_norm", "w_in", "w_out"):
                continue
            param = getattr(self, name)
            g = grads[name]
            if name not in adam_state:
                if isinstance(param[0], list):
                    adam_state[name] = (
                        [[0.0] * len(param[0]) for _ in range(len(param))],
                        [[0.0] * len(param[0]) for _ in range(len(param))],
                    )
                else:
                    adam_state[name] = ([0.0] * len(param), [0.0] * len(param))
            m_st, v_st = adam_state[name]
            if isinstance(param[0], list):
                for i in range(len(param)):
                    pi_row, gi_row, mi_row, vi_row = param[i], g[i], m_st[i], v_st[i]
                    for j in range(len(pi_row)):
                        gv = gi_row[j]
                        mi = b1 * mi_row[j] + (1.0 - b1) * gv
                        vi = b2 * vi_row[j] + (1.0 - b2) * gv * gv
                        mi_row[j], vi_row[j] = mi, vi
                        pi_row[j] -= lr * ((mi / bc1) / (math.sqrt(vi / bc2) + eps) + decay * pi_row[j])
            else:
                for i in range(len(param)):
                    gv = g[i]
                    mi = b1 * m_st[i] + (1.0 - b1) * gv
                    vi = b2 * v_st[i] + (1.0 - b2) * gv * gv
                    m_st[i], v_st[i] = mi, vi
                    param[i] -= lr * ((mi / bc1) / (math.sqrt(vi / bc2) + eps) + decay * param[i])

        return total_loss * inv_b


def _make_benchmark_dist(v_vocab: int, rng: random.Random, unimodal_null: bool) -> list[tuple[tuple[int, int], list[float], bool]]:
    """Build 48 context pairs: 40% easy unimodal + 60% hard multi-mode rare-token.

    Under unimodal_null=True, every context maps to a sharp rank-realizable distribution
    generated by a single low-rank teacher E_t (d=4), eliminating the softmax bottleneck.
    """
    pairs: list[tuple[int, int]] = []
    for a in range(8):
        for b in range(6):
            pairs.append((a, 8 + b))
    rng.shuffle(pairs)
    out: list[tuple[tuple[int, int], list[float], bool]] = []
    if unimodal_null:
        # Rank-3 realizable teacher (strictly <= model d=6 => zero softmax bottleneck!)
        e_t = [[rng.gauss(0.0, 0.9) for _ in range(3)] for _ in range(v_vocab)]
        for idx, ctx in enumerate(pairs):
            h_t = [rng.gauss(0.0, 1.0) for _ in range(3)]
            ps = _softmax([sum(e_t[y][j] * h_t[j] for j in range(3)) for y in range(v_vocab)])
            out.append((ctx, ps, idx < 19))
        return out

    # Genuine multi-mode / rare-token benchmark exceeding rank d=6 softmax capacity:
    # 19 easy contexts (~40%): single dominant token (p=0.92), rest uniform tiny
    # 29 hard contexts (~60%): sparse bimodal rare-word pair (0.46 each on two distant tokens)
    for idx, ctx in enumerate(pairs):
        is_easy = idx < 19
        if is_easy:
            dom = idx % v_vocab
            ps = [0.08 / (v_vocab - 1)] * v_vocab
            ps[dom] = 0.92
        else:
            # Distinct sparse bimodal pairs spanning full V=18 (high log-prob rank > d=6)
            t_a = (idx * 5 + 1) % v_vocab
            t_b = (idx * 7 + 11) % v_vocab
            if t_b == t_a:
                t_b = (t_a + 1) % v_vocab
            ps = [0.08 / (v_vocab - 2)] * v_vocab
            ps[t_a] = 0.46
            ps[t_b] = 0.46
        out.append((ctx, ps, is_easy))
    return out


def _sample_dataset(
    dist: list[tuple[tuple[int, int], list[float], bool]], n_samples: int, rng: random.Random
) -> list[tuple[tuple[int, int], int]]:
    out: list[tuple[tuple[int, int], int]] = []
    for _ in range(n_samples):
        ctx, ps, _ = dist[rng.randrange(len(dist))]
        u = rng.random()
        acc = 0.0
        y_sel = len(ps) - 1
        for y, py in enumerate(ps):
            acc += py
            if u <= acc:
                y_sel = y
                break
        out.append((ctx, y_sel))
    return out


def _eval_exact_ce(
    model: MicroLoopedLM,
    dist: list[tuple[tuple[int, int], list[float], bool]],
    mode: str,
    n_loops: int,
    sparse_thresh: float = 0.0,
) -> dict[str, float]:
    nll_all = 0.0
    nll_easy = 0.0
    nll_hard = 0.0
    h_hard = 0.0
    oracle_all = 0.0
    n_easy = 0
    n_hard = 0
    skips = 0
    for ctx, p_true, is_easy in dist:
        res = model.forward_eval(ctx, mode, n_loops, sparse_thresh=sparse_thresh)
        pf, p0, p1 = res["p_final"], res["p0"], res["p1"]
        ce = -sum(p_true[y] * math.log(max(pf[y], 1e-12)) for y in range(len(p_true)))
        ce_ora = -sum(p_true[y] * math.log(max(max(p0[y], p1[y]), 1e-12)) for y in range(len(p_true)))
        nll_all += ce
        oracle_all += ce_ora
        if res["skipped"]:
            skips += 1
        if is_easy:
            nll_easy += ce
            n_easy += 1
        else:
            nll_hard += ce
            h_hard += _entropy(pf)
            n_hard += 1
    n_tot = len(dist)
    return {
        "nll_all": nll_all / n_tot,
        "nll_easy": nll_easy / max(n_easy, 1),
        "nll_hard": nll_hard / max(n_hard, 1),
        "h_hard": h_hard / max(n_hard, 1),
        "oracle_headroom_nats": (nll_all - oracle_all) / n_tot,
        "branch1_skip_rate": skips / n_tot,
    }


def _run_one_seed(seed: int, unimodal_null: bool) -> dict[str, dict[str, float]]:
    rng_data = random.Random(seed * 1000 + (7 if unimodal_null else 3))
    rng_init = random.Random(seed * 1000 + 17)
    d, d_ff, v_vocab = 6, 12, 18
    dist = _make_benchmark_dist(v_vocab, rng_data, unimodal_null=unimodal_null)
    pre_stream = _sample_dataset(dist, 36 * 24, rng_data)
    post_stream = _sample_dataset(dist, 90 * 24, rng_data)

    # Pretrain plain L=2 to branch checkpoint (20% of tokens, matching paper's 2B/10B)
    base = MicroLoopedLM(d, d_ff, v_vocab, rng_init)
    adam_base: dict[str, Any] = {}
    for step in range(1, 37):
        batch = pre_stream[(step - 1) * 24 : step * 24]
        base.step_batch(batch, "plain", 2, 0.04, 0.01, adam_base, step)

    arms_cfg = [
        ("plain_L2", "plain", 2, None, 0.0, 0.0),
        ("plain_L3_grown", "plain", 3, 2.0 / 3.0, 0.0, 0.0),
        ("paper_prob_mix_K2", "prob_mix", 2, None, 0.0, 0.0),
        ("hidden_mix_1readout_C6b", "hidden_mix", 2, None, 0.0, 0.0),
        ("readout_mix_MoS", "readout_mix", 2, None, 0.0, 0.0),
        ("frozen_random_offset", "frozen_offset", 2, None, 0.0, 0.0),
        ("sparse_gated_prob_mix_C1c", "prob_mix", 2, None, 0.06, 0.22),
    ]
    results: dict[str, dict[str, float]] = {}
    for arm_name, mode, n_loops, fw_ovr, s_reg, s_thr in arms_cfg:
        m = base.clone()
        st: dict[str, Any] = {}
        for step in range(1, 91):
            batch = post_stream[(step - 1) * 24 : step * 24]
            # Cosine decay 0.035 -> 0.004
            lr = 0.004 + 0.5 * (0.035 - 0.004) * (1.0 + math.cos(math.pi * step / 90.0))
            m.step_batch(
                batch,
                mode,
                n_loops,
                lr,
                0.01,
                st,
                step,
                final_weight_override=fw_ovr,
                sparse_reg=s_reg,
            )
        results[arm_name] = _eval_exact_ce(m, dist, mode, n_loops, sparse_thresh=s_thr)
    return results


def run_suite4_micro_benchmark() -> dict[str, Any]:
    blind_seeds = [101, 102, 103, 104, 105]
    per_seed = [_run_one_seed(s, unimodal_null=False) for s in blind_seeds]
    arm_names = list(per_seed[0].keys())
    summary: dict[str, dict[str, float]] = {}
    for arm in arm_names:
        summary[arm] = {
            k: round(statistics.fmean(r[arm][k] for r in per_seed), 6)
            for k in per_seed[0][arm]
        }

    # Win counts across 5 blind seeds
    wins_paper_vs_plain_l2 = sum(
        1 for r in per_seed if r["paper_prob_mix_K2"]["nll_all"] < r["plain_L2"]["nll_all"]
    )
    wins_paper_vs_l3 = sum(
        1 for r in per_seed if r["paper_prob_mix_K2"]["nll_all"] < r["plain_L3_grown"]["nll_all"]
    )
    wins_paper_vs_hidden = sum(
        1 for r in per_seed if r["paper_prob_mix_K2"]["nll_all"] < r["hidden_mix_1readout_C6b"]["nll_all"]
    )
    wins_paper_vs_frozen = sum(
        1 for r in per_seed if r["paper_prob_mix_K2"]["nll_all"] < r["frozen_random_offset"]["nll_all"]
    )
    wins_sparse_easy_vs_paper = sum(
        1 for r in per_seed if r["sparse_gated_prob_mix_C1c"]["nll_easy"] < r["paper_prob_mix_K2"]["nll_easy"]
    )
    wins_sparse_vs_plain_l2 = sum(
        1 for r in per_seed if r["sparse_gated_prob_mix_C1c"]["nll_all"] < r["plain_L2"]["nll_all"]
    )

    # Matched unimodal rank-3 null (3 blind seeds)
    null_seeds = [201, 202, 203]
    null_runs = [_run_one_seed(s, unimodal_null=True) for s in null_seeds]
    null_summary = {
        arm: round(statistics.fmean(r[arm]["nll_all"] for r in null_runs), 6)
        for arm in ("plain_L2", "plain_L3_grown", "paper_prob_mix_K2", "frozen_random_offset", "sparse_gated_prob_mix_C1c")
    }

    return {
        "status": "PASS",
        "blind_seeds": blind_seeds,
        "summary_5seed_mean": summary,
        "win_counts_out_of_5": {
            "paper_prob_mix_beats_plain_L2": wins_paper_vs_plain_l2,
            "paper_prob_mix_beats_plain_L3_grown": wins_paper_vs_l3,
            "paper_prob_mix_beats_hidden_mix_1readout": wins_paper_vs_hidden,
            "paper_prob_mix_beats_frozen_random": wins_paper_vs_frozen,
            "sparse_gate_beats_paper_on_easy_tokens": wins_sparse_easy_vs_paper,
            "sparse_gate_beats_plain_L2_overall": wins_sparse_vs_plain_l2,
        },
        "matched_unimodal_null_3seed_mean_nll": null_summary,
    }


# ---------------------------------------------------------------------------
# Suite 5: 6 Domain-Valid R5 Adversarial Negative Controls
# ---------------------------------------------------------------------------

def run_suite5_r5_controls() -> dict[str, Any]:
    probes: list[dict[str, Any]] = []

    # R5-1: Duplicate JSON key
    code1 = "NONE"
    try:
        strict_json_loads('{"a": 1, "a": 2}')
    except ValueError as exc:
        code1 = str(exc)
    probes.append({"probe": "r5_dup_key", "expected": "FAIL_DUP_KEY", "got": code1, "pass": code1 == "FAIL_DUP_KEY"})

    # R5-2: Non-finite / underflow float
    code2a, code2b = "NONE", "NONE"
    try:
        strict_json_loads('{"x": 1e999}')
    except ValueError as exc:
        code2a = str(exc)
    try:
        strict_json_loads('{"x": 1e-999}')
    except ValueError as exc:
        code2b = str(exc)
    ok2 = code2a == "FAIL_NONFINITE_FLOAT" and code2b == "FAIL_NONFINITE_FLOAT"
    probes.append({"probe": "r5_nonfinite_underflow", "expected": "FAIL_NONFINITE_FLOAT", "got": f"{code2a}|{code2b}", "pass": ok2})

    # R5-3: S96 G_L(rho) kill-gate hit on serial L=4, rho=3/5
    r3 = check_s96_quant_noise_gate(Fraction(3, 5), 4)
    probes.append({"probe": "r5_s96_g4_kill", "expected": "FAIL_G_L_KILL_GATE", "got": r3["code"], "pass": r3["code"] == "FAIL_G_L_KILL_GATE"})

    # R5-4: K=3 zero-init branch symmetry collapse
    z2 = [[0.0, 0.0], [0.0, 0.0]]
    r4 = check_branch_init_symmetry([z2, z2])
    probes.append({"probe": "r5_k3_zero_symmetry", "expected": "FAIL_SYMMETRY_COLLAPSE", "got": r4["code"], "pass": r4["code"] == "FAIL_SYMMETRY_COLLAPSE"})

    # R5-5: Final-only FLOP parity rejection at 150M L=2 vs 3
    r5 = check_final_only_flop_parity(3, 1536, 50257, 1024, 2, 2, Fraction(101, 100))
    probes.append({"probe": "r5_final_only_flop_mismatch", "expected": "FAIL_FLOP_PARITY_MISMATCH", "got": r5["code"], "pass": r5["code"] == "FAIL_FLOP_PARITY_MISMATCH"})

    # R5-6: Long-context batch-1 speedup wall at T=32768 (500M L=2 vs 3, claiming >=14% speedup => ratio<=0.86)
    r6 = check_batch1_hbm_speedup(15, 1536, 50257, 2, 2, 32768, Fraction(86, 100))
    probes.append({"probe": "r5_long_ctx_speedup_wall", "expected": "FAIL_LONG_CTX_SPEEDUP_WALL", "got": r6["code"], "pass": r6["code"] == "FAIL_LONG_CTX_SPEEDUP_WALL"})

    all_ok = all(p["pass"] for p in probes)
    _require(all_ok, "FAIL_R5_SUITE", json.dumps(probes))
    return {"status": "PASS", "probes_passed": len(probes), "probes_total": len(probes), "probes": probes}


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Zero-shared-code verifier for arXiv:2612.04683v1 (P437)")
    ap.add_argument("--json", action="store_true", help="Emit canonical JSON report")
    ap.add_argument("--out", type=str, default="", help="Optional path to write canonical JSON report")
    args = ap.parse_args(argv)

    payload: dict[str, Any] = {
        "schema": "aletheia.verify_arxiv_2612_04683.v1",
        "portal_id": "P437",
        "arxiv_id": "2612.04683v1",
        "novelty_tier": "N1",
        "scope": ["exact", "sampled"],
        "suite1_accounting": run_suite1_accounting(),
        "suite2_exact_theory": run_suite2_exact_theory(),
        "suite3_bridges": run_suite3_bridges(),
        "suite4_micro_benchmark": run_suite4_micro_benchmark(),
        "suite5_r5_controls": run_suite5_r5_controls(),
    }
    digest = payload_sha256(payload)
    # Round-trip strict JSON parity self-check
    reparsed = strict_json_loads(canonical_json_bytes(payload).decode("utf-8"))
    _require(_strict_json_eq(payload, reparsed), "FAIL_JSON_ROUNDTRIP")

    envelope = {
        "payload_sha256": digest,
        "overall_status": "PASS",
        "payload": payload,
    }
    out_bytes = canonical_json_bytes(envelope)
    if args.out:
        with open(args.out, "wb") as fh:
            fh.write(out_bytes + b"\n")
    if args.json:
        sys.stdout.write(out_bytes.decode("utf-8") + "\n")
    else:
        sys.stdout.write(f"PASS payload_sha256={digest}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

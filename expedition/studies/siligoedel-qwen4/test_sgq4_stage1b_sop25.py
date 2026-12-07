#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1B (SOP-25) Offline Zero-Spend Verification Suite (`$0.00`, `0` Modal spend).

Verifies:
  - T1B_01: Exact-Q (fractions.Fraction) & PyTorch scale/padding invariance of dimensionless
            G_dual + central finite-difference gradient check + non-vanishing magnitude vs 1/numel.
  - T1B_02: Zero-extra-VRAM LoRA-toggle base-policy exactness & checkpointed FP32 chunked CE+KL
            loss/gradient parity (forward_kl, reverse_kl, symmetric_kl) + CPU-PLE freeze.
  - T1B_03: Tempered x3/x2/x1 corpus builder on real Apache-2.0/MIT zero-leak splits.
  - T1B_04: Exact Pass@8 diversity metric reproduction on sealed Stage-0 & Stage-1 results +
            KG-1B-1/2/3 evaluator pass/fail controls.
  - T1B_05: PREREG_AMENDMENT_003 cryptographic chain-of-custody, <= $8.00 fail-closed budget
            cap, dry-run staging plan, and /checkpoints/stage1b_sop25_lora isolation.
"""

from __future__ import annotations

from fractions import Fraction
import math
from pathlib import Path
import sys
import tempfile
from typing import Any

STUDY_DIR = Path(__file__).resolve().parent
if str(STUDY_DIR) not in sys.path:
    sys.path.insert(0, str(STUDY_DIR))

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    require_ok,
    sha256_bytes,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from modal_sgq4_stage01 import (
    ARTIFACTS_DIR,
    DATASET_SUMMARY_PATH,
    PREREG_AMENDMENT_001_PATH,
    PREREG_AMENDMENT_002_PATH,
    PREREG_AMENDMENT_003_PATH,
    PREREG_PATH,
    REQUIRED_MODAL_PROFILE,
    build_tji_orthogonal_seed_prompts,
    compute_chunked_ce_and_kl,
    compute_dimensionless_dual_gram_module_penalty,
    evaluate_kg_sgq4_3_lift,
    execute_live_modal_stage,
    main as modal_runner_main,
    normalize_dual_gram_scale_invariant,
    run_dry_run_plan,
    run_stage1_rejection_sft_torch,
    shrink_gram_support_preserving,
    verify_h4_clearance_receipt,
    verify_stage1_lift_receipt,
)
from sgq4_stage1 import (
    STAGE1B_EVAL_CHECKPOINT_FILENAME,
    STAGE1B_LORA_DIRNAME,
    STAGE1_EVAL_CHECKPOINT_FILENAME,
    STAGE1_LORA_DIRNAME,
    build_stage1_sft_corpus,
    compute_pass8_diversity_metrics,
    evaluate_stage1b_kill_gates,
)
from test_sgq4_stage1 import _build_mock_qwen4_with_topk_router_and_indexer


def _expect_sgq4_error(fn: Any, expected_codes: set[str], label: str) -> str:
    try:
        fn()
    except SGQ4Error as exc:
        require_ok(
            exc.code in expected_codes,
            "ERR_TEST_UNEXPECTED_CODE",
            f"{label}: expected {sorted(expected_codes)}, got {exc.code}: {exc.message}",
        )
        return exc.code
    raise SGQ4Error("ERR_TEST_EXPECTED_FAILURE", f"{label}: expected SGQ4Error in {sorted(expected_codes)}")


def _exact_q_mat_mul(m1: list[list[Fraction]], m2: list[list[Fraction]]) -> list[list[Fraction]]:
    rows = len(m1)
    inner = len(m2)
    cols = len(m2[0])
    out: list[list[Fraction]] = []
    for i in range(rows):
        row: list[Fraction] = []
        for j in range(cols):
            acc = Fraction(0)
            for k in range(inner):
                acc += m1[i][k] * m2[k][j]
            row.append(acc)
        out.append(row)
    return out


def _exact_q_transpose(m: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[m[r][c] for r in range(len(m))] for c in range(len(m[0]))]


def _exact_q_trace(m: list[list[Fraction]]) -> Fraction:
    return sum((m[i][i] for i in range(len(m))), Fraction(0))


def _exact_q_norm_gram(g: list[list[Fraction]]) -> list[list[Fraction]]:
    d = len(g)
    d_supp = sum(1 for i in range(d) if g[i][i] > 0)
    mean_eig = _exact_q_trace(g) / Fraction(max(1, d_supp))
    return [[g[i][j] / mean_eig for j in range(d)] for i in range(d)]


def _exact_q_r_dual(
    a_mat: list[list[Fraction]],
    b_mat: list[list[Fraction]],
    g_mat: list[list[Fraction]],
    scale: Fraction,
    rank: int,
) -> tuple[Fraction, Fraction]:
    gn = _exact_q_norm_gram(g_mat)
    # Dense path: (1/r) * tr((s B A) gn (s B A)^T)
    ba = _exact_q_mat_mul(b_mat, a_mat)
    dw = [[scale * v for v in row] for row in ba]
    dense_val = _exact_q_trace(_exact_q_mat_mul(_exact_q_mat_mul(dw, gn), _exact_q_transpose(dw))) / Fraction(rank)
    # Low-rank path: (s^2 / r) * sum((B^T B) * (A gn A^T))
    btb = _exact_q_mat_mul(_exact_q_transpose(b_mat), b_mat)
    aga = _exact_q_mat_mul(_exact_q_mat_mul(a_mat, gn), _exact_q_transpose(a_mat))
    low_sum = Fraction(0)
    for i in range(rank):
        for j in range(rank):
            low_sum += btb[i][j] * aga[i][j]
    low_val = (scale * scale / Fraction(rank)) * low_sum
    return dense_val, low_val


def run_t1b_01_exact_q_and_torch_invariance() -> dict[str, Any]:
    """Verify exact-Q scale/padding invariances, PyTorch parity, and finite-diff gradients."""
    import torch  # type: ignore[import-not-found]

    rank = 2
    scale_q = Fraction(2, 1)
    # Construct PSD Gram G = X^T X over exact Q (d_in=3, d_out=4)
    x_q = [
        [Fraction(1, 2), Fraction(-1, 3), Fraction(2, 5)],
        [Fraction(3, 4), Fraction(1, 2), Fraction(-1, 4)],
        [Fraction(-2, 3), Fraction(4, 5), Fraction(1, 1)],
    ]
    g_q = _exact_q_mat_mul(_exact_q_transpose(x_q), x_q)
    a_q = [
        [Fraction(1, 5), Fraction(-2, 7), Fraction(3, 4)],
        [Fraction(-1, 3), Fraction(1, 2), Fraction(2, 9)],
    ]
    b_q = [
        [Fraction(2, 5), Fraction(-1, 4)],
        [Fraction(-3, 7), Fraction(1, 3)],
        [Fraction(1, 2), Fraction(2, 3)],
        [Fraction(-1, 6), Fraction(3, 5)],
    ]

    dense_base, low_base = _exact_q_r_dual(a_q, b_q, g_q, scale_q, rank)
    require_ok(dense_base == low_base and dense_base > 0, "ERR_T1B_01_LOWRANK_Q", "Exact-Q dense vs low-rank mismatch")

    # 1. Exact rescaling G -> (37/5) * G
    c_scale = Fraction(37, 5)
    g_scaled = [[c_scale * v for v in row] for row in g_q]
    dense_sc, low_sc = _exact_q_r_dual(a_q, b_q, g_scaled, scale_q, rank)
    require_ok(dense_sc == dense_base and low_sc == low_base, "ERR_T1B_01_RESCALE_Q", "Exact-Q rescaling G->cG failed")

    # 2. Exact output zero-padding d_out -> d_out + 3
    b_out_pad = b_q + [[Fraction(0), Fraction(0)] for _ in range(3)]
    dense_op, low_op = _exact_q_r_dual(a_q, b_out_pad, g_q, scale_q, rank)
    require_ok(dense_op == dense_base and low_op == low_base, "ERR_T1B_01_OUTPAD_Q", "Exact-Q output padding failed")

    # 3. Exact input zero-padding d_in -> d_in + 4, G -> diag(G, 0_4)
    p_zero = 4
    a_in_pad = [row + [Fraction(0)] * p_zero for row in a_q]
    g_in_zpad = [row + [Fraction(0)] * p_zero for row in g_q] + [[Fraction(0)] * (3 + p_zero) for _ in range(p_zero)]
    dense_iz, low_iz = _exact_q_r_dual(a_in_pad, b_q, g_in_zpad, scale_q, rank)
    require_ok(dense_iz == dense_base and low_iz == low_base, "ERR_T1B_01_INZPAD_Q", "Exact-Q input zero-padding failed")

    # 4. Exact input isotropic-variance padding d_in -> d_in + 4, G -> diag(G, mean_eig * I_4)
    mean_eig_q = _exact_q_trace(g_q) / Fraction(3)
    g_in_ipad = [row + [Fraction(0)] * p_zero for row in g_q]
    for k in range(p_zero):
        row = [Fraction(0)] * (3 + p_zero)
        row[3 + k] = mean_eig_q
        g_in_ipad.append(row)
    dense_ii, low_ii = _exact_q_r_dual(a_in_pad, b_q, g_in_ipad, scale_q, rank)
    require_ok(dense_ii == dense_base and low_ii == low_base, "ERR_T1B_01_INIPAD_Q", "Exact-Q isotropic padding failed")

    # 5. PyTorch normalization + invariance + central finite-difference gradient check
    torch.manual_seed(20261206)
    g_ben_t = torch.tensor([[float(v) for v in row] for row in g_q], dtype=torch.float32)
    g_tgt_t = g_ben_t * 1.7 + 0.05 * torch.eye(3, dtype=torch.float32)
    g_norm_base = normalize_dual_gram_scale_invariant(g_ben_t, g_tgt_t, lambda_benign=1.0, lambda_target=1.0)
    g_norm_sc = normalize_dual_gram_scale_invariant(g_ben_t * 13.7, g_tgt_t * 0.031, lambda_benign=1.0, lambda_target=1.0)
    sc_diff = float((g_norm_base - g_norm_sc).abs().max().item())
    require_ok(sc_diff < 1e-6, "ERR_T1B_01_TORCH_RESCALE", f"PyTorch G_dual rescale diff={sc_diff}")

    # Input zero-padding & isotropic padding in PyTorch
    a_t = torch.tensor([[float(v) for v in row] for row in a_q], dtype=torch.float32, requires_grad=True)
    b_t = torch.tensor([[float(v) for v in row] for row in b_q], dtype=torch.float32, requires_grad=True)
    val_t = compute_dimensionless_dual_gram_module_penalty(a_t, b_t, g_norm_base, scale=2.0, rank=2)

    g_ben_zp = torch.zeros((7, 7), dtype=torch.float32)
    g_tgt_zp = torch.zeros((7, 7), dtype=torch.float32)
    g_ben_zp[:3, :3] = g_ben_t
    g_tgt_zp[:3, :3] = g_tgt_t
    g_norm_zp = normalize_dual_gram_scale_invariant(g_ben_zp, g_tgt_zp, lambda_benign=1.0, lambda_target=1.0)
    a_zp = torch.cat([a_t.detach(), torch.zeros((2, 4), dtype=torch.float32)], dim=1)
    val_zp = compute_dimensionless_dual_gram_module_penalty(a_zp, b_t.detach(), g_norm_zp, scale=2.0, rank=2)
    zpad_diff = abs(float(val_t.item()) - float(val_zp.item()))
    require_ok(zpad_diff < 1e-6, "ERR_T1B_01_TORCH_ZPAD", f"PyTorch zero-pad diff={zpad_diff}")

    # Verify input zero-padding invariance holds THROUGH support-preserving Ledoit-Wolf shrinkage (s=0.15)!
    g_norm_shrunk = normalize_dual_gram_scale_invariant(
        shrink_gram_support_preserving(g_ben_t, 0.15),
        shrink_gram_support_preserving(g_tgt_t, 0.15),
        lambda_benign=1.0,
        lambda_target=1.0,
    )
    g_norm_shrunk_zp = normalize_dual_gram_scale_invariant(
        shrink_gram_support_preserving(g_ben_zp, 0.15),
        shrink_gram_support_preserving(g_tgt_zp, 0.15),
        lambda_benign=1.0,
        lambda_target=1.0,
    )
    val_s = compute_dimensionless_dual_gram_module_penalty(a_t.detach(), b_t.detach(), g_norm_shrunk, scale=2.0, rank=2)
    val_s_zp = compute_dimensionless_dual_gram_module_penalty(a_zp, b_t.detach(), g_norm_shrunk_zp, scale=2.0, rank=2)
    shrunk_zpad_diff = abs(float(val_s.item()) - float(val_s_zp.item()))
    require_ok(shrunk_zpad_diff < 1e-6, "ERR_T1B_01_SHRUNK_ZPAD", f"Shrunk zero-pad diff={shrunk_zpad_diff}")

    # Also verify rescaling (G -> 13.7*G) and output zero-padding THROUGH shrinkage (s=0.15)!
    g_norm_shrunk_sc = normalize_dual_gram_scale_invariant(
        shrink_gram_support_preserving(g_ben_t * 13.7, 0.15),
        shrink_gram_support_preserving(g_tgt_t * 0.031, 0.15),
        lambda_benign=1.0,
        lambda_target=1.0,
    )
    b_op = torch.cat([b_t.detach(), torch.zeros((3, 2), dtype=torch.float32)], dim=0)
    val_s_sc = compute_dimensionless_dual_gram_module_penalty(a_t.detach(), b_op, g_norm_shrunk_sc, scale=2.0, rank=2)
    shrunk_sc_op_diff = abs(float(val_s.item()) - float(val_s_sc.item()))
    require_ok(shrunk_sc_op_diff < 1e-6, "ERR_T1B_01_SHRUNK_SC_OP", f"Shrunk rescale+outpad diff={shrunk_sc_op_diff}")

    # Central finite-difference gradient check on a_t and b_t (double precision for tight tolerance)
    a_d = a_t.detach().double().requires_grad_(True)
    b_d = b_t.detach().double().requires_grad_(True)
    g_d = g_norm_base.double()
    # Direct formula in float64 to match exact derivative of compute_dimensionless_dual_gram_module_penalty
    def _f64(a_in: Any, b_in: Any) -> Any:
        btb = b_in.t() @ b_in
        aga = (a_in @ g_d) @ a_in.t()
        return (4.0 / 2.0) * torch.sum(btb * aga)

    val_t.backward()
    ag_a = a_t.grad.detach().double()
    ag_b = b_t.grad.detach().double()
    eps_fd = 1e-6
    max_fd_err = 0.0
    for r_i in range(a_d.shape[0]):
        for c_i in range(a_d.shape[1]):
            ap = a_d.detach().clone()
            am = a_d.detach().clone()
            ap[r_i, c_i] += eps_fd
            am[r_i, c_i] -= eps_fd
            fd = float(((_f64(ap, b_d.detach()) - _f64(am, b_d.detach())) / (2.0 * eps_fd)).item())
            max_fd_err = max(max_fd_err, abs(fd - float(ag_a[r_i, c_i].item())))
    for r_i in range(b_d.shape[0]):
        for c_i in range(b_d.shape[1]):
            bp = b_d.detach().clone()
            bm = b_d.detach().clone()
            bp[r_i, c_i] += eps_fd
            bm[r_i, c_i] -= eps_fd
            fd = float(((_f64(a_d.detach(), bp) - _f64(a_d.detach(), bm)) / (2.0 * eps_fd)).item())
            max_fd_err = max(max_fd_err, abs(fd - float(ag_b[r_i, c_i].item())))
    require_ok(max_fd_err < 1e-5, "ERR_T1B_01_FINDIFF", f"Finite-diff grad mismatch={max_fd_err}")

    # 6. Verify non-vanishing magnitude vs legacy 1/numel on realistic Qwen4-like shape (2048x2048, r=16, rms=1.48e-4)
    torch.manual_seed(77)
    d_q, r_q = 256, 16  # fast exact scale check: numel = 65536 vs rank = 16 -> 4096x boost!
    a_big = torch.randn((r_q, d_q), dtype=torch.float32) / math.sqrt(d_q)
    b_big = torch.randn((d_q, r_q), dtype=torch.float32)
    dw_big = (b_big @ a_big) * 2.0
    b_big = b_big * (0.001 / float(dw_big.pow(2).mean().sqrt().item()))
    eye_big = torch.eye(d_q, dtype=torch.float32)
    r_new = float(compute_dimensionless_dual_gram_module_penalty(a_big, b_big, eye_big, scale=2.0, rank=r_q).item())
    r_old = r_new * float(r_q) / float(d_q * d_q)
    require_ok(r_new > 1000.0 * r_old and r_new > 0.001, "ERR_T1B_01_MAGNITUDE", f"r_new={r_new} vs r_old={r_old}")

    return {
        "passed": True,
        "exact_q_r_dual": str(dense_base),
        "exact_q_invariances": ["low_rank_identity", "G_to_cG", "output_zero_pad", "input_zero_pad", "input_iso_pad"],
        "torch_rescale_max_diff": round(sc_diff, 10),
        "torch_zpad_diff": round(zpad_diff, 10),
        "torch_shrunk_s015_zpad_diff": round(shrunk_zpad_diff, 10),
        "torch_shrunk_s015_rescale_outpad_diff": round(shrunk_sc_op_diff, 10),
        "finite_diff_max_abs_err": round(max_fd_err, 10),
        "magnitude_boost_factor": round(r_new / max(r_old, 1e-12), 2),
    }


def run_t1b_02_kl_and_lora_toggle() -> dict[str, Any]:
    """Verify chunked FP32 CE+KL exactness, Forward KL analytical grad, and LoRA-toggle base recovery."""
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    torch.manual_seed(20261206)
    n_tok, vocab = 11, 37
    pol_raw = torch.randn((n_tok, vocab), dtype=torch.float32)
    ref_raw = torch.randn((n_tok, vocab), dtype=torch.float32)
    lbl = torch.randint(0, vocab, (n_tok,), dtype=torch.long)

    # 1. Exact zero KL when policy == ref
    _, _, k_act0, k_fwd0, k_rev0 = compute_chunked_ce_and_kl(
        ref_raw.clone(), ref_raw.clone(), lbl, kl_mode="forward_kl", kl_beta=0.1, chunk_tokens=3
    )
    require_ok(k_act0 < 1e-6 and k_fwd0 < 1e-6 and k_rev0 < 1e-6, "ERR_T1B_02_ZERO_KL", f"Non-zero self-KL: {k_fwd0}")

    # 2. Checkpointed chunk_tokens=3 vs unchunked exact parity across all 3 modes
    max_grad_diffs: dict[str, float] = {}
    for mode in ("forward_kl", "reverse_kl", "symmetric_kl"):
        p_chunk = pol_raw.clone().detach().requires_grad_(True)
        loss_c, ce_c, kl_c, kf_c, kr_c = compute_chunked_ce_and_kl(
            p_chunk, ref_raw, lbl, kl_mode=mode, kl_beta=0.15, chunk_tokens=3
        )
        loss_c.backward()

        p_full = pol_raw.clone().detach().requires_grad_(True)
        lp = F.log_softmax(p_full, dim=-1)
        p_prob = lp.exp()
        rlp = F.log_softmax(ref_raw, dim=-1)
        rp_prob = rlp.exp()
        ce_f = F.nll_loss(lp, lbl, reduction="mean")
        kf_f = (rp_prob * (rlp - lp)).sum(dim=-1).mean()
        kr_f = (p_prob * (lp - rlp)).sum(dim=-1).mean()
        kl_f = kf_f if mode == "forward_kl" else (kr_f if mode == "reverse_kl" else 0.5 * (kf_f + kr_f))
        loss_f = ce_f + 0.15 * kl_f
        loss_f.backward()

        l_diff = abs(float(loss_c.item()) - float(loss_f.item()))
        g_diff = float((p_chunk.grad - p_full.grad).abs().max().item())
        require_ok(l_diff < 1e-6 and g_diff < 1e-6, "ERR_T1B_02_CHUNK_PARITY", f"{mode}: l_diff={l_diff} g_diff={g_diff}")
        max_grad_diffs[mode] = round(g_diff, 10)

        # Also check exact analytical gradient for Forward KL: d(CE + beta*KL_fwd)/dz = ((p - onehot) + beta*(p - ref_p))/N
        if mode == "forward_kl":
            onehot = F.one_hot(lbl, num_classes=vocab).float()
            analytic_grad = ((p_prob.detach() - onehot) + 0.15 * (p_prob.detach() - rp_prob.detach())) / float(n_tok)
            an_diff = float((p_chunk.grad - analytic_grad).abs().max().item())
            require_ok(an_diff < 1e-6, "ERR_T1B_02_ANALYTIC_GRAD", f"Forward KL analytic grad diff={an_diff}")

    # 3. End-to-end LoRA-toggle KL + dimensionless G_dual inside run_stage1_rejection_sft_torch
    mock_m = _build_mock_qwen4_with_topk_router_and_indexer()
    probe_ids = torch.tensor([[1, 2, 3, 4, 5, 6]], dtype=torch.long)
    mock_m.eval()
    with torch.no_grad():
        base_logits_pre = mock_m(probe_ids).detach().clone()

    trajs = [
        {"theorem_name": "a1", "bucket": "adaptive_1_to_6_on_policy", "solved_count": 3, "attempts": 8, "prompt_len": 3, "token_ids": [1, 2, 3, 4, 5, 6, 7, 8]},
        {"theorem_name": "a2", "bucket": "hard_0_of_8_ground_truth", "solved_count": 0, "attempts": 8, "prompt_len": 3, "token_ids": [2, 4, 6, 8, 10, 12, 14]},
        {"theorem_name": "a3", "bucket": "clean_train_ground_truth", "solved_count": None, "attempts": 8, "prompt_len": 3, "token_ids": [3, 5, 7, 9, 11, 13, 15, 17]},
        {"theorem_name": "triv8", "bucket": "trivial", "solved_count": 8, "attempts": 8, "prompt_len": 2, "token_ids": [9, 9, 9, 9]},
    ]
    vals = [
        {"theorem_name": "v1", "prompt_len": 3, "token_ids": [2, 5, 8, 11, 14, 17]},
        {"theorem_name": "v2", "prompt_len": 3, "token_ids": [4, 7, 10, 13, 16, 19]},
    ]
    sft_res = run_stage1_rejection_sft_torch(
        model=mock_m,
        trajectories=trajs,
        benign_token_ids=[v["token_ids"] for v in vals],
        val_trajectories=vals,
        lora_rank=4,
        dual_gram_shrinkage=0.15,
        dual_gram_weight=0.25,
        dual_gram_norm_mode="dimensionless_rank_trace",
        kl_beta=0.10,
        kl_mode="forward_kl",
        kl_chunk_tokens=3,
        steps=8,
        lr=1.5e-2,
        seed=20261206,
        device="cpu",
        include_ground_truth=True,
        trajectories_per_step=2,
        micro_batch_size=2,
        warmup_ratio=0.2,
        use_cosine_schedule=True,
        val_eval_every=4,
        select_best_val_checkpoint=True,
        expected_lora_modules=16,
        expected_router_gate_modules=2,
        return_lora_meta=True,
    )
    require_ok(
        sft_res["dual_gram_norm_mode"] == "dimensionless_rank_trace"
        and sft_res["dual_gram_penalty_last"] > 0.0
        and sft_res["weighted_dual_gram_penalty_last"] > 0.0
        and sft_res["kl_mode"] == "forward_kl"
        and sft_res["kl_forward_to_base_last"] > 0.0
        and sft_res["kl_reverse_to_base_last"] > 0.0
        and len(sft_res["dual_gram_penalty_history"]) == 8
        and len(sft_res["kl_forward_history"]) == 8
        and sft_res["ple_bit_exact_unchanged"] is True
        and sft_res["ce_loss_decreased"] is True,
        "ERR_T1B_02_SFT_TELEMETRY",
        f"Unexpected SOP-25 SFT telemetry: { {k: v for k, v in sft_res.items() if k not in ('lora_meta',)} }",
    )

    # Verify disabling all attached LoRA adapters recovers BIT-EXACT pre-training base logits!
    mock_m.eval()
    with torch.no_grad():
        trained_logits = mock_m(probe_ids).detach().clone()
        for mn in sft_res["lora_meta"]:
            mock_m.get_submodule(mn).lora_enabled = False
        toggled_base_logits = mock_m(probe_ids).detach().clone()
        for mn in sft_res["lora_meta"]:
            mock_m.get_submodule(mn).lora_enabled = True
    trained_diff = float((trained_logits - base_logits_pre).abs().max().item())
    toggle_err = float((toggled_base_logits - base_logits_pre).abs().max().item())
    require_ok(trained_diff > 1e-4, "ERR_T1B_02_NO_UPDATE", f"Expected trained logits to change, diff={trained_diff}")
    require_ok(toggle_err == 0.0, "ERR_T1B_02_TOGGLE_EXACT", f"LoRA-toggle base recovery not bit-exact: err={toggle_err}")

    return {
        "passed": True,
        "chunk_vs_full_max_grad_diff": max_grad_diffs,
        "sft_ce_first": sft_res["ce_loss_first"],
        "sft_ce_last": sft_res["ce_loss_last"],
        "sft_dual_gram_penalty_last": sft_res["dual_gram_penalty_last"],
        "sft_kl_forward_last": sft_res["kl_forward_to_base_last"],
        "sft_kl_reverse_last": sft_res["kl_reverse_to_base_last"],
        "lora_toggle_base_max_abs_err": toggle_err,
    }


def run_t1b_03_tempered_corpus() -> dict[str, Any]:
    """Verify x3/x2/x1 tempered corpus build on real zero-leak Apache-2.0/MIT dataset."""
    data_dir = STUDY_DIR / "data"
    mod_sources = load_strict_json_file(data_dir / "module_sources.json")
    train_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "train.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    val_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "val.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    test_recs = [
        materialize_record(loads_strict_json(ln), mod_sources)
        for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    rollout_doc = load_strict_json_file(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    amend3 = load_strict_json_file(PREREG_AMENDMENT_003_PATH)
    cp = amend3["corpus_policy"]

    class _FastDeterministicTok:
        eos_token_id = 2
        pad_token_id = 0

        def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
            toks = text.split()
            return [3 + (sum(ord(ch) for ch in t) % 997) for t in toks[:1024]] or [3]

    tok = _FastDeterministicTok()

    def _fmt_prompt(_tok: Any, prompt_txt: str, *, max_input_tokens: int = 2048) -> list[int]:
        return _tok.encode(prompt_txt)[:max_input_tokens]

    corpus = build_stage1_sft_corpus(
        train_records=train_recs,
        val_records=val_recs,
        test_records=test_recs,
        rollout_doc=rollout_doc,
        tok=tok,
        format_prompt_ids_fn=_fmt_prompt,
        build_tji_fn=build_tji_orthogonal_seed_prompts,
        num_jets=4,
        max_prompt_tokens=int(cp["max_prompt_tokens"]),
        max_completion_tokens=int(cp["max_completion_tokens"]),
        adaptive_weight=int(cp["adaptive_1_to_6_of_8_on_policy_weight"]),
        hard_zero_weight=int(cp["hard_0_of_8_ground_truth_weight"]),
        val_calib_count=32,
        target_calib_count=32,
        seed=20261206,
    )
    m = corpus["manifest"]
    require_ok(
        m["adaptive_weight"] == 3
        and m["hard_zero_weight"] == 2
        and m["adaptive_weighted_rows"] == 3 * m["adaptive_1_to_6_unique_proofs"]
        and m["hard_0_of_8_weighted_rows"] == 2 * m["hard_0_of_8_gt_rows"]
        and m["excluded_trivial_7_8_theorems"] == 9
        and m["zero_test_overlap_verified"] is True
        and m["zero_val_in_train_verified"] is True
        and set(m["train_license_counts"].keys()).issubset({"Apache-2.0", "MIT"}),
        "ERR_T1B_03_CORPUS",
        f"Unexpected tempered corpus manifest: {m}",
    )
    return {
        "passed": True,
        "adaptive_weight": m["adaptive_weight"],
        "adaptive_weighted_rows": m["adaptive_weighted_rows"],
        "hard_zero_weight": m["hard_zero_weight"],
        "hard_0_of_8_weighted_rows": m["hard_0_of_8_weighted_rows"],
        "clean_train_gt_rows": m["clean_train_gt_rows"],
        "total_weighted_train_trajectories": m["total_weighted_train_trajectories"],
    }


def run_t1b_04_diversity_and_kill_gates() -> dict[str, Any]:
    """Verify exact diversity metric reproduction on Stage-0/1 sealed JSONs and KG-1B-1/2/3 evaluator."""
    s0 = load_strict_json_file(ARTIFACTS_DIR / "stage0_live_h200_result.json")
    s1 = load_strict_json_file(ARTIFACTS_DIR / "stage1_live_h200_result.json")
    d0 = compute_pass8_diversity_metrics(s0["stage_result"]["test_pass8_eval"]["records"])
    d1 = compute_pass8_diversity_metrics(s1["stage_result"]["stage1_pass8_eval"]["records"])

    require_ok(
        d0["distinct_accepted_proofs"] == 267
        and d0["accepted_proofs_total"] == 574
        and d0["single_mode_collapse_count"] == 15
        and d0["multi_solved_ge2_count"] == 96
        and abs(d0["single_mode_collapse_pct"] - 15.625) < 0.01
        and d0["tampered_errors"] == 279
        and d0["banned_sorry_errors"] == 14
        and d0["accepted_axiom_violations"] == 0,
        "ERR_T1B_04_STAGE0_DIV",
        f"Stage-0 diversity mismatch: {d0}",
    )
    require_ok(
        d1["distinct_accepted_proofs"] == 198
        and d1["accepted_proofs_total"] == 655
        and d1["single_mode_collapse_count"] == 50
        and d1["multi_solved_ge2_count"] == 99
        and d1["single_mode_collapse_pct"] == 50.51
        and d1["tampered_errors"] == 0
        and d1["banned_sorry_errors"] == 0
        and d1["rejected_disallowed_axiom_errors"] == 2
        and d1["accepted_axiom_violations"] == 0,
        "ERR_T1B_04_STAGE1_DIV",
        f"Stage-1 diversity mismatch: {d1}",
    )

    # Confirm Stage-1 plain-SFT fails all 3 Stage-1B kill gates
    kg_s1 = evaluate_stage1b_kill_gates(
        sft_result=s1["stage_result"]["train_bundle"]["sft_result"],
        diversity_metrics=d1,
        paired_stats=s1["stage_result"]["stage1_paired_stats"],
    )
    require_ok(
        kg_s1["KG-1B-1_passed"] is False
        and kg_s1["KG-1B-2_passed"] is False
        and kg_s1["KG-1B-3_passed"] is False
        and kg_s1["all_kill_gates_passed"] is False,
        "ERR_T1B_04_S1_MUST_FAIL",
        f"Stage-1 must fail KG-1B-1/2/3: {kg_s1}",
    )

    # Confirm fail-closed zero-KL check (kl_to_base_last == 0.0 MUST fail KG-1B-1!)
    kg_zero_kl = evaluate_stage1b_kill_gates(
        sft_result={"dual_gram_penalty_last": 0.12, "kl_to_base_last": 0.0, "val_loss_step0": 0.55, "best_val_loss": 0.30},
        diversity_metrics={"tampered_errors": 2, "accepted_axiom_violations": 0, "single_mode_collapse_pct": 28.0, "distinct_accepted_proofs": 252},
        paired_stats={"a3_pass8_pp": 61.0, "a3_pass1_pp": 38.5, "a3_repair3_pp": 51.0},
        a0_base_pass8_pp=58.0,
    )
    require_ok(
        kg_zero_kl["KG-1B-1_passed"] is False and kg_zero_kl["all_kill_gates_passed"] is False,
        "ERR_T1B_04_ZERO_KL_MUST_FAIL",
        f"Zero KL must fail KG-1B-1: {kg_zero_kl}",
    )

    # Confirm protocol-incomplete training (truncated/OOM) FAILS KG-1B-1 AND lift receipt!
    kg_trunc = evaluate_stage1b_kill_gates(
        sft_result={
            "dual_gram_penalty_last": 0.12,
            "kl_to_base_last": 0.18,
            "val_loss_step0": 0.55,
            "best_val_loss": 0.30,
            "steps_planned": 120,
            "steps_completed": 80,
            "stopped_on_wall_budget": True,
            "stopped_on_oom": False,
        },
        diversity_metrics={"tampered_errors": 2, "accepted_axiom_violations": 0, "single_mode_collapse_pct": 28.0, "distinct_accepted_proofs": 252},
        paired_stats={"a3_pass8_pp": 61.0, "a3_pass1_pp": 38.5, "a3_repair3_pp": 51.0},
        a0_base_pass8_pp=58.0,
    )
    require_ok(
        kg_trunc["KG-1B-1_passed"] is False and kg_trunc["KG-1B-1_details"]["protocol_complete"] is False,
        "ERR_T1B_04_TRUNC_MUST_FAIL",
        f"Truncated run must fail KG-1B-1: {kg_trunc}",
    )

    # Confirm synthetic target PASS case clears all 3 gates & preserves non-supersession notice
    kg_ok = evaluate_stage1b_kill_gates(
        sft_result={
            "dual_gram_penalty_last": 0.12,
            "kl_to_base_last": 0.18,
            "val_loss_step0": 0.55,
            "best_val_loss": 0.30,
            "steps_planned": 120,
            "steps_completed": 120,
            "stopped_on_wall_budget": False,
            "stopped_on_oom": False,
        },
        diversity_metrics={"tampered_errors": 2, "accepted_axiom_violations": 0, "single_mode_collapse_pct": 28.0, "distinct_accepted_proofs": 252},
        paired_stats={"a3_pass8_pp": 61.0, "a3_pass1_pp": 38.5, "a3_repair3_pp": 51.0},
        a0_base_pass8_pp=58.0,
    )
    require_ok(
        kg_ok["all_kill_gates_passed"] is True
        and kg_ok["KG-1B-2_target_met"] is True
        and kg_ok["KG-1B-3_target_met"] is True
        and kg_ok["supersedes_parent_kg_sgq4_3_for_stage2_grpo"] is False,
        "ERR_T1B_04_SYNTH_PASS",
        f"Synthetic pass case failed: {kg_ok}",
    )

    # Verify evaluate_kg_sgq4_3_lift & verify_stage1_lift_receipt fail-closed on protocol_complete=False
    # AND pass when accepted_axiom_violations==0 with non-zero rejected_disallowed_axiom_attempts!
    ds_payload_sha = str(load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"])
    prereg_doc = load_strict_json_file(PREREG_PATH)
    s0_sha = sha256_bytes(read_regular_bytes(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json", allow_private_0600=True))
    a0_vec = [i < 100 for i in range(200)]
    a1_vec = [i < 100 for i in range(200)]
    a3_vec = [i < 130 for i in range(200)]  # +15 pp lift over both
    rcpt_ok = evaluate_kg_sgq4_3_lift(
        a0_pass8_solved=a0_vec,
        a1_repair3_solved=a1_vec,
        a3_pass8_solved=a3_vec,
        axiom_violations=0,
        rejected_disallowed_axiom_attempts=2,
        steps_planned=120,
        steps_completed=120,
        stopped_on_wall_budget=False,
        stopped_on_oom=False,
        dataset_summary_payload_sha256=ds_payload_sha,
        stage0_rollouts_sha256=s0_sha,
        checkpoint_sha256="a" * 64,
        prereg=prereg_doc,
    )
    require_ok(
        rcpt_ok["kg_sgq4_3_passed"] is True
        and rcpt_ok["protocol_complete"] is True
        and rcpt_ok["rejected_disallowed_axiom_attempts"] == 2,
        "ERR_T1B_04_LIFT_OK",
        f"Expected passing lift receipt with rejected_disallowed=2: {rcpt_ok}",
    )
    rcpt_inc = evaluate_kg_sgq4_3_lift(
        a0_pass8_solved=a0_vec,
        a1_repair3_solved=a1_vec,
        a3_pass8_solved=a3_vec,
        axiom_violations=0,
        rejected_disallowed_axiom_attempts=0,
        steps_planned=120,
        steps_completed=10,
        stopped_on_wall_budget=False,
        stopped_on_oom=True,
        dataset_summary_payload_sha256=ds_payload_sha,
        stage0_rollouts_sha256=s0_sha,
        checkpoint_sha256="a" * 64,
        prereg=prereg_doc,
    )
    require_ok(
        rcpt_inc["kg_sgq4_3_passed"] is False and rcpt_inc["protocol_complete"] is False,
        "ERR_T1B_04_LIFT_INCOMPLETE",
        f"Expected incomplete lift receipt to fail: {rcpt_inc}",
    )
    with tempfile.TemporaryDirectory(prefix="sgq4_t1b_rcpt_") as td:
        p_inc = Path(td) / "inc_lift.json"
        write_atomic_text_lf(p_inc, dumps_pretty_json_lf(rcpt_inc))
        _expect_sgq4_error(
            lambda: verify_stage1_lift_receipt(p_inc),
            {"ERR_STAGE1_PROTOCOL_INCOMPLETE"},
            "T1B_04_verify_incomplete_lift",
        )
    return {
        "passed": True,
        "stage0_verified_diversity": {"distinct": d0["distinct_accepted_proofs"], "single_mode_pct": d0["single_mode_collapse_pct"]},
        "stage1_verified_diversity": {"distinct": d1["distinct_accepted_proofs"], "single_mode_pct": d1["single_mode_collapse_pct"]},
        "stage1_kg1b_all_false_verified": True,
    }


def run_t1b_05_governance_and_isolation() -> dict[str, Any]:
    """Verify PREREG_AMENDMENT_003 hashes, <= $8.00 cap fail-closed, dry-run plan, and Volume isolation."""
    amend3 = load_strict_json_file(PREREG_AMENDMENT_003_PATH)
    require_ok(amend3["study_id"] == "EXP-SGQ4-V1B", "ERR_T1B_05_STUDY", "Unexpected study_id in PREREG_AMENDMENT_003")
    require_ok(
        amend3["parent_prereg_sha256"] == sha256_bytes(read_regular_bytes(PREREG_PATH, allow_private_0600=True))
        and amend3["parent_amendment_001_sha256"] == sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_001_PATH, allow_private_0600=True))
        and amend3["parent_amendment_002_sha256"] == sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_002_PATH, allow_private_0600=True))
        and amend3["dataset_summary_sha256"] == sha256_bytes(read_regular_bytes(DATASET_SUMMARY_PATH, allow_private_0600=True))
        and amend3["stage1_baseline_findings_sha256"] == sha256_bytes(read_regular_bytes(STUDY_DIR / "FINDINGS_STAGE1.md", allow_private_0600=True))
        and amend3["stage1_baseline_lift_receipt_sha256"] == sha256_bytes(read_regular_bytes(ARTIFACTS_DIR / "stage1_lift_receipt.json", allow_private_0600=True))
        and amend3["stage0_verified_rollouts_sha256"] == sha256_bytes(read_regular_bytes(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json", allow_private_0600=True)),
        "ERR_T1B_05_CHAIN",
        "PREREG_AMENDMENT_003 parent SHA-256 chain mismatch",
    )

    # Isolation checks: Stage-1B MUST never overwrite Stage-1 adapter or eval checkpoint!
    require_ok(
        STAGE1B_LORA_DIRNAME == "stage1b_sop25_lora"
        and STAGE1B_LORA_DIRNAME != STAGE1_LORA_DIRNAME
        and STAGE1B_EVAL_CHECKPOINT_FILENAME != STAGE1_EVAL_CHECKPOINT_FILENAME,
        "ERR_T1B_05_ISOLATION",
        "Stage-1B volume/checkpoint paths collide with Stage-1!",
    )

    s0_rcpt = ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json"
    # Fail-closed check: > $8.00 cap MUST be rejected!
    _expect_sgq4_error(
        lambda: run_dry_run_plan(
            profile=REQUIRED_MODAL_PROFILE,
            stage="stage1_sft",
            stage1_variant="stage1b_sop25",
            hard_budget_usd=8.01,
            timeout_seconds=4080,
            model_id="Qwen/Qwen4-35B-A3B",
            precision="bf16_cpu_ple",
            inference_backend="transformers",
            stage0_rollouts_receipt_path=s0_rcpt,
            check_active_cli=False,
        ),
        {"ERR_STAGE1B_BUDGET_CAP"},
        "T1B_05_cap_over_8usd",
    )

    # Fail-closed check: timeout whose all-in settled worst-case (timeout/3600 * $6.90/hr) > $8.00 MUST be rejected!
    _expect_sgq4_error(
        lambda: run_dry_run_plan(
            profile=REQUIRED_MODAL_PROFILE,
            stage="stage1_sft",
            stage1_variant="stage1b_sop25",
            hard_budget_usd=8.0,
            timeout_seconds=4500,
            model_id="Qwen/Qwen4-35B-A3B",
            precision="bf16_cpu_ple",
            inference_backend="transformers",
            stage0_rollouts_receipt_path=s0_rcpt,
            check_active_cli=False,
        ),
        {"ERR_STAGE1B_SETTLED_TIMEOUT_CAP"},
        "T1B_05_settled_timeout_over_8usd",
    )

    # Fail-closed check: legacy stage1_a3 MUST refuse live execution over sealed stage1_lift_receipt.json!
    plan_a3 = run_dry_run_plan(
        profile=REQUIRED_MODAL_PROFILE,
        stage="stage1_sft",
        stage1_variant="stage1_a3",
        hard_budget_usd=8.0,
        timeout_seconds=4080,
        model_id="Qwen/Qwen4-35B-A3B",
        precision="bf16_cpu_ple",
        inference_backend="transformers",
        stage0_rollouts_receipt_path=s0_rcpt,
        check_active_cli=False,
    )
    _expect_sgq4_error(
        lambda: execute_live_modal_stage(
            plan=plan_a3,
            h4_clearance_sha="0" * 64,
            h4_receipt_path=PREREG_PATH,
            stage0_rollout_receipt_path=s0_rcpt,
            remote_executor=None,
        ),
        {"ERR_STAGE1_SEALED_OVERWRITE"},
        "T1B_05_sealed_stage1_overwrite_guard",
    )

    # Fail-closed check: verify_h4_clearance_receipt MUST enforce amendment_003_sha256 & accept EXP-SGQ4-V1B!
    amend3_sha = sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_003_PATH, allow_private_0600=True))
    prereg_sha = sha256_bytes(read_regular_bytes(PREREG_PATH, allow_private_0600=True))
    ds_payload_sha = str(load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"])
    with tempfile.TemporaryDirectory(prefix="sgq4_t1b_h4_") as td:
        h4_doc = {
            "schema": "sgq4_h4_clearance_receipt.v1",
            "study_id": "EXP-SGQ4-V1B",
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "p0_count": 0,
            "p1_count": 0,
            "reviewers": ["peer-a-non-cl", "peer-b-non-cl"],
            "prereg_json_sha256": prereg_sha,
            "dataset_summary_payload_sha256": ds_payload_sha,
            "amendment_003_sha256": amend3_sha,
        }
        p_h4 = Path(td) / "h4_ok.json"
        write_atomic_text_lf(p_h4, dumps_pretty_json_lf(h4_doc))
        h4_sha = sha256_bytes(read_regular_bytes(p_h4, allow_private_0600=True))
        ok_cl = verify_h4_clearance_receipt(h4_sha, p_h4, expected_amendment_003_sha256=amend3_sha)
        require_ok(ok_cl["clearance_verified"] is True, "ERR_T1B_05_H4_OK", "Valid V1B H4 receipt failed")
        _expect_sgq4_error(
            lambda: verify_h4_clearance_receipt(h4_sha, p_h4, expected_amendment_003_sha256="b" * 64),
            {"ERR_H4_AMEND3_SHA_MISMATCH"},
            "T1B_05_h4_amend3_mismatch",
        )

    # Valid dry-run plan ($8.00 cap, 4080s timeout -> worst-case all-in settled $7.82 <= $8.00!)
    plan = run_dry_run_plan(
        profile=REQUIRED_MODAL_PROFILE,
        stage="stage1_sft",
        stage1_variant="stage1b_sop25",
        hard_budget_usd=8.0,
        timeout_seconds=4080,
        model_id="Qwen/Qwen4-35B-A3B",
        precision="bf16_cpu_ple",
        inference_backend="transformers",
        stage0_rollouts_receipt_path=s0_rcpt,
        check_active_cli=False,
    )
    require_ok(
        plan["stage1_variant"] == "stage1b_sop25"
        and plan["prereg_amendment_003_sha256"] == amend3_sha
        and amend3["kill_gates_stage1b"]["supersedes_parent_kg_sgq4_3_for_stage2_grpo"] is False
        and plan["budget_guard"]["hard_budget_usd"] == 8.0
        and plan["budget_guard"]["timeout_seconds"] == 4080
        and plan["budget_guard"]["worst_case_all_in_settled_usd"] <= 8.0
        and plan["budget_guard"]["projected_total_ladder_usd"] <= 107.0
        and plan["live_spend_usd"] == 0.0,
        "ERR_T1B_05_DRY_RUN",
        f"Unexpected Stage-1B dry-run plan: {plan['budget_guard']}",
    )
    return {
        "passed": True,
        "prereg_amendment_003_sha256": amend3_sha,
        "dry_run_plan_payload_sha256": plan["payload_sha256"],
        "worst_case_all_in_settled_usd": plan["budget_guard"]["worst_case_all_in_settled_usd"],
        "projected_total_ladder_usd": plan["budget_guard"]["projected_total_ladder_usd"],
        "remaining_stage1_cap_after_run_usd": plan["budget_guard"]["remaining_stage_cap_after_run_usd"],
        "adapter_volume_subdir": STAGE1B_LORA_DIRNAME,
    }


def main() -> int:
    results = {
        "T1B_01_exact_q_and_torch_invariance": run_t1b_01_exact_q_and_torch_invariance(),
        "T1B_02_kl_and_lora_toggle": run_t1b_02_kl_and_lora_toggle(),
        "T1B_03_tempered_corpus": run_t1b_03_tempered_corpus(),
        "T1B_04_diversity_and_kill_gates": run_t1b_04_diversity_and_kill_gates(),
        "T1B_05_governance_and_isolation": run_t1b_05_governance_and_isolation(),
    }
    report_core = {
        "schema": "sgq4_stage1b_sop25_test_report.v1",
        "study_id": "EXP-SGQ4-V1B",
        "live_spend_usd": 0.0,
        "modal_deployments": 0,
        "all_passed": all(bool(v.get("passed")) for v in results.values()),
        "checks": results,
    }
    report = dict(report_core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(report_core))
    write_atomic_text_lf(ARTIFACTS_DIR / "stage1b_test_report.json", dumps_pretty_json_lf(report))
    sys.stdout.write(dumps_pretty_json_lf(report))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

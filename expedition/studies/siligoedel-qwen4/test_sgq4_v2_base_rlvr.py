#!/usr/bin/env python3
"""Unit tests for EXP-SGQ4-V2 Zero-SFT Direct-from-Base Verifier-Guided Dr. GRPO.

Run locally on CPU ($0, CUDA_VISIBLE_DEVICES="", PYTHONDONTWRITEBYTECODE=1, -I -B):
  CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 \
    PYTHONPATH=. "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B test_sgq4_v2_base_rlvr.py

Zero bare `assert`s; verifies:
1. Lean 4 AST normalizer (`norm_ast_lean_proof`) comment/nested-comment/indent/header-echo invariance & tactic preservation.
2. Exact 1/sqrt(c) AST-dedup Dr. GRPO advantages: exact-Q/FP64 zero-mean, permutation invariance,
   valid > invalid dominance, strict concavity diversity boost, degenerate 0/8 & 8/8 filtering.
3. Clipped Dr. GRPO + LoRA-toggle Schulman k3 KL loss & constant-L_norm length-bias immunity on PyTorch CPU:
   gradient finiteness, bit-exact pi_0 recovery at iter 0 (old_logp == ref_logp, kl == 0.0),
   micro_batch=1 vs micro_batch=2 gradient parity, prior adapter reload at iter >= 1, CPU-PLE bit-exact unchanged!
4. Deterministic 256-prompt RL pool: 0/0 overlap with test_pure_init & val across all 5 dedup keys,
   Apache-2.0/MIT only (0 Meta/AGPL/null), 64 Stage-0 + 192 sweet-spot fresh, adaptive curriculum selector.
5. Isolated checkpoint directory guard (`v2_base_rlvr/` ONLY; refuses `stage1_sft_lora` & `stage1b_sop25_lora`),
   mount-safe `/checkpoints` read preflight, budget cap <= $15.00 (`timeout * 6.90 / 3600 <= cap`),
   H4 0-Claude clearance receipt cryptographic binding, NVML multi-iter aggregation,
   4-arm paired stats + 1/8 tail survival + KG-V2-1/2/3 kill gates, and dry-run plan verification.
"""

from __future__ import annotations

import json
import math
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import torch  # type: ignore[import-not-found]

from sgq4_common import (
    SGQ4Error,
    canonical_json_bytes,
    dumps_pretty_json_lf,
    load_strict_json_file,
    loads_strict_json,
    read_regular_bytes,
    sha256_bytes,
    write_atomic_text_lf,
)
from sgq4_dataset import materialize_record
from modal_sgq4_stage01 import (
    ARTIFACTS_DIR,
    DATASET_SUMMARY_PATH,
    STUDY_DIR,
    _build_tiny_qwen4_mock_model,
    _read_checkpoint_bytes_mount_safe,
)
from sgq4_v2_base_rlvr import (
    STUDY_ID_V2,
    V2_CHECKPOINT_SUBDIR,
    aggregate_nvml_phase_summaries,
    build_v2_rl_prompt_pool,
    compute_chunked_dr_grpo_loss,
    compute_dedup_dr_grpo_group_advantages,
    compute_v2_diversity_metrics,
    compute_v2_iter_lr,
    evaluate_v2_kill_gates,
    evaluate_v2_paired_stats_and_tail,
    norm_ast_lean_proof,
    run_v2_dr_grpo_macro_iter_torch,
    select_macro_iter_prompts,
    strip_lean_comments,
    validate_v2_isolated_checkpoint_dir,
)
from modal_sgq4_v2_base_rlvr import (
    PREREG_V2_PATH,
    V2_DEFAULT_TIMEOUT_SECONDS,
    V2_H4_BOUND_CODE_FILES,
    V2_HARD_BUDGET_CAP_USD,
    build_v2_dry_run_plan,
    enforce_v2_cumulative_spend_guard,
    validate_v2_budget_and_timeout,
    verify_v2_h4_clearance_receipt,
    wait_for_gpu_vram_teardown,
)


def _check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TEST_FAIL: {msg}")


def _expect_sgq4_err(fn: Any, expected_code: str, msg: str) -> None:
    try:
        fn()
    except SGQ4Error as exc:
        if exc.code != expected_code:
            raise RuntimeError(f"TEST_FAIL: {msg}: expected code {expected_code}, got {exc.code} ({exc})") from exc
        return
    raise RuntimeError(f"TEST_FAIL: {msg}: expected SGQ4Error({expected_code}), did not raise")


def test_norm_ast_lean_proof() -> dict[str, Any]:
    sig = "theorem sumFin_zero {n} : sumFin (fun _ : Fin n => 0) = 0"
    p_echo = (
        "theorem sumFin_zero {n} : sumFin (fun _ : Fin n => 0) = 0 := by\n"
        "  -- outer comment\n"
        "  induction n with\n"
        "  | zero => rfl\n"
        "  | succ n ih =>\n"
        "    rw [sumFin_succ]\n"
        "    simp [ih]"
    )
    p_body_indented = (
        ":= by\n"
        "  /- nested /- inner -/ block comment -/\n"
        "  induction n with\n"
        "  | zero => rfl\n"
        "  | succ n ih =>\n"
        "      rw [sumFin_succ];\n"
        "      simp [ih]"
    )
    p_distinct = (
        ":= by\n"
        "  induction n with\n"
        "  | zero => rfl\n"
        "  | succ n ih =>\n"
        "      rw [sumFin_succ]\n"
        "      rw [ih]\n"
        "      rfl"
    )
    k1 = norm_ast_lean_proof(p_echo, statement_signature=sig)
    k2 = norm_ast_lean_proof(p_body_indented, statement_signature=sig)
    k3 = norm_ast_lean_proof(p_distinct, statement_signature=sig)
    _check(k1 == k2 and len(k1) > 0, f"Header-echo + nested comment + indent should match: {k1!r} vs {k2!r}")
    _check(k1 != k3, f"Distinct proof tactics must stay distinct: {k1!r} vs {k3!r}")

    # String literal containing `--` or `/-` must be preserved
    s_lit = ':= by exact "-- not comment /- nope -/"'
    _check('"-- not comment /- nope -/"' in strip_lean_comments(s_lit), "String literal must survive comment stripping")
    # Lean char literal containing `"` must NOT break subsequent comment stripping
    c_lit = ":= by\n  have c := '\"' -- trailing comment\n  rfl"
    _check("-- trailing comment" not in strip_lean_comments(c_lit) and "'\"'" in strip_lean_comments(c_lit), "Char literal desynced comment stripping")
    # Fallback header strip when extract_and_check_immutability raises (mismatched sig)
    k_fb = norm_ast_lean_proof("theorem wrong_hdr : True := by\n  rfl", statement_signature="theorem other_hdr : True")
    _check(k_fb == "by rfl", f"Expected fallback header strip to yield 'by rfl', got {k_fb!r}")
    # `<;>` combinator and inline `;` preserved
    k_comb = norm_ast_lean_proof(":= by constructor <;> rfl")
    _check("< ; >" in k_comb, f"Expected <;> combinator tokens in {k_comb!r}")
    k_inline_semi = norm_ast_lean_proof(":= by rw [h]; simp")
    k_juxt = norm_ast_lean_proof(":= by rw [h] simp")
    _check(k_inline_semi != k_juxt, f"Inline ';' must not collide with juxtaposition: {k_inline_semi!r} vs {k_juxt!r}")
    return {"passed": True, "canonical_key_sample": k1}


def test_dedup_dr_grpo_advantages_invariances() -> dict[str, Any]:
    # 1. Degenerate 0/8 and 8/8 must be inactive with exact 0.0 advantages
    g0 = compute_dedup_dr_grpo_group_advantages([0] * 8, ["bad"] * 8)
    _check(g0["active"] is False and all(a == 0.0 for a in g0["advantages"]), "0/8 group must be inactive")
    g8 = compute_dedup_dr_grpo_group_advantages([1] * 8, [f":= p{i}" for i in range(8)])
    _check(g8["active"] is False and all(a == 0.0 for a in g8["advantages"]), "8/8 group must be inactive")

    # 2. Exact rational verification when multiplicities are perfect squares: c=4 -> 1/2, c=1 -> 1
    # 4 identical clones + 1 novel + 3 invalid: r_dedup = [1/2, 1/2, 1/2, 1/2, 1, 0, 0, 0]
    # Exact sum = 3, mean = 3/8 -> clone adv = 1/8, novel adv = 5/8, invalid adv = -3/8
    proofs_mix = [":= by omega", ":= by\n  omega", ":= by omega -- hi", ":= by /-x-/ omega", ":= by decide", "err", "err", "err"]
    rewards_mix = [1, 1, 1, 1, 1, 0, 0, 0]
    res = compute_dedup_dr_grpo_group_advantages(rewards_mix, proofs_mix)
    _check(res["active"] is True, "5/8 group must be active")
    _check(res["distinct_valid_ast"] == 2, f"Expected 2 distinct ASTs, got {res['distinct_valid_ast']}")
    _check(res["multiplicities"] == [4, 4, 4, 4, 1, 0, 0, 0], f"Unexpected mults: {res['multiplicities']}")
    exact_expected = [Fraction(1, 8)] * 4 + [Fraction(5, 8)] + [Fraction(-3, 8)] * 3
    for got, exp_q in zip(res["advantages"], exact_expected, strict=True):
        _check(abs(got - float(exp_q)) < 1e-14, f"Exact-Q mismatch: got={got} expected={float(exp_q)}")
    _check(abs(sum(res["advantages"])) < 1e-14, "Sum of advantages must be exact zero")

    # 3. Permutation invariance
    perm = [4, 7, 0, 5, 2, 6, 1, 3]
    res_p = compute_dedup_dr_grpo_group_advantages([rewards_mix[i] for i in perm], [proofs_mix[i] for i in perm])
    for new_i, orig_i in enumerate(perm):
        _check(abs(res_p["advantages"][new_i] - res["advantages"][orig_i]) < 1e-14, "Permutation invariance violated")

    # 4. Strict diversity concavity: 4 distinct valid proofs > 4 identical valid clones in total positive credit
    g_dist = compute_dedup_dr_grpo_group_advantages([1, 1, 1, 1, 0, 0, 0, 0], [":= by simp", ":= by omega", ":= by decide", ":= rfl", "x", "x", "x", "x"])
    g_clon = compute_dedup_dr_grpo_group_advantages([1, 1, 1, 1, 0, 0, 0, 0], [":= by simp"] * 4 + ["x"] * 4)
    pos_dist = sum(a for r, a in zip([1, 1, 1, 1, 0, 0, 0, 0], g_dist["advantages"], strict=True) if r == 1)
    pos_clon = sum(a for r, a in zip([1, 1, 1, 1, 0, 0, 0, 0], g_clon["advantages"], strict=True) if r == 1)
    _check(abs(pos_dist - 2.0) < 1e-14 and abs(pos_clon - 1.0) < 1e-14 and pos_dist > pos_clon, f"Expected 2.0 > 1.0, got {pos_dist} vs {pos_clon}")

    # 5. Valid-over-invalid strict dominance even in extreme 6-clone + 1-novel + 1-invalid 7/8 group
    g_ext = compute_dedup_dr_grpo_group_advantages([1] * 7 + [0], [":= rfl"] * 6 + [":= by decide", "bad"])
    min_valid_adv = min(g_ext["advantages"][:7])
    invalid_adv = g_ext["advantages"][7]
    _check(min_valid_adv > invalid_adv, f"Valid adv {min_valid_adv} must strictly exceed invalid {invalid_adv}")
    _check(sum(g_ext["advantages"][:7]) > 0.0, "Total valid group advantage must be strictly positive")

    return {"passed": True, "exact_q_verified": True}


def test_dr_grpo_loss_and_length_bias_immunity() -> dict[str, Any]:
    torch.manual_seed(1234)
    vocab = 32
    # Check exact length-bias immunity: 2x longer wrong sequence gets exact 2x sum of per-token gradients (constant per-token scale!)
    logits_short = torch.randn((4, vocab), dtype=torch.float32, requires_grad=True)
    lbl_s = torch.tensor([1, 2, 3, 4], dtype=torch.long)
    with torch.no_grad():
        lp_s = torch.log_softmax(logits_short, dim=-1).gather(-1, lbl_s.unsqueeze(-1)).squeeze(-1)
    out_s = compute_chunked_dr_grpo_loss(
        active_logits=logits_short,
        active_labels=lbl_s,
        old_logp=lp_s,
        ref_logp=lp_s,
        token_advantages=torch.full((4,), -0.5),
        clip_eps=0.2,
        kl_beta=0.02,
        length_norm_constant=128.0,
        num_step_rollouts=1,
        chunk_tokens=2,
    )
    out_s["loss"].backward()
    g_short = logits_short.grad.detach().clone()

    # Exact duplicate concatenated to 2x length
    logits_long = torch.cat([logits_short.detach(), logits_short.detach()], dim=0).requires_grad_(True)
    lbl_l = torch.cat([lbl_s, lbl_s], dim=0)
    lp_l = torch.cat([lp_s, lp_s], dim=0)
    out_l = compute_chunked_dr_grpo_loss(
        active_logits=logits_long,
        active_labels=lbl_l,
        old_logp=lp_l,
        ref_logp=lp_l,
        token_advantages=torch.full((8,), -0.5),
        clip_eps=0.2,
        kl_beta=0.02,
        length_norm_constant=128.0,
        num_step_rollouts=1,
        chunk_tokens=3,
    )
    out_l["loss"].backward()
    g_long = logits_long.grad.detach()
    # First 4 tokens in 8-token sequence MUST have IDENTICAL gradient to 4-token sequence (zero per-sequence 1/|y| distortion!)
    max_diff = float((g_long[:4] - g_short).abs().max().item())
    _check(max_diff < 1e-6, f"Dr. GRPO length-bias immunity violated: max_diff={max_diff}")
    # Also at pi == pi_0, k3 KL must be exact 0.0
    _check(abs(out_s["kl_sum"]) < 1e-12 and abs(out_s["approx_kl_sum"]) < 1e-12, f"Expected 0 KL at init, got {out_s['kl_sum']}")

    # Check PPO clipping: when rho > 1 + eps and A > 0, gradient through clipped branch is 0!
    logits_hi = torch.randn((4, vocab), dtype=torch.float32, requires_grad=True)
    with torch.no_grad():
        lp_hi = torch.log_softmax(logits_hi, dim=-1).gather(-1, lbl_s.unsqueeze(-1)).squeeze(-1)
    # Set old_logp = lp_hi - 0.5 -> rho = exp(0.5) = 1.6487 > 1.2 (clipped for A > 0!)
    out_clip = compute_chunked_dr_grpo_loss(
        active_logits=logits_hi,
        active_labels=lbl_s,
        old_logp=lp_hi - 0.5,
        ref_logp=lp_hi,
        token_advantages=torch.full((4,), 0.5),
        clip_eps=0.2,
        kl_beta=0.0,
        length_norm_constant=128.0,
        num_step_rollouts=1,
        chunk_tokens=4,
    )
    out_clip["loss"].backward()
    _check(out_clip["clipped_tokens"] == 4, f"Expected all 4 tokens clipped, got {out_clip['clipped_tokens']}")
    _check(float(logits_hi.grad.abs().max().item()) < 1e-7, f"Clipped positive-adv tokens should have 0 PG grad, got {logits_hi.grad.abs().max().item()}")
    return {"passed": True, "length_immunity_diff": max_diff}


def test_torch_macro_iter_lora_toggle_and_reload() -> dict[str, Any]:
    # Build tiny Qwen4 mock model (with CPU PLE + MoE router gate + linear projections)
    torch.manual_seed(20261207)
    model_0 = _build_tiny_qwen4_mock_model()
    active_groups = [
        {
            "record_id": "mock_p0",
            "solved_count": 3,
            "rollouts": [
                {"attempt_index": 1, "jet_index": 0, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [5, 6, 7], "reward": 1, "multiplicity": 1, "advantage": 0.625},
                {"attempt_index": 2, "jet_index": 1, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [5, 8, 9, 10], "reward": 1, "multiplicity": 1, "advantage": 0.625},
                {"attempt_index": 3, "jet_index": 2, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [6, 7], "reward": 1, "multiplicity": 1, "advantage": 0.625},
                {"attempt_index": 4, "jet_index": 3, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [11, 12, 13], "reward": 0, "multiplicity": 0, "advantage": -0.375},
                {"attempt_index": 5, "jet_index": 0, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [14, 15], "reward": 0, "multiplicity": 0, "advantage": -0.375},
                {"attempt_index": 6, "jet_index": 1, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [12, 11, 10, 9], "reward": 0, "multiplicity": 0, "advantage": -0.375},
                {"attempt_index": 7, "jet_index": 2, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [8, 7, 6], "reward": 0, "multiplicity": 0, "advantage": -0.375},
                {"attempt_index": 8, "jet_index": 3, "prompt_token_ids": [1, 2, 3, 4], "completion_token_ids": [15, 14, 13], "reward": 0, "multiplicity": 0, "advantage": -0.375},
            ],
        }
    ]

    # Iter 0 (fresh zero-init B -> pi_{theta_0} == pi_0 bit-exact!)
    res0 = run_v2_dr_grpo_macro_iter_torch(
        model=model_0,
        active_groups=active_groups,
        init_lora_state=None,
        lora_rank=4,
        lora_alpha=8.0,
        lr=1e-2,
        ppo_epochs=2,
        prompts_per_opt_step=1,
        micro_batch_size=2,
        clip_eps=0.2,
        kl_beta=0.02,
        length_norm_constant=16.0,
        kl_chunk_tokens=4,
        seed=20261207,
        device="cpu",
        pad_token_id=0,
    )
    _check(res0["ple_bit_exact_unchanged"] is True, "PLE must remain bit-exact unchanged at iter 0")
    _check(res0["loaded_prev_adapter"] is False, "Iter 0 must not report loaded_prev_adapter")
    _check(res0["old_ref_max_abs_diff_init"] == 0.0, f"Iter 0 old_logp must equal ref_logp bit-exact, got {res0['old_ref_max_abs_diff_init']}")
    _check(res0["opt_steps_completed"] == 2, f"Expected 2 opt steps, got {res0['opt_steps_completed']}")
    _check(res0["step_metrics"][0]["mean_k3_kl_to_base"] == 0.0, f"Step 1 of iter 0 must have exact 0 KL to base, got {res0['step_metrics'][0]['mean_k3_kl_to_base']}")
    _check(res0["step_metrics"][1]["mean_k3_kl_to_base"] > 0.0, "Step 2 must show strictly positive finite KL after LoRA update")
    _check(res0["lora_router_gate_modules"] >= 1, "Must attach router-gate LoRA")

    # Iter 1: fresh model loading iter_0 adapter state -> old_logp != ref_logp (> 0 diff), KL finite, PLE unchanged!
    torch.manual_seed(20261207)
    model_1 = _build_tiny_qwen4_mock_model()
    res1 = run_v2_dr_grpo_macro_iter_torch(
        model=model_1,
        active_groups=active_groups,
        init_lora_state=res0["lora_state_cpu"],
        lora_rank=4,
        lora_alpha=8.0,
        lr=5e-3,
        ppo_epochs=2,
        prompts_per_opt_step=1,
        micro_batch_size=1,
        clip_eps=0.2,
        kl_beta=0.02,
        length_norm_constant=16.0,
        kl_chunk_tokens=4,
        seed=20261208,
        device="cpu",
        pad_token_id=0,
    )
    _check(res1["loaded_prev_adapter"] is True, "Iter 1 must load previous adapter")
    _check(res1["old_ref_max_abs_diff_init"] > 0.0, "Iter 1 old_logp (from iter 0 LoRA) must differ from frozen base ref_logp")
    _check(res1["ple_bit_exact_unchanged"] is True, "PLE must remain bit-exact unchanged at iter 1")

    # Micro-batch parity check (micro_batch=1 vs micro_batch=2 produce identical iter-0 weights!)
    torch.manual_seed(20261207)
    m_mb1 = _build_tiny_qwen4_mock_model()
    torch.manual_seed(20261207)
    m_mb2 = _build_tiny_qwen4_mock_model()
    r_mb1 = run_v2_dr_grpo_macro_iter_torch(
        model=m_mb1, active_groups=active_groups, lora_rank=4, lora_alpha=8.0, lr=1e-3,
        ppo_epochs=1, prompts_per_opt_step=1, micro_batch_size=1, length_norm_constant=16.0, seed=77, device="cpu",
    )
    r_mb2 = run_v2_dr_grpo_macro_iter_torch(
        model=m_mb2, active_groups=active_groups, lora_rank=4, lora_alpha=8.0, lr=1e-3,
        ppo_epochs=1, prompts_per_opt_step=1, micro_batch_size=2, length_norm_constant=16.0, seed=77, device="cpu",
    )
    max_w_diff = max(
        float((r_mb1["lora_state_cpu"][k] - r_mb2["lora_state_cpu"][k]).abs().max().item())
        for k in r_mb1["lora_state_cpu"]
    )
    _check(max_w_diff < 1e-5, f"micro_batch=1 vs 2 parity diff too large: {max_w_diff}")

    # Non-nn.Linear TopKRouter gate test exercising `_V2MoELoRAGate` directly (with direct attr `norm_topk_prob=True`, no `.config`!)
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    class _MockTopKRouter(nn.Module):
        def __init__(self, dim: int, n_exp: int, top_k: int) -> None:
            super().__init__()
            self.weight = nn.Parameter(torch.randn(n_exp, dim) * 0.1)
            self.top_k = top_k
            self.norm_topk_prob = True

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            h = hidden_states.reshape(-1, self.weight.shape[1])
            logits = F.linear(h, self.weight)
            probs = F.softmax(logits, dtype=torch.float32, dim=-1)
            vals, idxs = torch.topk(probs, self.top_k, dim=-1)
            if self.norm_topk_prob:
                vals = vals / vals.sum(dim=-1, keepdim=True)
            return logits, vals.to(logits.dtype), idxs

    class _MockTopKMoEModel(nn.Module):
        def __init__(self, vocab: int = 32, dim: int = 16, n_exp: int = 4) -> None:
            super().__init__()
            self.ple_embedding = nn.Embedding(vocab, dim, dtype=torch.bfloat16)
            self.embed = nn.Embedding(vocab, dim)
            self.q_proj = nn.Linear(dim, dim, bias=False)
            self.mlp = nn.Module()
            self.mlp.gate = _MockTopKRouter(dim, n_exp, top_k=2)
            self.experts = nn.ModuleList([nn.Linear(dim, dim, bias=False) for _ in range(n_exp)])
            self.lm_head = nn.Linear(dim, vocab, bias=False)

        def forward(self, input_ids: Any, attention_mask: Any | None = None, use_cache: bool = False) -> Any:
            h = self.embed(input_ids) + self.ple_embedding(input_ids).to(dtype=torch.float32) * 0.05
            h = self.q_proj(h)
            bsz, seqlen, dim = h.shape
            _rlog, rscores, ridx = self.mlp.gate(h)
            h_flat = h.reshape(-1, dim)
            moe_out = torch.zeros_like(h_flat)
            for k_i in range(ridx.shape[-1]):
                for e_i in range(len(self.experts)):
                    mask = ridx[:, k_i] == e_i
                    if bool(mask.any().item()):
                        moe_out[mask] = moe_out[mask] + self.experts[e_i](h_flat[mask]) * rscores[mask, k_i].unsqueeze(-1)
            return self.lm_head((h_flat + moe_out).reshape(bsz, seqlen, dim))

    torch.manual_seed(20261207)
    topk_model = _MockTopKMoEModel()
    res_topk = run_v2_dr_grpo_macro_iter_torch(
        model=topk_model,
        active_groups=active_groups,
        init_lora_state=None,
        lora_rank=4,
        lora_alpha=8.0,
        lr=1e-2,
        ppo_epochs=2,
        prompts_per_opt_step=1,
        micro_batch_size=2,
        clip_eps=0.2,
        kl_beta=0.02,
        length_norm_constant=16.0,
        kl_chunk_tokens=4,
        seed=20261207,
        device="cpu",
        expected_router_gate_modules=1,
    )
    _check(res_topk["old_ref_max_abs_diff_init"] == 0.0, f"TopKRouter zero-init diff must be exact 0.0, got {res_topk['old_ref_max_abs_diff_init']}")
    _check(res_topk["ple_bit_exact_unchanged"] is True, "TopKRouter model PLE mutated")
    gate_b = res_topk["lora_state_cpu"]["mlp.gate.lora_b"]
    _check(float(gate_b.abs().max().item()) > 0.0, "TopKRouter gate lora_b received zero gradient update!")

    return {
        "passed": True,
        "iter0_kl_step1": res0["step_metrics"][0]["mean_k3_kl_to_base"],
        "iter0_kl_step2": res0["step_metrics"][1]["mean_k3_kl_to_base"],
        "iter1_old_ref_diff": res1["old_ref_max_abs_diff_init"],
        "mb1_vs_mb2_max_w_diff": round(max_w_diff, 8),
        "topk_router_zero_init_diff": res_topk["old_ref_max_abs_diff_init"],
        "topk_router_gate_lora_b_max": round(float(gate_b.abs().max().item()), 6),
    }


def test_real_prompt_pool_zero_leak_and_curriculum() -> dict[str, Any]:
    data_dir = STUDY_DIR / "data"
    mod_sources = load_strict_json_file(data_dir / "module_sources.json")
    train_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (data_dir / "train.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    val_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (data_dir / "val.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    test_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (data_dir / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    s0_doc = load_strict_json_file(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")

    pool = build_v2_rl_prompt_pool(
        train_records=train_recs,
        val_records=val_recs,
        test_records=test_recs,
        stage0_rollout_doc=s0_doc,
        target_pool_size=256,
        min_proof_chars=25,
        max_proof_chars=320,
        seed=20261207,
    )
    m = pool["manifest"]
    _check(m["actual_pool_size"] == 256, f"Expected 256 prompts, got {m['actual_pool_size']}")
    _check(m["stage0_train_count"] == 64 and m["stage0_adaptive_1_to_6_count"] == 28, "Stage-0 core counts mismatch")
    _check(m["fresh_sweet_spot_count"] == 192, "Expected 192 fresh sweet-spot prompts")
    _check(m["audit"]["zero_leak_verified"] is True and m["audit"]["permissive_only_verified"] is True, "Zero-leak/permissive failed")
    for k, ov in m["audit"]["overlaps"].items():
        _check(ov["val"] == 0 and ov["test_pure_init"] == 0, f"Leak on {k}: {ov}")

    # Test deterministic 6-iter curriculum selection covers all 6 iterations cleanly with unique 80-prompt batches
    hist: dict[str, list[int]] = {}
    seen_union: set[str] = set()
    for it_idx in range(6):
        batch = select_macro_iter_prompts(
            pool_records=pool["records"],
            stage0_solved_by_id=pool["stage0_solved_by_id"],
            fresh_record_ids=pool["fresh_record_ids"],
            history_solved_by_id=hist,
            iter_idx=it_idx,
            prompts_per_iter=80,
            seed=20261207,
        )
        _check(len(batch) == 80 and len({r["record_id"] for r in batch}) == 80, f"Bad batch at iter {it_idx}")
        for idx_r, r in enumerate(batch):
            rid = str(r["record_id"])
            seen_union.add(rid)
            hist.setdefault(rid, []).append(idx_r % 9)
    _check(len(seen_union) >= 220, f"Expected broad pool coverage across 6 iters, got {len(seen_union)}/256")
    return {
        "passed": True,
        "pool_size": m["actual_pool_size"],
        "unique_modules": m["unique_modules_covered"],
        "licenses": m["audit"]["license_counts"],
        "repos": m["audit"]["source_repo_counts"],
        "pool_record_ids_sha256": m["pool_record_ids_sha256"],
    }


def test_guards_budget_h4_nvml_and_kill_gates() -> dict[str, Any]:
    # 1. Isolated checkpoint dir guard
    validate_v2_isolated_checkpoint_dir("v2_base_rlvr")
    validate_v2_isolated_checkpoint_dir("v2_base_rlvr/iter_0")
    validate_v2_isolated_checkpoint_dir("v2_base_rlvr/final_adapter")
    _expect_sgq4_err(lambda: validate_v2_isolated_checkpoint_dir("stage1_sft_lora"), "ERR_V2_CKPT_SUBDIR", "Must block stage1_sft_lora")
    _expect_sgq4_err(lambda: validate_v2_isolated_checkpoint_dir("stage1b_sop25_lora"), "ERR_V2_CKPT_SUBDIR", "Must block stage1b_sop25_lora")
    _expect_sgq4_err(lambda: validate_v2_isolated_checkpoint_dir("v2_base_rlvr/stage1_sft_lora"), "ERR_V2_FORBIDDEN_SIBLING_CKPT", "Must block nested sibling")

    # 2. Mount-safe read preflight
    with tempfile.TemporaryDirectory(prefix="sgq4_v2_mount_") as td:
        p = Path(td) / "ckpt.json"
        write_atomic_text_lf(p, '{"ok": true}\n')
        _check(_read_checkpoint_bytes_mount_safe(p) == b'{"ok": true}\n', "Mount-safe read mismatch")

    # 3. Budget & timeout all-in settled guard
    bg = validate_v2_budget_and_timeout(hard_budget_usd=V2_HARD_BUDGET_CAP_USD, timeout_seconds=V2_DEFAULT_TIMEOUT_SECONDS)
    _check(bg["worst_case_all_in_settled_usd"] == 12.65 and bg["within_cap"] is True, f"Unexpected budget guard: {bg}")
    _expect_sgq4_err(lambda: validate_v2_budget_and_timeout(hard_budget_usd=15.01, timeout_seconds=6600), "ERR_V2_BUDGET_CAP", "Must reject > $15 cap")
    _expect_sgq4_err(lambda: validate_v2_budget_and_timeout(hard_budget_usd=15.00, timeout_seconds=7830), "ERR_V2_TIMEOUT_BOUNDS", "Must reject > 7800s")
    _expect_sgq4_err(lambda: validate_v2_budget_and_timeout(hard_budget_usd=15.00, timeout_seconds=1700), "ERR_V2_TIMEOUT_BOUNDS", "Must reject < 1800s")
    _expect_sgq4_err(lambda: validate_v2_budget_and_timeout(hard_budget_usd=10.00, timeout_seconds=6600), "ERR_V2_SETTLED_TIMEOUT_CAP", "Must reject timeout exceeding cap")

    # 4. Complete H4 0-Claude clearance receipt cryptographic binding (ALL code modules + ALL 3 sealed baselines!)
    prereg_raw = read_regular_bytes(PREREG_V2_PATH, allow_private_0600=True)
    prereg_sha = sha256_bytes(prereg_raw)
    prereg_doc = loads_strict_json(prereg_raw.decode("utf-8"))
    ds_sha = load_strict_json_file(DATASET_SUMMARY_PATH)["payload_sha256"]
    sealed_art = dict(prereg_doc["sealed_baseline_artifacts"])
    with tempfile.TemporaryDirectory(prefix="sgq4_v2_h4_") as td:
        good_doc: dict[str, Any] = {
            "schema": "sgq4_h4_clearance_receipt.v1",
            "study_id": STUDY_ID_V2,
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "p0_count": 0,
            "p1_count": 0,
            "snap_gone": 1,
            "reviewers": ["synthetic-h4-peer-unit-test"],
            "prereg_v2_sha256": prereg_sha,
            "dataset_summary_payload_sha256": ds_sha,
            "a0_stage0_live_sha256": sealed_art["a0_stage0_live_sha256"],
            "a2_stage1_live_sha256": sealed_art["a2_stage1_live_sha256"],
            "a3b_stage1b_live_sha256": sealed_art["a3b_stage1b_live_sha256"],
        }
        for key_name, rel_f in V2_H4_BOUND_CODE_FILES.items():
            good_doc[key_name] = sha256_bytes(read_regular_bytes(STUDY_DIR / rel_f, allow_private_0600=True))

        good_p = Path(td) / "good.json"
        write_atomic_text_lf(good_p, dumps_pretty_json_lf(good_doc))
        good_sha = sha256_bytes(read_regular_bytes(good_p, allow_private_0600=True))
        ok_res = verify_v2_h4_clearance_receipt(good_sha, good_p)
        _check(ok_res["clearance_verified"] is True, "Valid H4 receipt must verify")

        # Tampered verifier SHA must fail closed
        bad_ver = dict(good_doc, sgq4_lean_verifier_sha256="0" * 64)
        bv_p = Path(td) / "bad_ver.json"
        write_atomic_text_lf(bv_p, dumps_pretty_json_lf(bad_ver))
        _expect_sgq4_err(lambda: verify_v2_h4_clearance_receipt(sha256_bytes(read_regular_bytes(bv_p, allow_private_0600=True)), bv_p), "ERR_H4_CODE_SHA_MISMATCH", "Must reject mismatched verifier SHA")

        # Tampered baseline SHA must fail closed
        bad_base = dict(good_doc, a0_stage0_live_sha256="0" * 64)
        bb_p = Path(td) / "bad_base.json"
        write_atomic_text_lf(bb_p, dumps_pretty_json_lf(bad_base))
        _expect_sgq4_err(lambda: verify_v2_h4_clearance_receipt(sha256_bytes(read_regular_bytes(bb_p, allow_private_0600=True)), bb_p), "ERR_H4_BASELINE_SHA_MISMATCH", "Must reject mismatched baseline SHA")

        bad_claude = dict(good_doc, reviewers=["claude-opus-5"])
        bad_p = Path(td) / "bad_claude.json"
        write_atomic_text_lf(bad_p, dumps_pretty_json_lf(bad_claude))
        bad_sha = sha256_bytes(read_regular_bytes(bad_p, allow_private_0600=True))
        _expect_sgq4_err(lambda: verify_v2_h4_clearance_receipt(bad_sha, bad_p), "ERR_H4_CLAUDE_FORBIDDEN", "Must block Claude reviewer")

        bad_p0 = dict(good_doc, p0_count=1)
        bp0 = Path(td) / "bad_p0.json"
        write_atomic_text_lf(bp0, dumps_pretty_json_lf(bad_p0))
        _expect_sgq4_err(lambda: verify_v2_h4_clearance_receipt(sha256_bytes(read_regular_bytes(bp0, allow_private_0600=True)), bp0), "ERR_H4_P0_NONZERO", "Must block P0 > 0")

        # 4b. Ledger-aware cumulative pre-spend guard (must block retry over $15 V2 cap and over $107 global cap!)
        led_ok_p = Path(td) / "led_ok.json"
        write_atomic_text_lf(led_ok_p, dumps_pretty_json_lf({"cumulative_total_usd": 13.8214, "cumulative_usd_by_stage": {"v2_base_rlvr": 0.0}, "total_ladder_hard_cap_usd": 107.0}))
        cg_ok = enforce_v2_cumulative_spend_guard(ledger_path=led_ok_p, worst_case_all_in_usd=14.72)
        _check(cg_ok["within_cumulative_caps"] is True, "Clean ledger must pass cumulative guard")

        led_retry_p = Path(td) / "led_retry.json"
        write_atomic_text_lf(led_retry_p, dumps_pretty_json_lf({"cumulative_total_usd": 28.54, "cumulative_usd_by_stage": {"v2_base_rlvr": 14.72}, "total_ladder_hard_cap_usd": 107.0}))
        _expect_sgq4_err(lambda: enforce_v2_cumulative_spend_guard(ledger_path=led_retry_p, worst_case_all_in_usd=14.72), "ERR_V2_CUMULATIVE_CAP", "Retry over $15 V2 cap must fail closed")

        led_glob_p = Path(td) / "led_glob.json"
        write_atomic_text_lf(led_glob_p, dumps_pretty_json_lf({"cumulative_total_usd": 98.0, "cumulative_usd_by_stage": {"v2_base_rlvr": 0.0}, "total_ladder_hard_cap_usd": 107.0}))
        _expect_sgq4_err(lambda: enforce_v2_cumulative_spend_guard(ledger_path=led_glob_p, worst_case_all_in_usd=14.72), "ERR_V2_GLOBAL_LADDER_CAP", "Global ladder > $107 must fail closed")

        led_missing_p = Path(td) / "does_not_exist_ledger.json"
        _expect_sgq4_err(lambda: enforce_v2_cumulative_spend_guard(ledger_path=led_missing_p, worst_case_all_in_usd=14.72), "ERR_V2_LEDGER_MISSING", "Missing ledger must fail closed")

    # 4c. Fail-closed NVML teardown check when CUDA_VISIBLE_DEVICES=""
    td_fail = wait_for_gpu_vram_teardown(timeout_s=0.1, require_nvml=True)
    if not td_fail["nvml_observed"]:
        _check(td_fail["within_teardown_limit"] is False, "require_nvml=True must fail closed when NVML unavailable")

    # 5. Cosine LR schedule check
    lr0 = compute_v2_iter_lr(0, 6, lr_max=3e-5, lr_min=1e-5)
    lr5 = compute_v2_iter_lr(5, 6, lr_max=3e-5, lr_min=1e-5)
    _check(abs(lr0 - 3e-5) < 1e-12 and abs(lr5 - 1e-5) < 1e-12, f"Bad cosine schedule: {lr0} -> {lr5}")

    # 6. Multi-iter NVML aggregation
    seg1 = {
        "nvml_available": True, "telemetry_complete": True, "sample_count": 100,
        "pwr_ok_cnt": 100, "pwr_fail_cnt": 0, "thr_ok_cnt": 100, "thr_fail_cnt": 0,
        "throttle_supported": True, "throttle_mask_u64_hex": "0x0000000000000001",
        "duration_s": 100.0, "total_tokens": 50000, "nvml_avg_power_w": 200.0,
        "nvml_max_power_w": 450.0, "nvml_mean_temp_c": 40.0, "nvml_max_temp_c": 48.0, "energy_j_run": 20000.0,
    }
    seg2 = dict(seg1, duration_s=200.0, energy_j_run=60000.0, total_tokens=150000, nvml_max_power_w=510.0, throttle_mask_u64_hex="0x0000000000000004")
    agg = aggregate_nvml_phase_summaries([seg1, seg2], phase_name="test_phase", token_metric_unit="tokens")
    _check(agg["telemetry_complete"] is True and agg["pwr_valid_ratio"] == 1.0, "NVML agg must be complete")
    _check(abs(agg["energy_j_run"] - 80000.0) < 1e-6 and abs(agg["energy_j_per_tok"] - 0.4) < 1e-6, f"Bad NVML agg math: {agg}")
    _check(agg["throttle_mask_u64_hex"] == "0x0000000000000005", "Throttle union mismatch")
    # Strict 100% valid sample ratio: even 1 pwr_fail must mark telemetry_complete=False!
    seg_bad = dict(seg1, pwr_fail_cnt=1)
    agg_bad = aggregate_nvml_phase_summaries([seg_bad], phase_name="bad_nvml", token_metric_unit="tokens")
    _check(agg_bad["telemetry_complete"] is False, "NVML with pwr_fail_cnt > 0 must not be telemetry_complete")

    # 7. Kill gates KG-V2-1/2/3 PASS and FAIL boundary check
    n = 200
    a0_p1 = [i < 60 for i in range(n)]
    a0_zs = [i < 64 for i in range(n)]
    a0_rep = [i < 92 for i in range(n)]
    a0_p8 = [i < 116 for i in range(n)]
    tail_ids = [f"r_{i}" for i in range(20)]
    # Synthetic passing A4: P@1=84 (42%), ZS=82 (41%), P@8=132 (66%), rep3=110 (55%), Union>=136 (68%), tail=18/20, 2 distinct proofs each
    a4_p8_recs = []
    a4_rep_tr = []
    for i in range(n):
        solved_p8 = i < 132
        solved_p1 = i < 84
        vproofs = [":= by omega", ":= by simp"] if solved_p8 else []
        a4_p8_recs.append(
            {
                "record_id": f"r_{i}",
                "module_family": f"fam_{i % 5}",
                "solved_count": 2 if solved_p8 else 0,
                "pass_at_1": solved_p1,
                "pass_at_k": solved_p8,
                "verified_proofs": vproofs,
                "attempt_verdicts": [{"verified": solved_p8, "error_code": None, "axiom_ok": True, "leanchecker_fresh_ok": True}],
            }
        )
        solved_zs = i < 82
        solved_r = i < 110 or (132 <= i < 136)
        a4_rep_tr.append({"solved": solved_r, "solved_turn": 1 if solved_zs else (2 if solved_r else None)})

    div = compute_v2_diversity_metrics(a4_p8_recs)
    stats = evaluate_v2_paired_stats_and_tail(
        a4_pass8_records=a4_p8_recs,
        a4_repair_traces=a4_rep_tr,
        a0_pass1_solved=a0_p1,
        a0_pass8_solved=a0_p8,
        a0_zero_shot_solved=a0_zs,
        a0_repair3_solved=a0_rep,
        a0_tail_1_of_8_record_ids=tail_ids,
        bootstrap_reps=200,
    )
    kg_pass = evaluate_v2_kill_gates(
        diversity_metrics=div,
        paired_stats=stats,
        iters_planned=6,
        iters_completed=6,
        stopped_on_wall_budget=False,
        stopped_on_oom=False,
        eval_deadline_truncated=False,
        nvml_all_complete=True,
    )
    _check(kg_pass["all_kill_gates_passed"] is True and kg_pass["verdict"] == "PASS_FRONTIER_UNLOCK", f"Expected full PASS: {kg_pass}")

    # Protocol incomplete must fail-closed KG-V2-1
    kg_trunc = evaluate_v2_kill_gates(
        diversity_metrics=div,
        paired_stats=stats,
        iters_planned=6,
        iters_completed=5,
        stopped_on_wall_budget=True,
        stopped_on_oom=False,
        eval_deadline_truncated=False,
        nvml_all_complete=True,
    )
    _check(kg_trunc["KG-V2-1_anti_collapse"]["passed"] is False and kg_trunc["all_kill_gates_passed"] is False, "Incomplete protocol must fail KG-V2-1")

    # 8. Dry-run plan generation
    plan = build_v2_dry_run_plan()
    _check(plan["study_id"] == STUDY_ID_V2 and plan["budget_guard"]["worst_case_all_in_settled_usd"] <= 15.0, "Dry-run plan invalid")
    return {"passed": True, "dry_run_plan_sha": plan["payload_sha256"][:16]}


def main() -> int:
    tests_map = {
        "norm_ast_lean_proof": test_norm_ast_lean_proof(),
        "dedup_dr_grpo_advantages_invariances": test_dedup_dr_grpo_advantages_invariances(),
        "dr_grpo_loss_and_length_bias_immunity": test_dr_grpo_loss_and_length_bias_immunity(),
        "torch_macro_iter_lora_toggle_and_reload": test_torch_macro_iter_lora_toggle_and_reload(),
        "real_prompt_pool_zero_leak_and_curriculum": test_real_prompt_pool_zero_leak_and_curriculum(),
        "guards_budget_h4_nvml_and_kill_gates": test_guards_budget_h4_nvml_and_kill_gates(),
    }
    all_ok = all(bool(v.get("passed")) for v in tests_map.values())
    report = {
        "schema": "sgq4_v2_test_report.v1",
        "study_id": STUDY_ID_V2,
        "tests": tests_map,
        "all_passed": all_ok,
    }
    write_atomic_text_lf(ARTIFACTS_DIR / "v2_test_report.json", dumps_pretty_json_lf(report))
    print(dumps_pretty_json_lf(report))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

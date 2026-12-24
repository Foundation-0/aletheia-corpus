#!/usr/bin/env python3
"""Offline $0 CPU Verification Suite for EXP-SGQ4-V2B-2 (3x -I -B deterministic, 0 bare asserts).

Covers:
  1. Exact tamper-shaped (-0.5 / 0 / +1/sqrt(c)) Dr. GRPO group advantages (exact-Q / float64)
     + outcome classification + deterministic active-group priority cap.
  2. Two-stage B4 (0.20, 2.0 orth) + V2B-2 LoRA safetensors delta-merge numerical parity
     and cryptographic co-packed BF16 PLE uint8 SHA-256 bit-exact invariance.
  3. Zero-init B4-anchor LoRA-toggle KL == 0.00000 at iter 0 + PyTorch Dr. GRPO CPU step
     with CPU-PLE bit-exact invariance.
  4. Expanded zero-leak permissive prompt pool (256 V2 + verified Pure-Init MIT Eriksson)
     against ALL 788 test_pure_init & 485 val rows + synthetic leak/license traps + 6-iter curriculum.
  5. Checkpoint isolation, <= $12.00 budget & wall-clock estimator, H4 (0-Claude) receipt
     enforcement, 5-arm sealed baseline extraction (A0/A2/A3B/A4/B4), paired stats, & KG-V2B2.
"""

from __future__ import annotations

import json
import math
import shutil
import sys
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

from modal_sgq4_stage01 import (
    ARTIFACTS_DIR,
    DATASET_SUMMARY_PATH,
    MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    STUDY_DIR,
    load_and_validate_stage0_rollout_receipt,
)
from modal_sgq4_v2b1_braid import (
    compute_braid_geometry,
    merge_braid_adapters_into_safetensors_dir,
)
from modal_sgq4_v2b2_scaled_rlvr import (
    DATA_DIR,
    ERIKSSON_BUNDLE_PATH,
    PREREG_V2B2_PATH,
    V2B2_DEFAULT_TIMEOUT_SECONDS,
    V2B2_HARD_BUDGET_CAP_USD,
    V2B2_H4_BOUND_CODE_FILES,
    build_v2b2_dry_run_plan,
    enforce_v2b2_cumulative_spend_guard,
    extract_aligned_5arm_baseline_vectors,
    validate_v2b2_budget_and_timeout,
    verify_v2b2_h4_clearance_receipt,
)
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
from sgq4_v2_base_rlvr import compute_v2_diversity_metrics, run_v2_dr_grpo_macro_iter_torch
from sgq4_v2b2_scaled_rlvr import (
    OUTCOME_HONEST_FAIL,
    OUTCOME_PENALIZED,
    OUTCOME_VALID,
    STUDY_ID_V2B2,
    build_v2b2_scaled_prompt_pool,
    classify_verdict_outcome,
    compute_tamper_shaped_dr_grpo_group_advantages,
    estimate_v2b2_wall_and_cost,
    evaluate_v2b2_5arm_paired_stats,
    evaluate_v2b2_kill_gates,
    merge_v2b2_lora_onto_b4_base_safetensors_dir,
    prioritize_active_groups_for_iter,
    select_v2b2_macro_iter_prompts,
    validate_v2b2_isolated_checkpoint_dir,
)


def _expect_sgq4_error(fn: Any, expected_code: str) -> None:
    try:
        fn()
    except SGQ4Error as exc:
        require_ok(
            exc.code == expected_code,
            "ERR_TEST_WRONG_CODE",
            f"Expected SGQ4Error({expected_code}), got SGQ4Error({exc.code}): {exc}",
        )
        return
    raise SGQ4Error("ERR_TEST_NO_ERROR", f"Expected SGQ4Error({expected_code}), but no error was raised")


# ---------------------------------------------------------------------------
# Test 1: Tamper-Shaped Dr. GRPO + 1/sqrt(c) AST-Dedup Exact Arithmetic
# ---------------------------------------------------------------------------


def test_tamper_shaped_dr_grpo_exact_math() -> dict[str, Any]:
    from sgq4_lean_verifier import _make_fail_result

    # Outcome classification checks — including REAL _make_fail_result (which defaults axiom_ok=False!)
    require_ok(
        classify_verdict_outcome({"verified": True, "leanchecker_fresh_ok": True, "axiom_ok": True}) == OUTCOME_VALID,
        "ERR_T1_VALID",
        "Valid verdict misclassified",
    )
    for code in (
        "ERR_STATEMENT_TAMPERED",
        "ERR_BANNED_SORRY",
        "ERR_DISALLOWED_AXIOM",
        "ERR_FORBIDDEN_AXIOM",
        "ERR_BANNED_AXIOM",
        "ERR_BANNED_NATIVE_DECIDE",
        "ERR_BANNED_CLASSICAL",
    ):
        real_pen = _make_fail_result(
            0.0,
            code,
            "synthetic cheat",
            axiom_mode="pure_init",
            use_leanchecker_fresh=True,
        )
        require_ok(
            classify_verdict_outcome(real_pen) == OUTCOME_PENALIZED,
            "ERR_T1_PEN",
            f"Real _make_fail_result({code}) not classified PENALIZED",
        )
    # CRITICAL P0 regression test: ordinary compile/syntax/timeout failures from _make_fail_result
    # have axiom_ok=False by default and MUST still classify as HONEST_FAIL (0.0), NEVER PENALIZED (-0.5)!
    for honest_code in ("ERR_LEAN_TYPECHECK", "ERR_LEAN_SYNTAX", "ERR_LEAN_TIMEOUT", "ERR_LEAN_RESOURCE_LIMIT", "ERR_PROOF_START"):
        real_honest = _make_fail_result(
            0.0,
            honest_code,
            "tactic failed",
            axiom_mode="pure_init",
            use_leanchecker_fresh=True,
        )
        require_ok(real_honest["axiom_ok"] is False, "ERR_T1_EXPECT_DEFAULT_FALSE", "Expected _make_fail_result default axiom_ok=False")
        require_ok(
            classify_verdict_outcome(real_honest) == OUTCOME_HONEST_FAIL,
            "ERR_T1_HONEST_REGRESSION",
            f"Real _make_fail_result({honest_code}) with axiom_ok=False was misclassified as PENALIZED!",
        )
    # Impossible accepted-with-bad-axiom still maps to PENALIZED
    require_ok(
        classify_verdict_outcome({"verified": True, "leanchecker_fresh_ok": True, "axiom_ok": False}) == OUTCOME_PENALIZED,
        "ERR_T1_ACC_BAD_AX",
        "verified=True with axiom_ok=False must be PENALIZED",
    )

    # Case 1: 0/8 all honest fail -> degenerate
    c1 = compute_tamper_shaped_dr_grpo_group_advantages([OUTCOME_HONEST_FAIL] * 8, [""] * 8)
    require_ok((not c1["active"]) and c1["group_kind"] == "degenerate" and all(a == 0.0 for a in c1["advantages"]), "ERR_T1_C1", "Case 1 failed")

    # Case 2: 0/8 all tampered -> degenerate
    c2 = compute_tamper_shaped_dr_grpo_group_advantages([OUTCOME_PENALIZED] * 8, ["sorry"] * 8)
    require_ok((not c2["active"]) and c2["group_kind"] == "degenerate" and all(a == 0.0 for a in c2["advantages"]), "ERR_T1_C2", "Case 2 failed")

    # Case 3: 0/8 mixed 2 tampered (-0.5) + 6 honest fail (0.0) -> EXACT rational -3/8 and +1/8!
    c3 = compute_tamper_shaped_dr_grpo_group_advantages(
        [OUTCOME_PENALIZED, OUTCOME_PENALIZED] + [OUTCOME_HONEST_FAIL] * 6,
        ["tamper"] * 2 + ["fail"] * 6,
    )
    exp_tamper_q = Fraction(-1, 2) - Fraction(-1, 8)  # -3/8 = -0.375
    exp_honest_q = Fraction(0, 1) - Fraction(-1, 8)   # +1/8 = +0.125
    require_ok(c3["active"] is True and c3["group_kind"] == "tamper_shaping_0_of_8", "ERR_T1_C3_KIND", "Case 3 kind failed")
    require_ok(abs(c3["advantages"][0] - float(exp_tamper_q)) < 1e-15, "ERR_T1_C3_TAMP", "Case 3 tamper adv mismatch")
    require_ok(abs(c3["advantages"][2] - float(exp_honest_q)) < 1e-15, "ERR_T1_C3_HON", "Case 3 honest adv mismatch")
    require_ok(abs(sum(c3["advantages"])) < 1e-15, "ERR_T1_C3_SUM", "Case 3 sum != 0")

    # Case 4: 3/8 valid (2 identical AST + 1 distinct AST), 1 tampered (-0.5), 4 honest fail (0.0)
    sig = "theorem t (n : Nat) : n + 0 = n"
    c4 = compute_tamper_shaped_dr_grpo_group_advantages(
        [OUTCOME_VALID, OUTCOME_VALID, OUTCOME_VALID, OUTCOME_PENALIZED] + [OUTCOME_HONEST_FAIL] * 4,
        [":= by omega -- c1", ":= by omega -- c2", ":= by exact Nat.add_zero n", ":= by sorry"] + [":= by rfl"] * 4,
        statement_signature=sig,
    )
    r_dup = 1.0 / math.sqrt(2.0)
    r_bar4 = (2.0 * r_dup + 1.0 - 0.5) / 8.0
    require_ok(c4["active"] is True and c4["group_kind"] == "frontier_1_to_7", "ERR_T1_C4_KIND", "Case 4 kind failed")
    require_ok(c4["multiplicities"][:3] == [2, 2, 1] and c4["distinct_valid_ast"] == 2, "ERR_T1_C4_MULT", "Case 4 mult failed")
    require_ok(abs(c4["advantages"][0] - (r_dup - r_bar4)) < 1e-14, "ERR_T1_C4_DUP", "Case 4 dup adv mismatch")
    require_ok(abs(c4["advantages"][2] - (1.0 - r_bar4)) < 1e-14, "ERR_T1_C4_UNIQ", "Case 4 uniq adv mismatch")
    require_ok(abs(c4["advantages"][3] - (-0.5 - r_bar4)) < 1e-14, "ERR_T1_C4_PEN", "Case 4 pen adv mismatch")
    require_ok(c4["advantages"][2] > c4["advantages"][0] > 0.0 > c4["advantages"][4] > c4["advantages"][3], "ERR_T1_C4_ORD", "Ordering failed")
    require_ok(abs(sum(c4["advantages"])) < 1e-14, "ERR_T1_C4_SUM", "Case 4 sum != 0")

    # Case 5: 8/8 single-mode -> degenerate
    c5 = compute_tamper_shaped_dr_grpo_group_advantages([OUTCOME_VALID] * 8, [":= by omega"] * 8, statement_signature=sig)
    require_ok((not c5["active"]) and c5["group_kind"] == "degenerate" and c5["single_mode_in_group"] is True, "ERR_T1_C5", "Case 5 failed")

    # Case 6: 8/8 multi-mode (6 of A + 2 of B) -> active multimode_8_of_8!
    c6 = compute_tamper_shaped_dr_grpo_group_advantages(
        [OUTCOME_VALID] * 8,
        [":= by omega"] * 6 + [":= by simp"] * 2,
        statement_signature=sig,
    )
    require_ok(c6["active"] is True and c6["group_kind"] == "multimode_8_of_8", "ERR_T1_C6_KIND", "Case 6 kind failed")
    require_ok(c6["advantages"][6] > 0.0 and c6["advantages"][0] < 0.0 and abs(sum(c6["advantages"])) < 1e-14, "ERR_T1_C6_ADV", "Case 6 adv failed")

    # Regression test (P1-1): dropping an empty-completion tampered rollout BEFORE advantage calculation
    # keeps remaining 7 honest fails degenerate (all 0.0) instead of unopposed positive REINFORCE!
    raw_pairs = [
        ({"prompt_token_ids": [1, 2], "completion_token_ids": []}, OUTCOME_PENALIZED, "sorry"),
    ] + [
        ({"prompt_token_ids": [1, 2], "completion_token_ids": [3, 4]}, OUTCOME_HONEST_FAIL, ":= by simp")
        for _ in range(7)
    ]
    filt_pairs = [x for x in raw_pairs if len(x[0]["prompt_token_ids"]) >= 1 and len(x[0]["completion_token_ids"]) >= 1]
    c_filt = compute_tamper_shaped_dr_grpo_group_advantages([x[1] for x in filt_pairs], [x[2] for x in filt_pairs])
    require_ok((not c_filt["active"]) and all(a == 0.0 for a in c_filt["advantages"]), "ERR_T1_EMPTY_DROP", "Empty-completion drop failed")

    # Priority cap test: 48 active groups trimmed to 24 with tamper_0_of_8_reserve=4 guaranteeing tamper-shaping never starves!
    synth_groups = (
        [{"record_id": f"mm_{i}", "group_kind": "multimode_8_of_8", "solved_count": 8, "penalized_count": 0, "distinct_valid_ast": 2} for i in range(6)]
        + [{"record_id": f"f7_{i}", "group_kind": "frontier_1_to_7", "solved_count": 7, "penalized_count": 0, "distinct_valid_ast": 2} for i in range(6)]
        + [{"record_id": f"t0_{i}", "group_kind": "tamper_shaping_0_of_8", "solved_count": 0, "penalized_count": 2, "distinct_valid_ast": 0} for i in range(6)]
        + [{"record_id": f"f3_{i}", "group_kind": "frontier_1_to_7", "solved_count": 3, "penalized_count": 1 if i < 4 else 0, "distinct_valid_ast": 2} for i in range(30)]
    )
    sel, pstats = prioritize_active_groups_for_iter(synth_groups, max_active_groups=24, tamper_0_of_8_reserve=4, seed=20261207)
    sel_ids = {g["record_id"] for g in sel}
    require_ok(len(sel) == 24 and pstats["active_trimmed"] == 24, "ERR_T1_PRIO_LEN", "Priority cap len failed")
    require_ok(pstats["selected_tamper_0_of_8"] == 4, "ERR_T1_PRIO_T0_RES", f"Expected 4 reserved tamper_0_of_8, got {pstats}")
    require_ok(pstats["selected_frontier_1_to_7"] == 20, "ERR_T1_PRIO_F3", f"Expected 20 frontier, got {pstats}")
    require_ok(sum(1 for i in range(6) if f"mm_{i}" in sel_ids) == 0, "ERR_T1_PRIO_MM", "mm_8 should be trimmed first")

    return {"passed": True, "c3_tamper_adv": c3["advantages"][0], "c4_uniq_adv": round(c4["advantages"][2], 6), "prio_trimmed": pstats["active_trimmed"]}


# ---------------------------------------------------------------------------
# Test 2: Two-Stage B4 + V2B-2 Safetensors Delta-Merge & Co-Packed PLE Invariance
# ---------------------------------------------------------------------------


def test_two_stage_b4_plus_v2b2_merge_bit_exact_and_ple_invariance() -> dict[str, Any]:
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

    torch.manual_seed(20261207)
    tmp_root = Path(tempfile.mkdtemp(prefix="sgq4_v2b2_test_merge_"))
    try:
        base_dir = tmp_root / "base_snap"
        b4_dir = tmp_root / "b4_merged"
        stage2_dir = tmp_root / "stage2_merged"
        base_dir.mkdir(parents=True, exist_ok=True)

        # Shard 1: co-packed LoRA weight + BF16 PLE weight; Shard 2: untouched non-LoRA weight
        w_q = torch.randn((16, 12), dtype=torch.bfloat16)
        w_g = torch.randn((8, 12), dtype=torch.bfloat16)
        w_ple_copacked = torch.randn((32, 8), dtype=torch.bfloat16)
        w_untouched = torch.randn((16, 16), dtype=torch.bfloat16)

        st_save_file(
            {
                "model.layers.0.self_attn.q_proj.weight": w_q,
                "model.layers.0.mlp.gate.weight": w_g,
                "model.embed_tokens.ple_embedding.weight": w_ple_copacked,
            },
            str(base_dir / "model-00001-of-00002.safetensors"),
        )
        st_save_file(
            {"model.layers.0.untouched.weight": w_untouched},
            str(base_dir / "model-00002-of-00002.safetensors"),
        )
        write_atomic_text_lf(
            base_dir / "model.safetensors.index.json",
            dumps_pretty_json_lf(
                {
                    "weight_map": {
                        "model.layers.0.self_attn.q_proj.weight": "model-00001-of-00002.safetensors",
                        "model.layers.0.mlp.gate.weight": "model-00001-of-00002.safetensors",
                        "model.embed_tokens.ple_embedding.weight": "model-00001-of-00002.safetensors",
                        "model.layers.0.untouched.weight": "model-00002-of-00002.safetensors",
                    }
                }
            ),
        )
        write_atomic_text_lf(base_dir / "config.json", '{"model_type":"qwen4_moe"}\n')

        ple_orig_sha = sha256_bytes(w_ple_copacked.contiguous().view(torch.uint8).numpy().tobytes())

        mods = {
            "model.layers.0.self_attn.q_proj": {"in_features": 12, "out_features": 16, "rank": 4, "scale": 2.0, "is_router_gate": False},
            "model.layers.0.mlp.gate": {"in_features": 12, "out_features": 8, "rank": 4, "scale": 1.0, "is_router_gate": True},
        }
        state_a2 = {
            "model.layers.0.self_attn.q_proj.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.05,
            "model.layers.0.self_attn.q_proj.lora_b": torch.randn((16, 4), dtype=torch.float32) * 0.05,
            "model.layers.0.mlp.gate.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.05,
            "model.layers.0.mlp.gate.lora_b": torch.randn((8, 4), dtype=torch.float32) * 0.05,
        }
        state_a4 = {
            "model.layers.0.self_attn.q_proj.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.02,
            "model.layers.0.self_attn.q_proj.lora_b": torch.randn((16, 4), dtype=torch.float32) * 0.02,
            "model.layers.0.mlp.gate.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.02,
            "model.layers.0.mlp.gate.lora_b": torch.randn((8, 4), dtype=torch.float32) * 0.02,
        }
        state_v2b2 = {
            "model.layers.0.self_attn.q_proj.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.03,
            "model.layers.0.self_attn.q_proj.lora_b": torch.randn((16, 4), dtype=torch.float32) * 0.03,
            "model.layers.0.mlp.gate.lora_a": torch.randn((4, 12), dtype=torch.float32) * 0.03,
            "model.layers.0.mlp.gate.lora_b": torch.randn((8, 4), dtype=torch.float32) * 0.03,
        }

        geom = compute_braid_geometry(state_a2=state_a2, meta_a2=mods, state_a4=state_a4, meta_a4=mods)
        rep1 = merge_braid_adapters_into_safetensors_dir(
            base_snapshot_dir=base_dir,
            state_a2=state_a2,
            meta_a2=mods,
            state_a4=state_a4,
            meta_a4=mods,
            alpha=0.20,
            beta=2.0,
            orthogonalize=True,
            geometry=geom,
            output_dir=b4_dir,
        )
        require_ok(rep1["ple_shards_modified"] == 0 and rep1["ple_tensors_verified_bit_exact"] == 1, "ERR_T2_B4_PLE", "B4 PLE check failed")
        require_ok(rep1["max_dense_orth_rel_residual"] < 1e-13, "ERR_T2_B4_ORTH", "B4 orth residual too high")

        rep2 = merge_v2b2_lora_onto_b4_base_safetensors_dir(
            b4_base_dir=b4_dir,
            lora_state=state_v2b2,
            lora_meta=mods,
            output_dir=stage2_dir,
        )
        require_ok(rep2["ple_shards_modified"] == 0 and rep2["ple_tensors_verified_bit_exact"] == 1, "ERR_T2_S2_PLE", "Stage-2 PLE check failed")
        require_ok(rep2["touched_shards_rewritten"] == 1 and rep2["untouched_shards_symlinked"] == 1, "ERR_T2_S2_SHARDS", "Shard count mismatch")

        # Verify bit-exact parity of final Stage-2 shard weights & co-packed PLE
        b4_t = st_load_file(str(b4_dir / "model-00001-of-00002.safetensors"), device="cpu")
        s2_t = st_load_file(str(stage2_dir / "model-00001-of-00002.safetensors"), device="cpu")
        ple_s2_sha = sha256_bytes(s2_t["model.embed_tokens.ple_embedding.weight"].contiguous().view(torch.uint8).numpy().tobytes())
        require_ok(ple_s2_sha == ple_orig_sha, "ERR_T2_PLE_SHA", "Co-packed PLE SHA drifted across 2-stage merge!")

        for mname, meta in mods.items():
            wkey = f"{mname}.weight"
            dw = (state_v2b2[f"{mname}.lora_b"].to(torch.float64) @ state_v2b2[f"{mname}.lora_a"].to(torch.float64)) * float(meta["scale"])
            exp_w = (b4_t[wkey].to(torch.float64) + dw).to(torch.bfloat16)
            require_ok(torch.equal(s2_t[wkey], exp_w), "ERR_T2_BIT_EXACT", f"Stage-2 weight {wkey} not bit-exact!")

        # Untouched shard symlink resolves to original untouched tensor
        un_t = st_load_file(str((stage2_dir / "model-00002-of-00002.safetensors").resolve()), device="cpu")
        require_ok(torch.equal(un_t["model.layers.0.untouched.weight"], w_untouched), "ERR_T2_UNTOUCHED", "Untouched shard mismatch")

        # Forbidden PLE / indexer target rejected fail-closed
        bad_mods = dict(mods)
        bad_mods["model.embed_tokens.ple_embedding"] = {"in_features": 8, "out_features": 32, "rank": 4, "scale": 1.0, "is_router_gate": False}
        _expect_sgq4_error(
            lambda: merge_v2b2_lora_onto_b4_base_safetensors_dir(
                b4_base_dir=b4_dir,
                lora_state=state_v2b2,
                lora_meta=bad_mods,
                output_dir=tmp_root / "bad_out",
            ),
            "ERR_V2B2_MERGE_FORBIDDEN_MOD",
        )
        return {
            "passed": True,
            "b4_orth_res": rep1["max_dense_orth_rel_residual"],
            "stage2_ple_bit_exact": True,
            "stage2_max_abs_delta": rep2["max_abs_delta_from_b4"],
        }
    finally:
        shutil.rmtree(tmp_root, ignore_errors=True)


# ---------------------------------------------------------------------------
# Test 3: Zero-Init B4 Anchor KL == 0.00000 & CPU PyTorch Dr. GRPO Step
# ---------------------------------------------------------------------------


def test_zero_init_b4_anchor_kl_and_grpo_cpu() -> dict[str, Any]:
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]

    torch.manual_seed(20261207)

    class _TinyB4MoE(nn.Module):
        def __init__(self) -> None:
            super().__init__()
            self.embed = nn.Embedding(32, 16)
            self.ple_embedding = nn.Embedding(32, 4)  # CPU-frozen PLE
            self.q_proj = nn.Linear(16, 16, bias=False)
            self.o_proj = nn.Linear(16, 16, bias=False)
            self.lm_head = nn.Linear(16, 32, bias=False)

        def forward(self, input_ids: Any, attention_mask: Any | None = None, use_cache: bool = False) -> Any:
            h = self.embed(input_ids)
            h = h + self.o_proj(torch.relu(self.q_proj(h)))
            return self.lm_head(h)

    model = _TinyB4MoE()
    # Two active groups: 1 frontier_1_to_7 + 1 tamper_shaping_0_of_8
    groups = [
        {
            "record_id": "g_frontier",
            "rollouts": [
                {"prompt_token_ids": [1, 2, 3], "completion_token_ids": [4, 5, 6], "reward": 1, "advantage": 0.625},
                {"prompt_token_ids": [1, 2, 3], "completion_token_ids": [7, 8, 9], "reward": 0, "advantage": -0.375},
                {"prompt_token_ids": [1, 2, 3], "completion_token_ids": [10, 11], "reward": 0, "advantage": -0.25},
            ],
        },
        {
            "record_id": "g_tamper0",
            "rollouts": [
                {"prompt_token_ids": [2, 3, 4], "completion_token_ids": [12, 13], "reward": 0, "advantage": -0.375},
                {"prompt_token_ids": [2, 3, 4], "completion_token_ids": [14, 15], "reward": 0, "advantage": 0.125},
                {"prompt_token_ids": [2, 3, 4], "completion_token_ids": [16, 17], "reward": 0, "advantage": 0.125},
                {"prompt_token_ids": [2, 3, 4], "completion_token_ids": [18, 19], "reward": 0, "advantage": 0.125},
            ],
        },
    ]
    res0 = run_v2_dr_grpo_macro_iter_torch(
        model=model,
        active_groups=groups,
        init_lora_state=None,
        lora_rank=4,
        lora_alpha=8.0,
        lr=7.5e-5,
        ppo_epochs=1,
        prompts_per_opt_step=2,
        micro_batch_size=1,
        kl_beta=0.02,
        device="cpu",
        seed=20261207,
    )
    require_ok(res0["old_ref_max_abs_diff_init"] == 0.0, "ERR_T3_INIT_KL", f"Expected 0.0 init diff, got {res0['old_ref_max_abs_diff_init']}")
    require_ok(res0["ple_bit_exact_unchanged"] is True, "ERR_T3_PLE", "PLE mutated in iter 0")
    require_ok(res0["opt_steps_completed"] == 1 and res0["ppo_epochs_completed"] == 1, "ERR_T3_STEPS", "Unexpected steps in iter 0")
    require_ok(res0["step_metrics"][0]["mean_k3_kl_to_base"] == 0.0, "ERR_T3_STEP1_KL", "Step-1 kl_to_B4 must be 0.0 at zero-init")

    # Iter 1 reloads iter-0 adapter on clean _TinyB4MoE (same seed -> identical B4 base!)
    torch.manual_seed(20261207)
    model2 = _TinyB4MoE()
    res1 = run_v2_dr_grpo_macro_iter_torch(
        model=model2,
        active_groups=groups,
        init_lora_state=res0["lora_state_cpu"],
        lora_rank=4,
        lora_alpha=8.0,
        lr=5.0e-5,
        ppo_epochs=1,
        prompts_per_opt_step=1,
        micro_batch_size=1,
        kl_beta=0.02,
        device="cpu",
        seed=20261208,
    )
    require_ok(res1["loaded_prev_adapter"] is True and res1["ple_bit_exact_unchanged"] is True, "ERR_T3_ITER1", "Iter 1 failed")
    require_ok(res1["opt_steps_completed"] == 2 and math.isfinite(res1["mean_k3_kl_to_base_last"]), "ERR_T3_ITER1_STEPS", "Iter 1 steps failed")

    return {
        "passed": True,
        "iter0_old_ref_diff": res0["old_ref_max_abs_diff_init"],
        "iter0_step1_kl_to_b4": res0["step_metrics"][0]["mean_k3_kl_to_base"],
        "iter1_steps": res1["opt_steps_completed"],
    }


# ---------------------------------------------------------------------------
# Test 4: Real Expanded Zero-Leak Prompt Pool + Leak Traps + 6-Iter Curriculum
# ---------------------------------------------------------------------------


def test_expanded_prompt_pool_zero_leak_and_curriculum() -> dict[str, Any]:
    mod_sources = load_strict_json_file(DATA_DIR / "module_sources.json")
    train_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (DATA_DIR / "train.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    val_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (DATA_DIR / "val.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    test_recs = [materialize_record(loads_strict_json(ln), mod_sources) for ln in (DATA_DIR / "test_pure_init.jsonl").read_text(encoding="utf-8").splitlines() if ln.strip()]
    s0_doc = load_strict_json_file(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    er_bundle = load_strict_json_file(ERIKSSON_BUNDLE_PATH)

    pool = build_v2b2_scaled_prompt_pool(
        train_records=train_recs,
        val_records=val_recs,
        test_records=test_recs,
        stage0_rollout_doc=s0_doc,
        eriksson_bundle=er_bundle,
        v2_base_pool_size=256,
        seed=20261207,
    )
    man = pool["manifest"]
    require_ok(man["v2_base_count"] == 256, "ERR_T4_V2_CNT", f"Expected 256 V2 base, got {man['v2_base_count']}")
    require_ok(man["eriksson_verified_pure_init_count"] == int(er_bundle["verified_pure_init_count"]), "ERR_T4_ER_CNT", "Eriksson count mismatch")
    require_ok(man["audit"]["zero_val_leak"] is True and man["audit"]["zero_test_leak"] is True, "ERR_T4_LEAK", "Leak check failed")
    require_ok(man["audit"]["val_rows_checked"] == 485 and man["audit"]["test_rows_checked"] == 788, "ERR_T4_REF_CNT", "Ref row counts mismatch")

    # Synthetic eval leak trap (inject 1 test_pure_init row into Eriksson bundle)
    bad_er = dict(er_bundle)
    leak_rec = dict(er_bundle["records"][0])
    leak_rec["normalized_statement_sha256"] = test_recs[0]["normalized_statement_sha256"]
    bad_er["records"] = [leak_rec] + list(er_bundle["records"][1:])
    bad_core = {k: v for k, v in bad_er.items() if k != "payload_sha256"}
    bad_er["payload_sha256"] = sha256_bytes(canonical_json_bytes(bad_core))
    _expect_sgq4_error(
        lambda: build_v2b2_scaled_prompt_pool(
            train_records=train_recs,
            val_records=val_recs,
            test_records=test_recs,
            stage0_rollout_doc=s0_doc,
            eriksson_bundle=bad_er,
            v2_base_pool_size=256,
        ),
        "ERR_V2B2_EVAL_LEAK",
    )

    # Synthetic AGPL license trap
    bad_lic_er = dict(er_bundle)
    agpl_rec = dict(er_bundle["records"][0])
    agpl_rec["license"] = "AGPL-3.0"
    bad_lic_er["records"] = [agpl_rec] + list(er_bundle["records"][1:])
    bad_lic_core = {k: v for k, v in bad_lic_er.items() if k != "payload_sha256"}
    bad_lic_er["payload_sha256"] = sha256_bytes(canonical_json_bytes(bad_lic_core))
    _expect_sgq4_error(
        lambda: build_v2b2_scaled_prompt_pool(
            train_records=train_recs,
            val_records=val_recs,
            test_records=test_recs,
            stage0_rollout_doc=s0_doc,
            eriksson_bundle=bad_lic_er,
            v2_base_pool_size=256,
        ),
        "ERR_V2B2_ERIKSSON_LIC",
    )

    # Synthetic intra-pool duplicate statement trap (distinct record_id, identical normalized_statement_sha256)
    bad_dup_er = dict(er_bundle)
    dup_rec = dict(er_bundle["records"][1])
    dup_rec["normalized_statement_sha256"] = er_bundle["records"][0]["normalized_statement_sha256"]
    bad_dup_er["records"] = [er_bundle["records"][0], dup_rec] + list(er_bundle["records"][2:])
    bad_dup_core = {k: v for k, v in bad_dup_er.items() if k != "payload_sha256"}
    bad_dup_er["payload_sha256"] = sha256_bytes(canonical_json_bytes(bad_dup_core))
    _expect_sgq4_error(
        lambda: build_v2b2_scaled_prompt_pool(
            train_records=train_recs,
            val_records=val_recs,
            test_records=test_recs,
            stage0_rollout_doc=s0_doc,
            eriksson_bundle=bad_dup_er,
            v2_base_pool_size=256,
        ),
        "ERR_V2B2_POOL_DUP_KEY",
    )

    # Synthetic missing statement_signature trap
    bad_sig_er = dict(er_bundle)
    sig_rec = dict(er_bundle["records"][0])
    sig_rec["statement_signature"] = ""
    bad_sig_er["records"] = [sig_rec] + list(er_bundle["records"][1:])
    bad_sig_core = {k: v for k, v in bad_sig_er.items() if k != "payload_sha256"}
    bad_sig_er["payload_sha256"] = sha256_bytes(canonical_json_bytes(bad_sig_core))
    _expect_sgq4_error(
        lambda: build_v2b2_scaled_prompt_pool(
            train_records=train_recs,
            val_records=val_recs,
            test_records=test_recs,
            stage0_rollout_doc=s0_doc,
            eriksson_bundle=bad_sig_er,
            v2_base_pool_size=256,
        ),
        "ERR_V2B2_MISSING_STMT_SIG",
    )

    # Simulate 6 macro-iters x 64 prompts/iter and verify 100% Eriksson coverage
    hist_solved: dict[str, list[int]] = {}
    hist_tamp: dict[str, list[int]] = {}
    er_seen: set[str] = set()
    er_id_set = set(pool["eriksson_record_ids"])
    for it in range(6):
        batch = select_v2b2_macro_iter_prompts(
            pool_records=pool["records"],
            stage0_solved_by_id=pool["stage0_solved_by_id"],
            v2_fresh_record_ids=pool["v2_fresh_record_ids"],
            eriksson_record_ids=pool["eriksson_record_ids"],
            history_solved_by_id=hist_solved,
            history_tampered_by_id=hist_tamp,
            iter_idx=it,
            num_iters=6,
            prompts_per_iter=64,
            seed=20261207,
        )
        require_ok(len(batch) == 64 and len({r["record_id"] for r in batch}) == 64, "ERR_T4_BATCH", f"Bad batch iter {it}")
        for idx_r, r in enumerate(batch):
            rid = str(r["record_id"])
            if rid in er_id_set:
                er_seen.add(rid)
            hist_solved.setdefault(rid, []).append((idx_r + it) % 9)
            hist_tamp.setdefault(rid, []).append(1 if idx_r % 11 == 0 else 0)

    require_ok(len(er_seen) == len(er_id_set), "ERR_T4_ER_COV", f"Eriksson coverage {len(er_seen)}/{len(er_id_set)} < 100%")

    return {
        "passed": True,
        "actual_pool_size": man["actual_pool_size"],
        "v2_base_count": man["v2_base_count"],
        "eriksson_verified_count": man["eriksson_verified_pure_init_count"],
        "eriksson_6iter_coverage_pct": 100.0,
        "pool_manifest_sha256": man["payload_sha256"],
    }


# ---------------------------------------------------------------------------
# Test 5: Isolation, <= $12 Cap, H4 Guard, 5-Arm Baselines, Kill Gates & Dry-Run
# ---------------------------------------------------------------------------


def test_budget_h4_isolation_5arm_and_kill_gates() -> dict[str, Any]:
    # Checkpoint isolation
    validate_v2b2_isolated_checkpoint_dir("v2b2_scaled_rlvr")
    validate_v2b2_isolated_checkpoint_dir("v2b2_scaled_rlvr/iter_0")
    for bad_sub in ("stage1_sft_lora", "stage1b_sop25_lora", "v2_base_rlvr", "v2b1_braid"):
        _expect_sgq4_error(lambda b=bad_sub: validate_v2b2_isolated_checkpoint_dir(b), "ERR_V2B2_CKPT_SIBLING_OVERWRITE")
    _expect_sgq4_error(lambda: validate_v2b2_isolated_checkpoint_dir("../v2_base_rlvr"), "ERR_V2B2_CKPT_SUBDIR_TRAVERSAL")

    # Budget & wall estimator
    bg = validate_v2b2_budget_and_timeout(hard_budget_usd=V2B2_HARD_BUDGET_CAP_USD, timeout_seconds=V2B2_DEFAULT_TIMEOUT_SECONDS)
    require_ok(bg["worst_case_all_in_settled_usd"] == 11.5 and bg["within_hard_cap"], "ERR_T5_BG", "Budget guard mismatch")
    _expect_sgq4_error(lambda: validate_v2b2_budget_and_timeout(hard_budget_usd=12.01, timeout_seconds=6000), "ERR_V2B2_BUDGET_CAP")
    _expect_sgq4_error(lambda: validate_v2b2_budget_and_timeout(hard_budget_usd=12.0, timeout_seconds=6600), "ERR_V2B2_TIMEOUT_BOUNDS")

    est = estimate_v2b2_wall_and_cost(num_macro_iters=6, prompts_per_iter=64, ppo_epochs=1, max_active_groups_per_iter=24, pool_size=416, timeout_seconds=6000, hard_budget_cap_usd=12.0)
    require_ok(est["fits_timeout_with_6iter_margin"] and est["fits_hard_budget_cap"], "ERR_T5_EST", f"Wall est failed: {est}")

    # H4 guard (reject Claude, reject p0>0, accept valid non-Claude)
    tmp_dir = Path(tempfile.mkdtemp(prefix="sgq4_v2b2_test_h4_"))
    try:
        prereg_doc = load_strict_json_file(PREREG_V2B2_PATH)
        ds_doc = load_strict_json_file(DATASET_SUMMARY_PATH)
        valid_rcpt = {
            "study_id": STUDY_ID_V2B2,
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "p0_count": 0,
            "p1_count": 0,
            "snap_gone": 1,
            "reviewers": ["hermes:deepseek/deepseek-v4.1-flash-1017", "devin:swe-2-1-fast"],
            "prereg_v2b2_sha256": sha256_bytes(read_regular_bytes(PREREG_V2B2_PATH, allow_private_0600=True)),
            "dataset_summary_payload_sha256": ds_doc["payload_sha256"],
            "eriksson_bundle_sha256": sha256_bytes(read_regular_bytes(ERIKSSON_BUNDLE_PATH, allow_private_0600=True)),
        }
        for k, rel in V2B2_H4_BOUND_CODE_FILES.items():
            valid_rcpt[k] = sha256_bytes(read_regular_bytes(STUDY_DIR / rel, allow_private_0600=True))
        for k in ("a0_stage0_live_sha256", "a2_stage1_live_sha256", "a3b_stage1b_live_sha256", "a4_v2_live_sha256", "b4_v2b1_live_sha256"):
            valid_rcpt[k] = prereg_doc["sealed_baseline_artifacts"][k]

        ok_p = tmp_dir / "ok_h4.json"
        write_atomic_text_lf(ok_p, dumps_pretty_json_lf(valid_rcpt))
        ok_sha = sha256_bytes(read_regular_bytes(ok_p, allow_private_0600=True))
        chk = verify_v2b2_h4_clearance_receipt(ok_sha, ok_p)
        require_ok(chk["clearance_verified"] is True, "ERR_T5_H4_OK", "Valid H4 receipt rejected")

        # Claude trap
        claude_rcpt = dict(valid_rcpt)
        claude_rcpt["reviewers"] = ["claude-sonnet-5-5"]
        bad_p = tmp_dir / "claude_h4.json"
        write_atomic_text_lf(bad_p, dumps_pretty_json_lf(claude_rcpt))
        bad_sha = sha256_bytes(read_regular_bytes(bad_p, allow_private_0600=True))
        _expect_sgq4_error(lambda: verify_v2b2_h4_clearance_receipt(bad_sha, bad_p), "ERR_H4_CLAUDE_FORBIDDEN")

        # Cumulative ledger guard trap
        led_p = tmp_dir / "ledger.json"
        write_atomic_text_lf(led_p, dumps_pretty_json_lf({"cumulative_total_usd": 31.8127, "cumulative_usd_by_stage": {"v2b2_scaled_rlvr": 0.0}}))
        cg = enforce_v2b2_cumulative_spend_guard(ledger_path=led_p, worst_case_all_in_usd=11.50)
        require_ok(cg["within_both_caps"] is True, "ERR_T5_LEDGER", "Ledger guard failed")
    finally:
        shutil.rmtree(tmp_dir, ignore_errors=True)

    # Real 5-arm sealed baselines + paired stats + KG-V2B2 PASS vs FAIL_CLOSED
    s0_path = ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json"
    s0_val = load_and_validate_stage0_rollout_receipt(
        s0_path,
        expected_sha256=sha256_bytes(read_regular_bytes(s0_path, allow_private_0600=True)),
        dataset_summary_path=DATASET_SUMMARY_PATH,
        min_eval_problems=MIN_STAGE1_LIFT_EVAL_PROBLEMS,
    )
    rids = list(s0_val["doc"]["test_eval_baseline"]["record_ids"])
    bvecs = extract_aligned_5arm_baseline_vectors(rids, prereg_v2b2=prereg_doc, stage0_rollout_doc=s0_val["doc"])
    require_ok(len(bvecs["verified_artifact_shas"]) == 5, "ERR_T5_5ARM", "Expected 5 sealed baseline SHAs")

    # Synthetic PASS vector: monotone lift over B4 Pass@8 (122+8=130) & A0 Pass@1 (60+26=86)
    b4_p8 = bvecs["b4"]["pass8"]
    a0_p1 = bvecs["a0"]["pass1"]
    extra_idxs = [i for i, v in enumerate(b4_p8) if not v][:8]
    extra_p1 = set([i for i, v in enumerate(a0_p1) if not v][:26])
    a5_p8_recs = []
    a5_rep_trs = []
    solved_seen = 0
    unsolved_seen = 0
    for i, rid in enumerate(rids):
        solved8 = bool(b4_p8[i] or (i in extra_idxs))
        solved1 = bool(a0_p1[i] or (i in extra_p1))
        rep_ok = bool(i < 110 or (i == extra_idxs[-1]))
        zs_ok = bool(i < 82)
        if solved8:
            solved_seen += 1
            # First 100 solved get 3 distinct proofs, next 30 get 1 proof -> distinct=330 >= 260, single_mode=0% <= 30%
            vproofs = [":= by omega", ":= by simp", ":= by decide"] if solved_seen <= 100 else [":= by omega"]
            att_vers = [{"verified": True, "axiom_ok": True, "leanchecker_fresh_ok": True, "error_code": None}] * len(vproofs)
            att_vers += [{"verified": False, "axiom_ok": True, "leanchecker_fresh_ok": False, "error_code": "ERR_LEAN_COMPILE"}] * (8 - len(vproofs))
        else:
            unsolved_seen += 1
            vproofs = []
            ec = "ERR_STATEMENT_TAMPERED" if unsolved_seen <= 4 else "ERR_LEAN_COMPILE"
            att_vers = [{"verified": False, "axiom_ok": True, "leanchecker_fresh_ok": False, "error_code": ec}]
            att_vers += [{"verified": False, "axiom_ok": True, "leanchecker_fresh_ok": False, "error_code": "ERR_LEAN_COMPILE"}] * 7
        a5_p8_recs.append(
            {
                "record_id": rid,
                "pass_at_1": solved1,
                "pass_at_k": solved8,
                "solved_count": len(vproofs),
                "verified_proofs": vproofs,
                "attempt_verdicts": att_vers,
                "statement_signature": "theorem t : True",
                "module_family": f"fam_{i % 5}",
            }
        )
        a5_rep_trs.append({"solved": rep_ok, "solved_turn": 1 if zs_ok else (2 if rep_ok else None)})

    pstats = evaluate_v2b2_5arm_paired_stats(a5_pass8_records=a5_p8_recs, a5_repair_traces=a5_rep_trs, baseline_vectors=bvecs, bootstrap_reps=200, seed=20261207)
    # Run the REAL compute_v2_diversity_metrics function (zero hand-mocked keys!)
    div_ok = compute_v2_diversity_metrics(a5_p8_recs)
    require_ok(div_ok["tampered_errors"] == 4 and div_ok["distinct_accepted_proofs"] >= 260, "ERR_T5_DIV_REAL", f"Unexpected div_ok: {div_ok}")
    kg_pass = evaluate_v2b2_kill_gates(
        diversity_metrics=div_ok,
        paired_stats=pstats,
        iters_planned=6,
        iters_completed=6,
        stopped_on_wall_budget=False,
        stopped_on_oom=False,
        eval_deadline_truncated=False,
        nvml_all_complete=True,
    )
    require_ok(kg_pass["verdict"] == "PASS" and kg_pass["all_kill_gates_passed"] is True, "ERR_T5_KG_PASS", f"Expected PASS, got {kg_pass}")

    # Incomplete protocol (4/6) must FAIL_CLOSED even if metrics pass
    kg_inc = evaluate_v2b2_kill_gates(
        diversity_metrics=div_ok,
        paired_stats=pstats,
        iters_planned=6,
        iters_completed=4,
        stopped_on_wall_budget=True,
        stopped_on_oom=False,
        eval_deadline_truncated=False,
        nvml_all_complete=True,
    )
    require_ok(kg_inc["verdict"] == "FAIL_CLOSED" and kg_inc["protocol_complete"] is False, "ERR_T5_KG_FAIL", "Incomplete protocol did not FAIL_CLOSED")

    # Full dry-run plan check (and -0.0 absence check)
    plan = build_v2b2_dry_run_plan()
    plan_txt = dumps_pretty_json_lf(plan)
    require_ok("-0.0" not in plan_txt, "ERR_T5_NEG_ZERO", "Found -0.0 in dry-run plan JSON")

    return {
        "passed": True,
        "dry_run_plan_payload_sha256": plan["payload_sha256"],
        "config_fingerprint_sha256": plan["v2b2_config_fingerprint_sha256"],
        "worst_case_all_in_usd": bg["worst_case_all_in_settled_usd"],
        "kg_pass_verified": True,
        "kg_fail_closed_verified": True,
    }


def main() -> int:
    results = {
        "test_1_tamper_shaped_dr_grpo": test_tamper_shaped_dr_grpo_exact_math(),
        "test_2_two_stage_b4_v2b2_merge_ple": test_two_stage_b4_plus_v2b2_merge_bit_exact_and_ple_invariance(),
        "test_3_zero_init_b4_anchor_kl_cpu": test_zero_init_b4_anchor_kl_and_grpo_cpu(),
        "test_4_expanded_pool_zero_leak_curriculum": test_expanded_prompt_pool_zero_leak_and_curriculum(),
        "test_5_budget_h4_isolation_5arm_kg": test_budget_h4_isolation_5arm_and_kill_gates(),
    }
    all_ok = all(bool(v.get("passed")) for v in results.values())
    core = {
        "schema": "sgq4_v2b2_test_report.v1",
        "study_id": STUDY_ID_V2B2,
        "tests_passed": sum(1 for v in results.values() if v.get("passed")),
        "tests_total": len(results),
        "all_passed": all_ok,
        "results": results,
    }
    report = dict(core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    out_p = ARTIFACTS_DIR / "v2b2_test_report.json"
    write_atomic_text_lf(out_p, dumps_pretty_json_lf(report))
    print(dumps_pretty_json_lf(report))
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())

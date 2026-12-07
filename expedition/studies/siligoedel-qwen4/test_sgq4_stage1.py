#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""EXP-SGQ4-V1 Stage-1 Zero-Spend Local CPU Verification Suite ($0.00, 0 Modal deploys)."""

from __future__ import annotations

import ast
import hashlib
import multiprocessing as mp
import os
from pathlib import Path
import shutil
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
    PREREG_PATH,
    REQUIRED_MODAL_PROFILE,
    _format_qwen4_chat_prompt_ids,
    build_tji_orthogonal_seed_prompts,
    enforce_stage_budget_guard,
    run_dry_run_plan,
    run_stage1_rejection_sft_torch,
)
from sgq4_stage1 import (
    build_stage1_sft_corpus,
    compute_exact_mcnemar_test,
    evaluate_stage1_paired_stats,
    execute_stage1_eval_with_checkpoints,
    merge_lora_adapter_into_safetensors_dir,
    prepare_local_hf_snapshot_dir,
)


def _expect_error(fn: Any, expected_codes: set[str], label: str) -> str:
    try:
        fn()
    except SGQ4Error as exc:
        require_ok(
            exc.code in expected_codes,
            "ERR_TEST_WRONG_CODE",
            f"{label}: expected {sorted(expected_codes)}, got {exc.code} ({exc.message})",
        )
        return exc.code
    raise SGQ4Error("ERR_TEST_NO_ERROR", f"{label}: expected one of {sorted(expected_codes)}, but succeeded")


class _MockQwen4Tokenizer:
    eos_token_id = 248046
    pad_token_id = 248044

    def encode(self, text: str, add_special_tokens: bool = False) -> list[int]:
        _ = add_special_tokens
        toks = [100 + (sum(w.encode("utf-8")) % 500) for w in text.split()]
        return toks if toks else [101]

    def apply_chat_template(
        self,
        messages: list[dict[str, str]],
        *,
        add_generation_prompt: bool = True,
        tokenize: bool = True,
        reasoning_effort: str = "off",
        enable_thinking: bool = False,
    ) -> list[int]:
        _ = (add_generation_prompt, tokenize, reasoning_effort, enable_thinking)
        body = " ".join(m.get("content", "") for m in messages)
        return [248045, 846] + self.encode(body)[:256] + [248046, 248045, 74455]


def _spawn_selftest_worker(out_path_str: str) -> None:
    """Module-level worker proving `multiprocessing.get_context('spawn')` clean re-import & IPC."""
    from sgq4_common import dumps_pretty_json_lf as _djson, write_atomic_text_lf as _watom
    from sgq4_stage1 import compute_exact_mcnemar_test as _mcn

    mc = _mcn([False, False, False, False], [True, True, True, True])
    _watom(Path(out_path_str), _djson({"spawn_ok": True, "p": mc["mcnemar_exact_two_sided_p"]}))


def _build_mock_qwen4_with_topk_router_and_indexer() -> Any:
    import torch  # type: ignore[import-not-found]
    import torch.nn as nn  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    class _MockTopKRouter(nn.Module):
        def __init__(self, hidden: int, n_exp: int = 8, top_k: int = 2) -> None:
            super().__init__()
            self.top_k = top_k
            self.num_experts = n_exp
            self.norm_topk_prob = True
            self.hidden_dim = hidden
            self.weight = nn.Parameter(torch.empty((n_exp, hidden), dtype=torch.bfloat16))
            nn.init.normal_(self.weight, mean=0.0, std=0.02)

        def forward(self, hidden_states: Any) -> tuple[Any, Any, Any]:
            h = hidden_states.reshape(-1, self.hidden_dim)
            logits = F.linear(h, self.weight)
            probs = F.softmax(logits, dtype=torch.float32, dim=-1)
            top_v, top_i = torch.topk(probs, self.top_k, dim=-1)
            top_v = (top_v / top_v.sum(dim=-1, keepdim=True)).to(logits.dtype)
            return logits, top_v, top_i

    class _MockIndexer(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            # Intentionally ends with `k_proj` to verify `.indexer.` exclusion!
            self.index_qk_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)

    class _MockAttn(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.q_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.k_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.v_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.o_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.indexer = _MockIndexer(dim)

        def forward(self, x: Any) -> Any:
            q = self.q_proj(x)
            k = self.k_proj(x)
            v = self.v_proj(x)
            return self.o_proj(torch.tanh(q + k) * v)

    class _MockSharedExpert(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.gate_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.up_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)
            self.down_proj = nn.Linear(dim, dim, bias=False, dtype=torch.bfloat16)

        def forward(self, x: Any) -> Any:
            return self.down_proj(F.silu(self.gate_proj(x)) * self.up_proj(x))

    class _MockMLP(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.gate = _MockTopKRouter(dim, n_exp=8, top_k=2)
            self.shared_expert = _MockSharedExpert(dim)

        def forward(self, x: Any) -> Any:
            b, l, d = x.shape
            _, scores, _ = self.gate(x.reshape(-1, d))
            r = scores.mean(dim=-1, keepdim=True).reshape(b, l, 1)
            return self.shared_expert(x) * (1.0 + 0.1 * r)

    class _MockPLE(nn.Module):
        def __init__(self, dim: int) -> None:
            super().__init__()
            self.ple_embedding = nn.Embedding(32, dim, dtype=torch.bfloat16)

    class _MockLayer(nn.Module):
        def __init__(self, dim: int, with_ple: bool) -> None:
            super().__init__()
            self.self_attn = _MockAttn(dim)
            self.mlp = _MockMLP(dim)
            self.ple = _MockPLE(dim) if with_ple else None

        def forward(self, x: Any, ids: Any) -> Any:
            if self.ple is not None:
                x = x + 0.1 * self.ple.ple_embedding(ids % 32)
            x = x + self.self_attn(x)
            x = x + self.mlp(x)
            return x

    class _MockLM(nn.Module):
        def __init__(self, vocab: int, dim: int) -> None:
            super().__init__()
            self.embed_tokens = nn.Embedding(vocab, dim, dtype=torch.bfloat16)
            self.layers = nn.ModuleList([_MockLayer(dim, False), _MockLayer(dim, True)])

        def forward(self, ids: Any) -> Any:
            x = self.embed_tokens(ids)
            for lyr in self.layers:
                x = lyr(x, ids)
            return x

    class _MockRoot(nn.Module):
        def __init__(self, vocab: int = 64, dim: int = 16) -> None:
            super().__init__()
            self.model = nn.Module()
            self.model.language_model = _MockLM(vocab, dim)
            self.lm_head = nn.Linear(dim, vocab, bias=False, dtype=torch.bfloat16)

        def forward(self, input_ids: Any, attention_mask: Any | None = None, use_cache: bool = False) -> Any:
            _ = (attention_mask, use_cache)
            return self.lm_head(self.model.language_model(input_ids))

    torch.manual_seed(20261206)
    return _MockRoot(vocab=64, dim=16)


def main() -> int:
    import torch  # type: ignore[import-not-found]
    from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

    torch.set_num_threads(1)
    checks: dict[str, Any] = {}

    # S1_01: Cryptographic binding of PREREG_AMENDMENT_002_STAGE1.json + cap enforcement
    amend2 = load_strict_json_file(PREREG_AMENDMENT_002_PATH)
    prereg = load_strict_json_file(PREREG_PATH)
    ds_sum = load_strict_json_file(DATASET_SUMMARY_PATH)
    s0_roll_path = ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json"
    s0_roll_sha = sha256_bytes(read_regular_bytes(s0_roll_path, allow_private_0600=True))
    require_ok(
        amend2["parent_prereg_sha256"] == sha256_bytes(read_regular_bytes(PREREG_PATH, allow_private_0600=True))
        and amend2["parent_amendment_001_sha256"] == sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_001_PATH, allow_private_0600=True))
        and amend2["dataset_summary_payload_sha256"] == ds_sum["payload_sha256"]
        and amend2["stage0_verified_rollouts_sha256"] == s0_roll_sha
        and abs(float(amend2["effective_stage1_cap_usd"]) - 15.8778) <= 1e-6
        and float(amend2["planned_single_run_hard_budget_usd"]) <= float(amend2["effective_stage1_cap_usd"]),
        "ERR_S1_01_BINDING",
        "PREREG_AMENDMENT_002_STAGE1.json binding mismatch",
    )
    _expect_error(
        lambda: enforce_stage_budget_guard(
            "stage1_sft",
            15.88,
            7200,
            prior_stage0_spend_usd=6.1222,
            prior_total_spend_usd=6.1222,
            prereg=prereg,
        ),
        {"ERR_STAGE_CUMULATIVE_CAP_EXCEEDED"},
        "S1_01_over_cap",
    )
    checks["S1_01_PREREG_AMENDMENT_002_BINDING"] = {"passed": True, "effective_cap_usd": 15.8778}

    # S1_02: Real corpus builder on full train/val/test_pure_init splits + 0/0 leak + negative controls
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
    rollout_doc = load_strict_json_file(s0_roll_path)
    tok = _MockQwen4Tokenizer()

    c1 = build_stage1_sft_corpus(
        train_records=train_recs,
        val_records=val_recs,
        test_records=test_recs,
        rollout_doc=rollout_doc,
        tok=tok,
        format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
        build_tji_fn=build_tji_orthogonal_seed_prompts,
        num_jets=4,
        seed=20261206,
    )
    c2 = build_stage1_sft_corpus(
        train_records=train_recs,
        val_records=val_recs,
        test_records=test_recs,
        rollout_doc=rollout_doc,
        tok=tok,
        format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
        build_tji_fn=build_tji_orthogonal_seed_prompts,
        num_jets=4,
        seed=20261206,
    )
    m1 = c1["manifest"]
    require_ok(m1["payload_sha256"] == c2["manifest"]["payload_sha256"], "ERR_S1_02_NONDET", "Corpus builder non-deterministic")
    require_ok(
        m1["zero_test_overlap_verified"] is True
        and m1["excluded_trivial_7_8_theorems"] == 9
        and m1["adaptive_1_to_6_unique_proofs"] == 80
        and m1["adaptive_weighted_rows"] == 800
        and 25 <= m1["hard_0_of_8_gt_rows"] <= 27
        and m1["hard_0_of_8_weighted_rows"] == 4 * m1["hard_0_of_8_gt_rows"]
        and m1["val_held_out_trajectories"] == 32
        and m1["total_weighted_train_trajectories"] > 4100
        and all(t["prompt_len"] > 0 and t["completion_len"] > 0 for t in c1["train_trajectories"]),
        "ERR_S1_02_COUNTS",
        f"Unexpected Stage-1 corpus manifest: {m1}",
    )
    trivial_ids = {str(r["record_id"]) for r in rollout_doc["train_rollouts"] if int(r["solved_count"]) >= 7}
    train_out_ids = {str(t["record_id"]) for t in c1["train_trajectories"]}
    require_ok(len(trivial_ids & train_out_ids) == 0, "ERR_S1_02_TRIVIAL_LEAK", "7..8/8 trivial theorems entered Stage-1 train pool")

    # Negative controls: test leak, Meta HOLD_PRIVATE_TOS, AGPL-3.0
    leaked_train = list(train_recs[:5]) + [dict(test_recs[0])]
    _expect_error(
        lambda: build_stage1_sft_corpus(
            train_records=leaked_train,
            val_records=val_recs[:5],
            test_records=test_recs[:5],
            rollout_doc={"train_rollouts": []},
            tok=tok,
            format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
            build_tji_fn=build_tji_orthogonal_seed_prompts,
        ),
        {"ERR_STAGE1_TRAIN_TEST_LEAK"},
        "S1_02_leak_reject",
    )
    bad_tos = dict(train_recs[0])
    bad_tos["rel_path"] = "HOLD_PRIVATE_TOS/meta.lean"
    _expect_error(
        lambda: build_stage1_sft_corpus(
            train_records=[bad_tos],
            val_records=val_recs[:2],
            test_records=test_recs[:2],
            rollout_doc={"train_rollouts": []},
            tok=tok,
            format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
            build_tji_fn=build_tji_orthogonal_seed_prompts,
        ),
        {"ERR_STAGE1_TOS_TAINT"},
        "S1_02_tos_reject",
    )
    bad_lic = dict(train_recs[0])
    bad_lic["license"] = "AGPL-3.0"
    _expect_error(
        lambda: build_stage1_sft_corpus(
            train_records=[bad_lic],
            val_records=val_recs[:2],
            test_records=test_recs[:2],
            rollout_doc={"train_rollouts": []},
            tok=tok,
            format_prompt_ids_fn=_format_qwen4_chat_prompt_ids,
            build_tji_fn=build_tji_orthogonal_seed_prompts,
        ),
        {"ERR_STAGE1_LICENSE_TAINT"},
        "S1_02_lic_reject",
    )
    checks["S1_02_CORPUS_BUILDER_ZERO_LEAK_AND_HYGIENE"] = {
        "passed": True,
        "total_weighted": m1["total_weighted_train_trajectories"],
        "adaptive_uniq": m1["adaptive_1_to_6_unique_proofs"],
        "excluded_trivial": m1["excluded_trivial_7_8_theorems"],
        "manifest_sha256": m1["payload_sha256"],
    }

    # S1_03: TopKRouter LoRA + .indexer. exclusion + exact low-rank G_dual parity + completion masking
    mock_m = _build_mock_qwen4_with_topk_router_and_indexer()
    trajs_s3 = [
        {"theorem_name": "a1", "bucket": "adaptive_1_to_6_on_policy", "solved_count": 3, "attempts": 8, "prompt_len": 4, "token_ids": [1, 2, 3, 4, 5, 6, 7, 8]},
        {"theorem_name": "a2", "bucket": "hard_0_of_8_ground_truth", "solved_count": 0, "attempts": 8, "prompt_len": 3, "token_ids": [2, 4, 6, 8, 10, 12, 14]},
        {"theorem_name": "a3", "bucket": "clean_train_ground_truth", "solved_count": None, "attempts": 8, "prompt_len": 3, "token_ids": [3, 5, 7, 9, 11, 13, 15, 17, 19]},
        {"theorem_name": "triv8", "bucket": "trivial", "solved_count": 8, "attempts": 8, "prompt_len": 2, "token_ids": [9, 9, 9, 9]},
    ]
    val_s3 = [
        {"theorem_name": "v1", "prompt_len": 3, "token_ids": [2, 5, 8, 11, 14, 17]},
        {"theorem_name": "v2", "prompt_len": 3, "token_ids": [4, 7, 10, 13, 16, 19]},
    ]
    sft_s3 = run_stage1_rejection_sft_torch(
        model=mock_m,
        trajectories=trajs_s3,
        benign_token_ids=[v["token_ids"] for v in val_s3],
        val_trajectories=val_s3,
        lora_rank=4,
        dual_gram_shrinkage=0.15,
        steps=6,
        lr=1.5e-2,
        seed=20261206,
        device="cpu",
        include_ground_truth=True,
        trajectories_per_step=2,
        micro_batch_size=2,
        warmup_ratio=0.2,
        use_cosine_schedule=True,
        val_eval_every=3,
        select_best_val_checkpoint=True,
        expected_lora_modules=16,
        expected_router_gate_modules=2,
        return_lora_meta=True,
    )
    lora_meta_s3 = sft_s3["lora_meta"]
    require_ok(
        sft_s3["trajectories_kept_adaptive_6_of_8"] == 1
        and sft_s3["trajectories_kept_hard_gt"] == 1
        and sft_s3["trajectories_kept_clean_gt"] == 1
        and sft_s3["trajectories_excluded_trivial_7_8"] == 1
        and sft_s3["lora_router_gate_modules"] == 2
        and sft_s3["lora_excluded_candidates"] == 2  # the two .indexer.index_qk_proj modules!
        and not any(".indexer." in k for k in lora_meta_s3)
        and any(k.endswith("mlp.gate") and v["is_router_gate"] is True for k, v in lora_meta_s3.items())
        and sft_s3["loss_decreased"] is True
        and sft_s3["ple_bit_exact_unchanged"] is True
        and sft_s3["val_loss_step0"] is not None
        and sft_s3["best_val_step"] >= 1
        and len(sft_s3["val_loss_history"]) >= 2,
        "ERR_S1_03_TOPK_SFT",
        f"Unexpected S1_03 result: { {k: v for k, v in sft_s3.items() if k != 'lora_meta'} }",
    )
    # Fail-closed check: mismatched expected_lora_modules MUST raise ERR_LORA_COUNT_MISMATCH
    mock_m_bad = _build_mock_qwen4_with_topk_router_and_indexer()
    _expect_error(
        lambda: run_stage1_rejection_sft_torch(
            model=mock_m_bad,
            trajectories=trajs_s3,
            benign_token_ids=[v["token_ids"] for v in val_s3],
            lora_rank=4,
            steps=1,
            device="cpu",
            include_ground_truth=True,
            expected_lora_modules=290,
        ),
        {"ERR_LORA_COUNT_MISMATCH"},
        "S1_03_lora_count_mismatch",
    )
    # Verify exact algebraic low-rank Dual-Gram trace identity vs dense matrix product
    first_mod_name = sorted(lora_meta_s3.keys())[0]
    first_lmod = mock_m.get_submodule(first_mod_name)
    d_in_chk = int(first_lmod.in_features)
    x_det = torch.linspace(-1.0, 1.0, 6 * d_in_chk, dtype=torch.float32).reshape(6, d_in_chk)
    g_test = (x_det.t() @ x_det) / 6.0 + 0.1 * torch.eye(d_in_chk, dtype=torch.float32)
    dw_dense = first_lmod.delta_weight().float()
    pen_dense = float((torch.sum((dw_dense @ g_test) * dw_dense) / float(dw_dense.numel())).item())
    a_f = first_lmod.lora_a.float()
    b_f = first_lmod.lora_b.float()
    pen_fast = float(
        ((first_lmod.scale * first_lmod.scale) * torch.sum((b_f.t() @ b_f) * ((a_f @ g_test) @ a_f.t())) / float(dw_dense.numel())).item()
    )
    require_ok(
        abs(pen_dense - pen_fast) <= 1e-5 * max(1.0, abs(pen_dense)),
        "ERR_S1_03_GDUAL_PARITY",
        f"Low-rank Dual-Gram mismatch: dense={pen_dense} vs fast={pen_fast}",
    )
    checks["S1_03_TOPK_ROUTER_INDEXER_AND_LOWRANK_GDUAL"] = {
        "passed": True,
        "lora_attached": sft_s3["lora_attached_modules"],
        "router_gates": sft_s3["lora_router_gate_modules"],
        "indexer_excluded": sft_s3["lora_excluded_candidates"],
        "gdual_abs_err": round(abs(pen_dense - pen_fast), 9),
    }

    # Verify Accelerate meta-offload AlignDevicesHook detaches cleanly back to real CPU BF16 PLE
    from accelerate.hooks import AlignDevicesHook, add_hook_to_module, remove_hook_from_module  # type: ignore[import-not-found]
    from accelerate.utils import PrefixedDataset  # type: ignore[import-not-found]

    ple_emb_test = mock_m.model.language_model.layers[1].ple.ple_embedding
    ple_w_orig = ple_emb_test.weight.detach().clone()
    wmap_test = PrefixedDataset({"ple_embedding.weight": ple_w_orig}, "ple_embedding.")
    add_hook_to_module(
        ple_emb_test,
        AlignDevicesHook(execution_device="cpu", offload=True, io_same_device=False, weights_map=wmap_test),
        append=False,
    )
    require_ok(ple_emb_test.weight.device.type == "meta", "ERR_S1_03_HOOK_META", "Expected meta device under offload hook")
    remove_hook_from_module(ple_emb_test, recurse=True)
    require_ok(
        ple_emb_test.weight.device.type == "cpu" and bool(torch.equal(ple_emb_test.weight, ple_w_orig)),
        "ERR_S1_03_HOOK_RESTORE",
        "remove_hook_from_module failed to restore exact CPU BF16 PLE weight",
    )

    # S1_04: Real multi-shard safetensors 8-shard-style delta-merge + symlinked PLE immutability
    tmp_merge = Path(tempfile.mkdtemp(prefix="sgq4_s1_merge_"))
    try:
        hf_root = tmp_merge / "hf_cache"
        blobs = hf_root / "models--Qwen--Qwen4-35B-A3B" / "blobs"
        snap_sh = hf_root / "models--Qwen--Qwen4-35B-A3B" / "snapshots" / "rev1"
        snap_hub = hf_root / "hub" / "models--Qwen--Qwen4-35B-A3B" / "snapshots" / "rev1"
        blobs.mkdir(parents=True, exist_ok=True)
        snap_sh.mkdir(parents=True, exist_ok=True)
        snap_hub.mkdir(parents=True, exist_ok=True)

        w_q_orig = torch.linspace(-0.5, 0.5, 16 * 16, dtype=torch.bfloat16).reshape(16, 16)
        w_gate_orig = torch.linspace(-0.2, 0.2, 8 * 16, dtype=torch.bfloat16).reshape(8, 16)
        w_ple_orig = torch.linspace(0.1, 0.9, 32 * 16, dtype=torch.bfloat16).reshape(32, 16)

        st_save_file(
            {"model.language_model.layers.1.ple.ple_embedding.weight": w_ple_orig},
            str(blobs / "blob_ple"),
            metadata={"format": "pt"},
        )
        st_save_file(
            {
                "model.language_model.layers.0.self_attn.q_proj.weight": w_q_orig,
                "model.language_model.layers.0.mlp.gate.weight": w_gate_orig,
            },
            str(blobs / "blob_touched"),
            metadata={"format": "pt"},
        )
        os.symlink("../../blobs/blob_ple", str(snap_sh / "model-00001-of-00002.safetensors"))
        os.symlink("../../blobs/blob_touched", str(snap_sh / "model-00002-of-00002.safetensors"))
        idx_doc = {
            "metadata": {"total_size": 1000},
            "weight_map": {
                "model.language_model.layers.1.ple.ple_embedding.weight": "model-00001-of-00002.safetensors",
                "model.language_model.layers.0.self_attn.q_proj.weight": "model-00002-of-00002.safetensors",
                "model.language_model.layers.0.mlp.gate.weight": "model-00002-of-00002.safetensors",
            },
        }
        write_atomic_text_lf(snap_sh / "model.safetensors.index.json", dumps_pretty_json_lf(idx_doc))
        for fname in ("config.json", "tokenizer_config.json", "tokenization_qwen4.py", "encoding_qwen4.py", "tiktoken.model"):
            write_atomic_text_lf(snap_hub / fname, "{}\n" if fname.endswith(".json") else "# stub\n")

        view_dir = tmp_merge / "base_view"
        merged_dir = tmp_merge / "merged_out"
        resolved_view = prepare_local_hf_snapshot_dir(hf_root, "Qwen/Qwen4-35B-A3B", view_dir)
        require_ok(resolved_view == view_dir, "ERR_S1_04_VIEW", "prepare_local_hf_snapshot_dir returned None")

        la_q = torch.ones((4, 16), dtype=torch.float32) * 0.05
        lb_q = torch.ones((16, 4), dtype=torch.float32) * 0.10
        la_g = torch.ones((4, 16), dtype=torch.float32) * 0.02
        lb_g = torch.ones((8, 4), dtype=torch.float32) * 0.05
        l_state = {
            "model.language_model.layers.0.self_attn.q_proj.lora_a": la_q,
            "model.language_model.layers.0.self_attn.q_proj.lora_b": lb_q,
            "model.language_model.layers.0.mlp.gate.lora_a": la_g,
            "model.language_model.layers.0.mlp.gate.lora_b": lb_g,
        }
        l_meta = {
            "model.language_model.layers.0.self_attn.q_proj": {"rank": 4, "scale": 2.0, "in_features": 16, "out_features": 16, "is_router_gate": False},
            "model.language_model.layers.0.mlp.gate": {"rank": 4, "scale": 1.0, "in_features": 16, "out_features": 8, "is_router_gate": True},
        }
        m_rep = merge_lora_adapter_into_safetensors_dir(
            base_snapshot_dir=view_dir,
            lora_state=l_state,
            lora_meta=l_meta,
            output_dir=merged_dir,
        )
        require_ok(
            m_rep["touched_shards_rewritten"] == 1
            and m_rep["untouched_shards_symlinked"] == 1
            and m_rep["merged_lora_tensors"] == 2
            and m_rep["ple_shards_modified"] == 0
            and (merged_dir / "model-00001-of-00002.safetensors").is_symlink()
            and not (merged_dir / "model-00002-of-00002.safetensors").is_symlink(),
            "ERR_S1_04_MERGE_META",
            f"Unexpected merge report: {m_rep}",
        )
        merged_sh = st_load_file(str(merged_dir / "model-00002-of-00002.safetensors"), device="cpu")
        exp_q = (w_q_orig.float() + (lb_q @ la_q) * 2.0).to(torch.bfloat16)
        exp_g = (w_gate_orig.float() + (lb_g @ la_g) * 1.0).to(torch.bfloat16)
        require_ok(
            bool(torch.equal(merged_sh["model.language_model.layers.0.self_attn.q_proj.weight"], exp_q))
            and bool(torch.equal(merged_sh["model.language_model.layers.0.mlp.gate.weight"], exp_g)),
            "ERR_S1_04_MERGE_EXACT",
            "Merged weights do not match exact W_base + scale*(B@A)",
        )
        _expect_error(
            lambda: merge_lora_adapter_into_safetensors_dir(
                base_snapshot_dir=view_dir,
                lora_state=l_state,
                lora_meta={"model.language_model.layers.1.ple.ple_embedding": {"rank": 4, "scale": 1.0}},
                output_dir=tmp_merge / "bad_merge",
            ),
            {"ERR_MERGE_PLE_FORBIDDEN"},
            "S1_04_ple_merge_forbid",
        )
        checks["S1_04_SAFETENSORS_DELTA_MERGE_AND_PLE_IMMUTABLE"] = {"passed": True, "max_abs_delta": m_rep["max_abs_delta"]}
    finally:
        shutil.rmtree(tmp_merge, ignore_errors=True)

    # S1_05: Exact McNemar test + Stage-1 eval checkpoint resume (live Lean 4.36.0 + leanchecker --fresh)
    mc20 = compute_exact_mcnemar_test([False] * 20, [True] * 20)
    require_ok(
        mc20["n01_treatment_only_wins"] == 20
        and mc20["n10_baseline_only_regressions"] == 0
        and abs(mc20["mcnemar_exact_two_sided_p"] - (2.0 / float(1 << 20))) <= 1e-7,
        "ERR_S1_05_MCNEMAR_20",
        f"Unexpected McNemar 20/0: {mc20}",
    )
    mc_tie = compute_exact_mcnemar_test([i < 5 for i in range(10)], [i >= 5 for i in range(10)])
    require_ok(mc_tie["mcnemar_exact_two_sided_p"] == 1.0, "ERR_S1_05_MCNEMAR_TIE", f"Expected p=1.0, got {mc_tie}")

    tmp_eval = Path(tempfile.mkdtemp(prefix="sgq4_s1_eval_"))
    try:
        synth_recs = [
            {
                "record_id": "s1_rec_0",
                "module_family": "fam_a",
                "context_prefix": "",
                "statement_signature": "theorem s1_add_zero (n : Nat) : n + 0 = n",
                "theorem_name": "s1_add_zero",
                "qualified_name": "s1_add_zero",
            },
            {
                "record_id": "s1_rec_1",
                "module_family": "fam_b",
                "context_prefix": "",
                "statement_signature": "theorem s1_add_comm (a b : Nat) : a + b = b + a",
                "theorem_name": "s1_add_comm",
                "qualified_name": "s1_add_comm",
            },
        ]

        def _batch_prop(prompts: list[str]) -> list[str]:
            outs: list[str] = []
            for p in prompts:
                if "s1_add_zero" in p:
                    outs.append(":= Nat.add_zero n")
                elif "Previous Lean 4.36.0 compiler error" in p:
                    outs.append(":= Nat.add_comm a b")
                else:
                    outs.append(":= by sorry")
            return outs

        # Real 3-shot truncate -> resume -> idempotent-resume test of Stage-1 eval checkpointing!
        ev_shot1 = execute_stage1_eval_with_checkpoints(
            dataset_summary_payload_sha256=ds_sum["payload_sha256"],
            stage1_config_fingerprint_sha256="a" * 64,
            adapter_sha256="b" * 64,
            paired_test_records=synth_recs,
            tji_jets=2,
            use_costate_allocation=False,
            base_turns_per_problem=2,
            k_attempts=2,
            axiom_mode="pure_init_strict",
            use_leanchecker_fresh=True,
            batch_proposer_fn=_batch_prop,
            verify_workers=1,
            batch_problems_per_chunk=1,
            deadline_monotonic=0.0,
            checkpoint_dir=tmp_eval,
        )
        require_ok(
            ev_shot1["deadline_truncated"] is True and ev_shot1["test_pass8"]["evaluated_count"] == 0,
            "ERR_S1_05_SHOT1_TRUNC",
            "Shot 1 with expired deadline must truncate cleanly with 0 unverified rows",
        )
        # Shot 2 resumes from the committed checkpoint (resumed_from_checkpoint == True) and completes all 2 records!
        ev_res = execute_stage1_eval_with_checkpoints(
            dataset_summary_payload_sha256=ds_sum["payload_sha256"],
            stage1_config_fingerprint_sha256="a" * 64,
            adapter_sha256="b" * 64,
            paired_test_records=synth_recs,
            tji_jets=2,
            use_costate_allocation=False,
            base_turns_per_problem=2,
            k_attempts=2,
            axiom_mode="pure_init_strict",
            use_leanchecker_fresh=True,
            batch_proposer_fn=_batch_prop,
            verify_workers=1,
            batch_problems_per_chunk=1,
            checkpoint_dir=tmp_eval,
        )
        require_ok(
            ev_res["resumed_from_checkpoint"] is True
            and ev_res["deadline_truncated"] is False
            and ev_res["test_pass8"]["passk_solved"] == 1
            and ev_res["stage_repair"]["solved_zero_shot"] == 1
            and ev_res["stage_repair"]["solved_repair"] == 2
            and len(ev_res["verified_proofs_bundle"]) == 2
            and ev_res["verified_proofs_bundle"][1]["repair_verified_proof"] == ":= Nat.add_comm a b",
            "ERR_S1_05_EVAL",
            f"Unexpected Stage-1 eval result: resumed={ev_res['resumed_from_checkpoint']} p8={ev_res['test_pass8']['passk_solved']}/{ev_res['stage_repair']['solved_repair']}",
        )
        # Shot 3: idempotent full-resume from completed checkpoint (0 new generations needed!)
        shot3_calls = 0

        def _batch_prop_zero(_prompts: list[str]) -> list[str]:
            nonlocal shot3_calls
            shot3_calls += 1
            return _batch_prop(_prompts)

        ev_res3 = execute_stage1_eval_with_checkpoints(
            dataset_summary_payload_sha256=ds_sum["payload_sha256"],
            stage1_config_fingerprint_sha256="a" * 64,
            adapter_sha256="b" * 64,
            paired_test_records=synth_recs,
            tji_jets=2,
            use_costate_allocation=False,
            base_turns_per_problem=2,
            k_attempts=2,
            axiom_mode="pure_init_strict",
            use_leanchecker_fresh=True,
            batch_proposer_fn=_batch_prop_zero,
            verify_workers=1,
            batch_problems_per_chunk=1,
            checkpoint_dir=tmp_eval,
        )
        require_ok(
            ev_res3["resumed_from_checkpoint"] is True and shot3_calls == 0 and ev_res3["test_pass8"]["passk_solved"] == 1,
            "ERR_S1_05_IDEMPOTENT_RESUME",
            f"Expected 0 proposer calls on full resume, got {shot3_calls}",
        )
        pstats = evaluate_stage1_paired_stats(
            paired_test_records=synth_recs,
            a0_pass1_solved=[False, False],
            a0_pass8_solved=[True, False],
            a1_repair3_solved=[True, False],
            a3_pass1_solved=[bool(r["pass_at_1"]) for r in ev_res["test_pass8"]["records"]],
            a3_pass8_solved=[bool(r["pass_at_k"]) for r in ev_res["test_pass8"]["records"]],
            a3_zero_shot_solved=[bool(tr["solved_turn"] == 1) for tr in ev_res["stage_repair"]["traces"]],
            a3_repair3_solved=[bool(tr["solved"]) for tr in ev_res["stage_repair"]["traces"]],
            n_bootstrap=200,
        )
        require_ok(
            pstats["a3_union_solved"] == 2 and pstats["a3_repair_only_wins_over_pass8"] == 1,
            "ERR_S1_05_STATS",
            f"Unexpected paired stats: {pstats}",
        )
        checks["S1_05_EVAL_CHECKPOINT_AND_EXACT_MCNEMAR"] = {"passed": True, "commits": ev_res["checkpoint_commits_count"]}
    finally:
        shutil.rmtree(tmp_eval, ignore_errors=True)

    # S1_06: Dry-run Stage-1 plan + AST hygiene (0 bare assert, 0 torch.randn, 0 torch.save, 0 home paths)
    plan_s1 = run_dry_run_plan(
        profile=REQUIRED_MODAL_PROFILE,
        stage="stage1_sft",
        hard_budget_usd=10.0,
        timeout_seconds=7200,
        model_id="Qwen/Qwen4-35B-A3B",
        precision="bf16_cpu_ple",
        inference_backend="transformers",
        stage0_rollouts_receipt_path=s0_roll_path,
        stage0_rollouts_sha=s0_roll_sha,
        check_active_cli=False,
    )
    require_ok(
        plan_s1["live_spend_usd"] == 0.0
        and plan_s1["modal_deployments"] == 0
        and abs(float(plan_s1["budget_guard"]["effective_stage_cap_usd"]) - 15.8778) <= 1e-6
        and plan_s1["prereg_amendment_002_sha256"] == sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_002_PATH, allow_private_0600=True)),
        "ERR_S1_06_DRY_RUN",
        f"Unexpected Stage-1 dry-run plan: {plan_s1['budget_guard']}",
    )
    home_prefix = "/ho" + "me/"
    for fname in ("modal_sgq4_stage01.py", "sgq4_stage1.py", "test_sgq4_stage1.py"):
        src = (STUDY_DIR / fname).read_text(encoding="utf-8")
        tree = ast.parse(src, filename=fname)
        bare_asserts = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        randn_calls = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Attribute) and n.attr == "randn"]
        torch_saves = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Attribute) and n.attr == "save" and isinstance(n.value, ast.Name) and "torch" in n.value.id]
        require_ok(len(bare_asserts) == 0, "ERR_S1_06_ASSERT", f"Bare assert in {fname}: {bare_asserts}")
        require_ok(len(randn_calls) == 0, "ERR_S1_06_RANDN", f"torch.randn in {fname}: {randn_calls}")
        require_ok(len(torch_saves) == 0, "ERR_S1_06_TORCH_SAVE", f"torch.save pickle in {fname}: {torch_saves}")
        require_ok(home_prefix not in src, "ERR_S1_06_HOME_PATH", f"Unix home path literal found in {fname}")

    checks["S1_06_DRY_RUN_AND_AST_HYGIENE"] = {"passed": True, "plan_sha256": plan_s1["payload_sha256"]}

    # S1_07: Real multiprocessing.get_context("spawn") isolation test
    tmp_sp = Path(tempfile.mkdtemp(prefix="sgq4_s1_spawn_"))
    try:
        sp_out = tmp_sp / "spawn_out.json"
        ctx = mp.get_context("spawn")
        p = ctx.Process(target=_spawn_selftest_worker, args=(str(sp_out),))
        p.start()
        p.join(timeout=60)
        require_ok(p.exitcode == 0 and sp_out.is_file(), "ERR_S1_07_SPAWN", f"Spawn subprocess failed: exitcode={p.exitcode}")
        sp_doc = load_strict_json_file(sp_out)
        require_ok(sp_doc.get("spawn_ok") is True and abs(float(sp_doc.get("p", 0.0)) - 0.125) <= 1e-9, "ERR_S1_07_SPAWN_DOC", f"Bad spawn doc: {sp_doc}")
        checks["S1_07_SPAWN_SUBPROCESS_ISOLATION"] = {"passed": True, "exitcode": 0}
    finally:
        shutil.rmtree(tmp_sp, ignore_errors=True)

    out_core = {
        "schema": "sgq4_stage1_test_report.v2",
        "study_id": "EXP-SGQ4-V1",
        "all_passed": all(v["passed"] is True for v in checks.values()),
        "runner_sha256": sha256_bytes(read_regular_bytes(STUDY_DIR / "modal_sgq4_stage01.py", allow_private_0600=True)),
        "stage1_mod_sha256": sha256_bytes(read_regular_bytes(STUDY_DIR / "sgq4_stage1.py", allow_private_0600=True)),
        "amendment_002_sha256": sha256_bytes(read_regular_bytes(PREREG_AMENDMENT_002_PATH, allow_private_0600=True)),
        "checks": checks,
    }
    out = dict(out_core)
    out["payload_sha256"] = sha256_bytes(canonical_json_bytes(out_core))
    sys.stdout.write(dumps_pretty_json_lf(out))
    return 0 if out["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

"""Verification tests for the local radical-honesty Fold-KV demos and committed Apple Silicon receipts."""

from __future__ import annotations

import importlib.util
import json
from pathlib import Path

import torch
import torch.nn as nn

from coherence_llm.memory.hooks import _apply_norm_tensor as hooks_apply_norm_tensor
from coherence_llm.memory.monoid_fold import _apply_norm_tensor as monoid_apply_norm_tensor

REPO_ROOT = Path(__file__).resolve().parents[1]
DEMO_PATH = REPO_ROOT / "examples" / "demo_5min_fold_kv.py"
RECEIPT_3B_PATH = REPO_ROOT / "results" / "demo_5min_local_qwen25_3b.json"
RECEIPT_1M_PATH = REPO_ROOT / "results" / "llamacpp_fold_1m_apple_silicon.json"
RECEIPT_PG19_1M_PATH = REPO_ROOT / "results" / "llamacpp_fold_pg19_ppl_1m_apple_silicon.json"
RECEIPT_FAIR_QUEST_PATH = REPO_ROOT / "results" / "fair_fp16_quest_vs_ir_apple_silicon.json"
RECEIPT_7B_PATH = REPO_ROOT / "results" / "full_stack_7b_apple_silicon.json"


def _load_demo_module():
    spec = importlib.util.spec_from_file_location("demo_5min_fold_kv", DEMO_PATH)
    assert spec is not None and spec.loader is not None
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def test_demo_5min_dry_run_tiny_passes() -> None:
    mod = _load_demo_module()
    assert mod.main(["--dry-run-tiny"]) == 0


def test_demo_5min_committed_receipt_integrity() -> None:
    assert RECEIPT_3B_PATH.exists(), f"Missing committed local demo receipt: {RECEIPT_3B_PATH}"
    data = json.loads(RECEIPT_3B_PATH.read_text())
    rows = data["rows"]
    assert len(rows) == 3

    bins = []
    for row in rows:
        assert row["native"]["hit"] is True
        assert row["monoid_lossy"]["hit"] is False
        assert row["fold_reversible"]["hit"] is True

        f = row["fold_reversible"]
        assert abs(f["whole_cache_mib"] - (f["hot_total_mib"] + f["cold_packed_mib"])) <= 0.02
        assert f["hot_compression_ratio"] > f["whole_cache_compression_ratio"] > 1.0
        bins.append(row["monoid_lossy"]["n_live_bins"])

    assert bins == [4, 5, 6]


def test_llamacpp_1m_and_full_stack_7b_receipts_integrity() -> None:
    assert RECEIPT_1M_PATH.exists(), f"Missing 1M receipt: {RECEIPT_1M_PATH}"
    d1m = json.loads(RECEIPT_1M_PATH.read_text())
    fold_rows = [r for r in d1m["throughput_sweep"] if r["arm"] == "fold_kv"]
    assert fold_rows[-1]["length"] == 1048576
    assert fold_rows[-1]["returncode"] == 0
    assert fold_rows[-1]["popcount_ok"] is True
    assert fold_rows[-1]["final_bins"] == 12
    assert fold_rows[-1]["fold_kv_cells"] == 3072

    needles = d1m["needle_sweep"]
    lossy = [n for n in needles if n["arm_label"] == "fold_lossy"]
    unfold = [n for n in needles if n["arm_label"] == "fold_unfold"]
    assert len(lossy) == 3 and all(not n["exact"] for n in lossy)
    assert len(unfold) == 3 and all(n["exact"] for n in unfold)
    assert unfold[-1]["dist"] == 131072

    assert RECEIPT_7B_PATH.exists(), f"Missing 7B full-stack receipt: {RECEIPT_7B_PATH}"
    d7 = json.loads(RECEIPT_7B_PATH.read_text())
    assert d7["params_after"] < d7["params_before"]
    assert d7["structural_stack"]["tuning_fork_o_proj_err_after"] < d7["structural_stack"]["tuning_fork_o_proj_err_before"]
    assert d7["living_cache_roundtrip"]["roundtrip_ok"] is True

    assert RECEIPT_PG19_1M_PATH.exists(), f"Missing PG-19 1M PPL receipt: {RECEIPT_PG19_1M_PATH}"
    dpg = json.loads(RECEIPT_PG19_1M_PATH.read_text())
    fold_pg = [r for r in dpg["ppl_sweep"] if r["arm"] == "fold_kv"]
    assert fold_pg[-1]["length"] == 1048576
    assert fold_pg[-1]["returncode"] == 0
    assert fold_pg[-1]["tf_finite"] == "256/256"
    assert fold_pg[-1]["nonfinite"] == 0
    assert fold_pg[-1]["popcount_ok"] is True
    assert fold_pg[-1]["final_bins"] == 12

    assert RECEIPT_FAIR_QUEST_PATH.exists(), f"Missing Fair FP16 Quest receipt: {RECEIPT_FAIR_QUEST_PATH}"
    dfq = json.loads(RECEIPT_FAIR_QUEST_PATH.read_text())
    assert set(dfq["models"].keys()) == {"allenai/OLMo-2-1124-7B", "Qwen/Qwen2.5-7B"}
    for model_id, mdata in dfq["models"].items():
        arms = mdata["arms"]
        assert arms["exact_full_kv"]["exact_hits"] == 16, f"Ceiling failed on {model_id}"
        assert arms["window_only_k0"]["exact_hits"] == 0, f"Leakage detected on {model_id}"
        assert arms["quest_fp16_per_head"]["meta_bytes_per_head_block"] == 512
        assert arms["ir_centroid_4bit"]["meta_bytes_per_head_block"] < 60


def test_qk_norm_supports_per_head_and_full_width_olmo2() -> None:
    """Verify QK-Norm handles both per-head [d_h] (Qwen3/Gemma4) and full-width [n_h*d_h] (OLMo-2)."""
    torch.manual_seed(0)
    B, n_h, L, d_h = 2, 4, 7, 16
    x = torch.randn(B, n_h, L, d_h)

    per_head_norm = nn.LayerNorm(d_h)
    full_width_norm = nn.LayerNorm(n_h * d_h)
    ref_per_head = per_head_norm(x)
    ref_full_width = full_width_norm(x.transpose(1, 2).reshape(B, L, n_h * d_h)).reshape(B, L, n_h, d_h).transpose(1, 2)

    for fn in (hooks_apply_norm_tensor, monoid_apply_norm_tensor):
        assert torch.allclose(fn(per_head_norm, x), ref_per_head, atol=1e-6)
        assert torch.allclose(fn(full_width_norm, x), ref_full_width, atol=1e-6)

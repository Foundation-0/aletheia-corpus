#!/usr/bin/env python3
"""Offline $0 CPU Unit Test Suite for EXP-SGQ4-V2B-1 (Orthogonal Weight-Space Braid Sweep).

Zero bare `assert`s, deterministic across 3x `-I -B` runs, PYCACHE=0, WEIGHTS=0.
Verifies:
  1. Exact-Q (fractions.Fraction) & float64 Frobenius / SPD G-metric orthogonality,
     Pythagorean KL decoupling, scale invariance, collinearity, zero-norm safety,
     and catastrophic_cancellation_kappa bounds (kappa_add_ortho <= sqrt(2)).
  2. Low-rank r x r Gram inner product equivalence vs dense matrix trace (< 1e-11),
     independent rank-2r orthogonality residual, BF16 multi-shard delta-merge bit-exactness
     for B1..B4, untouched PLE symlink, and measured mixed-shard PLE fail-closed rejection.
  3. Pre-vLLM mount-safe leaf read, SHA-256 pinning, O_NOFOLLOW symlink rejection,
     recursive fail-closed G_dual detection (ERR_V2B1_G_DUAL_PRESENT_UNSUPPORTED),
     and ReadOnlyOleanPrefixCacheView exercised directly through real `verify_proofs_batch`
     with Lean 4.36.0 `leanchecker --fresh` (workers=1).
  4. Budget cap (<= $4.50), timeout bound, cumulative ledger guard, `_write_v2b1_spend_receipt_safe`
     ledger update, recursive `_sanitize_json_neg_zero`, isolated `/checkpoints/v2b1_braid/`
     write guard, H4 0-Claude 8-module + 4-baseline binding, and live $0 dry-run plan.
  5. KG-V2B1 boundary controls, decoupled 4-arm GPU-gen + unified cross-arm dedup verify +
     guaranteed winner repair3 + ranked-remaining repair3 + resume path verification.
"""

from __future__ import annotations

import contextlib
from fractions import Fraction
import io
import math
import os
import sys
import tempfile
import time
from pathlib import Path
from typing import Any

_THIS_DIR = Path(__file__).resolve().parent
if str(_THIS_DIR) not in sys.path:
    sys.path.insert(0, str(_THIS_DIR))

import torch  # type: ignore[import-not-found]
from safetensors.torch import load_file as st_load_file, save_file as st_save_file  # type: ignore[import-not-found]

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
from sgq4_lean_verifier import SharedOleanPrefixCache, verify_proofs_batch
from modal_sgq4_stage01 import ARTIFACTS_DIR, STUDY_DIR
from sgq4_stage1 import STAGE1_LORA_META_FILENAME, STAGE1_LORA_WEIGHTS_FILENAME
import modal_sgq4_v2b1_braid as v2b1


def _expect_err(fn: Any, expected_code: str, msg: str) -> None:
    try:
        fn()
    except SGQ4Error as exc:
        require_ok(
            expected_code in str(exc),
            "ERR_TEST_WRONG_CODE",
            f"{msg}: expected {expected_code!r}, got {exc!r}",
        )
        return
    require_ok(False, "ERR_TEST_NO_EXC", f"{msg}: expected SGQ4Error({expected_code!r}) but succeeded")


def _mat_mul_q(a: list[list[Fraction]], b: list[list[Fraction]]) -> list[list[Fraction]]:
    m, k, n = len(a), len(b), len(b[0])
    return [[sum((a[i][t] * b[t][j] for t in range(k)), Fraction(0)) for j in range(n)] for i in range(m)]


def _mat_t_q(a: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[a[i][j] for i in range(len(a))] for j in range(len(a[0]))]


def _inner_q(u: list[list[Fraction]], v: list[list[Fraction]], g: list[list[Fraction]]) -> Fraction:
    ugvt = _mat_mul_q(_mat_mul_q(u, g), _mat_t_q(v))
    return sum((ugvt[i][i] for i in range(len(ugvt))), Fraction(0))


def test_exact_q_and_float64_orthogonality() -> dict[str, Any]:
    u_q = [
        [Fraction(3, 5), Fraction(-1, 4), Fraction(2, 7)],
        [Fraction(1, 3), Fraction(4, 5), Fraction(-1, 2)],
    ]
    v_q = [
        [Fraction(-2, 5), Fraction(1, 2), Fraction(3, 7)],
        [Fraction(1, 6), Fraction(-3, 5), Fraction(2, 3)],
    ]
    g_spd = [
        [Fraction(5), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(4), Fraction(1)],
        [Fraction(0), Fraction(1), Fraction(3)],
    ]
    g_eye = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
    ]
    for g_name, g_mat in (("frobenius", g_eye), ("spd_g", g_spd)):
        n2_u = _inner_q(u_q, u_q, g_mat)
        uv = _inner_q(u_q, v_q, g_mat)
        c = uv / n2_u
        v_perp = [[v_q[i][j] - c * u_q[i][j] for j in range(3)] for i in range(2)]
        require_ok(_inner_q(v_perp, u_q, g_mat) == 0, "ERR_TEST_Q_ORTH", f"{g_name}: <V^perp, U> != 0")

        k = Fraction(7, 3)
        ku = [[k * u_q[i][j] for j in range(3)] for i in range(2)]
        c_k = _inner_q(ku, v_q, g_mat) / _inner_q(ku, ku, g_mat)
        v_perp_k = [[v_q[i][j] - c_k * ku[i][j] for j in range(3)] for i in range(2)]
        require_ok(v_perp_k == v_perp, "ERR_TEST_Q_SCALE_INV", f"{g_name}: V^perp not scale-invariant")

        alpha, beta = Fraction(1, 5), Fraction(2, 1)
        braid = [[alpha * u_q[i][j] + beta * v_perp[i][j] for j in range(3)] for i in range(2)]
        lhs = _inner_q(braid, braid, g_mat)
        rhs = (alpha ** 2) * n2_u + (beta ** 2) * _inner_q(v_perp, v_perp, g_mat)
        require_ok(lhs == rhs, "ERR_TEST_Q_PYTH", f"{g_name}: Pythagorean KL decoupling failed")

    gen = torch.Generator().manual_seed(20261207)
    d_out, d_in, r = 48, 32, 8
    a_u = torch.randn((r, d_in), generator=gen, dtype=torch.float64)
    b_u = torch.randn((d_out, r), generator=gen, dtype=torch.float64)
    a_v = torch.randn((r, d_in), generator=gen, dtype=torch.float64)
    b_v = torch.randn((d_out, r), generator=gen, dtype=torch.float64)
    s_u, s_v = 2.0, 1.0
    u_dense = (b_u @ a_u) * s_u
    v_dense = (b_v @ a_v) * s_v

    lr_frob = v2b1.compute_lora_pair_inner_product(a_u, b_u, s_u, a_v, b_v, s_v, g_mat=None)
    dense_frob = float((u_dense * v_dense).sum().item())
    require_ok(abs(lr_frob - dense_frob) < 1e-11, "ERR_TEST_LR_FROB", "Low-rank vs dense Frobenius mismatch")

    m_rand = torch.randn((d_in, d_in), generator=gen, dtype=torch.float64)
    g_spd_t = (m_rand.T @ m_rand) / float(d_in) + 0.5 * torch.eye(d_in, dtype=torch.float64)
    lr_g = v2b1.compute_lora_pair_inner_product(a_u, b_u, s_u, a_v, b_v, s_v, g_mat=g_spd_t)
    dense_g = float(torch.trace((u_dense @ g_spd_t) @ v_dense.T).item())
    require_ok(abs(lr_g - dense_g) < 1e-11, "ERR_TEST_LR_G", "Low-rank vs dense G-inner mismatch")

    return {"status": "PASS", "diff_frob_le_1e11": True, "diff_g_le_1e11": True}


def _make_synthetic_adapters(seed: int = 20261207) -> tuple[dict[str, torch.Tensor], dict[str, dict[str, Any]], dict[str, torch.Tensor], dict[str, dict[str, Any]]]:
    gen = torch.Generator().manual_seed(seed)
    specs = [
        ("model.layers.0.self_attn.q_proj", 16, 12, 4, 2.0, False, "normal"),
        ("model.layers.0.mlp.gate", 8, 12, 4, 1.0, True, "antiparallel"),
        ("model.layers.1.self_attn.o_proj", 16, 12, 4, 2.0, False, "zero_a2"),
        ("model.layers.1.shared_experts.down_proj", 12, 16, 4, 2.0, False, "exact_orth"),
    ]
    st_a2: dict[str, torch.Tensor] = {}
    st_a4: dict[str, torch.Tensor] = {}
    meta_a2: dict[str, dict[str, Any]] = {}
    meta_a4: dict[str, dict[str, Any]] = {}
    for mod, dout, din, r, scale, is_rg, kind in specs:
        a2_a = torch.randn((r, din), generator=gen, dtype=torch.float32) * 0.05
        a2_b = torch.randn((dout, r), generator=gen, dtype=torch.float32) * 0.05
        if kind == "antiparallel":
            a4_a = a2_a.clone()
            a4_b = (-0.098) * a2_b.clone() + torch.randn((dout, r), generator=gen, dtype=torch.float32) * 0.0002
        elif kind == "zero_a2":
            a2_a = torch.zeros((r, din), dtype=torch.float32)
            a2_b = torch.zeros((dout, r), dtype=torch.float32)
            a4_a = torch.randn((r, din), generator=gen, dtype=torch.float32) * 0.02
            a4_b = torch.randn((dout, r), generator=gen, dtype=torch.float32) * 0.02
        elif kind == "exact_orth":
            a2_b[dout // 2 :, :] = 0.0
            a4_a = torch.randn((r, din), generator=gen, dtype=torch.float32) * 0.02
            a4_b = torch.randn((dout, r), generator=gen, dtype=torch.float32) * 0.02
            a4_b[: dout // 2, :] = 0.0
        else:
            a4_a = torch.randn((r, din), generator=gen, dtype=torch.float32) * 0.015
            a4_b = torch.randn((dout, r), generator=gen, dtype=torch.float32) * 0.015
        st_a2[f"{mod}.lora_a"] = a2_a
        st_a2[f"{mod}.lora_b"] = a2_b
        st_a4[f"{mod}.lora_a"] = a4_a
        st_a4[f"{mod}.lora_b"] = a4_b
        m_ent = {"scale": scale, "rank": r, "is_router_gate": is_rg}
        meta_a2[mod] = dict(m_ent)
        meta_a4[mod] = dict(m_ent)
    return st_a2, meta_a2, st_a4, meta_a4


def test_geometry_and_bf16_merge_equivalence() -> dict[str, Any]:
    st_a2, meta_a2, st_a4, meta_a4 = _make_synthetic_adapters()
    geom = v2b1.compute_braid_geometry(
        state_a2=st_a2,
        meta_a2=meta_a2,
        state_a4=st_a4,
        meta_a4=meta_a4,
        ref_alpha=0.20,
        ref_beta=2.0,
    )
    gs = geom["summary"]
    pm = geom["per_module"]
    require_ok(gs["module_count"] == 4, "ERR_TEST_GEOM_CNT", "Expected 4 modules")
    require_ok(gs["global_orth_inner_residual_abs"] < 1e-12, "ERR_TEST_GLOBAL_ORTH", "Global orth residual too large")
    require_ok(gs["max_module_orth_rel_residual"] < 1e-12, "ERR_TEST_MOD_ORTH", "Module orth rel residual too large")

    rg_m = pm["model.layers.0.mlp.gate"]
    require_ok(rg_m["cos_a2_a4"] < -0.95, "ERR_TEST_ANTI_COS", f"Expected antiparallel cos < -0.95, got {rg_m['cos_a2_a4']}")
    require_ok(rg_m["kappa_add_linear_020_200"] > 10.0, "ERR_TEST_ANTI_KAPPA", "Expected large linear kappa")
    require_ok(rg_m["kappa_add_ortho_020_200"] <= math.sqrt(2.0) + 1e-6, "ERR_TEST_ORTH_KAPPA_BND", "Ortho kappa exceeded sqrt(2)")

    z_m = pm["model.layers.1.self_attn.o_proj"]
    require_ok(z_m["proj_coeff"] == 0.0 and abs(z_m["norm_a4_perp"] - z_m["norm_a4"]) < 1e-9, "ERR_TEST_ZERO_A2", "Zero A2 edge failed")

    o_m = pm["model.layers.1.shared_experts.down_proj"]
    require_ok(abs(o_m["cos_a2_a4"]) < 1e-12, "ERR_TEST_EXACT_ORTH_COS", "Exact orth module cos != 0")

    with tempfile.TemporaryDirectory(prefix="sgq4_v2b1_tmerge_") as td:
        base_dir = Path(td) / "base"
        base_dir.mkdir(parents=True, exist_ok=True)
        gen = torch.Generator().manual_seed(99)
        s1_t = {
            "model.layers.0.self_attn.q_proj.weight": torch.randn((16, 12), generator=gen, dtype=torch.bfloat16),
            "model.layers.1.self_attn.o_proj.weight": torch.randn((16, 12), generator=gen, dtype=torch.bfloat16),
        }
        s2_t = {
            "model.layers.0.mlp.gate.weight": torch.randn((8, 12), generator=gen, dtype=torch.bfloat16),
            "model.layers.1.shared_experts.down_proj.weight": torch.randn((12, 16), generator=gen, dtype=torch.bfloat16),
        }
        s3_ple = {"model.ple_embedding.weight": torch.randn((32, 16), generator=gen, dtype=torch.bfloat16)}
        st_save_file(s1_t, str(base_dir / "model-00001-of-00003.safetensors"))
        st_save_file(s2_t, str(base_dir / "model-00002-of-00003.safetensors"))
        st_save_file(s3_ple, str(base_dir / "model-00003-of-00003.safetensors"))
        ple_orig_sha = sha256_bytes((base_dir / "model-00003-of-00003.safetensors").read_bytes())

        weight_map = {
            **{k: "model-00001-of-00003.safetensors" for k in s1_t},
            **{k: "model-00002-of-00003.safetensors" for k in s2_t},
            **{k: "model-00003-of-00003.safetensors" for k in s3_ple},
        }
        write_atomic_text_lf(base_dir / "model.safetensors.index.json", dumps_pretty_json_lf({"weight_map": weight_map}))
        write_atomic_text_lf(base_dir / "config.json", dumps_pretty_json_lf({"model_type": "qwen4_moe"}))

        merged_gate_b3 = merged_gate_b4 = merged_orth_b3 = merged_orth_b4 = None
        for aid, alpha, beta, orth in (("B1", 0.20, 1.0, False), ("B2", 0.35, 1.0, False), ("B3", 0.20, 2.0, False), ("B4", 0.20, 2.0, True)):
            out_dir = Path(td) / f"merged_{aid}"
            mrep = v2b1.merge_braid_adapters_into_safetensors_dir(
                base_snapshot_dir=base_dir,
                state_a2=st_a2,
                meta_a2=meta_a2,
                state_a4=st_a4,
                meta_a4=meta_a4,
                alpha=alpha,
                beta=beta,
                orthogonalize=orth,
                geometry=geom,
                output_dir=out_dir,
            )
            require_ok(mrep["ple_shards_modified"] == 0, "ERR_TEST_PLE_MOD", f"{aid}: PLE shards modified")
            require_ok(mrep["touched_shards_rewritten"] == 2 and mrep["untouched_shards_symlinked"] == 1, "ERR_TEST_SHARD_CNT", "Wrong shard counts")
            ple_out = out_dir / "model-00003-of-00003.safetensors"
            require_ok(ple_out.is_symlink() and sha256_bytes(ple_out.read_bytes()) == ple_orig_sha, "ERR_TEST_PLE_INTACT", "PLE shard mutated")

            m_s1 = st_load_file(str(out_dir / "model-00001-of-00003.safetensors"))
            m_s2 = st_load_file(str(out_dir / "model-00002-of-00003.safetensors"))
            merged_all, base_all = {**m_s1, **m_s2}, {**s1_t, **s2_t}
            for mod in sorted(meta_a2.keys()):
                wkey = f"{mod}.weight"
                u = (st_a2[f"{mod}.lora_b"].double() @ st_a2[f"{mod}.lora_a"].double()) * float(meta_a2[mod]["scale"])
                v = (st_a4[f"{mod}.lora_b"].double() @ st_a4[f"{mod}.lora_a"].double()) * float(meta_a4[mod]["scale"])
                delta_ref = (alpha * u + beta * (v - float(pm[mod]["proj_coeff"]) * u)) if orth else (alpha * u + beta * v)
                w_ref = (base_all[wkey].double() + delta_ref).to(torch.bfloat16)
                require_ok(bool(torch.equal(merged_all[wkey], w_ref)), "ERR_TEST_BITEXACT", f"{aid} {mod} BF16 mismatch")

            if aid == "B3":
                merged_gate_b3, merged_orth_b3 = m_s2["model.layers.0.mlp.gate.weight"], m_s2["model.layers.1.shared_experts.down_proj.weight"]
            elif aid == "B4":
                merged_gate_b4, merged_orth_b4 = m_s2["model.layers.0.mlp.gate.weight"], m_s2["model.layers.1.shared_experts.down_proj.weight"]

        require_ok(merged_gate_b3 is not None and merged_gate_b4 is not None and not bool(torch.equal(merged_gate_b3, merged_gate_b4)), "ERR_TEST_B34_DIFF", "B3 & B4 must differ")
        require_ok(merged_orth_b3 is not None and merged_orth_b4 is not None and bool(torch.equal(merged_orth_b3, merged_orth_b4)), "ERR_TEST_B34_EQ", "B3 & B4 must match when cos==0")

        # Co-packed mixed-shard PLE test (matches real Qwen4 model-00032-of-00033.safetensors!):
        # Co-packed PLE BF16 tensor must survive BIT-EXACT (ple_shards_modified==0, ple_tensors_verified_bit_exact==1),
        # while targeting a PLE key with LoRA fails closed with ERR_BRAID_PLE_FORBIDDEN!
        mixed_dir = Path(td) / "base_mixed_ple"
        mixed_dir.mkdir(parents=True, exist_ok=True)
        st_save_file({**s1_t, **s3_ple}, str(mixed_dir / "model-00001-of-00002.safetensors"))
        st_save_file(s2_t, str(mixed_dir / "model-00002-of-00002.safetensors"))
        wm_mix = {
            **{k: "model-00001-of-00002.safetensors" for k in {**s1_t, **s3_ple}},
            **{k: "model-00002-of-00002.safetensors" for k in s2_t},
        }
        write_atomic_text_lf(mixed_dir / "model.safetensors.index.json", dumps_pretty_json_lf({"weight_map": wm_mix}))
        mix_out = Path(td) / "merged_mixed_ok"
        mrep_mix = v2b1.merge_braid_adapters_into_safetensors_dir(
            base_snapshot_dir=mixed_dir,
            state_a2=st_a2,
            meta_a2=meta_a2,
            state_a4=st_a4,
            meta_a4=meta_a4,
            alpha=0.20,
            beta=2.0,
            orthogonalize=False,
            geometry=geom,
            output_dir=mix_out,
        )
        require_ok(
            mrep_mix["ple_shards_modified"] == 0 and mrep_mix["ple_tensors_verified_bit_exact"] == 1,
            "ERR_TEST_MIXED_PLE_INV",
            f"Co-packed PLE tensor must be verified bit-exact unchanged: {mrep_mix}",
        )
        m_mix_s1 = st_load_file(str(mix_out / "model-00001-of-00002.safetensors"))
        require_ok(
            bool(torch.equal(m_mix_s1["model.ple_embedding.weight"], s3_ple["model.ple_embedding.weight"])),
            "ERR_TEST_MIXED_PLE_EQ",
            "Co-packed PLE tensor bytes differed after merge",
        )
        bad_meta = {**meta_a2, "model.ple_embedding": {"scale": 1.0}}
        _expect_err(
            lambda: v2b1.merge_braid_adapters_into_safetensors_dir(
                base_snapshot_dir=mixed_dir,
                state_a2=st_a2,
                meta_a2=bad_meta,
                state_a4=st_a4,
                meta_a4=bad_meta,
                alpha=0.20,
                beta=2.0,
                orthogonalize=False,
                geometry=geom,
                output_dir=Path(td) / "merged_ple_forbidden",
            ),
            "ERR_BRAID_PLE_FORBIDDEN",
            "Targeting a PLE module with LoRA must fail closed",
        )

    return {
        "status": "PASS",
        "antiparallel_kappa_linear": rg_m["kappa_add_linear_020_200"],
        "antiparallel_kappa_ortho": rg_m["kappa_add_ortho_020_200"],
        "b1_b4_bf16_bit_exact": True,
        "copacked_ple_bit_exact_and_lora_ple_rejected": True,
    }


def _write_adapter_dir(adp_dir: Path, state: dict[str, torch.Tensor], modules: dict[str, dict[str, Any]], *, ple_ok: bool = True) -> str:
    adp_dir.mkdir(parents=True, exist_ok=True)
    w_path = adp_dir / STAGE1_LORA_WEIGHTS_FILENAME
    st_save_file(state, str(w_path), metadata={"format": "pt"})
    w_sha = sha256_bytes(w_path.read_bytes())
    cfg_core = {
        "schema": "sgq4_test_adapter_cfg.v1",
        "adapter_weights_sha256": w_sha,
        "ple_bit_exact_unchanged": ple_ok,
        "modules": modules,
    }
    cfg = dict(cfg_core)
    cfg["payload_sha256"] = sha256_bytes(canonical_json_bytes(cfg_core))
    write_atomic_text_lf(adp_dir / STAGE1_LORA_META_FILENAME, dumps_pretty_json_lf(cfg))
    return w_sha


def test_mount_safe_preflight_gdual_and_real_verifier_prefix_view() -> dict[str, Any]:
    st_a2, meta_a2, st_a4, meta_a4 = _make_synthetic_adapters()
    with tempfile.TemporaryDirectory(prefix="sgq4_v2b1_tpre_") as td:
        ckpt = Path(td) / "checkpoints"
        sha_a2 = _write_adapter_dir(ckpt / "stage1_sft_lora", st_a2, meta_a2)
        sha_a4 = _write_adapter_dir(ckpt / "v2_base_rlvr" / "final_adapter", st_a4, meta_a4)
        src_cfg = {
            "a2_subdir": "stage1_sft_lora",
            "a4_subdir": "v2_base_rlvr/final_adapter",
            "a2_expected_weights_sha256": sha_a2,
            "a4_expected_weights_sha256": sha_a4,
            "expected_lora_modules_count": 4,
            "expected_router_gate_count": 1,
        }
        loaded = v2b1.load_and_verify_source_adapters_mount_safe(ckpt, src_cfg)
        require_ok(loaded["module_count"] == 4 and loaded["g_dual_files_found"] == [], "ERR_TEST_PRE_OK", "Valid preflight failed")

        # Recursive fail-closed G_dual detection (nested 2 levels deep under v2_base_rlvr/iter_0/)
        nested_g = ckpt / "v2_base_rlvr" / "iter_0" / "g_dual_matrices.safetensors"
        nested_g.parent.mkdir(parents=True, exist_ok=True)
        nested_g.write_bytes(b"mock")
        _expect_err(
            lambda: v2b1.load_and_verify_source_adapters_mount_safe(ckpt, src_cfg, fail_on_persisted_g_dual=True),
            "ERR_V2B1_G_DUAL_PRESENT_UNSUPPORTED",
            "Unexpected persisted G_dual tensor file must fail closed",
        )
        nested_g.unlink()

        _expect_err(
            lambda: v2b1.load_and_verify_source_adapters_mount_safe(ckpt, dict(src_cfg, a4_expected_weights_sha256="0" * 64)),
            "ERR_V2B1_A4_SHA_MISMATCH",
            "Mismatched A4 SHA must fail closed",
        )

        # Symlinked weights rejected via O_NOFOLLOW
        ckpt_sym = Path(td) / "checkpoints_sym"
        _write_adapter_dir(ckpt_sym / "stage1_sft_lora", st_a2, meta_a2)
        _write_adapter_dir(ckpt_sym / "v2_base_rlvr" / "final_adapter", st_a4, meta_a4)
        target_real = ckpt_sym / "v2_base_rlvr" / "final_adapter" / "real_weights.safetensors"
        w_sym = ckpt_sym / "v2_base_rlvr" / "final_adapter" / STAGE1_LORA_WEIGHTS_FILENAME
        os.rename(w_sym, target_real)
        os.symlink(str(target_real), str(w_sym))
        _expect_err(
            lambda: v2b1.load_and_verify_source_adapters_mount_safe(ckpt_sym, src_cfg),
            "ERR_SYMLINK_OR_OPEN",
            "Symlinked adapter weights must be rejected by O_NOFOLLOW",
        )

    # Real Lean 4.36.0 end-to-end test: SharedOleanPrefixCache -> export_manifest -> ReadOnlyOleanPrefixCacheView -> verify_proofs_batch!
    tiny_rec = {
        "record_id": "test_ro_view_001",
        "module": "SGQ4ROViewTest",
        "module_id": "SGQ4ROViewTest",
        "theorem_name": "ro_view_true",
        "qualified_name": "SGQ4ROViewTest.ro_view_true",
        "context_prefix": (
            "namespace SGQ4ROViewTest\n"
            "def helperBase : Nat := 21\n"
            "def helperStep : Nat := 21\n"
            "def helperVal : Nat := helperBase + helperStep\n"
        ),
        "statement_signature": "theorem ro_view_true : helperVal = 42",
    }
    with SharedOleanPrefixCache(axiom_mode="pure_init") as real_cache:
        st_bld = real_cache.build_from_records([tiny_rec], workers=1, lean_timeout_s=20.0)
        require_ok(int(st_bld["compiled_ok"]) == 1, "ERR_TEST_REAL_PFX_BUILD", f"Real prefix build failed: {st_bld}")
        manifest = v2b1.export_prefix_cache_manifest(real_cache)
        view = v2b1.ReadOnlyOleanPrefixCacheView.from_manifest(manifest)
        require_ok(view.is_sealed and view.stats()["axiom_mode"] == "pure_init", "ERR_TEST_VIEW_META", "RO view meta invalid")
        verdicts, dl_hit = verify_proofs_batch(
            [(tiny_rec, "theorem ro_view_true : helperVal = 42 := by rfl")],
            axiom_mode="pure_init",
            submission_mode="auto",
            unwrap_markdown=True,
            use_leanchecker_fresh=True,
            allow_shaped_partial=False,
            prefix_cache=view,  # type: ignore[arg-type]
            verify_workers=1,
            lean_threads=1,
            lean_timeout_s=20.0,
            leanchecker_timeout_s=60.0,
        )
        require_ok(
            not dl_hit
            and len(verdicts) == 1
            and verdicts[0]["verified"] is True
            and verdicts[0]["leanchecker_fresh_ok"] is True
            and verdicts[0]["prefix_cache_hit"] is True,
            "ERR_TEST_VIEW_REAL_VERIFY",
            f"ReadOnlyOleanPrefixCacheView failed real verify_proofs_batch: {verdicts}",
        )
        # Ensure view.cleanup() does NOT delete parent-owned cache dir!
        view.cleanup()
        require_ok(real_cache.cache_dir.is_dir(), "ERR_TEST_VIEW_CLEANUP_SAFE", "RO view cleanup deleted parent cache!")

    return {"status": "PASS", "g_dual_fail_closed": True, "real_leanchecker_ro_view_cache_hit": True}


def test_governance_budget_h4_sanitization_and_dry_run() -> dict[str, Any]:
    v2b1.validate_v2b1_isolated_output_subdir("v2b1_braid")
    for bad_dir in ("stage1_sft_lora", "stage1b_sop25_lora", "v2_base_rlvr", "../v2b1_braid", "/v2b1_braid", "v2b1_braid/v2_base_rlvr"):
        _expect_err(lambda bd=bad_dir: v2b1.validate_v2b1_isolated_output_subdir(bd), "ERR_V2B1_", f"Should reject {bad_dir!r}")

    # Recursive -0.0 sanitizer test
    dirty = {"a": -0.0, "b": [-0.0, {"c": -0.0, "d": -1.5}]}
    clean = v2b1._sanitize_json_neg_zero(dirty)
    parsed = loads_strict_json(canonical_json_bytes(clean).decode("utf-8"))
    require_ok(parsed["a"] == 0.0 and parsed["b"][1]["d"] == -1.5, "ERR_TEST_NEG_ZERO", "Recursive -0.0 sanitizer failed")

    bg = v2b1.validate_v2b1_budget_and_timeout(hard_budget_usd=4.50, timeout_seconds=2280)
    require_ok(bg["worst_case_all_in_settled_usd"] == 4.37 and bg["within_hard_cap"], "ERR_TEST_BG", "Bad budget guard")
    _expect_err(lambda: v2b1.validate_v2b1_budget_and_timeout(hard_budget_usd=4.51, timeout_seconds=2280), "ERR_V2B1_BUDGET_CAP", "Cap > 4.50 must fail")
    _expect_err(lambda: v2b1.validate_v2b1_budget_and_timeout(hard_budget_usd=4.50, timeout_seconds=2400), "ERR_V2B1_TIMEOUT", "Timeout > 2340 must fail")

    # NVML 0.999 tolerance guard checks
    require_ok(
        v2b1._nvml_segment_strict_ok({"telemetry_complete": True, "sample_count": 2000, "pwr_fail_cnt": 1, "pwr_valid_ratio": 0.9995}),
        "ERR_TEST_NVML_TOL_OK",
        "1 transient poll blip out of 2000 should pass 0.999 gate",
    )
    require_ok(
        not v2b1._nvml_segment_strict_ok({"telemetry_complete": True, "sample_count": 2000, "pwr_fail_cnt": 20, "pwr_valid_ratio": 0.990}),
        "ERR_TEST_NVML_TOL_FAIL",
        "0.990 valid ratio must fail 0.999 gate",
    )

    with tempfile.TemporaryDirectory(prefix="sgq4_v2b1_tgov_") as td:
        _expect_err(
            lambda: v2b1.enforce_v2b1_cumulative_spend_guard(ledger_path=Path(td) / "missing.json", worst_case_all_in_usd=4.4275),
            "ERR_V2B1_LEDGER_MISSING",
            "Missing spend ledger must fail closed",
        )
        # Test _write_v2b1_spend_receipt_safe ledger update
        led_p = Path(td) / "ledger.json"
        rcpt_out = Path(td) / "spend_rcpt.json"
        write_atomic_text_lf(
            led_p,
            dumps_pretty_json_lf({"cumulative_usd_by_stage": {"v2_base_rlvr": 13.7521}, "cumulative_total_usd": 27.5735, "total_ladder_hard_cap_usd": 107.0, "runs": []}),
        )
        s_rcpt = v2b1._write_v2b1_spend_receipt_safe(
            receipt_path=rcpt_out,
            ledger_path=led_p,
            status="OK",
            gpu_name="NVIDIA H200",
            hard_budget_usd=4.50,
            total_gpu_s=1500.0,
            client_wall_s=1510.0,
            h4_clearance_sha="a" * 64,
            active_apps_post=0,
            error=None,
            update_ledger=True,
        )
        upd_led = load_strict_json_file(led_p)
        require_ok(
            s_rcpt["within_hard_cap"] is True
            and s_rcpt["teardown_verified_zero"] is True
            and abs(upd_led["cumulative_usd_by_stage"]["v2b1_braid"] - s_rcpt["all_in_settled_bound_usd"]) < 1e-6
            and len(upd_led["runs"]) == 1,
            "ERR_TEST_LEDGER_UPD",
            "Spend receipt / ledger update failed",
        )

        # Live dry-run plan against real on-disk prereg + dataset_summary + sealed A0/A2/A3B/A4 + modal_spend_ledger.json
        plan = v2b1.build_v2b1_dry_run_plan()
        require_ok(plan["study_id"] == v2b1.STUDY_ID_V2B1 and len(plan["sealed_baseline_artifact_shas"]) == 4, "ERR_TEST_PLAN", "Dry-run plan invalid")

        prereg_doc = load_strict_json_file(v2b1.PREREG_V2B1_PATH)
        rcpt_doc: dict[str, Any] = {
            "study_id": v2b1.STUDY_ID_V2B1,
            "verdict": "CLEAR_FOR_LIVE_SPEND",
            "p0_count": 0,
            "p1_count": 0,
            "snap_gone": 1,
            "reviewers": ["hermes:deepseek/deepseek-v4.1-flash-1017", "devin:swe-2-1-fast"],
            "prereg_v2b1_sha256": plan["prereg_v2b1_sha256"],
            "dataset_summary_payload_sha256": plan["dataset_summary_payload_sha256"],
        }
        for k, rel in v2b1.V2B1_H4_BOUND_CODE_FILES.items():
            rcpt_doc[k] = sha256_bytes(read_regular_bytes(STUDY_DIR / rel, allow_private_0600=True))
        for sk in ("a0_stage0_live_sha256", "a2_stage1_live_sha256", "a3b_stage1b_live_sha256", "a4_v2_live_sha256"):
            rcpt_doc[sk] = prereg_doc["sealed_baseline_artifacts"][sk]

        rcpt_p = Path(td) / "h4_ok.json"
        write_atomic_text_lf(rcpt_p, dumps_pretty_json_lf(rcpt_doc))
        v_ok = v2b1.verify_v2b1_h4_clearance_receipt(sha256_bytes(rcpt_p.read_bytes()), rcpt_p)
        require_ok(v_ok["clearance_verified"] is True, "ERR_TEST_H4_OK", "Valid H4 receipt failed")

        bad_cl_p = Path(td) / "h4_bad_cl.json"
        write_atomic_text_lf(bad_cl_p, dumps_pretty_json_lf(dict(rcpt_doc, reviewers=["claude-opus-4-6"])))
        _expect_err(lambda: v2b1.verify_v2b1_h4_clearance_receipt(sha256_bytes(bad_cl_p.read_bytes()), bad_cl_p), "ERR_H4_CLAUDE_FORBIDDEN", "Forbidden reviewer must fail")

        bad_p1_p = Path(td) / "h4_bad_p1.json"
        write_atomic_text_lf(bad_p1_p, dumps_pretty_json_lf(dict(rcpt_doc, p1_count=1)))
        _expect_err(lambda: v2b1.verify_v2b1_h4_clearance_receipt(sha256_bytes(bad_p1_p.read_bytes()), bad_p1_p), "ERR_H4_P1_NONZERO", "Nonzero p1 must fail")

    return {
        "status": "PASS",
        "dry_run_plan_sha256": plan["payload_sha256"],
        "worst_case_all_in_usd": bg["worst_case_all_in_settled_usd"],
        "ledger_update_verified": True,
        "neg_zero_sanitizer_verified": True,
    }


def test_kill_gates_decoupled_sweep_and_resume() -> dict[str, Any]:
    def _mk_sm(aid: str, p8: float, p1: float, sm: float, tamp: int, ax: int = 0, rep_ok: bool = True) -> dict[str, Any]:
        return {
            "arm_id": aid,
            "evaluated_n": 200,
            "pass8_deadline_truncated": False,
            "pass8_count": int(round(p8 * 2)),
            "pass8_pct": p8,
            "pass1_count": int(round(p1 * 2)),
            "pass1_pct": p1,
            "single_mode_pct": sm,
            "single_mode_den": 80,
            "tampered_attempts": tamp,
            "distinct_proofs": 250,
            "accepted_axiom_violations": ax,
            "accepted_tamper_or_sorry_violations": 0,
            "repair3_evaluated": rep_ok,
        }

    kg_pass = v2b1.evaluate_v2b1_kill_gates(
        arm_summaries={"B1": _mk_sm("B1", 60.0, 36.0, 28.0, 30), "B4": _mk_sm("B4", 63.0, 37.0, 30.0, 40)},
        winner_arm_id="B4",
        all_4_pass8_complete=True,
        winner_repair3_complete=True,
        nvml_all_complete=True,
        arm_ranking_order=["B4", "B1"],
    )
    require_ok(
        kg_pass["verdict"] == "PASS_KG_V2B1"
        and kg_pass["passing_kg_v2b1_arms"] == ["B4"]
        and kg_pass["track2_v2b2_handoff_recommendation"] == "INIT_FROM_CLEAN_FORMAT_BRAID:B4",
        "ERR_TEST_KG_PASS",
        f"Expected PASS & B4 ranked handoff: {kg_pass}",
    )
    kg_fail_t = v2b1.evaluate_v2b1_kill_gates(
        arm_summaries={"B4": _mk_sm("B4", 63.5, 38.0, 25.0, 41)},
        winner_arm_id="B4",
        all_4_pass8_complete=True,
        winner_repair3_complete=True,
        nvml_all_complete=True,
    )
    require_ok(kg_fail_t["verdict"] == "FAIL_CLOSED", "ERR_TEST_KG_TAMP", "tampered=41 must fail")
    kg_fail_oom = v2b1.evaluate_v2b1_kill_gates(
        arm_summaries={"B4": _mk_sm("B4", 65.0, 40.0, 20.0, 10)},
        winner_arm_id="B4",
        all_4_pass8_complete=True,
        winner_repair3_complete=True,
        nvml_all_complete=True,
        stopped_on_oom=True,
    )
    require_ok(kg_fail_oom["verdict"] == "FAIL_CLOSED_INCOMPLETE", "ERR_TEST_KG_OOM", "OOM must fail closed incomplete")

    # End-to-end decoupled orchestrator test: 4-arm pass8_gen -> unified dedup verify -> winner + ranked #2 repair3 -> full resume test!
    plan = v2b1.build_v2b1_dry_run_plan()
    s0_doc = load_strict_json_file(ARTIFACTS_DIR / "stage0_verified_pass8_rollouts.json")
    rec_ids = list(s0_doc["test_eval_baseline"]["record_ids"])
    bvecs = v2b1.extract_aligned_4arm_baseline_vectors(rec_ids, prereg_v2b1=plan["prereg_v2b1"], stage0_rollout_doc=s0_doc)
    mock_plan = dict(plan)
    mock_plan["stage0_rollout_receipt"] = s0_doc
    mock_plan["baseline_vectors"] = bvecs
    st_a2, meta_a2, st_a4, meta_a4 = _make_synthetic_adapters()

    with tempfile.TemporaryDirectory(prefix="sgq4_v2b1_torc_") as td:
        ckpt = Path(td) / "checkpoints"
        sha_a2 = _write_adapter_dir(ckpt / "stage1_sft_lora", st_a2, meta_a2)
        sha_a4 = _write_adapter_dir(ckpt / "v2_base_rlvr" / "final_adapter", st_a4, meta_a4)
        prereg_m = dict(plan["prereg_v2b1"])
        prereg_m["source_adapters_readonly"] = {
            "a2_subdir": "stage1_sft_lora",
            "a4_subdir": "v2_base_rlvr/final_adapter",
            "a2_expected_weights_sha256": sha_a2,
            "a4_expected_weights_sha256": sha_a4,
            "expected_lora_modules_count": 4,
            "expected_router_gate_count": 1,
        }
        mock_plan["prereg_v2b1"] = prereg_m

        arm_targets = {"B1": 115, "B2": 130, "B3": 122, "B4": 124}
        calls: list[tuple[str, str]] = []

        def _mock_subproc(cfg_path: str, _out_path: str) -> dict[str, Any]:
            cfg = load_strict_json_file(Path(cfg_path))
            aid = str(cfg["arm_spec"]["arm_id"])
            mode = str(cfg["mode"])
            calls.append((aid, mode))
            recs_in = list(cfg["paired_test_records"])
            if mode == "pass8_gen":
                cands: list[str] = []
                for i in range(len(recs_in)):
                    solved = i < arm_targets[aid]
                    p1_ok = i < 80 if aid == "B2" else (i < 70)
                    for att in range(1, 9):
                        ok = solved and (att == 1 if p1_ok else att in (2, 3))
                        if ok:
                            # Shared identical proofs for i < 100 across arms to verify real cross-arm dedup!
                            cands.append(f"OK_PROOF_SHARED_{i}_{att}" if i < 100 else f"OK_PROOF_{aid}_{i}_{att}")
                        elif aid != "B2" and att == 8 and i < 60:
                            cands.append("TAMP_SLIP")
                        else:
                            cands.append("FAIL_PROOF")
                return {
                    "schema": "sgq4_v2b1_subproc_result.v1",
                    "arm_id": aid,
                    "mode": mode,
                    "tokens_total": 12000,
                    "gen_deadline_truncated": False,
                    "candidates_flat": cands,
                    "repair3_result": None,
                }
            traces = []
            for i, r in enumerate(recs_in):
                sol = i < (112 if aid == "B2" else 104)
                traces.append(
                    {
                        "theorem_name": str(r["theorem_name"]),
                        "solved": sol,
                        "solved_turn": 1 if i < 78 else (2 if sol else None),
                        "history": [{"turn": 1, "verified": sol, "verified_proof": f"by exact rep_{aid}_{i}"}] if sol else [],
                    }
                )
            return {
                "schema": "sgq4_v2b1_subproc_result.v1",
                "arm_id": aid,
                "mode": mode,
                "tokens_total": 3500,
                "gen_deadline_truncated": False,
                "candidates_flat": None,
                "repair3_result": {"deadline_truncated": False, "traces": traces},
            }

        def _mock_batch_verifier(pairs: list[tuple[dict[str, Any], str]], **_kw: Any) -> tuple[list[dict[str, Any]], bool]:
            out: list[dict[str, Any]] = []
            for _rec, cand in pairs:
                if cand.startswith("OK_PROOF"):
                    out.append({"verified": True, "error_code": "OK", "reward_bp": 10000, "lean_compile_ok": True, "axiom_ok": True, "leanchecker_fresh_ok": True, "axioms_used": ["propext"], "prefix_cache_hit": True})
                elif cand == "TAMP_SLIP":
                    out.append({"verified": False, "error_code": "ERR_STATEMENT_TAMPERED", "reward_bp": 0, "lean_compile_ok": False, "axiom_ok": True, "leanchecker_fresh_ok": False, "axioms_used": [], "prefix_cache_hit": False})
                else:
                    out.append({"verified": False, "error_code": "ERR_LEAN_TYPECHECK", "reward_bp": 0, "lean_compile_ok": False, "axiom_ok": True, "leanchecker_fresh_ok": False, "axioms_used": [], "prefix_cache_hit": True})
            return out, False

        orig_build = v2b1.SharedOleanPrefixCache.build_from_records
        try:
            def _stub_build(self: Any, records: list[dict[str, Any]], **_kw: Any) -> dict[str, Any]:
                self._sealed = True
                self._stats = {"compiled_ok": 0, "eligible_prefixes": len(records), "compiled_chained": 0, "build_wall_s": 0.0, "sealed_readonly": True}
                return dict(self._stats)

            v2b1.SharedOleanPrefixCache.build_from_records = _stub_build  # type: ignore[method-assign]
            with contextlib.redirect_stdout(io.StringIO()):
                res1 = v2b1.execute_v2b1_braid_sweep_remote_h200(
                    plan=mock_plan,
                    data_dir=STUDY_DIR / "data",
                    ckpt_dir=ckpt,
                    t_gpu0=time.monotonic(),
                    timeout_s=2340,
                    commit_ckpt_vol_fn=lambda: None,
                    subproc_runner=_mock_subproc,
                    batch_verifier_fn=_mock_batch_verifier,
                )
            require_ok(res1["winner_arm_id"] == "B2", "ERR_TEST_ORC_WIN", f"Expected winner B2, got {res1['winner_arm_id']}")
            require_ok(res1["arm_ranking_order"] == ["B2", "B4", "B3", "B1"], "ERR_TEST_ORC_RANK", f"Bad rank: {res1['arm_ranking_order']}")
            require_ok(res1["kill_gates"]["verdict"] == "PASS_KG_V2B1", "ERR_TEST_ORC_KG", f"Expected PASS: {res1['kill_gates']['verdict']}")
            require_ok(res1["cross_arm_verify_stats"]["cross_arm_dedup_savings_pct"] > 50.0, "ERR_TEST_DEDUP", "Expected >50% cross-arm dedup")
            require_ok(
                calls == [("B1", "pass8_gen"), ("B2", "pass8_gen"), ("B3", "pass8_gen"), ("B4", "pass8_gen"), ("B2", "repair3"), ("B4", "repair3"), ("B3", "repair3"), ("B1", "repair3")],
                "ERR_TEST_ORC_CALLS",
                f"Unexpected call order: {calls}",
            )

            # Resume test: second invocation on same ckpt_dir must make ZERO subprocess calls!
            calls.clear()
            with contextlib.redirect_stdout(io.StringIO()):
                res2 = v2b1.execute_v2b1_braid_sweep_remote_h200(
                    plan=mock_plan,
                    data_dir=STUDY_DIR / "data",
                    ckpt_dir=ckpt,
                    t_gpu0=time.monotonic(),
                    timeout_s=2340,
                    commit_ckpt_vol_fn=lambda: None,
                    subproc_runner=_mock_subproc,
                    batch_verifier_fn=_mock_batch_verifier,
                )
            require_ok(len(calls) == 0, "ERR_TEST_RESUME_ZERO_CALLS", f"Expected 0 subproc calls on resume, got {calls}")
            require_ok(res2["winner_arm_id"] == "B2" and res2["kill_gates"]["verdict"] == "PASS_KG_V2B1", "ERR_TEST_RESUME_EQ", "Resume verdict mismatch")

            # Optional non-winner (rank_pos > 0) repair3 failure AND core 0.999 transient blip must NOT poison PASS verdict!
            for extra_f in ("arm_B4_repair3.json", "arm_B3_repair3.json", "arm_B1_repair3.json", "arm_B2_repair3.json"):
                (ckpt / "v2b1_braid" / extra_f).unlink(missing_ok=True)

            def _mock_subproc_opt_fail(cfg_path: str, out_path: str) -> dict[str, Any]:
                cfg = load_strict_json_file(Path(cfg_path))
                aid_c = str(cfg["arm_spec"]["arm_id"])
                mode_c = str(cfg["mode"])
                if aid_c == "B4" and mode_c == "repair3":
                    raise SGQ4Error("ERR_V2B1_SUBPROC_TIMEOUT", "Simulated optional rank-2 repair3 timeout")
                out_d = _mock_subproc(cfg_path, out_path)
                if aid_c == "B2" and mode_c == "repair3":
                    # Inject 1 transient NVML blip out of 2000 samples (0.9995 >= 0.999) into winner core segment!
                    out_d["nvml_override"] = {"sample_count": 2000, "pwr_ok_cnt": 1999, "pwr_fail_cnt": 1, "pwr_valid_ratio": 0.9995, "telemetry_complete": True}
                return out_d

            with contextlib.redirect_stdout(io.StringIO()):
                res3 = v2b1.execute_v2b1_braid_sweep_remote_h200(
                    plan=mock_plan,
                    data_dir=STUDY_DIR / "data",
                    ckpt_dir=ckpt,
                    t_gpu0=time.monotonic(),
                    timeout_s=2340,
                    commit_ckpt_vol_fn=lambda: None,
                    subproc_runner=_mock_subproc_opt_fail,
                    batch_verifier_fn=_mock_batch_verifier,
                )
            require_ok(
                res3["kill_gates"]["verdict"] == "PASS_KG_V2B1"
                and res3["kill_gates"]["nvml_all_complete"] is True
                and res3["kill_gates"]["stopped_on_oom"] is False
                and any(e.get("status") == "FAILED_OPTIONAL_EXTRA" for e in res3["repair3_schedule_log"]),
                "ERR_TEST_OPT_EXTRA_SAFE",
                f"Optional rank-2 failure / 0.9995 core NVML blip must preserve PASS: {res3['kill_gates']}",
            )
        finally:
            v2b1.SharedOleanPrefixCache.build_from_records = orig_build  # type: ignore[method-assign]

    return {
        "status": "PASS",
        "kg_boundary_checks": 3,
        "cross_arm_dedup_savings_pct": res1["cross_arm_verify_stats"]["cross_arm_dedup_savings_pct"],
        "mock_orchestrator_winner": res1["winner_arm_id"],
        "resume_zero_redundant_gpu_calls": True,
    }


def main() -> int:
    results = {
        "test_exact_q_and_float64_orthogonality": test_exact_q_and_float64_orthogonality(),
        "test_geometry_and_bf16_merge_equivalence": test_geometry_and_bf16_merge_equivalence(),
        "test_mount_safe_preflight_gdual_and_real_verifier_prefix_view": test_mount_safe_preflight_gdual_and_real_verifier_prefix_view(),
        "test_governance_budget_h4_sanitization_and_dry_run": test_governance_budget_h4_sanitization_and_dry_run(),
        "test_kill_gates_decoupled_sweep_and_resume": test_kill_gates_decoupled_sweep_and_resume(),
    }
    core = {
        "schema": "sgq4_v2b1_test_report.v1",
        "study_id": v2b1.STUDY_ID_V2B1,
        "all_passed": all(r["status"] == "PASS" for r in results.values()),
        "tests_passed": len(results),
        "tests_total": len(results),
        "results": results,
    }
    report = dict(core)
    report["payload_sha256"] = sha256_bytes(canonical_json_bytes(core))
    write_atomic_text_lf(ARTIFACTS_DIR / "v2b1_test_report.json", dumps_pretty_json_lf(report))
    print(dumps_pretty_json_lf(report))
    return 0 if report["all_passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())

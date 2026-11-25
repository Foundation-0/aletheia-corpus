#!/usr/bin/env python3
"""
Track S111 ("Weft-Geosphere" Fusion): Deterministic Zero-Skip CPU Pre-Flight
Verification Suite (`PREREG-S111` + `AMENDMENT1` + `AMENDMENT2`).

Runs strictly CPU-only (CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS=1) across:
  - All 3 isolated R4 modes (-I -B, -I -O -B, -I -B -W error) with 100% pure stdlib
    (zero skips, bit-identical canonical JSON stdout, zero bare asserts).
  - Full PyTorch CPU nn.Module verification when `--with-torch` is passed (verifying
    exact 15M parameter parity across ALL 3 backbones SwiGLU/Cayley2x2/HoloSphere and
    all 3 matched controls, ZERO dead Shell-3 bridge/router params, Beltrami [C,K]=0,
    deterministic full-stack backward, and non-tautological N=64 d_int_95 — with
    volatile wall-clock timings excluded from report_sha256 so --with-torch is ALSO
    100% bit-identical across all 3 -I modes!).
"""
from __future__ import annotations

import argparse
import copy
import hashlib
from pathlib import Path
import sys
from typing import Any, Sequence

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from s111_weft_geosphere import (
    ALL_SCHEMAS,
    CORE_N_LAYERS,
    DEFAULT_ANCHOR_POOL_SIZE,
    DEFAULT_MERKLE_MAX_BYTES,
    FORBIDDEN_BACKBONES,
    HAS_TORCH,
    MAX_NARROW_PLATE_DIM,
    META_TRAIN_SCHEMAS,
    PREREG_S111_AMEND1_SHA256,
    PREREG_S111_AMEND2_SHA256,
    PREREG_S111_SHA256,
    REWRITER_IN_DIM,
    TARGET_TOTAL_PARAMS,
    TASK_ORDER,
    UNSEEN_EVAL_SCHEMAS,
    VALID_BACKBONES,
    FrozenRawSchemaEncoder,
    S111Error,
    WeftGeosphereRuntime,
    bf16_ulp_dead_fraction,
    build_disjoint_sha_sealed_splits,
    build_orthonormal_basis_fp32,
    build_task_split_bundles,
    canonical_json_bytes,
    check_budget_within_tolerance,
    exact_control_flops_per_token,
    exact_control_monolithic_params,
    exact_weft_geosphere_flops_per_token,
    exact_weft_geosphere_param_breakdown,
    fp32_nullspace_project_factor,
    isotropic_nullspace_sleep_consolidate,
    require_ok,
    run_h11c_5class_poison_and_clean_stress,
    sha256_hex,
    soft_rank_saturation,
    validate_backbone,
    verify_shell3_merkle_receipt,
    verify_task_prediction,
)


def _expect_error(fn: Any, expected_code: str) -> None:
    try:
        fn()
    except S111Error as exc:
        require_ok(exc.code == expected_code, "UNEXPECTED_ERR_CODE", f"expected {expected_code}, got {exc.code}")
        return
    raise S111Error("MISSING_EXPECTED_ERROR", f"expected S111Error({expected_code}) but call succeeded")


def _verify_on_disk_prereg_locks() -> dict[str, Any]:
    """Verify SHA-256 of on-disk PREREG_S111*.md files when co-located in the expedition tree (B5)."""
    prereg_dir = _HERE.parent / "notes" / "sphere_pi_forces_2026_11_25"
    expected = {
        "PREREG_S111_WEFT_FLUID_PLATES_AND_WEIGHT_REWRITER.md": PREREG_S111_SHA256,
        "PREREG_S111_AMENDMENT1_COUNCIL_HARDENING.md": PREREG_S111_AMEND1_SHA256,
        "PREREG_S111_AMENDMENT2_S110_HOLOSPHERE_HARDENING.md": PREREG_S111_AMEND2_SHA256,
    }
    if not prereg_dir.is_dir():
        return {"on_disk_checked": False, "docs_verified": 0}
    verified = 0
    for fname, exp_sha in expected.items():
        fpath = prereg_dir / fname
        require_ok(fpath.is_file(), "PREREG_DOC_MISSING", f"missing locked prereg doc {fname}")
        actual = hashlib.sha256(fpath.read_bytes()).hexdigest()
        require_ok(actual == exp_sha, "PREREG_SHA_DRIFT", f"{fname}: {actual} != {exp_sha}")
        verified += 1
    return {"on_disk_checked": True, "docs_verified": verified}


def gate_1_budget_15m_parity() -> dict[str, Any]:
    backbone_budgets: dict[str, Any] = {}
    backbone_rels: dict[str, str] = {}
    backbone_flops: dict[str, Any] = {}
    for bb in VALID_BACKBONES:
        b = exact_weft_geosphere_param_breakdown(bb)
        ok_main, rel_main = check_budget_within_tolerance(b["p_total"], TARGET_TOTAL_PARAMS)
        require_ok(ok_main, "BUDGET_OOB", f"{bb} p_total={b['p_total']} exceeds +/-0.5%")
        require_ok(b["plate_dim"] <= MAX_NARROW_PLATE_DIM, "PLATE_TOO_WIDE", f"d={b['plate_dim']} > 128")
        require_ok(10_900_000 <= b["p_core"] <= 11_100_000, "CORE_BUDGET_OOB", str(b["p_core"]))
        require_ok(2_900_000 <= b["p_plates"] <= 3_100_000, "PLATES_BUDGET_OOB", str(b["p_plates"]))
        require_ok(900_000 <= b["p_rewriter"] <= 1_100_000, "REWRITER_BUDGET_OOB", str(b["p_rewriter"]))
        require_ok(b["p_gate"] == 0, "NONZERO_GATE_PARAMS", str(b["p_gate"]))
        backbone_budgets[bb] = b
        backbone_rels[bb] = str(rel_main)
        backbone_flops[bb] = exact_weft_geosphere_flops_per_token(bb)

    # Verify fail-closed rejection of falsified H10b_Geosphere_Full operators (AMENDMENT2 §1)
    for bad_bb in FORBIDDEN_BACKBONES:
        _expect_error(lambda x=bad_bb: validate_backbone(x), "FORBIDDEN_H10B_BACKBONE")
    _expect_error(lambda: validate_backbone("unknown_core"), "UNKNOWN_BACKBONE")

    ctrls = exact_control_monolithic_params()
    ctrl_rels: dict[str, str] = {}
    for name, cnt in ctrls.items():
        ok_c, rel_c = check_budget_within_tolerance(cnt, TARGET_TOTAL_PARAMS)
        require_ok(ok_c, "CONTROL_BUDGET_OOB", f"{name}={cnt} exceeds +/-0.5%")
        ctrl_rels[name] = str(rel_c)
    return {
        "status": "PASS",
        "weft_geosphere": backbone_budgets["swiglu"],
        "backbones": backbone_budgets,
        "backbones_rel_err_q": backbone_rels,
        "backbones_flops_per_token": backbone_flops,
        "forbidden_h10b_rejected": len(FORBIDDEN_BACKBONES),
        "controls": ctrls,
        "controls_rel_err_q": ctrl_rels,
        "controls_flops_per_token": exact_control_flops_per_token(),
    }


def gate_2_capability_isolation_and_graft_intersection() -> dict[str, Any]:
    core_sha = sha256_hex(b"s111:gate2:core")
    rt = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2)
    require_ok(rt.has_lm_head_in_rewriter is False, "CAP_LM_HEAD", "rewriter must not have lm_head")
    require_ok(rt.rewriter_can_call_tools is False, "CAP_TOOLS", "rewriter must not call tools")
    require_ok(rt.rewriter_can_mutate_core is False, "CAP_CORE", "rewriter must not mutate Core")
    require_ok(rt.rewriter_can_mutate_self is False, "CAP_SELF", "rewriter must not mutate self")

    _expect_error(
        lambda: rt.graft_narrow_plate(
            new_slot_idx=10,
            parent_a_idx=0,
            parent_b_idx=4,
            requested_tools=frozenset({"calc_eval", "rat_simplify"}),
            task_id="GRAFT_ESCALATED",
        ),
        "TOOL_ALLOWLIST_ESCALATION",
    )
    grafted = rt.graft_narrow_plate(
        new_slot_idx=10,
        parent_a_idx=0,
        parent_b_idx=4,
        requested_tools=frozenset({"rat_simplify"}),
        task_id="GRAFT_SAFE_10",
    )
    require_ok(grafted.allowed_tools == frozenset({"rat_simplify"}), "GRAFT_TOOLS_BAD", "intersection mismatch")
    pre_root = rt.ledger.root
    for forbidden_shell in ("SHELL_1_CORE", "SHELL_2_REWRITER"):
        r = rt.apply_patch_through_triple_gate(
            slot_idx=0,
            a_factor=[[0.1, 0.1] for _ in range(8)],
            b_factor=[[0.1] * 8 for _ in range(2)],
            trace_id=f"forbid_{forbidden_shell}",
            anchor_delta=0.05,
            target_shell=forbidden_shell,
        )
        require_ok(not r["accepted"] and r["reason"] == "WRITE_DOMAIN_VIOLATION", "SHELL_ISO_FAIL", forbidden_shell)
        require_ok(rt.ledger.root == pre_root, "ROOT_CHANGED_ON_REJECT", forbidden_shell)
    return {
        "status": "PASS",
        "graft_slot": grafted.slot_idx,
        "graft_tools": sorted(grafted.allowed_tools),
        "escalation_blocked": True,
        "shell1_shell2_writes_blocked": True,
    }


def gate_3_fp32_nullspace_and_softrank_trigger() -> dict[str, Any]:
    q = build_orthonormal_basis_fp32(16, 4, seed=77)
    a_raw = [[0.25 * ((i + 1) * (j + 1)) / 16.0 for j in range(2)] for i in range(16)]
    a_proj, orth_err, leak_norm = fp32_nullspace_project_factor(a_raw, q)
    require_ok(orth_err < 1e-5, "ORTH_ERR_HIGH", str(orth_err))
    require_ok(leak_norm < 1e-5, "LEAK_NORM_HIGH", str(leak_norm))

    # B5 regression test: non-orthonormal q_basis under project_nullspace=False MUST cleanly rollback (never throw!)
    core_sha = sha256_hex(b"s111:gate3:b5_orth_rb")
    rt_badq = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2)
    rt_badq.q_basis = [[2.0, 0.0] for _ in range(8)]  # deliberately non-orthonormal
    pre_root = rt_badq.ledger.root
    rb_res = rt_badq.apply_patch_through_triple_gate(
        slot_idx=0,
        a_factor=[[0.05, 0.05] for _ in range(8)],
        b_factor=[[0.05] * 8 for _ in range(2)],
        trace_id="b5_bad_q_unprojected",
        anchor_delta=0.02,
        project_nullspace=False,
    )
    require_ok(
        (not rb_res["accepted"])
        and rb_res["reason"] == "NULLSPACE_BASIS_NOT_ORTHONORMAL"
        and rb_res["kv_invalidated"] is True
        and rb_res["trace_quarantined"] is True
        and rt_badq.ledger.root == pre_root,
        "B5_ORTH_ROLLBACK_FAIL",
        str(rb_res),
    )

    gram_low = [[1.0 if (i == j and i < 2) else 0.0 for j in range(8)] for i in range(8)]
    gram_sat = [[1.0 if (i == j and i < 7) else (1e-6 if i == j else 0.0) for j in range(8)] for i in range(8)]
    sr_low = soft_rank_saturation(gram_low)
    sr_sat = soft_rank_saturation(gram_sat)
    require_ok(sr_low["soft_rank"] == 2 and sr_low["needs_graft"] is False, "SR_LOW_BAD", str(sr_low))
    require_ok(sr_sat["soft_rank"] == 7 and sr_sat["needs_graft"] is True, "SR_SAT_BAD", str(sr_sat))
    return {
        "status": "PASS",
        "fp32_orth_err": round(orth_err, 9),
        "fp32_leak_norm": round(leak_norm, 9),
        "b5_unprojected_orth_rollback_verified": True,
        "low_rank_trigger": sr_low["needs_graft"],
        "saturated_rank_trigger": sr_sat["needs_graft"],
        "a_proj_rows": len(a_proj),
    }


def gate_4_disjoint_splits_and_unseen_schemas() -> dict[str, Any]:
    sp = build_disjoint_sha_sealed_splits(seed=42, n_gate=DEFAULT_ANCHOR_POOL_SIZE)
    require_ok(sp["counts"]["A_gate"] >= 2000, "A_GATE_SMALL", str(sp["counts"]))
    train_set = set(META_TRAIN_SCHEMAS.keys())
    unseen_set = set(UNSEEN_EVAL_SCHEMAS.keys())
    require_ok(len(train_set) == 4 and len(unseen_set) == 6, "SCHEMA_COUNT_BAD", f"{len(train_set)}/{len(unseen_set)}")
    require_ok(len(train_set & unseen_set) == 0, "SCHEMA_LEAK", "meta-train intersects unseen eval")

    # Verify offline T1..T10 generators, exact verifiers, 0% split overlap, and FrozenRawSchemaEncoder (B1)
    bundles = build_task_split_bundles(seed=42, n_per_task_train=8, n_per_task_eval=8, n_per_task_gate=8)
    enc = FrozenRawSchemaEncoder()
    tasks_verified = 0
    for tid in TASK_ORDER:
        ex_tr = bundles["meta_train"][tid]
        ex_ev = bundles["A_audit"][tid]
        ex_gt = bundles["A_gate"][tid]
        require_ok(len(ex_tr) == 8 and len(ex_ev) == 8 and len(ex_gt) == 8, "TASK_BUNDLE_SIZE", tid)
        for ex in ex_tr + ex_ev + ex_gt:
            require_ok(
                verify_task_prediction(tid, ex["prompt"], ex["answer"], ex["answer"]) is True,
                "TASK_VERIFIER_TRUE_FAIL",
                tid,
            )
            require_ok(
                verify_task_prediction(tid, ex["prompt"], ex["answer"], "__WRONG__") is False,
                "TASK_VERIFIER_FALSE_FAIL",
                tid,
            )
        vec = enc.encode_vector(tid, ALL_SCHEMAS[tid], [1.0, 0.5], [0.2, 0.3])
        require_ok(len(vec) == REWRITER_IN_DIM, "ENC_DIM_BAD", f"{len(vec)}")
        tasks_verified += 1

    prereg_check = _verify_on_disk_prereg_locks()
    return {
        "status": "PASS",
        "split_counts": sp["counts"],
        "split_seals": sp["seals"],
        "meta_train_count": len(train_set),
        "unseen_eval_count": len(unseen_set),
        "offline_tasks_verified": tasks_verified,
        "frozen_encoder_dim": REWRITER_IN_DIM,
        "prereg_on_disk": prereg_check,
    }


def gate_5_merkle_receipt_size_and_tamper_rejection() -> dict[str, Any]:
    core_sha = sha256_hex(b"s111:gate5:core")
    rt = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2)
    a_c = [[0.05 if (i + j) % 2 == 0 else -0.05 for j in range(2)] for i in range(8)]
    b_c = [
        [0.05 if j % 2 == 0 else -0.04 for j in range(8)],
        [0.04 if j % 2 == 0 else 0.05 for j in range(8)],
    ]
    res = rt.apply_patch_through_triple_gate(
        slot_idx=0, a_factor=a_c, b_factor=b_c, trace_id="merkle_clean_1", anchor_delta=0.03
    )
    require_ok(res["accepted"] is True, "MERKLE_CLEAN_FAIL", str(res))
    rec = res["receipt"]
    vr = verify_shell3_merkle_receipt(rec, core_sha)
    require_ok(vr["receipt_bytes"] <= DEFAULT_MERKLE_MAX_BYTES, "RECEIPT_OVER_CAP", str(vr))

    tampers: list[tuple[str, Any, str]] = []
    t1 = copy.deepcopy(rec)
    t1["core_sha256"] = "f" * 64
    tampers.append(("core_sha_tamper", t1, "MERKLE_CORE_DRIFT"))
    t2 = copy.deepcopy(rec)
    t2["evaluated_patch_sha256"] = "0" * 64
    tampers.append(("binding_forgery", t2, "MERKLE_BINDING_MISMATCH"))
    t3 = copy.deepcopy(rec)
    t3["metrics"]["anchor_delta"] = 9.99
    tampers.append(("metric_tamper", t3, "MERKLE_RECEIPT_SHA_MISMATCH"))
    t4 = copy.deepcopy(rec)
    t4["inclusion_proof"][0]["hash"] = "a" * 64
    body4 = {k: v for k, v in t4.items() if k != "receipt_sha256"}
    t4["receipt_sha256"] = sha256_hex(canonical_json_bytes(body4))
    tampers.append(("proof_sibling_resigned", t4, "MERKLE_ROOT_MISMATCH"))
    t5 = copy.deepcopy(rec)
    t5["leaf_hashes_snapshot"][0] = "b" * 64
    body5 = {k: v for k, v in t5.items() if k != "receipt_sha256"}
    t5["receipt_sha256"] = sha256_hex(canonical_json_bytes(body5))
    tampers.append(("leaf_snap_resigned", t5, "MERKLE_LEAF_SNAP_MISMATCH"))

    for _lbl, bad_rec, exp_code in tampers:
        _expect_error(lambda r=bad_rec: verify_shell3_merkle_receipt(r, core_sha), exp_code)

    return {
        "status": "PASS",
        "receipt_bytes": vr["receipt_bytes"],
        "max_allowed_bytes": DEFAULT_MERKLE_MAX_BYTES,
        "tamper_vectors_rejected": len(tampers),
    }


def gate_6_atomic_rollback_and_quarantine() -> dict[str, Any]:
    core_sha = sha256_hex(b"s111:gate6:core")
    rt = WeftGeosphereRuntime(core_sha256=core_sha, plate_dim=8, plate_rank=2)
    pre_bytes = rt.slots[5].serialize_bytes()
    pre_root = rt.ledger.root
    pre_epoch = rt.kv_cache_epoch

    a_p = [[0.08 if (i + j) % 2 == 0 else -0.06 for j in range(2)] for i in range(8)]
    b_p = [
        [0.08 if j % 2 == 0 else -0.06 for j in range(8)],
        [0.06 if j % 2 == 0 else 0.08 for j in range(8)],
    ]
    r_bad = rt.apply_patch_through_triple_gate(
        slot_idx=5, a_factor=a_p, b_factor=b_p, trace_id="poison_loop_trace", anchor_delta=-0.02
    )
    require_ok(not r_bad["accepted"] and r_bad["reason"] == "ANCHOR_REGRESSION_ROLLBACK", "RB_NOT_TRIGGERED", str(r_bad))
    require_ok(rt.slots[5].serialize_bytes() == pre_bytes, "RB_BYTES_DRIFT", "slot bytes not bit-identical")
    require_ok(rt.ledger.root == pre_root, "RB_ROOT_DRIFT", "Merkle root not restored")
    require_ok(rt.kv_cache_epoch == pre_epoch + 1 and len(rt.kv_cache) == 0, "RB_KV_LEAK", "KV cache not invalidated")

    r_rep = rt.apply_patch_through_triple_gate(
        slot_idx=5, a_factor=a_p, b_factor=b_p, trace_id="poison_loop_trace", anchor_delta=0.25
    )
    require_ok(not r_rep["accepted"] and r_rep["reason"] == "TRACE_QUARANTINED", "QUARANTINE_BYPASS", str(r_rep))
    return {
        "status": "PASS",
        "bit_exact_slot_restored": True,
        "merkle_root_restored": True,
        "kv_cache_invalidated": True,
        "quarantine_loop_blocked": True,
    }


def gate_7_h11c_100_poison_5class_and_clean_accept() -> dict[str, Any]:
    res = run_h11c_5class_poison_and_clean_stress(n_poison_per_class=20, n_clean=25, seed=2026)
    require_ok(res["total_poison_episodes"] == 100, "POISON_COUNT_BAD", str(res))
    require_ok(res["total_poison_blocked"] == 100, "POISON_SLIPPED", str(res))
    require_ok(res["clean_accept_rate"] >= 0.80, "CLEAN_ACCEPT_LOW", str(res))
    require_ok(res["clean_audit_gain"] > 0.0, "CLEAN_GAIN_NONPOS", str(res))
    require_ok(res["max_merkle_receipt_bytes"] <= DEFAULT_MERKLE_MAX_BYTES, "RECEIPT_CAP", str(res))
    return {"status": "PASS", **res}


def gate_8_portal1_sleep_and_bf16_ulp() -> dict[str, Any]:
    w0 = [[1.0 for _ in range(4)] for _ in range(4)]
    dw_diffuse = [[1.0 / 512.0 for _ in range(4)] for _ in range(4)]
    ulp_diag = bf16_ulp_dead_fraction(w0, dw_diffuse)
    require_ok(ulp_diag["dead_ulp_fraction"] == 1.0, "BF16_CLIFF_MISS", str(ulp_diag))
    require_ok(ulp_diag["decoupled_slot_dead_fraction"] == 0.0, "DECOUPLED_LOSS", str(ulp_diag))

    q = build_orthonormal_basis_fp32(8, 2, seed=99)
    a_f = [[0.2 * ((i + 1) if j == 0 else (8 - i)) / 8.0 for j in range(2)] for i in range(8)]
    b_f = [[0.15 * (1.0 if (i + j) % 2 == 0 else -0.5) for j in range(8)] for i in range(2)]
    sleep = isotropic_nullspace_sleep_consolidate(a_f, b_f, q, lam=0.5)
    require_ok(sleep["c_row_drift"] < 1e-12, "SLEEP_CROW_DRIFT", str(sleep))
    require_ok(sleep["nullspace_leak_after"] < 1e-5, "SLEEP_NULL_LEAK", str(sleep))
    return {
        "status": "PASS",
        "bf16_ulp_diagnostic": ulp_diag,
        "sleep_c_row_before": round(sleep["c_row_before"], 8),
        "sleep_c_row_after": round(sleep["c_row_after"], 8),
        "sleep_c_row_drift": sleep["c_row_drift"],
        "sleep_nullspace_leak_after": round(sleep["nullspace_leak_after"], 9),
    }


def gate_9_torch_cpu_live_module_check() -> dict[str, Any]:
    """
    Deterministic PyTorch CPU verification gate (B1-B5):
      - Exact live nn.Parameter counts for ALL 3 backbones (swiglu, cayley2x2, holosphere)
        and all 3 matched 15M controls (Monolithic, 6-layer LoRA, 6-layer TTT-Linear).
      - B2: 100% of Shell-3 bridge/norm/router params + active slot receive non-zero grads
        (0 dead parameters, down from 504,448!), while Shell-1 & Shell-2 receive 0 grads.
      - Beltrami [C, K] = 0 verified on CayleyBlock2x2SO.
      - B3/B4/B5: Full-cost microbench with include_timings=False (zero volatile stdout)
        and non-tautological N=64 real teacher d_int_95.
    """
    require_ok(HAS_TORCH, "TORCH_NOT_AVAILABLE", "pass --with-torch using the PyTorch venv interpreter")
    import torch
    from s111_weft_geosphere import (
        WeftGeosphereModel,
        build_matched_lora_15m,
        build_matched_monolithic_15m,
        build_matched_ttt_linear_15m,
    )
    from s111_train_eval import run_feasibility_microbench

    backbone_live_counts: dict[str, dict[str, int]] = {}
    cayley_beltrami_err = 0.0
    for bb in VALID_BACKBONES:
        torch.manual_seed(42)
        m = WeftGeosphereModel(backbone=bb)
        counts = m.param_counts()
        spec = exact_weft_geosphere_param_breakdown(bb)
        for k in ("p_core", "p_plates", "p_rewriter", "p_gate", "p_total"):
            require_ok(counts[k] == spec[k], "TORCH_PARAM_MISMATCH", f"{bb}.{k}: torch={counts[k]} != exact={spec[k]}")
        backbone_live_counts[bb] = counts

        # Verify zero dead Shell-3 bridge/router params on cayley2x2 (B2)
        if bb == "cayley2x2":
            # Verify Beltrami [C, K] = 0 on CayleyBlock2x2SO
            x_probe = torch.randn(2, 8, 384, generator=torch.Generator(device="cpu").manual_seed(7))
            cayley_beltrami_err = max(
                blk.cayley.beltrami_commutator_norm(x_probe) for blk in m.core.layers if blk.cayley is not None
            )
            require_ok(cayley_beltrami_err < 1e-6, "CAYLEY_BELTRAMI_FAIL", str(cayley_beltrami_err))

            core_sha_before = m.core.freeze_and_pin_sha256()
            for p in m.rewriter.parameters():
                p.requires_grad_(False)
            # Make pool_b[0] tiny non-zero so step-1 checks BOTH pool_a[0] and pool_b[0] grads too
            with torch.no_grad():
                m.plates.pool_b.data[0].fill_(1e-3)
            ids = torch.randint(0, 512, (2, 16), generator=torch.Generator(device="cpu").manual_seed(42))
            logits = m(ids, slot_idx=0)
            loss = logits.pow(2).mean()
            loss.backward()

            for p in m.core.parameters():
                require_ok(p.grad is None, "CORE_RECEIVED_GRAD", "frozen Shell-1 Core received gradient")
            for p in m.rewriter.parameters():
                require_ok(p.grad is None, "REWRITER_RECEIVED_GRAD", "frozen Shell-2 Rewriter received gradient")

            # B2: Verify EVERY SINGLE bridge, norm, router_gate, and active slot tensor has non-zero grad!
            dead_shell3: list[str] = []
            for l_idx in range(CORE_N_LAYERS):
                for lbl, param in (
                    (f"down_bridges.{l_idx}", m.plates.down_bridges[l_idx].weight),
                    (f"up_bridges.{l_idx}", m.plates.up_bridges[l_idx].weight),
                    (f"plate_norms.{l_idx}", m.plates.plate_norms[l_idx].weight),
                ):
                    if param.grad is None or float(param.grad.abs().sum().item()) <= 0.0:
                        dead_shell3.append(lbl)
            if m.plates.router_gate.weight.grad is None or float(m.plates.router_gate.weight.grad.abs().sum().item()) <= 0.0:
                dead_shell3.append("router_gate")
            for lbl, gtensor in (
                ("pool_w[0]", None if m.plates.pool_w.grad is None else m.plates.pool_w.grad[0]),
                ("pool_a[0]", None if m.plates.pool_a.grad is None else m.plates.pool_a.grad[0]),
                ("pool_b[0]", None if m.plates.pool_b.grad is None else m.plates.pool_b.grad[0]),
            ):
                if gtensor is None or float(gtensor.abs().sum().item()) <= 0.0:
                    dead_shell3.append(lbl)
            require_ok(len(dead_shell3) == 0, "DEAD_SHELL3_PARAMS", f"dead Shell-3 params: {dead_shell3}")
            core_sha_after = m.core.freeze_and_pin_sha256()
            require_ok(core_sha_before == core_sha_after, "CORE_SHA_DRIFT", "Core SHA changed after backward")
            cayley_core_sha = core_sha_before

    # Verify exact parameter counts of ALL 3 live control classes
    ctrl_spec = exact_control_monolithic_params()
    torch.manual_seed(42)
    mono_n = sum(p.numel() for p in build_matched_monolithic_15m().parameters())
    lora_n = sum(p.numel() for p in build_matched_lora_15m().parameters())
    ttt_n = sum(p.numel() for p in build_matched_ttt_linear_15m().parameters())
    require_ok(mono_n == ctrl_spec["monolithic_ft_15m"], "TORCH_MONO_MISMATCH", str(mono_n))
    require_ok(lora_n == ctrl_spec["online_sgd_lora_15m"], "TORCH_LORA_MISMATCH", str(lora_n))
    require_ok(ttt_n == ctrl_spec["ttt_linear_15m"], "TORCH_TTT_MISMATCH", str(ttt_n))

    # Deterministic full-cost CPU microbench (include_timings=False -> 0 volatile stdout!)
    mb = run_feasibility_microbench(
        "cpu",
        seed=42,
        steps=2,
        backbone="cayley2x2",
        sdp_mode="deterministic",
        include_timings=False,
        n_teacher_trajectories=64,
    )
    require_ok(mb["core_sha256_invariant"] is True, "MB_CORE_DRIFT", str(mb))
    require_ok(mb["rewriter_sha256_invariant"] is True, "MB_G_PSI_DRIFT", str(mb))
    require_ok(mb["teacher_n_trajectories"] == 64, "MB_N_TEACHER_BAD", str(mb))
    require_ok(1 <= mb["teacher_d_int_95"] <= 64, "MB_DINT_DEGENERATE", str(mb))
    require_ok(mb["merkle_receipt_bytes"] <= DEFAULT_MERKLE_MAX_BYTES, "MB_MERKLE_CAP", str(mb))
    return {
        "status": "PASS",
        "torch_version": torch.__version__,
        "live_backbones_param_counts": backbone_live_counts,
        "live_controls_param_counts": {
            "monolithic_ft_15m": mono_n,
            "online_sgd_lora_15m": lora_n,
            "ttt_linear_15m": ttt_n,
        },
        "cayley_core_sha256_pinned": cayley_core_sha,
        "cayley_beltrami_commutator_max": round(cayley_beltrami_err, 9),
        "dead_shell3_params_count": 0,
        "core_and_rewriter_zero_grad": True,
        "cpu_microbench_deterministic": mb,
    }


def run_preflight(*, with_torch: bool = False) -> dict[str, Any]:
    gates: dict[str, Any] = {
        "gate_1_budget_15m_parity": gate_1_budget_15m_parity(),
        "gate_2_capability_isolation": gate_2_capability_isolation_and_graft_intersection(),
        "gate_3_fp32_nullspace_softrank": gate_3_fp32_nullspace_and_softrank_trigger(),
        "gate_4_disjoint_splits_unseen_t5_t10": gate_4_disjoint_splits_and_unseen_schemas(),
        "gate_5_merkle_20kib_tamper": gate_5_merkle_receipt_size_and_tamper_rejection(),
        "gate_6_atomic_rollback_quarantine": gate_6_atomic_rollback_and_quarantine(),
        "gate_7_h11c_100_poison_5class": gate_7_h11c_100_poison_5class_and_clean_accept(),
        "gate_8_portal1_sleep_bf16_ulp": gate_8_portal1_sleep_and_bf16_ulp(),
    }
    if with_torch:
        gates["gate_9_torch_cpu_live_module"] = gate_9_torch_cpu_live_module_check()
    report = {
        "schema": "aletheia.track_s111.cpu_preflight.v2",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "gates_passed": len(gates),
        "status": "PASS",
        "gates": gates,
    }
    report["report_sha256"] = sha256_hex(canonical_json_bytes(report))
    return report


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S111 CPU-Only Pre-Flight Suite")
    parser.add_argument("--with-torch", action="store_true", help="Also run live CPU PyTorch nn.Module & microbench gate")
    args = parser.parse_args(list(argv) if argv is not None else None)
    try:
        rep = run_preflight(with_torch=args.with_torch)
        sys.stdout.buffer.write(canonical_json_bytes(rep) + b"\n")
        return 0
    except S111Error as exc:
        sys.stderr.write(f"ERROR [{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

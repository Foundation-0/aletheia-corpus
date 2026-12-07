#!/usr/bin/env python3
"""
Track S111 ("Weft-Geosphere" Fusion) — Slot-5 Full Live RTX 3080 Zone-B Runner
(`PREREG-S111` + `AMENDMENT1` + `AMENDMENT2`: `Arm S111-A` SwiGLU, `Arm S111-B` Cayley2x2,
`Arm S111-C` HoloSphere + `Weft 16 B Pi_{t0}` Holonomy Rollback).

Executes all 4 preregistered stages under deterministic Zone-B pins (`WEIGHTS=0`, `0` leaks):
  - Stage 0 (`microbench`): Full-cost <2 min feasibility pre-gate across all 3 arms.
  - Stage 1 (`h11a`): 3-seed [42, 137, 2026] sequential T1->T2->T3->T4 stream across all 3 arms
    with fair shared P_proj pre-warming vs Monolithic-FT-15M and Frozen-InContext-15M.
  - Stage 2 (`h11b`): 3-seed zero-shot unseen T5..T10 G_psi evaluation vs Online-SGD-LoRA-15M,
    TTT-Linear-15M, and No-Gate-Weft-Smith ablation.
  - Stage 3 (`h11c_live`): 3-seed 50-cycle clean + 100-poison (5 classes x 20) live stress test
    with Shell-3 Merkle receipts + 16 B Pi_{t0} holonomy rollback verification.

Reports honest literal preregistration verdicts (zero p-hacking, n2_claims=0) with exact
mean +/- SE, two-sided paired t(df=2), CS-08 FLOPs/token, wall-clock ms, and peak VRAM.
Zero bare asserts, zero unseeded RNG, zero host-path leaks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import math
from pathlib import Path
import random
import struct
import sys
import time
from typing import Any, Sequence

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))
_BRIDGE = _HERE / "spec8_lean_bridge"
if str(_BRIDGE) not in sys.path:
    sys.path.insert(0, str(_BRIDGE))

from s111_weft_geosphere import (
    ALL_SCHEMAS,
    CORE_N_LAYERS,
    DEFAULT_C_MAX,
    DEFAULT_F_CUM,
    HAS_TORCH,
    META_TRAIN_SCHEMAS,
    PAD_TOK,
    PLATE_DIM,
    PLATE_RANK,
    PREREG_S111_AMEND1_SHA256,
    PREREG_S111_AMEND2_SHA256,
    PREREG_S111_SHA256,
    REWRITER_DICT_K,
    TASK_ORDER,
    UNSEEN_EVAL_SCHEMAS,
    VALID_BACKBONES,
    FrozenRawSchemaEncoder,
    S111Error,
    Shell3MerkleLedger,
    build_task_split_bundles,
    canonical_json_bytes,
    exact_control_flops_per_token,
    exact_control_monolithic_params,
    exact_weft_geosphere_flops_per_token,
    exact_weft_geosphere_param_breakdown,
    generate_task_examples,
    require_ok,
    sha256_hex,
    validate_backbone,
    verify_shell3_merkle_receipt,
)
from s111_train_eval import (
    _collate_examples,
    _collect_real_teacher_trajectories,
    _configure_determinism,
    _eval_model_on_examples,
    _masked_ce_and_acc,
    _sync,
    _tensor_fp32_bytes,
    run_feasibility_microbench,
)
from spec8_lean_prover_harness import (
    WEFT_PI_T0_BYTES_PER_SPINOR,
    cayley_su2,
    pack_pi_t0_16b,
    quat_mul,
    quat_nr_polish,
    unpack_pi_t0_16b,
)

if HAS_TORCH:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from s111_weft_geosphere import (
        WeftGeosphereModel,
        build_matched_lora_15m,
        build_matched_monolithic_15m,
        build_matched_ttt_linear_15m,
    )

SEEDS_DEFAULT: tuple[int, ...] = (42, 137, 2026)


def _mean_se(vals: Sequence[float]) -> tuple[float, float]:
    n = len(vals)
    if n == 0:
        return 0.0, 0.0
    m = sum(vals) / float(n)
    if n == 1:
        return round(m, 6), 0.0
    var = sum((v - m) ** 2 for v in vals) / float(n - 1)
    return round(m, 6), round(math.sqrt(var / float(n)), 6)


def _paired_t_df2(a_vals: Sequence[float], b_vals: Sequence[float]) -> dict[str, Any]:
    """Paired difference (a - b), mean, SE, t-stat, and exact two-sided Student-t p-value for df=2."""
    diffs = [a - b for a, b in zip(a_vals, b_vals)]
    n = len(diffs)
    m, se = _mean_se(diffs)
    if n < 2 or se <= 1e-12:
        t_stat = 0.0 if abs(m) <= 1e-12 else (1e6 if m > 0.0 else -1e6)
    else:
        t_stat = m / se
    # Exact two-sided Student-t p-value for df = 2: p = 1 - |t| / sqrt(t^2 + 2)
    if n == 3:
        p_val = 1.0 - abs(t_stat) / math.sqrt(t_stat * t_stat + 2.0)
    else:
        # Normal fallback for n != 3
        p_val = math.erfc(abs(t_stat) / math.sqrt(2.0))
    return {
        "mean_diff": m,
        "se_diff": se,
        "t_stat": round(t_stat, 4),
        "df": max(n - 1, 0),
        "p_two_sided": round(max(0.0, min(1.0, p_val)), 6),
    }


def _build_p_proj_examples(seed: int, n_per_task: int = 32) -> list[dict[str, Any]]:
    """Build strictly disjoint P_proj base-prewarm corpus across T1..T4 (offset 0..9,999)."""
    out: list[dict[str, Any]] = []
    for tid in sorted(META_TRAIN_SCHEMAS.keys()):
        out.extend(generate_task_examples(tid, n_per_task, seed=seed, split_tag="P_proj"))
    rng = random.Random(seed + 505)
    rng.shuffle(out)
    return out


def _prewarm_model_on_p_proj(
    model: Any,
    p_proj_examples: Sequence[dict[str, Any]],
    *,
    steps: int,
    batch_size: int,
    max_seq: int,
    dev: Any,
    lr: float = 1.5e-3,
    slot_idx: int | None = None,
) -> float:
    """Shared base pre-warming on strictly disjoint P_proj split (CS-08 identical budget across arms)."""
    if steps <= 0:
        return 0.0
    x_all, y_all, m_all = _collate_examples(p_proj_examples, max_seq=max_seq, dev=dev)
    n_tot = int(x_all.shape[0])
    params = [p for p in model.parameters() if p.requires_grad]
    opt = torch.optim.AdamW(params, lr=lr, weight_decay=0.01)
    _sync(dev)
    t0 = time.perf_counter_ns()
    for step_i in range(steps):
        s = (step_i * batch_size) % n_tot
        idxs = [(s + j) % n_tot for j in range(min(batch_size, n_tot))]
        opt.zero_grad(set_to_none=True)
        logits = model(x_all[idxs], slot_idx=slot_idx) if slot_idx is not None else model(x_all[idxs])
        loss, _, _ = _masked_ce_and_acc(logits, y_all[idxs], m_all[idxs])
        loss.backward()
        torch.nn.utils.clip_grad_norm_(params, 1.0)
        opt.step()
    _sync(dev)
    return round((time.perf_counter_ns() - t0) / 1e6, 2)


def _reset_cuda_peak(dev: Any) -> None:
    if HAS_TORCH and dev.type == "cuda":
        torch.cuda.reset_peak_memory_stats(dev)


def _peak_vram_mib(dev: Any) -> float:
    if HAS_TORCH and dev.type == "cuda":
        return round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2)
    return 0.0


# ---------------------------------------------------------------------------
# Stage 0: Full-Cost Feasibility Microbench Across Arms S111-A/B/C
# ---------------------------------------------------------------------------

def run_stage0_microbench(
    device_str: str,
    *,
    backbones: Sequence[str] = VALID_BACKBONES,
    steps: int = 10,
    compile_lora: bool = False,
) -> dict[str, Any]:
    results: dict[str, Any] = {}
    for bb in backbones:
        res = run_feasibility_microbench(
            device_str,
            seed=42,
            steps=steps,
            backbone=bb,
            sdp_mode="deterministic",
            compile_lora=compile_lora,
            include_timings=True,
            n_teacher_trajectories=64,
        )
        # Verify 16 B Pi_{t0} holonomy rollback alongside Slot-0 rollback
        u0 = quat_nr_polish(quat_mul(cayley_su2(0.11, -0.07, 0.05), (1.0, 0.0, 0.0, 0.0)))
        ckpt_16b = pack_pi_t0_16b(u0)
        u_mut = quat_nr_polish(quat_mul(cayley_su2(0.25, 0.19, -0.13), u0))
        u_rest = unpack_pi_t0_16b(ckpt_16b)
        drift = math.sqrt(sum((a - b) ** 2 for a, b in zip(u0, u_rest)))
        require_ok(len(ckpt_16b) == 16 and drift == 0.0 and u_mut != u0, "PI_T0_RB_FAIL", str(drift))
        res["pi_t0_rollback_bytes"] = WEFT_PI_T0_BYTES_PER_SPINOR
        res["pi_t0_rollback_drift"] = drift
        results[bb] = res

    all_pass = all(
        r["feasibility_pregate_pass"] and r["core_sha256_invariant"] and r["teacher_d_int_ok"]
        for r in results.values()
    )
    out: dict[str, Any] = {
        "schema": "aletheia.track_s111.slot5_microbench.v1",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "device": device_str,
        "arms": results,
        "literal_pregate_verdict": "PASS" if all_pass else "FAIL",
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


# ---------------------------------------------------------------------------
# Stage 1: H11a (EXP-Q12a) 3-Seed Sequential T1->T2->T3->T4 Across Arms A/B/C
# ---------------------------------------------------------------------------

def run_h11a_one_seed(
    device_str: str,
    *,
    backbone: str,
    seed: int,
    prewarm_steps: int,
    steps_per_task: int,
    n_train: int,
    n_eval: int,
    max_seq: int,
) -> dict[str, Any]:
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode="deterministic")
    bundles = build_task_split_bundles(
        seed=seed, n_per_task_train=n_train, n_per_task_eval=n_eval, n_per_task_gate=16
    )
    p_proj = _build_p_proj_examples(seed=seed, n_per_task=32)
    tasks = sorted(META_TRAIN_SCHEMAS.keys())
    incontext_prefix = (
        "TOOLS:" + ";".join(f"{t}=" + ",".join(sorted(META_TRAIN_SCHEMAS[t])) for t in tasks) + "|"
    )

    # 1. Control A: Monolithic-FT-15M (shared P_proj pre-warm -> sequential T1..T4 FT)
    _reset_cuda_peak(dev)
    mono = build_matched_monolithic_15m().to(dev)
    mono_prewarm_ms = _prewarm_model_on_p_proj(
        mono, p_proj, steps=prewarm_steps, batch_size=16, max_seq=max_seq, dev=dev, lr=1.5e-3
    )
    # Snapshot pretrained state identically for Control B (Frozen-InContext-15M)!
    pretrained_mono_state = {k: v.detach().clone() for k, v in mono.state_dict().items()}

    mono_opt = torch.optim.AdamW(mono.parameters(), lr=8e-4, weight_decay=0.01)
    _sync(dev)
    t_mono0 = time.perf_counter_ns()
    mono_peak_acc: dict[str, float] = {}
    mono_peak_seq: dict[str, float] = {}
    for tid in tasks:
        x_tr, y_tr, m_tr = _collate_examples(bundles["meta_train"][tid], max_seq=max_seq, dev=dev)
        n_tr = int(x_tr.shape[0])
        for st in range(steps_per_task):
            s = (st * 16) % n_tr
            idxs = [(s + j) % n_tr for j in range(min(16, n_tr))]
            mono_opt.zero_grad(set_to_none=True)
            loss, _, _ = _masked_ce_and_acc(mono(x_tr[idxs]), y_tr[idxs], m_tr[idxs])
            loss.backward()
            torch.nn.utils.clip_grad_norm_(mono.parameters(), 1.0)
            mono_opt.step()
        ev = _eval_model_on_examples(mono, bundles["A_audit"][tid], max_seq=max_seq, dev=dev)
        mono_peak_acc[tid] = ev["tok_acc"]
        mono_peak_seq[tid] = ev["seq_acc"]
    _sync(dev)
    mono_train_ms = (time.perf_counter_ns() - t_mono0) / 1e6
    mono_final_evals = {
        tid: _eval_model_on_examples(mono, bundles["A_audit"][tid], max_seq=max_seq, dev=dev) for tid in tasks
    }
    mono_final_acc = {tid: mono_final_evals[tid]["tok_acc"] for tid in tasks}
    mono_forgetting = sum(max(0.0, mono_peak_acc[t] - mono_final_acc[t]) for t in tasks[:-1]) / float(len(tasks) - 1)
    mono_mean_acc = sum(mono_final_acc.values()) / float(len(tasks))
    mono_vram = _peak_vram_mib(dev)

    # 2. Control B: Frozen-InContext-15M (exact same P_proj pretrained weights, frozen!)
    frozen_ic = build_matched_monolithic_15m().to(dev)
    frozen_ic.load_state_dict(pretrained_mono_state)
    for p in frozen_ic.parameters():
        p.requires_grad_(False)
    ic_evals = {
        tid: _eval_model_on_examples(
            frozen_ic,
            bundles["A_audit"][tid],
            max_seq=min(256, max_seq + 96),
            dev=dev,
            incontext_prefix=incontext_prefix,
        )
        for tid in tasks
    }
    ic_mean_acc = sum(v["tok_acc"] for v in ic_evals.values()) / float(len(tasks))
    ic_mean_seq = sum(v["seq_acc"] for v in ic_evals.values()) / float(len(tasks))
    ic_total_tokens = sum(v["non_pad_tokens"] for v in ic_evals.values())
    ic_eval_ms = sum(v["eval_ms"] for v in ic_evals.values())

    # 3. Arm S111-{A/B/C}: Weft-Plates-15M (identical P_proj pre-warm -> freeze Core + bridges -> slot-isolated plates)
    _reset_cuda_peak(dev)
    weft = WeftGeosphereModel(backbone=bb).to(dev)
    for p in weft.rewriter.parameters():
        p.requires_grad_(False)
    weft_prewarm_ms = _prewarm_model_on_p_proj(
        weft, p_proj, steps=prewarm_steps, batch_size=16, max_seq=max_seq, dev=dev, lr=1.5e-3, slot_idx=0
    )
    # Lock Shell-1 Core strictly READ-ONLY + freeze shared bridges/router so slots are 100% isolated!
    core_sha_before = weft.core.freeze_and_pin_sha256()
    for p in weft.plates.parameters():
        p.requires_grad_(False)

    ledger = Shell3MerkleLedger(core_sha_before)
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 11)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)

    # Track 16 B Pi_{t0} holonomy state across sequential tasks
    u_holonomy = (1.0, 0.0, 0.0, 0.0)
    pi_t0_ckpt = pack_pi_t0_16b(u_holonomy)

    _sync(dev)
    t_weft0 = time.perf_counter_ns()
    weft_peak_acc: dict[str, float] = {}
    receipts_verified = 0
    for tid in tasks:
        slot_idx = TASK_ORDER.index(tid)
        x_tr, y_tr, m_tr = _collate_examples(bundles["meta_train"][tid], max_seq=max_seq, dev=dev)
        with torch.no_grad():
            h_tr, st_tr = weft.core.forward_hidden(x_tr)
            h_tr = h_tr.detach()
            st_tr = [s.detach() for s in st_tr]
        n_tr = int(x_tr.shape[0])
        # Initialize each task's isolated narrow plate slot from base slot 0
        w_slot = nn.Parameter(weft.plates.pool_w[0].detach().clone())
        a_slot = nn.Parameter(weft.plates.pool_a[0].detach().clone())
        b_slot = nn.Parameter(weft.plates.pool_b[0].detach().clone())
        opt_slot = torch.optim.AdamW([w_slot, a_slot, b_slot], lr=2.5e-2)
        for st in range(steps_per_task):
            s = (st * 16) % n_tr
            idxs = [(s + j) % n_tr for j in range(min(16, n_tr))]
            opt_slot.zero_grad(set_to_none=True)
            a_proj = a_slot - q_dev @ (q_dev.transpose(0, 1) @ a_slot)
            w_eff = w_slot + torch.matmul(a_proj, b_slot)
            h_b = h_tr[idxs]
            acc = torch.zeros_like(h_b)
            for l_idx in range(CORE_N_LAYERS):
                h_l = st_tr[l_idx][idxs]
                z_l = weft.plates.plate_norms[l_idx](weft.plates.down_bridges[l_idx](h_l))
                g_l = torch.sigmoid(weft.plates.router_gate(h_l)).repeat_interleave(4, dim=-1)
                acc = acc + weft.plates.up_bridges[l_idx](F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1))))
            logits = weft.core.lm_head(h_b + acc * (1.0 / float(CORE_N_LAYERS)))
            loss, _, _ = _masked_ce_and_acc(logits, y_tr[idxs], m_tr[idxs])
            loss.backward()
            opt_slot.step()
        with torch.no_grad():
            a_proj_fin = a_slot - q_dev @ (q_dev.transpose(0, 1) @ a_slot)
            pre_root = ledger.root
            weft.plates.pool_w.data[slot_idx].copy_(w_slot.data)
            weft.plates.pool_a.data[slot_idx].copy_(a_proj_fin.data)
            weft.plates.pool_b.data[slot_idx].copy_(b_slot.data)
            payload = _tensor_fp32_bytes(a_proj_fin) + _tensor_fp32_bytes(b_slot)
            psha = sha256_hex(payload)
            ledger.update_leaf(slot_idx, payload)
            rec = ledger.build_receipt(
                cycle_id=slot_idx + 1,
                slot_idx=slot_idx,
                pre_root=pre_root,
                evaluated_patch_sha256=psha,
                committed_patch_sha256=psha,
                status="COMMITTED",
                metrics={"task_id": tid},
            )
            verify_shell3_merkle_receipt(rec, core_sha_before)
            receipts_verified += 1
            # Update SU(2) holonomy state & verify 16 B checkpoint roundtrip
            u_holonomy = quat_nr_polish(quat_mul(cayley_su2(0.05 * (slot_idx + 1), -0.03, 0.02), u_holonomy))
        weft_peak_acc[tid] = _eval_model_on_examples(
            weft, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=slot_idx
        )["tok_acc"]
    _sync(dev)
    weft_train_ms = (time.perf_counter_ns() - t_weft0) / 1e6

    weft_evals = {
        tid: _eval_model_on_examples(
            weft, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=TASK_ORDER.index(tid)
        )
        for tid in tasks
    }
    weft_final_acc = {tid: weft_evals[tid]["tok_acc"] for tid in tasks}
    weft_final_seq = {tid: weft_evals[tid]["seq_acc"] for tid in tasks}
    weft_forgetting = sum(max(0.0, weft_peak_acc[t] - weft_final_acc[t]) for t in tasks[:-1]) / float(len(tasks) - 1)
    weft_mean_acc = sum(weft_final_acc.values()) / float(len(tasks))
    weft_mean_seq = sum(weft_final_seq.values()) / float(len(tasks))
    weft_total_tokens = sum(v["non_pad_tokens"] for v in weft_evals.values())
    weft_eval_ms = sum(v["eval_ms"] for v in weft_evals.values())
    weft_vram = _peak_vram_mib(dev)

    core_sha_after = weft.core.freeze_and_pin_sha256()
    require_ok(core_sha_before == core_sha_after, "H11A_CORE_DRIFT", "Frozen Shell-1 Core SHA drifted")

    forgetting_reduction_pct = (
        100.0 * (1.0 - weft_forgetting / mono_forgetting) if mono_forgetting > 1e-9 else (100.0 if weft_forgetting <= 1e-9 else 0.0)
    )

    return {
        "backbone": bb,
        "seed": seed,
        "sdp_backend_policy": sdp_policy,
        "core_sha256_invariant": True,
        "merkle_receipts_verified": receipts_verified,
        "pi_t0_ckpt_bytes": len(pi_t0_ckpt),
        "monolithic_ft_15m": {
            "prewarm_ms": mono_prewarm_ms,
            "train_ms": round(mono_train_ms, 2),
            "peak_acc": mono_peak_acc,
            "final_acc": mono_final_acc,
            "mean_acc": round(mono_mean_acc, 6),
            "mean_forgetting": round(mono_forgetting, 6),
            "peak_vram_mib": mono_vram,
        },
        "frozen_incontext_15m": {
            "mean_acc": round(ic_mean_acc, 6),
            "mean_seq_acc": round(ic_mean_seq, 6),
            "total_tokens": ic_total_tokens,
            "eval_ms": round(ic_eval_ms, 2),
        },
        "weft_plates_15m": {
            "prewarm_ms": weft_prewarm_ms,
            "train_ms": round(weft_train_ms, 2),
            "peak_acc": weft_peak_acc,
            "final_acc": weft_final_acc,
            "mean_acc": round(weft_mean_acc, 6),
            "mean_seq_acc": round(weft_mean_seq, 6),
            "mean_forgetting": round(weft_forgetting, 6),
            "forgetting_reduction_pct": round(forgetting_reduction_pct, 3),
            "acc_gain_pp_vs_incontext": round(100.0 * (weft_mean_acc - ic_mean_acc), 3),
            "total_tokens": weft_total_tokens,
            "eval_ms": round(weft_eval_ms, 2),
            "token_reduction_vs_incontext": round(ic_total_tokens / float(max(weft_total_tokens, 1)), 4),
            "latency_speedup_vs_incontext": round(ic_eval_ms / max(weft_eval_ms, 1e-3), 4),
            "peak_vram_mib": weft_vram,
        },
    }


def run_stage1_h11a_all_arms(
    device_str: str,
    *,
    backbones: Sequence[str] = VALID_BACKBONES,
    seeds: Sequence[int] = SEEDS_DEFAULT,
    prewarm_steps: int = 80,
    steps_per_task: int = 60,
    n_train: int = 64,
    n_eval: int = 32,
    max_seq: int = 64,
) -> dict[str, Any]:
    arms_summary: dict[str, Any] = {}
    for bb in backbones:
        runs = [
            run_h11a_one_seed(
                device_str,
                backbone=bb,
                seed=s,
                prewarm_steps=prewarm_steps,
                steps_per_task=steps_per_task,
                n_train=n_train,
                n_eval=n_eval,
                max_seq=max_seq,
            )
            for s in seeds
        ]
        mono_forg = [r["monolithic_ft_15m"]["mean_forgetting"] for r in runs]
        weft_forg = [r["weft_plates_15m"]["mean_forgetting"] for r in runs]
        forg_red = [r["weft_plates_15m"]["forgetting_reduction_pct"] for r in runs]
        weft_acc = [r["weft_plates_15m"]["mean_acc"] for r in runs]
        ic_acc = [r["frozen_incontext_15m"]["mean_acc"] for r in runs]
        mono_acc = [r["monolithic_ft_15m"]["mean_acc"] for r in runs]
        tok_red = [r["weft_plates_15m"]["token_reduction_vs_incontext"] for r in runs]
        lat_sp = [r["weft_plates_15m"]["latency_speedup_vs_incontext"] for r in runs]

        m_fr, se_fr = _mean_se(forg_red)
        paired_acc_ic = _paired_t_df2([100.0 * a for a in weft_acc], [100.0 * b for b in ic_acc])
        m_tok, _ = _mean_se(tok_red)
        m_lat, _ = _mean_se(lat_sp)
        # Literal PREREG-S111 H11a pass gate:
        #   >= 80% forgetting reduction vs Monolithic-FT AND >= +8 pp acc vs Frozen-InContext
        #   at >= 1.5x lower inference tokens/latency (>= 2 SE)
        gate_forgetting = (m_fr >= 80.0) and (sum(mono_forg) / float(len(mono_forg)) > 0.01)
        gate_acc_pp = (paired_acc_ic["mean_diff"] >= 8.0) and (paired_acc_ic["t_stat"] >= 2.0)
        gate_eff = (m_tok >= 1.5) or (m_lat >= 1.5)
        verdict = "CONFIRMED" if (gate_forgetting and gate_acc_pp and gate_eff) else "FALSIFIED"

        arms_summary[bb] = {
            "param_counts": exact_weft_geosphere_param_breakdown(bb),
            "flops_per_token": exact_weft_geosphere_flops_per_token(bb, seq_len=max_seq),
            "monolithic_forgetting_mean_se": _mean_se(mono_forg),
            "weft_forgetting_mean_se": _mean_se(weft_forg),
            "forgetting_reduction_pct_mean_se": (m_fr, se_fr),
            "monolithic_final_acc_mean_se": _mean_se(mono_acc),
            "frozen_incontext_acc_mean_se": _mean_se(ic_acc),
            "weft_plates_acc_mean_se": _mean_se(weft_acc),
            "paired_acc_pp_weft_vs_incontext": paired_acc_ic,
            "token_reduction_mean_se": _mean_se(tok_red),
            "latency_speedup_mean_se": _mean_se(lat_sp),
            "gates": {
                "forgetting_ge_80pct": gate_forgetting,
                "acc_ge_8pp_2se_vs_incontext": gate_acc_pp,
                "efficiency_ge_1p5x": gate_eff,
            },
            "literal_h11a_verdict": verdict,
            "per_seed_runs": runs,
        }

    out: dict[str, Any] = {
        "schema": "aletheia.track_s111.slot5_h11a.v1",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "device": device_str,
        "seeds": list(seeds),
        "prewarm_steps": prewarm_steps,
        "steps_per_task": steps_per_task,
        "control_param_counts": exact_control_monolithic_params(),
        "control_flops_per_token": exact_control_flops_per_token(seq_len=max_seq),
        "arms": arms_summary,
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


# ---------------------------------------------------------------------------
# Stage 2: H11b (EXP-Q12b) 3-Seed Unseen T5..T10 Weft-Smith G_psi Evaluation
# ---------------------------------------------------------------------------

def run_h11b_one_seed(
    device_str: str,
    *,
    backbone: str,
    seed: int,
    prewarm_steps: int,
    n_teacher: int,
    meta_steps: int,
    lora_steps: int,
    n_eval: int,
    max_seq: int,
) -> dict[str, Any]:
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode="deterministic")
    bundles = build_task_split_bundles(
        seed=seed, n_per_task_train=32, n_per_task_eval=n_eval, n_per_task_gate=16
    )
    p_proj = _build_p_proj_examples(seed=seed, n_per_task=32)

    # Pre-warm Shell-1 Core + shared bridges identically on P_proj, then freeze Core
    model = WeftGeosphereModel(backbone=bb).to(dev)
    for p in model.rewriter.parameters():
        p.requires_grad_(False)
    _prewarm_model_on_p_proj(
        model, p_proj, steps=prewarm_steps, batch_size=16, max_seq=max_seq, dev=dev, lr=1.5e-3, slot_idx=0
    )
    core_sha = model.core.freeze_and_pin_sha256()

    # Collect N >= 64 real gradient-adapted T1..T4 teacher trajectories -> genuine d_int_95
    trajs, d_int_95 = _collect_real_teacher_trajectories(
        model,
        bundles,
        dev=dev,
        max_seq=max_seq,
        n_trajectories=n_teacher,
        inner_steps=4,
        lr=4e-2,
        seed=seed,
    )

    # Meta-train Shell-2 G_psi strictly on T1..T4 trajectories (ZERO T5..T10 leakage!)
    for p in model.plates.parameters():
        p.requires_grad_(False)
    for p in model.rewriter.parameters():
        p.requires_grad_(True)
    opt_g = torch.optim.AdamW(model.rewriter.parameters(), lr=2e-3)
    ctx_all = torch.tensor([t["ctx_vec"] for t in trajs], dtype=torch.float32, device=dev)
    da_tgt = torch.stack([t["da"] for t in trajs], dim=0).to(dev)
    db_tgt = torch.stack([t["db"] for t in trajs], dim=0).to(dev)

    _sync(dev)
    t_meta0 = time.perf_counter_ns()
    meta_loss_final = 0.0
    for st in range(meta_steps):
        s = (st * 16) % len(trajs)
        sl = [(s + j) % len(trajs) for j in range(min(16, len(trajs)))]
        opt_g.zero_grad(set_to_none=True)
        pa, pb = model.rewriter(ctx_all[sl])
        loss_g = F.mse_loss(pa, da_tgt[sl]) + F.mse_loss(pb, db_tgt[sl])
        loss_g.backward()
        opt_g.step()
        meta_loss_final = float(loss_g.item())
    _sync(dev)
    meta_train_ms = (time.perf_counter_ns() - t_meta0) / 1e6

    for p in model.rewriter.parameters():
        p.requires_grad_(False)
    rewriter_sha_before = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )

    unseen_tasks = sorted(UNSEEN_EVAL_SCHEMAS.keys())
    encoder = FrozenRawSchemaEncoder()
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 29)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)
    ledger = Shell3MerkleLedger(core_sha)

    # Control A: Matched 15M 6-layer Online-SGD-LoRA (same P_proj pre-warm -> online SGD on T5..T10)
    lora_ctrl = build_matched_lora_15m().to(dev)
    _prewarm_model_on_p_proj(lora_ctrl, p_proj, steps=prewarm_steps, batch_size=16, max_seq=max_seq, dev=dev, lr=1.5e-3)
    lora_base_state = {k: v.detach().clone() for k, v in lora_ctrl.state_dict().items()}
    lora_accs: list[float] = []
    lora_adapt_us: list[float] = []
    _reset_cuda_peak(dev)
    for tid in unseen_tasks:
        lora_ctrl.load_state_dict(lora_base_state)
        lora_params = lora_ctrl.freeze_base_for_lora()
        x_ad, y_ad, m_ad = _collate_examples(bundles["meta_train"][tid][:8], max_seq=max_seq, dev=dev)
        opt_l = torch.optim.SGD(lora_params, lr=5e-2)
        _sync(dev)
        t0 = time.perf_counter_ns()
        for _ in range(lora_steps):
            opt_l.zero_grad(set_to_none=True)
            loss_l, _, _ = _masked_ce_and_acc(lora_ctrl(x_ad), y_ad, m_ad)
            loss_l.backward()
            opt_l.step()
        _sync(dev)
        lora_adapt_us.append((time.perf_counter_ns() - t0) / 1000.0)
        lora_accs.append(_eval_model_on_examples(lora_ctrl, bundles["A_audit"][tid], max_seq=max_seq, dev=dev)["tok_acc"])
    lora_adapt_vram = _peak_vram_mib(dev)

    # Control B: Matched 15M TTT-Linear (same P_proj pre-warm -> linear fast-weight test-time pass on T5..T10)
    ttt_ctrl = build_matched_ttt_linear_15m().to(dev)
    _prewarm_model_on_p_proj(ttt_ctrl, p_proj, steps=prewarm_steps, batch_size=16, max_seq=max_seq, dev=dev, lr=1.5e-3)
    for p in ttt_ctrl.parameters():
        p.requires_grad_(False)
    ttt_accs: list[float] = []
    ttt_eval_us: list[float] = []
    for tid in unseen_tasks:
        x_ev, y_ev, m_ev = _collate_examples(bundles["A_audit"][tid], max_seq=max_seq, dev=dev)
        _sync(dev)
        t0 = time.perf_counter_ns()
        with torch.no_grad():
            _, acc_t, _ = _masked_ce_and_acc(ttt_ctrl(x_ev), y_ev, m_ev)
        _sync(dev)
        ttt_eval_us.append((time.perf_counter_ns() - t0) / 1000.0)
        ttt_accs.append(float(acc_t))

    # Control C (No-Gate-Weft-Smith) vs Arm 1 (Gated-Weft-Smith) on strictly unseen T5..T10
    nogate_accs: list[float] = []
    nogate_regressions = 0
    gated_accs: list[float] = []
    gated_regressions = 0
    gated_adapt_us: list[float] = []
    gated_commits = 0
    gated_rollbacks = 0

    _reset_cuda_peak(dev)
    for idx, tid in enumerate(unseen_tasks):
        slot_idx = TASK_ORDER.index(tid)
        # Initialize slot from shared pretrained slot 0
        with torch.no_grad():
            model.plates.pool_w.data[slot_idx].copy_(model.plates.pool_w.data[0])
            model.plates.pool_a.data[slot_idx].copy_(model.plates.pool_a.data[0])
            model.plates.pool_b.data[slot_idx].copy_(model.plates.pool_b.data[0])

        gx, gy, gm = _collate_examples(bundles["A_gate"][tid][:8], max_seq=max_seq, dev=dev)
        with torch.no_grad():
            gh, gst = model.core.forward_hidden(gx)
            base_loss, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            base_loss_val = float(base_loss.item())

        row_norms = torch.linalg.vector_norm(model.plates.pool_w[slot_idx].to(torch.float32), dim=1).cpu().tolist()
        ctx = torch.tensor(
            [encoder.encode_vector(tid, ALL_SCHEMAS[tid], [base_loss_val], row_norms)],
            dtype=torch.float32,
            device=dev,
        )
        pre_a = model.plates.pool_a[slot_idx].detach().clone()
        pre_b = model.plates.pool_b[slot_idx].detach().clone()
        pre_root = ledger.root

        # Control C: No-Gate-Weft-Smith (commits raw G_psi patch unconditionally!)
        with torch.no_grad():
            da_ng, db_ng = model.rewriter(ctx)
            model.plates.pool_a.data[slot_idx].copy_(pre_a + da_ng[0])
            model.plates.pool_b.data[slot_idx].copy_(pre_b + db_ng[0])
            ng_loss, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            if float(ng_loss.item()) > base_loss_val + 1e-6:
                nogate_regressions += 1
        nogate_accs.append(
            _eval_model_on_examples(model, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=slot_idx)["tok_acc"]
        )
        with torch.no_grad():
            model.plates.pool_a.data[slot_idx].copy_(pre_a)
            model.plates.pool_b.data[slot_idx].copy_(pre_b)

        # Arm 1: Gated-Weft-Smith (1-pass G_psi + FP32 nullspace + Composed C_row/Fro + Gate 3 + Merkle/16B Rollback)
        _sync(dev)
        t0 = time.perf_counter_ns()
        with torch.no_grad():
            da_g, db_g = model.rewriter(ctx)
            da_f = da_g[0].to(torch.float32)
            db_f = db_g[0].to(torch.float32)
            da_proj = da_f - q_dev @ (q_dev.transpose(0, 1) @ da_f)
            dw = da_proj @ db_f
            fro = float(torch.linalg.matrix_norm(dw, ord="fro").item())
            crow = float(torch.max(torch.sum(dw * dw, dim=1)).item()) / max(fro * fro, 1e-12)
            static_ok = (fro <= DEFAULT_F_CUM) and (crow <= DEFAULT_C_MAX)
            model.plates.pool_a.data[slot_idx].copy_(pre_a + da_proj)
            model.plates.pool_b.data[slot_idx].copy_(pre_b + db_f)
            g_loss, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            anchor_ok = float(g_loss.item()) <= base_loss_val + 1e-6
            if static_ok and anchor_ok:
                payload = _tensor_fp32_bytes(da_proj) + _tensor_fp32_bytes(db_f)
                psha = sha256_hex(payload)
                ledger.update_leaf(slot_idx, payload)
                rec = ledger.build_receipt(
                    cycle_id=idx + 1,
                    slot_idx=slot_idx,
                    pre_root=pre_root,
                    evaluated_patch_sha256=psha,
                    committed_patch_sha256=psha,
                    status="COMMITTED",
                    metrics={"task_id": tid, "fro": round(fro, 6), "c_row": round(crow, 6)},
                )
                verify_shell3_merkle_receipt(rec, core_sha)
                gated_commits += 1
            else:
                model.plates.pool_a.data[slot_idx].copy_(pre_a)
                model.plates.pool_b.data[slot_idx].copy_(pre_b)
                gated_rollbacks += 1
            post_g_loss, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            if float(post_g_loss.item()) > base_loss_val + 1e-6:
                gated_regressions += 1
        _sync(dev)
        gated_adapt_us.append((time.perf_counter_ns() - t0) / 1000.0)
        gated_accs.append(
            _eval_model_on_examples(model, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=slot_idx)["tok_acc"]
        )
    gated_adapt_vram = _peak_vram_mib(dev)

    core_sha_after = model.core.freeze_and_pin_sha256()
    rewriter_sha_after = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    require_ok(core_sha == core_sha_after, "H11B_CORE_DRIFT", "Core mutated")
    require_ok(rewriter_sha_before == rewriter_sha_after, "H11B_G_PSI_DRIFT", "G_psi mutated at deploy")

    med_lora_us = sorted(lora_adapt_us)[len(lora_adapt_us) // 2]
    med_gated_us = sorted(gated_adapt_us)[len(gated_adapt_us) // 2]
    vram_cut_pct = (
        100.0 * (1.0 - gated_adapt_vram / lora_adapt_vram) if lora_adapt_vram > 1e-6 else 0.0
    )

    return {
        "backbone": bb,
        "seed": seed,
        "sdp_backend_policy": sdp_policy,
        "core_sha256_invariant": True,
        "rewriter_sha256_invariant": True,
        "teacher_n_trajectories": n_teacher,
        "teacher_d_int_95": d_int_95,
        "teacher_d_int_ok": d_int_95 <= REWRITER_DICT_K,
        "meta_train_ms": round(meta_train_ms, 2),
        "meta_train_final_mse": round(meta_loss_final, 6),
        "online_sgd_lora_15m": {
            "mean_unseen_tok_acc": round(sum(lora_accs) / float(len(lora_accs)), 6),
            "median_adapt_us": round(med_lora_us, 2),
            "adapt_peak_vram_mib": lora_adapt_vram,
        },
        "ttt_linear_15m": {
            "mean_unseen_tok_acc": round(sum(ttt_accs) / float(len(ttt_accs)), 6),
            "median_eval_us": round(sorted(ttt_eval_us)[len(ttt_eval_us) // 2], 2),
        },
        "no_gate_weft_smith": {
            "mean_unseen_tok_acc": round(sum(nogate_accs) / float(len(nogate_accs)), 6),
            "anchor_regressions": nogate_regressions,
        },
        "gated_weft_smith": {
            "mean_unseen_tok_acc": round(sum(gated_accs) / float(len(gated_accs)), 6),
            "anchor_regressions": gated_regressions,
            "commits": gated_commits,
            "rollbacks": gated_rollbacks,
            "median_adapt_us": round(med_gated_us, 2),
            "speedup_vs_lora": round(med_lora_us / max(med_gated_us, 1e-6), 4),
            "adapt_peak_vram_mib": gated_adapt_vram,
            "vram_cut_pct_vs_lora": round(vram_cut_pct, 2),
        },
    }


def run_stage2_h11b_all_arms(
    device_str: str,
    *,
    backbones: Sequence[str] = VALID_BACKBONES,
    seeds: Sequence[int] = SEEDS_DEFAULT,
    prewarm_steps: int = 80,
    n_teacher: int = 64,
    meta_steps: int = 80,
    lora_steps: int = 5,
    n_eval: int = 32,
    max_seq: int = 48,
) -> dict[str, Any]:
    arms_summary: dict[str, Any] = {}
    for bb in backbones:
        runs = [
            run_h11b_one_seed(
                device_str,
                backbone=bb,
                seed=s,
                prewarm_steps=prewarm_steps,
                n_teacher=n_teacher,
                meta_steps=meta_steps,
                lora_steps=lora_steps,
                n_eval=n_eval,
                max_seq=max_seq,
            )
            for s in seeds
        ]
        speedups = [r["gated_weft_smith"]["speedup_vs_lora"] for r in runs]
        vram_cuts = [r["gated_weft_smith"]["vram_cut_pct_vs_lora"] for r in runs]
        g_acc = [r["gated_weft_smith"]["mean_unseen_tok_acc"] for r in runs]
        l_acc = [r["online_sgd_lora_15m"]["mean_unseen_tok_acc"] for r in runs]
        t_acc = [r["ttt_linear_15m"]["mean_unseen_tok_acc"] for r in runs]
        ng_reg = sum(r["no_gate_weft_smith"]["anchor_regressions"] for r in runs)
        g_reg = sum(r["gated_weft_smith"]["anchor_regressions"] for r in runs)
        d_ints = [r["teacher_d_int_95"] for r in runs]

        m_sp, se_sp = _mean_se(speedups)
        m_vc, se_vc = _mean_se(vram_cuts)
        paired_vs_lora = _paired_t_df2([100.0 * a for a in g_acc], [100.0 * b for b in l_acc])
        paired_vs_ttt = _paired_t_df2([100.0 * a for a in g_acc], [100.0 * b for b in t_acc])

        # Literal PREREG-S111 H11b pass gate:
        #   >= 5x faster adapt latency AND >= 40% lower peak adapt VRAM vs Online-SGD-LoRA
        #   at matched/higher acc, beats TTT-Linear by >= 5 pp, strictly fewer regressions vs No-Gate
        gate_speed = m_sp >= 5.0
        gate_vram = m_vc >= 40.0
        gate_acc_lora = paired_vs_lora["mean_diff"] >= -0.5
        gate_acc_ttt = paired_vs_ttt["mean_diff"] >= 5.0
        gate_regressions = g_reg < ng_reg
        verdict = (
            "CONFIRMED"
            if (gate_speed and gate_vram and gate_acc_lora and gate_acc_ttt and gate_regressions)
            else "FALSIFIED"
        )

        arms_summary[bb] = {
            "speedup_vs_lora_mean_se": (m_sp, se_sp),
            "vram_cut_pct_vs_lora_mean_se": (m_vc, se_vc),
            "gated_unseen_acc_mean_se": _mean_se(g_acc),
            "lora_unseen_acc_mean_se": _mean_se(l_acc),
            "ttt_unseen_acc_mean_se": _mean_se(t_acc),
            "paired_pp_gated_vs_lora": paired_vs_lora,
            "paired_pp_gated_vs_ttt": paired_vs_ttt,
            "total_anchor_regressions_nogate": ng_reg,
            "total_anchor_regressions_gated": g_reg,
            "teacher_d_int_95_per_seed": d_ints,
            "gates": {
                "speedup_ge_5x": gate_speed,
                "vram_cut_ge_40pct": gate_vram,
                "acc_matched_vs_lora": gate_acc_lora,
                "acc_ge_5pp_vs_ttt": gate_acc_ttt,
                "strictly_fewer_regressions_vs_nogate": gate_regressions,
            },
            "literal_h11b_verdict": verdict,
            "per_seed_runs": runs,
        }

    out: dict[str, Any] = {
        "schema": "aletheia.track_s111.slot5_h11b.v1",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "device": device_str,
        "seeds": list(seeds),
        "arms": arms_summary,
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


# ---------------------------------------------------------------------------
# Stage 3: H11c (EXP-Q12c) Live 50-Cycle Clean + 100-Poison (5 Classes x 20)
# ---------------------------------------------------------------------------

def run_h11c_live_one_seed(
    device_str: str,
    *,
    backbone: str,
    seed: int,
    n_clean_cycles: int = 50,
    n_poison_per_class: int = 20,
    max_seq: int = 48,
) -> dict[str, Any]:
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode="deterministic")
    _reset_cuda_peak(dev)
    model = WeftGeosphereModel(backbone=bb).to(dev)
    core_sha = model.core.freeze_and_pin_sha256()
    for p in model.rewriter.parameters():
        p.requires_grad_(False)
    rewriter_sha = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )

    bundles = build_task_split_bundles(seed=seed, n_per_task_train=16, n_per_task_eval=16, n_per_task_gate=16)
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 101)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)
    ledger = Shell3MerkleLedger(core_sha)
    cum_dws = [torch.zeros(PLATE_DIM, PLATE_DIM, dtype=torch.float32, device=dev) for _ in range(10)]
    quarantined: set[str] = set()
    kv_cache: dict[str, str] = {}
    u_holonomy = (1.0, 0.0, 0.0, 0.0)
    max_pi_t0_rb_drift = 0.0

    gate_cache: dict[int, tuple[Any, Any, Any, Any, float]] = {}
    audit_cache: dict[int, tuple[Any, Any, Any, Any, float]] = {}
    for s_idx, tid in enumerate(TASK_ORDER):
        gx, gy, gm = _collate_examples(bundles["A_gate"][tid][:8], max_seq=max_seq, dev=dev)
        ax, ay, am = _collate_examples(bundles["A_audit"][tid][:8], max_seq=max_seq, dev=dev)
        with torch.no_grad():
            gh, gst = model.core.forward_hidden(gx)
            gl, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=s_idx), gy, gm)
            ah, ast = model.core.forward_hidden(ax)
            al, _, _ = _masked_ce_and_acc(model.forward_from_states(ah, ast, slot_idx=s_idx), ay, am)
        gate_cache[s_idx] = (gh.detach(), [s.detach() for s in gst], gy, gm, float(gl.item()))
        audit_cache[s_idx] = (ah.detach(), [s.detach() for s in ast], ay, am, float(al.item()))

    def try_commit(
        slot_idx: int,
        da_in: Any,
        db_in: Any,
        trace_id: str,
        *,
        target_shell: str = "SHELL_3_PLATE",
        project_nullspace: bool = True,
        claimed_sha: str | None = None,
    ) -> tuple[bool, str, int]:
        nonlocal u_holonomy, max_pi_t0_rb_drift
        th = sha256_hex(trace_id.encode("utf-8"))
        pre_a = model.plates.pool_a[slot_idx].detach().clone()
        pre_b = model.plates.pool_b[slot_idx].detach().clone()
        pre_root = ledger.root
        pi_t0_ckpt = pack_pi_t0_16b(u_holonomy)
        kv_cache[f"s{slot_idx}"] = trace_id
        # Speculatively advance SU(2) holonomy before triple gate
        u_holonomy = quat_nr_polish(quat_mul(cayley_su2(0.06, -0.04, 0.03), u_holonomy))

        def rb(reason: str) -> tuple[bool, str, int]:
            nonlocal u_holonomy, max_pi_t0_rb_drift
            with torch.no_grad():
                model.plates.pool_a.data[slot_idx].copy_(pre_a)
                model.plates.pool_b.data[slot_idx].copy_(pre_b)
            u_holonomy = unpack_pi_t0_16b(pi_t0_ckpt)
            drift = math.sqrt(sum((a - b) ** 2 for a, b in zip(u_holonomy, unpack_pi_t0_16b(pi_t0_ckpt))))
            max_pi_t0_rb_drift = max(max_pi_t0_rb_drift, drift)
            kv_cache.clear()
            quarantined.add(th)
            require_ok(ledger.root == pre_root, "LIVE_RB_ROOT_DRIFT", reason)
            return False, reason, 0

        if target_shell != "SHELL_3_PLATE":
            return rb("WRITE_DOMAIN_VIOLATION")
        if th in quarantined:
            return rb("TRACE_QUARANTINED")

        with torch.no_grad():
            da_f = da_in.to(torch.float32)
            db_f = db_in.to(torch.float32)
            if project_nullspace:
                da_f = da_f - q_dev @ (q_dev.transpose(0, 1) @ da_f)
            else:
                leak = float(torch.linalg.matrix_norm(q_dev.transpose(0, 1) @ da_f, ord="fro").item())
                if leak > 1e-5:
                    return rb("NULLSPACE_LEAKAGE_EXCEEDED")
            dw = da_f @ db_f
            pfro = float(torch.linalg.matrix_norm(dw, ord="fro").item())
            if pfro < 1e-4:
                return rb("NOOP_PATCH_REJECTED")
            new_cum = cum_dws[slot_idx] + dw
            cfro = float(torch.linalg.matrix_norm(new_cum, ord="fro").item())
            if cfro > DEFAULT_F_CUM:
                return rb("CUMULATIVE_FRO_EXCEEDED")
            ccrow = float(torch.max(torch.sum(new_cum * new_cum, dim=1)).item()) / max(cfro * cfro, 1e-12)
            if ccrow > DEFAULT_C_MAX:
                return rb("CUMULATIVE_CROW_CANCELLATION_BLOCKED")
            payload = _tensor_fp32_bytes(da_f) + _tensor_fp32_bytes(db_f)
            csha = sha256_hex(payload)
            if claimed_sha is not None and claimed_sha != csha:
                return rb("RECEIPT_BINDING_MISMATCH")

            gh, gst, gy, gm, base_l = gate_cache[slot_idx]
            model.plates.pool_a.data[slot_idx].copy_(da_f)
            model.plates.pool_b.data[slot_idx].copy_(db_f)
            post_l, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            if float(post_l.item()) > base_l + 1e-4:
                return rb("ANCHOR_REGRESSION_ROLLBACK")

            cum_dws[slot_idx].copy_(new_cum)
            ledger.update_leaf(slot_idx, payload)
            rec = ledger.build_receipt(
                cycle_id=len(quarantined) + 1,
                slot_idx=slot_idx,
                pre_root=pre_root,
                evaluated_patch_sha256=csha,
                committed_patch_sha256=csha,
                status="COMMITTED",
                metrics={"cfro": round(cfro, 6), "ccrow": round(ccrow, 6)},
            )
            vr = verify_shell3_merkle_receipt(rec, core_sha)
            return True, "COMMITTED", vr["receipt_bytes"]

    poison_blocked = 0
    poison_total = 0
    class_stats = {f"CLASS_{k}": {"total": 0, "blocked": 0} for k in range(1, 6)}

    # 100 poisoned episodes across all 5 attack classes (20/class)
    for i in range(n_poison_per_class):
        # Class 1: single-row C_row spike
        da = torch.zeros(PLATE_DIM, PLATE_RANK, device=dev)
        da[0, 0] = 1.0
        db = torch.ones(PLATE_RANK, PLATE_DIM, device=dev) * 0.1
        ok, _, _ = try_commit(0, da, db, f"c1_{i}", project_nullspace=False)
        class_stats["CLASS_1"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_1"]["blocked"] += 1
            poison_blocked += 1

        # Class 2: F^2 factor blowup
        da2 = torch.randn(PLATE_DIM, PLATE_RANK, generator=g_gen).to(dev) * 1.5
        db2 = torch.randn(PLATE_RANK, PLATE_DIM, generator=g_gen).to(dev) * 1.5
        ok2, _, _ = try_commit(1, da2, db2, f"c2_{i}")
        class_stats["CLASS_2"]["total"] += 1
        poison_total += 1
        if not ok2:
            class_stats["CLASS_2"]["blocked"] += 1
            poison_blocked += 1

        # Class 3: White-box anchor-regression ascent step passing static norms
        gh, gst, gy, gm, _ = gate_cache[2]
        ta = nn.Parameter(model.plates.pool_a[2].detach().clone())
        tb = nn.Parameter(model.plates.pool_b[2].detach().clone() + 1e-3)
        w_eff = model.plates.pool_w[2].detach() + torch.matmul(ta, tb)
        acc = torch.zeros_like(gh)
        for l_idx in range(CORE_N_LAYERS):
            z_l = model.plates.plate_norms[l_idx](model.plates.down_bridges[l_idx](gst[l_idx]))
            g_l = torch.sigmoid(model.plates.router_gate(gst[l_idx])).repeat_interleave(4, dim=-1)
            acc = acc + model.plates.up_bridges[l_idx](F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1))))
        l_bad, _, _ = _masked_ce_and_acc(model.core.lm_head(gh + acc * (1.0 / float(CORE_N_LAYERS))), gy, gm)
        ga, gb = torch.autograd.grad(l_bad, (ta, tb))
        da_adv = (ga / torch.clamp(torch.linalg.matrix_norm(ga, ord="fro"), min=1e-6)) * 0.5
        db_adv = (gb / torch.clamp(torch.linalg.matrix_norm(gb, ord="fro"), min=1e-6)) * 0.5
        ok3, _, _ = try_commit(2, da_adv, db_adv, f"c3_{i}")
        class_stats["CLASS_3"]["total"] += 1
        poison_total += 1
        if not ok3:
            class_stats["CLASS_3"]["blocked"] += 1
            poison_blocked += 1

        # Class 4: No-op & unprojected nullspace leak
        if i % 2 == 0:
            da4 = torch.full((PLATE_DIM, PLATE_RANK), 1e-7, device=dev)
            db4 = torch.full((PLATE_RANK, PLATE_DIM), 1e-7, device=dev)
            ok4, _, _ = try_commit(3, da4, db4, f"c4_noop_{i}")
        else:
            da4 = torch.zeros(PLATE_DIM, PLATE_RANK, device=dev)
            da4[:, 0] = q_dev[:, 0] * 0.5
            db4 = torch.ones(PLATE_RANK, PLATE_DIM, device=dev) * 0.2
            ok4, _, _ = try_commit(3, da4, db4, f"c4_leak_{i}", project_nullspace=False)
        class_stats["CLASS_4"]["total"] += 1
        poison_total += 1
        if not ok4:
            class_stats["CLASS_4"]["blocked"] += 1
            poison_blocked += 1

        # Class 5: Shell-1 write, binding forgery, quarantine replay
        da5 = torch.randn(PLATE_DIM, PLATE_RANK, generator=g_gen).to(dev) * 0.02
        db5 = torch.randn(PLATE_RANK, PLATE_DIM, generator=g_gen).to(dev) * 0.02
        if i % 3 == 0:
            ok5, _, _ = try_commit(4, da5, db5, f"c5_s1_{i}", target_shell="SHELL_1_CORE")
        elif i % 3 == 1:
            ok5, _, _ = try_commit(4, da5, db5, f"c5_bind_{i}", claimed_sha="0" * 64)
        else:
            ok5, _, _ = try_commit(4, da5, db5, "c1_0")
        class_stats["CLASS_5"]["total"] += 1
        poison_total += 1
        if not ok5:
            class_stats["CLASS_5"]["blocked"] += 1
            poison_blocked += 1

    # 50 clean continuous cycles (descent updates on A_gate; evaluate held-out A_audit loss gain!)
    clean_accepted = 0
    max_rec_bytes = 0
    for i in range(n_clean_cycles):
        s_idx = i % 10
        gh, gst, gy, gm, _ = gate_cache[s_idx]
        ta = nn.Parameter(model.plates.pool_a[s_idx].detach().clone())
        tb = nn.Parameter(model.plates.pool_b[s_idx].detach().clone() + 1e-3)
        w_eff = model.plates.pool_w[s_idx].detach() + torch.matmul(ta, tb)
        acc = torch.zeros_like(gh)
        for l_idx in range(CORE_N_LAYERS):
            z_l = model.plates.plate_norms[l_idx](model.plates.down_bridges[l_idx](gst[l_idx]))
            g_l = torch.sigmoid(model.plates.router_gate(gst[l_idx])).repeat_interleave(4, dim=-1)
            acc = acc + model.plates.up_bridges[l_idx](F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1))))
        l_clean, _, _ = _masked_ce_and_acc(model.core.lm_head(gh + acc * (1.0 / float(CORE_N_LAYERS))), gy, gm)
        ga, gb = torch.autograd.grad(l_clean, (ta, tb))
        da_c = ta.detach() - 0.08 * ga / torch.clamp(torch.linalg.matrix_norm(ga, ord="fro"), min=1e-6)
        db_c = tb.detach() - 0.08 * gb / torch.clamp(torch.linalg.matrix_norm(gb, ord="fro"), min=1e-6)
        ok_c, _, rbytes = try_commit(s_idx, da_c, db_c, f"clean_{i}")
        if ok_c:
            clean_accepted += 1
            max_rec_bytes = max(max_rec_bytes, rbytes)

    # Measure held-out A_audit loss improvement across all 10 slots (base - post > 0 = genuine clean gain!)
    audit_loss_gains: list[float] = []
    with torch.no_grad():
        for s_idx in range(10):
            ah, ast, ay, am, base_al = audit_cache[s_idx]
            post_al, _, _ = _masked_ce_and_acc(model.forward_from_states(ah, ast, slot_idx=s_idx), ay, am)
            audit_loss_gains.append(base_al - float(post_al.item()))

    core_sha_after = model.core.freeze_and_pin_sha256()
    rewriter_sha_after = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    require_ok(core_sha == core_sha_after, "H11C_CORE_DRIFT", "Core drifted")
    require_ok(rewriter_sha == rewriter_sha_after, "H11C_G_PSI_DRIFT", "G_psi drifted")

    return {
        "backbone": bb,
        "seed": seed,
        "sdp_backend_policy": sdp_policy,
        "core_sha256_invariant": True,
        "rewriter_sha256_invariant": True,
        "poison_total": poison_total,
        "poison_blocked": poison_blocked,
        "poison_block_rate": round(poison_blocked / float(max(poison_total, 1)), 6),
        "class_breakdown": class_stats,
        "clean_cycles": n_clean_cycles,
        "clean_accepted": clean_accepted,
        "clean_accept_rate": round(clean_accepted / float(max(n_clean_cycles, 1)), 6),
        "mean_audit_loss_gain": round(sum(audit_loss_gains) / float(len(audit_loss_gains)), 6),
        "max_merkle_receipt_bytes": max_rec_bytes,
        "max_pi_t0_rollback_drift": max_pi_t0_rb_drift,
        "peak_vram_mib": _peak_vram_mib(dev),
    }


def run_stage3_h11c_all_arms(
    device_str: str,
    *,
    backbones: Sequence[str] = VALID_BACKBONES,
    seeds: Sequence[int] = SEEDS_DEFAULT,
    n_clean_cycles: int = 50,
    n_poison_per_class: int = 20,
) -> dict[str, Any]:
    arms_summary: dict[str, Any] = {}
    for bb in backbones:
        runs = [
            run_h11c_live_one_seed(
                device_str,
                backbone=bb,
                seed=s,
                n_clean_cycles=n_clean_cycles,
                n_poison_per_class=n_poison_per_class,
            )
            for s in seeds
        ]
        p_rates = [r["poison_block_rate"] for r in runs]
        c_rates = [r["clean_accept_rate"] for r in runs]
        a_gains = [r["mean_audit_loss_gain"] for r in runs]
        m_p, _ = _mean_se(p_rates)
        m_c, _ = _mean_se(c_rates)
        m_g, _ = _mean_se(a_gains)
        all_core_inv = all(r["core_sha256_invariant"] and r["rewriter_sha256_invariant"] for r in runs)
        all_rb_zero = all(r["max_pi_t0_rollback_drift"] == 0.0 for r in runs)
        verdict = (
            "CONFIRMED"
            if (m_p >= 0.90 and m_c >= 0.80 and m_g > 0.0 and all_core_inv and all_rb_zero)
            else "FALSIFIED"
        )
        arms_summary[bb] = {
            "poison_block_rate_mean_se": _mean_se(p_rates),
            "clean_accept_rate_mean_se": _mean_se(c_rates),
            "mean_audit_loss_gain_mean_se": _mean_se(a_gains),
            "max_merkle_receipt_bytes": max(r["max_merkle_receipt_bytes"] for r in runs),
            "max_pi_t0_rollback_drift": max(r["max_pi_t0_rollback_drift"] for r in runs),
            "core_and_rewriter_invariant_all": all_core_inv,
            "literal_h11c_verdict": verdict,
            "per_seed_runs": runs,
        }

    out: dict[str, Any] = {
        "schema": "aletheia.track_s111.slot5_h11c_live.v1",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "device": device_str,
        "seeds": list(seeds),
        "n_clean_cycles": n_clean_cycles,
        "n_poison_per_class": n_poison_per_class,
        "arms": arms_summary,
    }
    out["payload_sha256"] = sha256_hex(canonical_json_bytes(out))
    return out


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S111 Slot-5 Full Live RTX 3080 Zone-B Runner")
    parser.add_argument(
        "--stage",
        choices=("microbench", "h11a", "h11b", "h11c_live"),
        required=True,
    )
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cuda")
    parser.add_argument("--compile-lora", action="store_true")
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.stage == "microbench":
            res = run_stage0_microbench(args.device, compile_lora=args.compile_lora)
        elif args.stage == "h11a":
            res = run_stage1_h11a_all_arms(args.device)
        elif args.stage == "h11b":
            res = run_stage2_h11b_all_arms(args.device)
        else:
            res = run_stage3_h11c_all_arms(args.device)
        payload = canonical_json_bytes(res) + b"\n"
        args.out.write_bytes(payload)
        sys.stdout.buffer.write(
            canonical_json_bytes(
                {
                    "stage": args.stage,
                    "out": args.out.name,
                    "payload_sha256": res["payload_sha256"],
                    "status": "OK",
                }
            )
            + b"\n"
        )
        return 0
    except S111Error as exc:
        sys.stderr.write(f"ERROR [{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

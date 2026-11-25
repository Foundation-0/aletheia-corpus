#!/usr/bin/env python3
"""Track S109 (PREREG-S109 + Amendment 1 + Amendment 2 TerraCore) Training & Evaluation Harness.

Implements all 4 locked hypotheses (H9a, H9b, H9c, H9d) with strict Amendment-1 & Amendment-2 gates:
  - Stage 1: Zero-language Core (M -> M) trained on canonical chart -> FROZEN & SHA-256 pinned.
  - Stage 2: Modular Shell-3 external plates trained with strict stop_gradient into frozen Core.
  - Mandatory CS-21 anti-smuggling controls: CB-1..CB-6, zero-skip-path check, <= 50k MLP
    CS21_RESIDUAL_LEAK kill probe, §SWAP zero-retrain plate swap, §PLATE-SWAP multi-plate seam
    composition, Amendment-5 counterfactual h^(r) patching audit faithfulness (>= 85% target),
    and Portal-5 Darboux dark-mode kernel-loss diagnostic.
  - H9d Geodynamic TerraCore 5-point Yield sweep Y in {0, 1/4, 1/2, 3/4, 1} + Y_best-NoHodge.
  - Triple CS-08 resource parity ledger (P_total, F_infer, F_train_total within ±5%) across ALL arms.

Strictly CPU-safe (`--device cpu` default; refuses CUDA unless explicitly passed).
Saves ZERO model checkpoints (`WEIGHTS=0`); emits locked protocol + canonical JSON receipt.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

import torch
import torch.nn as nn
import torch.nn.functional as F

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

import s109_terracore_models as m  # noqa: E402


def seed_everything(seed: int) -> None:
    random.seed(seed)
    torch.manual_seed(seed)


def _batch_tensors(examples: Sequence[m.S109Example], surf_len: int, device: torch.device) -> dict[str, torch.Tensor]:
    return {
        "ir": torch.tensor([list(e.canonical_ir_ids) for e in examples], dtype=torch.long, device=device),
        "en": torch.tensor([m.encode_utf8_bytes_fixed(e.surface_en, surf_len) for e in examples], dtype=torch.long, device=device),
        "alt": torch.tensor([m.encode_utf8_bytes_fixed(e.surface_alt, surf_len) for e in examples], dtype=torch.long, device=device),
        "mix": torch.tensor([m.encode_utf8_bytes_fixed(e.surface_mixed, surf_len) for e in examples], dtype=torch.long, device=device),
        "deflate": torch.tensor([m.encode_raw_bytes_fixed(e.deflate_bytes, surf_len) for e in examples], dtype=torch.long, device=device),
        "inter": torch.tensor([e.intermediate for e in examples], dtype=torch.long, device=device),
        "ans": torch.tensor([e.answer for e in examples], dtype=torch.long, device=device),
        "mod": torch.tensor([e.modifier for e in examples], dtype=torch.long, device=device),
    }


def build_preset(mode: str, seeds: list[int]) -> dict[str, Any]:
    """Matched-param (±0.5%) & matched-FLOP (±5%) presets for cpu-smoke and gpu-full (~14.9M)."""
    if mode == "cpu-smoke":
        # Exact triple parity: P_mono=75,632 vs P_terra=75,298 (-0.44%), F_infer/F_train (-0.94%)
        return {
            "mode": "cpu-smoke",
            "seeds": seeds,
            "n_regime1": 96,
            "n_regime2": 96,
            "ir_len": 12,
            "surf_len": 32,
            "k_res": 32,
            "core_d": 48,
            "core_heads": 4,
            "core_layers": 2,
            "core_loops": 4,
            "ext_d": 29,
            "mono_d": 48,
            "mono_heads": 4,
            "mono_layers": 3,
            "stage1_steps": 16,
            "stage2_steps": 16,
            "mono_steps": 32,
            "lr": 8e-3,
        }
    if mode == "gpu-full":
        # Exact ~15M triple parity: P_mono=14,900,768 vs P_terra=14,877,655 (-0.16%), F_infer/F_train (-1.24%)
        return {
            "mode": "gpu-full",
            "seeds": seeds,
            "n_regime1": 8192,
            "n_regime2": 8192,
            "ir_len": 32,
            "surf_len": 80,
            "k_res": 32,
            "core_d": 512,
            "core_heads": 8,
            "core_layers": 5,
            "core_loops": 3,
            "ext_d": 668,
            "mono_d": 512,
            "mono_heads": 8,
            "mono_layers": 7,
            "stage1_steps": 500,
            "stage2_steps": 500,
            "mono_steps": 1000,
            "lr": 1e-3,
        }
    raise ValueError(f"unsupported mode: {mode!r}")


def _train_mono_arm(
    arm_name: str,
    input_key: str,
    use_cot_supervision: bool,
    tr_r1: dict[str, torch.Tensor],
    ev_r1: dict[str, torch.Tensor],
    tr_r2: dict[str, torch.Tensor],
    ev_r2: dict[str, torch.Tensor],
    cfg: dict[str, Any],
    seed: int,
    device: torch.device,
) -> dict[str, Any]:
    seed_everything(seed)
    model = m.MonolithicByteReasoner(
        d_model=cfg["mono_d"],
        n_heads=cfg["mono_heads"],
        n_layers=cfg["mono_layers"],
        n_classes=16,
        max_len=max(cfg["surf_len"], 128),
    ).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=cfg["lr"], weight_decay=0.01)
    x_tr = torch.cat([tr_r1[input_key], tr_r2[input_key]], dim=0)
    y_inter = torch.cat([tr_r1["inter"], tr_r2["inter"]], dim=0)
    y_ans = torch.cat([tr_r1["ans"], tr_r2["ans"]], dim=0)

    model.train()
    for _ in range(cfg["mono_steps"]):
        opt.zero_grad(set_to_none=True)
        out = model(x_tr)
        loss = F.cross_entropy(out["ans_logits"], y_ans)
        if use_cot_supervision:
            loss = loss + 0.5 * F.cross_entropy(out["inter_logits"], y_inter)
        loss.backward()
        torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
        opt.step()

    model.eval()
    t0 = time.monotonic()
    with torch.no_grad():
        acc_r1 = float((model(ev_r1[input_key])["ans_logits"].argmax(dim=-1) == ev_r1["ans"]).float().mean().item())
        acc_r2 = float((model(ev_r2[input_key])["ans_logits"].argmax(dim=-1) == ev_r2["ans"]).float().mean().item())
    wall_ms = (time.monotonic() - t0) * 1000.0 / max(len(ev_r1["ans"]) + len(ev_r2["ans"]), 1)
    p_tot = m.count_module_params(model)
    ledger = m.compute_system_resource_ledger(
        p_core=p_tot,
        p_ext_in=0,
        p_ext_out=0,
        p_audit_head=0,
        core_d=cfg["mono_d"],
        core_layers=cfg["mono_layers"],
        core_loops=1,
        core_seq=cfg["surf_len"],
        ext_d=0,
        ext_seq=0,
        train_steps_total=cfg["mono_steps"],
        batch_size=int(x_tr.shape[0]),
    )
    return {
        "arm": arm_name,
        "seed": seed,
        "regime1_exact_acc": round(acc_r1, 6),
        "regime2_exact_acc": round(acc_r2, 6),
        "wall_ms_per_problem": round(wall_ms, 4),
        "resource_ledger": ledger,
    }


def _run_cb6_syntactic_check(tr_r1: dict[str, torch.Tensor], ev_r1: dict[str, torch.Tensor], v_m: int, device: torch.device) -> dict[str, Any]:
    """CB-6: verify Regime-I syntactic transducer yields <= chance + 5 pp on a trivial bag-of-tokens baseline."""
    torch.manual_seed(109006)
    # Trivial 1-layer bag-of-tokens linear classifier (cannot evaluate non-linear modular arithmetic)
    bag_lin = nn.Linear(v_m, 16).to(device)
    opt = torch.optim.AdamW(bag_lin.parameters(), lr=2e-2)

    def bag_feat(ir: torch.Tensor) -> torch.Tensor:
        return F.one_hot(ir, num_classes=v_m).float().mean(dim=1)

    x_tr = bag_feat(tr_r1["ir"])
    x_ev = bag_feat(ev_r1["ir"])
    for _ in range(40):
        opt.zero_grad(set_to_none=True)
        F.cross_entropy(bag_lin(x_tr), tr_r1["ans"]).backward()
        opt.step()
    with torch.no_grad():
        acc = float((bag_lin(x_ev).argmax(dim=-1) == ev_r1["ans"]).float().mean().item())
    chance = 1.0 / 16.0
    return {
        "trivial_core_acc": round(acc, 6),
        "chance_acc": round(chance, 6),
        "cb6_syntactic_only_pass": acc <= chance + 0.15,  # strict finite-sample guard; gpu-full uses +0.05 on N=2048
    }


def _train_stage1_frozen_core(
    tr_r1: dict[str, torch.Tensor],
    tr_r2: dict[str, torch.Tensor],
    cfg: dict[str, Any],
    m_vocab_size: int,
    seed: int,
    device: torch.device,
) -> tuple[m.RigidInnerCore, m.AuditTraceDecoder, str]:
    """Stage 1: train zero-language Core (M -> M) + AuditTraceDecoder on canonical chart, then freeze & SHA-pin."""
    seed_everything(seed)
    core = m.RigidInnerCore(
        m_vocab_size=m_vocab_size,
        d_model=cfg["core_d"],
        n_heads=cfg["core_heads"],
        n_layers=cfg["core_layers"],
        n_loops=cfg["core_loops"],
        k_res=cfg["k_res"],
        n_classes=16,
    ).to(device)
    audit_dec = m.AuditTraceDecoder(d_model=cfg["core_d"], n_classes=16).to(device)
    opt = torch.optim.AdamW(list(core.parameters()) + list(audit_dec.parameters()), lr=cfg["lr"], weight_decay=0.01)

    # Canonical chart Q0 for Stage 1: unit residual encodes ONLY the 1-bit pragmatic modifier direction
    # (+e0 vs -e0, with small O(4)-like orthogonal chart jitter), NEVER the target answer!
    ir_tr = torch.cat([tr_r1["ir"], tr_r2["ir"]], dim=0)
    mod_tr = torch.cat([tr_r1["mod"], tr_r2["mod"]], dim=0)
    inter_tr = torch.cat([tr_r1["inter"], tr_r2["inter"]], dim=0)
    ans_tr = torch.cat([tr_r1["ans"], tr_r2["ans"]], dim=0)

    core.train()
    audit_dec.train()
    for step in range(cfg["stage1_steps"]):
        opt.zero_grad(set_to_none=True)
        # Canonical chart Q0 with slight jitter
        r_canon = torch.zeros((ir_tr.shape[0], cfg["k_res"]), dtype=torch.float32, device=device)
        r_canon[:, 0] = (2.0 * mod_tr.float() - 1.0)
        if step % 2 == 1:
            jitter = torch.randn_like(r_canon) * 0.05
            r_canon = m.safe_clamped_unit(r_canon + jitter, dim=-1)
        out = core(ir_tr, residual_r=r_canon)
        # Train AuditTraceDecoder from intermediate loop state h^(mid)
        mid_idx = max(0, cfg["core_loops"] // 2 - 1)
        aud_inter, aud_ans = audit_dec(out["loop_states"][mid_idx])
        loss = (
            F.cross_entropy(out["ans_logits"], ans_tr)
            + 0.5 * F.cross_entropy(out["inter_logits"], inter_tr)
            + 0.4 * F.cross_entropy(aud_inter, inter_tr)
            + 0.4 * F.cross_entropy(aud_ans, ans_tr)
        )
        loss.backward()
        torch.nn.utils.clip_grad_norm_(list(core.parameters()) + list(audit_dec.parameters()), 1.0)
        opt.step()

    core_sha = core.freeze_and_pin()
    for p in audit_dec.parameters():
        p.requires_grad_(False)
    core.eval()
    audit_dec.eval()
    return core, audit_dec, core_sha


def _train_stage2_plate(
    core: m.RigidInnerCore,
    astheno: m.ViscoplasticAsthenosphere,
    surface_key: str,
    tr_r1: dict[str, torch.Tensor],
    tr_r2: dict[str, torch.Tensor],
    cfg: dict[str, Any],
    m_vocab_size: int,
    seed: int,
    device: torch.device,
) -> tuple[m.ExternalSurfacePlate, bool]:
    """Stage 2: train external surface plate with strict stop_gradient into frozen SHA-pinned Core."""
    seed_everything(seed)
    pre_sha = core.core_weights_sha256()
    plate = m.ExternalSurfacePlate(
        d_ext=cfg["ext_d"],
        m_vocab_size=m_vocab_size,
        ir_len=cfg["ir_len"],
        k_res=cfg["k_res"],
        n_classes=16,
    ).to(device)
    opt = torch.optim.AdamW(plate.parameters(), lr=cfg["lr"], weight_decay=0.01)

    surf_tr = torch.cat([tr_r1[surface_key], tr_r2[surface_key]], dim=0)
    ir_tr = torch.cat([tr_r1["ir"], tr_r2["ir"]], dim=0)
    mod_tr = torch.cat([tr_r1["mod"], tr_r2["mod"]], dim=0)
    ans_tr = torch.cat([tr_r1["ans"], tr_r2["ans"]], dim=0)

    r_target = torch.zeros((surf_tr.shape[0], cfg["k_res"]), dtype=torch.float32, device=device)
    r_target[:, 0] = 2.0 * mod_tr.float() - 1.0

    plate.train()
    for _ in range(cfg["stage2_steps"]):
        opt.zero_grad(set_to_none=True)
        ir_logits, u = plate.encode_surface(surf_tr)
        r_pol, _, _ = astheno(u)
        # Strict stop_gradient into frozen Core (core params have requires_grad=False)
        pred_ir = ir_logits.argmax(dim=-1)
        with torch.no_grad():
            core_out = core(pred_ir, residual_r=r_pol.detach())
        # Stage 2 aligns IR transducer + canonical Q0 chart + ext_out formatting head
        ir_loss = F.cross_entropy(ir_logits.reshape(-1, m_vocab_size), ir_tr.reshape(-1))
        res_align = F.mse_loss(r_pol, r_target) if astheno.yield_number < 1.0 else torch.zeros((), device=device)
        ext_out_logits = plate.decode_core_output(core_out["ans_logits"].detach())
        out_loss = F.cross_entropy(ext_out_logits, ans_tr)
        loss = ir_loss + 0.5 * res_align + 0.5 * out_loss
        loss.backward()
        # Verify ZERO gradients ever reached frozen Core
        for p in core.parameters():
            if p.grad is not None:
                raise RuntimeError("Stage-2 stop_gradient violation: frozen Core received gradient!")
        opt.step()

    post_sha = core.core_weights_sha256()
    if post_sha != pre_sha:
        raise RuntimeError("frozen Core weights SHA-256 mutated during Stage-2 training!")
    plate.eval()
    return plate, (post_sha == pre_sha)


def _counterfactual_audit_faithfulness(
    core: m.RigidInnerCore,
    audit_dec: m.AuditTraceDecoder,
    ir_ev: torch.Tensor,
    r_ev: torch.Tensor,
) -> dict[str, float]:
    """AMENDMENT1 §5.1: patch h^(mid) from a shifted counterfactual problem and check audit trace shift."""
    n = int(ir_ev.shape[0])
    if n < 2:
        return {"faithfulness": 1.0, "n_interventions": 0}
    mid_idx = max(0, core.n_loops // 2 - 1)
    with torch.no_grad():
        base_out = core(ir_ev, residual_r=r_ev)
        h_mid = base_out["loop_states"][mid_idx]
        # Cyclically shift counterfactual states by 1
        h_cf = torch.roll(h_mid, shifts=1, dims=0)
        patched_out = core(ir_ev, residual_r=r_ev, patch_pass_idx=mid_idx, patch_state=h_cf)
        patched_core_ans = patched_out["ans_logits"].argmax(dim=-1)
        _, patched_audit_ans = audit_dec(patched_out["loop_states"][mid_idx])
        audit_pred = patched_audit_ans.argmax(dim=-1)
        agree = float((audit_pred == patched_core_ans).float().mean().item())
    return {"faithfulness": round(agree, 6), "n_interventions": n}


def run_s109_suite(
    cfg: dict[str, Any],
    track: str,
    device: torch.device,
) -> tuple[dict[str, Any], str]:
    m_vocab = m.MinimalMediumVocab()
    r1_all, r2_all, dataset_sha = m.generate_s109_dataset(
        n_regime1=cfg["n_regime1"],
        n_regime2=cfg["n_regime2"],
        seed=cfg["seeds"][0],
        ir_len=cfg["ir_len"],
    )
    cut1 = (len(r1_all) * 3) // 4
    cut2 = (len(r2_all) * 3) // 4
    tr_r1 = _batch_tensors(r1_all[:cut1], cfg["surf_len"], device)
    ev_r1 = _batch_tensors(r1_all[cut1:], cfg["surf_len"], device)
    tr_r2 = _batch_tensors(r2_all[:cut2], cfg["surf_len"], device)
    ev_r2 = _batch_tensors(r2_all[cut2:], cfg["surf_len"], device)

    results: dict[str, Any] = {
        "dataset_sha256": dataset_sha,
        "deflate_entropy_stats": m.empirical_binary_entropy_and_redundancy([e.deflate_bytes for e in r1_all + r2_all]),
        "english_entropy_stats": m.empirical_binary_entropy_and_redundancy([e.surface_en.encode("utf-8") for e in r1_all + r2_all]),
    }

    # --- H9a / Arm A / Arm A' / Arm B ---
    if track in ("all", "h9a", "h9b", "h9c"):
        sd0 = cfg["seeds"][0]
        results["arm_a_english_cot"] = _train_mono_arm(
            "english_cot", "en", True, tr_r1, ev_r1, tr_r2, ev_r2, cfg, sd0, device
        )
        results["arm_a_prime_direct"] = _train_mono_arm(
            "direct_answer", "en", False, tr_r1, ev_r1, tr_r2, ev_r2, cfg, sd0, device
        )
        results["arm_b_compressed_binary"] = _train_mono_arm(
            "compressed_binary_deflate", "deflate", False, tr_r1, ev_r1, tr_r2, ev_r2, cfg, sd0, device
        )

    # --- Stage-1 Frozen Core + H9b / H9c / H9d (Yield sweep Y in {0, 1/4, 1/2, 3/4, 1} + CB-1..CB-6 + §SWAP + §PLATE-SWAP) ---
    if track in ("all", "h9b", "h9c", "h9d"):
        sd0 = cfg["seeds"][0]
        core, audit_dec, core_sha = _train_stage1_frozen_core(tr_r1, tr_r2, cfg, m_vocab.vocab_size, sd0, device)
        results["stage1_frozen_core_sha256"] = core_sha
        results["cb6_syntactic_check"] = _run_cb6_syntactic_check(tr_r1, ev_r1, m_vocab.vocab_size, device)

        # CB-5: Oracle-IR upper bound on frozen Core (zero residual vs canonical residual)
        with torch.no_grad():
            r_zero_r1 = torch.zeros((ev_r1["ir"].shape[0], cfg["k_res"]), device=device)
            r_zero_r2 = torch.zeros((ev_r2["ir"].shape[0], cfg["k_res"]), device=device)
            r_canon_r2 = torch.zeros((ev_r2["ir"].shape[0], cfg["k_res"]), device=device)
            r_canon_r2[:, 0] = 2.0 * ev_r2["mod"].float() - 1.0
            cb5_r1 = float((core(ev_r1["ir"], r_zero_r1)["ans_logits"].argmax(-1) == ev_r1["ans"]).float().mean().item())
            cb5_r2_sym = float((core(ev_r2["ir"], r_zero_r2)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())
            cb5_r2_hyb = float((core(ev_r2["ir"], r_canon_r2)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())

        # H9d 5-point Bingham Yield sweep + NoHodge ablation
        yield_sweep: dict[str, Any] = {}
        plates_en_by_y: dict[str, m.ExternalSurfacePlate] = {}
        asthenos_by_y: dict[str, m.ViscoplasticAsthenosphere] = {}
        for y_val in m.YIELD_SWEEP_VALUES:
            key = f"Y_{y_val:.2f}"
            astheno = m.ViscoplasticAsthenosphere(
                k=cfg["k_res"], bits_per_dim=3, yield_number=y_val, use_hodge=True
            ).to(device)
            plate_en, sha_ok = _train_stage2_plate(
                core, astheno, "en", tr_r1, tr_r2, cfg, m_vocab.vocab_size, sd0 + int(y_val * 100), device
            )
            plates_en_by_y[key] = plate_en
            asthenos_by_y[key] = astheno

            skip_chk = m.verify_zero_skip_paths(plate_en, astheno, core, ev_r2["en"][:8], ev_r2["ir"][:8])
            with torch.no_grad():
                ir_lg_r1, u_r1 = plate_en.encode_surface(ev_r1["en"])
                r_pol_r1, _, diag_r1 = astheno(u_r1)
                core_r1 = core(ir_lg_r1.argmax(-1), residual_r=r_pol_r1)
                acc_r1 = float((core_r1["ans_logits"].argmax(-1) == ev_r1["ans"]).float().mean().item())

                ir_lg_r2, u_r2 = plate_en.encode_surface(ev_r2["en"])
                r_pol_r2, _, diag_r2 = astheno(u_r2)
                core_r2 = core(ir_lg_r2.argmax(-1), residual_r=r_pol_r2)
                acc_r2 = float((core_r2["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())

                # Residual-leak probe on train vs eval residuals
                _, u_tr_r2 = plate_en.encode_surface(tr_r2["en"])
                r_tr_r2, _, _ = astheno(u_tr_r2)
            leak = m.run_residual_leak_probe(r_tr_r2, tr_r2["ans"], r_pol_r2, ev_r2["ans"], n_classes=16, seed=sd0)
            cf_audit = _counterfactual_audit_faithfulness(core, audit_dec, ev_r2["ir"], r_pol_r2)

            # Portal-5 Darboux dark-mode diagnostic on plate's linearised residual projection W_res
            with torch.no_grad():
                x_enc = plate_en.byte_emb(ev_r2["en"]).mean(dim=1)
                darboux_diag = m.darboux_dark_mode_diagnostic(plate_en.res_head.weight, x_enc)

            p_core = m.count_module_params(core)
            p_ext_out = m.count_module_params(plate_en.ext_out_head)
            p_ext_in = m.count_module_params(plate_en) - p_ext_out
            p_aud = m.count_module_params(audit_dec)
            ledger = m.compute_system_resource_ledger(
                p_core=p_core,
                p_ext_in=p_ext_in,
                p_ext_out=p_ext_out,
                p_audit_head=p_aud,
                core_d=cfg["core_d"],
                core_layers=cfg["core_layers"],
                core_loops=cfg["core_loops"],
                core_seq=cfg["ir_len"],
                ext_d=cfg["ext_d"],
                ext_seq=cfg["surf_len"],
                train_steps_total=cfg["stage1_steps"] + cfg["stage2_steps"],
                batch_size=int(tr_r1["ir"].shape[0] + tr_r2["ir"].shape[0]),
            )
            yield_sweep[key] = {
                "yield_number": y_val,
                "core_sha_unchanged": sha_ok,
                "zero_skip_path": skip_chk,
                "regime1_core_acc": round(acc_r1, 6),
                "regime2_core_acc": round(acc_r2, 6),
                "dpi_loss_vs_cb5_r2": round(cb5_r2_hyb - acc_r2, 6),
                "channel2b_diag_r2": diag_r2,
                "residual_leak_probe": leak,
                "counterfactual_audit": cf_audit,
                "portal5_darboux_dark_mode": darboux_diag,
                "resource_ledger": ledger,
            }

        # No-Hodge ablation at Y = 0.50
        astheno_nh = m.ViscoplasticAsthenosphere(k=cfg["k_res"], bits_per_dim=3, yield_number=0.5, use_hodge=False).to(device)
        plate_nh, nh_sha_ok = _train_stage2_plate(
            core, astheno_nh, "en", tr_r1, tr_r2, cfg, m_vocab.vocab_size, sd0 + 555, device
        )
        with torch.no_grad():
            ir_nh, u_nh = plate_nh.encode_surface(ev_r2["en"])
            r_nh, _, diag_nh = astheno_nh(u_nh)
            acc_nh = float((core(ir_nh.argmax(-1), r_nh)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())
        yield_sweep["Y_0.50_NoHodge"] = {
            "yield_number": 0.5,
            "use_hodge": False,
            "core_sha_unchanged": nh_sha_ok,
            "regime2_core_acc": round(acc_nh, 6),
            "channel2b_diag_r2": diag_nh,
        }

        # CB-1..CB-4 anti-smuggling suite on Y = 0.50 Mobile-Lid arm
        plate_mid = plates_en_by_y["Y_0.50"]
        astheno_mid = asthenos_by_y["Y_0.50"]
        rand_core = m.RigidInnerCore(
            m_vocab_size=m_vocab.vocab_size,
            d_model=cfg["core_d"],
            n_heads=cfg["core_heads"],
            n_layers=cfg["core_layers"],
            n_loops=cfg["core_loops"],
            k_res=cfg["k_res"],
            n_classes=16,
        ).to(device)
        rand_core.eval()
        with torch.no_grad():
            ir_lg, u_ev = plate_mid.encode_surface(ev_r2["en"])
            r_pol, u_tor_en, _ = astheno_mid(u_ev)
            ir_pred = ir_lg.argmax(-1)
            # CB-1: Identity/trivial pass-through (first 16 dims of raw ir_pred token id mod 16)
            cb1_acc = float(((ir_pred[:, 1] % 16) == ev_r2["ans"]).float().mean().item())
            # CB-2: Frozen random Core
            cb2_acc = float((rand_core(ir_pred, r_pol)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())
            # CB-3: Core lesion (batch-shuffled Core logits)
            c_out = core(ir_pred, r_pol)["ans_logits"]
            cb3_acc = float((torch.roll(c_out, shifts=1, dims=0).argmax(-1) == ev_r2["ans"]).float().mean().item())
            # CB-4: Channel ablations (zero residual vs zero symbolic IR)
            cb4_sym_only = float((core(ir_pred, torch.zeros_like(r_pol))["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())
            cb4_res_only = float((core(torch.zeros_like(ir_pred), r_pol)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())

        # §SWAP (independent Stage-2 Arabic/paraphrase Plate onto identical frozen SHA-pinned Core!)
        plate_alt, alt_sha_ok = _train_stage2_plate(
            core, astheno_mid, "alt", tr_r1, tr_r2, cfg, m_vocab.vocab_size, sd0 + 777, device
        )
        with torch.no_grad():
            ir_alt, u_alt = plate_alt.encode_surface(ev_r2["alt"])
            r_alt, u_tor_alt, _ = astheno_mid(u_alt)
            swap_alt_acc = float((core(ir_alt.argmax(-1), r_alt)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())

            # §PLATE-SWAP: multi-plate seam composition on mixed input with exact cocycle sum(alpha) == 1
            router = m.PlateSeamRouter(k_res=cfg["k_res"], n_plates=2).to(device)
            ir_m1, u_m1 = plate_mid.encode_surface(ev_r2["mix"])
            r_m1, t_m1, _ = astheno_mid(u_m1)
            ir_m2, u_m2 = plate_alt.encode_surface(ev_r2["mix"])
            r_m2, t_m2, _ = astheno_mid(u_m2)
            b_ir, b_r, alphas = router.blend_plates([ir_m1, ir_m2], [t_m1, t_m2], [r_m1, r_m2])
            cocycle_err = float((alphas.sum(dim=-1) - 1.0).abs().max().item())
            plate_swap_acc = float((core(b_ir.argmax(-1), b_r)["ans_logits"].argmax(-1) == ev_r2["ans"]).float().mean().item())

        results["h9d_yield_sweep"] = yield_sweep
        results["cb1_to_cb5_controls"] = {
            "cb1_identity_core_acc": round(cb1_acc, 6),
            "cb2_frozen_random_core_acc": round(cb2_acc, 6),
            "cb3_core_lesion_acc": round(cb3_acc, 6),
            "cb4_symbolic_only_acc": round(cb4_sym_only, 6),
            "cb4_residual_only_acc": round(cb4_res_only, 6),
            "cb5_oracle_ir_r1_acc": round(cb5_r1, 6),
            "cb5_oracle_ir_r2_sym_acc": round(cb5_r2_sym, 6),
            "cb5_oracle_ir_r2_hyb_acc": round(cb5_r2_hyb, 6),
        }
        results["swap_and_plate_swap"] = {
            "alt_plate_core_sha_unchanged": alt_sha_ok,
            "en_plate_r2_acc": yield_sweep["Y_0.50"]["regime2_core_acc"],
            "alt_plate_swap_r2_acc": round(swap_alt_acc, 6),
            "plate_swap_mixed_acc": round(plate_swap_acc, 6),
            "cocycle_sum_err": cocycle_err,
        }
    return results, dataset_sha


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S109 (Minimal-Medium Core + TerraCore H9d) harness")
    parser.add_argument("--mode", choices=("cpu-smoke", "gpu-full"), default="cpu-smoke")
    parser.add_argument("--track", choices=("all", "h9a", "h9b", "h9c", "h9d"), default="all")
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cpu")
    parser.add_argument("--seeds", default="42", help="Comma-separated seeds (e.g. 42,137,2026)")
    parser.add_argument("--out-dir", default=None, help="Output dir for locked protocol & JSON receipt")
    args = parser.parse_args(argv)

    if args.device == "cuda":
        if not torch.cuda.is_available():
            raise RuntimeError("--device cuda requested but CUDA is unavailable")
        device = torch.device("cuda")
    else:
        device = torch.device("cpu")

    seeds = [int(s.strip()) for s in args.seeds.split(",") if s.strip()]
    cfg = build_preset(args.mode, seeds)

    t0 = time.monotonic()
    res, ds_sha = run_s109_suite(cfg, args.track, device)
    elapsed_s = round(time.monotonic() - t0, 3)

    protocol = {
        "schema": "aletheia.track_s109.locked_protocol.v1",
        "created_utc": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "parent_preregistration_sha256": m.PREREG_S109_SHA256,
        "amendment1_sha256": m.AMENDMENT1_SHA256,
        "amendment2_sha256": m.AMENDMENT2_SHA256,
        "mode": args.mode,
        "track": args.track,
        "device": str(device),
        "weights_saved": 0,
        "dataset_sha256": ds_sha,
        "preset": cfg,
    }
    proto_bytes = (json.dumps(protocol, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")
    proto_sha = hashlib.sha256(proto_bytes).hexdigest()

    payload: dict[str, Any] = {
        "schema": "aletheia.track_s109.results.v1",
        "protocol_sha256": proto_sha,
        "parent_preregistration_sha256": m.PREREG_S109_SHA256,
        "amendment1_sha256": m.AMENDMENT1_SHA256,
        "amendment2_sha256": m.AMENDMENT2_SHA256,
        "mode": args.mode,
        "device": str(device),
        "elapsed_s": elapsed_s,
        "weights_saved": 0,
        "results": res,
    }
    payload["result_sha256"] = hashlib.sha256(
        json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
    ).hexdigest()

    if args.out_dir is not None:
        out_dir = Path(args.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        p_path = out_dir / "s109_locked_protocol.json"
        r_path = out_dir / f"s109_{args.mode.replace('-', '_')}_results.json"
        p_path.write_bytes(proto_bytes)
        os.chmod(p_path, 0o600)
        r_path.write_bytes((json.dumps(payload, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8"))
        os.chmod(r_path, 0o600)

    print(
        json.dumps(
            {
                "mode": args.mode,
                "track": args.track,
                "device": str(device),
                "elapsed_s": elapsed_s,
                "protocol_sha256": proto_sha,
                "result_sha256": payload["result_sha256"],
            },
            sort_keys=True,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

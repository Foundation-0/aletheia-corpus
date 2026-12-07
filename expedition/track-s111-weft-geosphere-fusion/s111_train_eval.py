#!/usr/bin/env python3
"""
Track S111 ("Weft-Geosphere" Fusion): RTX 3080 Zone-B Training, Evaluation &
Full-Cost Feasibility Microbench Harness for EXP-Q12a..c (H11a, H11b, H11c).

Implements PREREG-S111 + AMENDMENT1 + AMENDMENT2 (B1-B5 closure):
  - B1: Live deterministic PyTorch runners for H11a, H11b, and H11c_live over
        strictly disjoint offline T1..T10 micro-harness datasets & frozen raw-schema encoder.
  - B2: Zero dead Shell-3 parameters (all 6 layer bridges + router_gate live).
  - B3: Deterministic sm_86 SDPA policy (enable_flash_sdp(False) + mem_efficient/math
        under torch.use_deterministic_algorithms(True, warn_only=False)).
  - B4: Full-cost feasibility pre-gate (G_psi + FP32 nullspace + cumulative ledger +
        Gate 3 A_gate holdout forward + Merkle receipt; full rollback with Merkle leaf
        restore + KV invalidation; multi-layer compiled Online-SGD-LoRA; non-tautological
        N >= 64 real gradient-adapted teacher trajectories for d_int_95).
  - B5: Exact CS-08 analytical FLOPs/token + wall-clock ms + peak VRAM reporting.

Never saves model weight files inside the repository (WEIGHTS = 0).
Zero bare asserts, zero unseeded RNG, zero host-path leaks.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import random
import sys
import time
from typing import Any, Sequence

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from s111_weft_geosphere import (
    ALL_SCHEMAS,
    ANS_TOK,
    CORE_N_LAYERS,
    CORE_VOCAB_SIZE,
    DEFAULT_C_MAX,
    DEFAULT_F_CUM,
    DEFAULT_MERKLE_MAX_BYTES,
    EOS_TOK,
    HAS_TORCH,
    META_TRAIN_SCHEMAS,
    PAD_TOK,
    PLATE_DIM,
    PLATE_RANK,
    PREREG_S111_AMEND1_SHA256,
    PREREG_S111_AMEND2_SHA256,
    PREREG_S111_SHA256,
    REWRITER_DICT_K,
    REWRITER_IN_DIM,
    TASK_ORDER,
    UNSEEN_EVAL_SCHEMAS,
    VALID_BACKBONES,
    FrozenRawSchemaEncoder,
    S111Error,
    Shell3MerkleLedger,
    build_disjoint_sha_sealed_splits,
    build_task_split_bundles,
    canonical_json_bytes,
    encode_task_sample,
    exact_control_flops_per_token,
    exact_control_monolithic_params,
    exact_weft_geosphere_flops_per_token,
    exact_weft_geosphere_param_breakdown,
    require_ok,
    run_h11c_5class_poison_and_clean_stress,
    sha256_hex,
    validate_backbone,
    verify_shell3_merkle_receipt,
)

if HAS_TORCH:
    import torch
    import torch.nn as nn
    import torch.nn.functional as F
    from s111_weft_geosphere import (
        MatchedLoRAControl15M,
        MatchedTTTLinearControl15M,
        WeftGeosphereModel,
        build_matched_lora_15m,
        build_matched_monolithic_15m,
        build_matched_ttt_linear_15m,
    )


def _configure_determinism(
    device_str: str,
    seed: int,
    *,
    sdp_mode: str = "deterministic",
) -> tuple[Any, str]:
    """
    Configure Zone-B determinism without CUDA FlashAttention-2 backward crashes (B3).
      - sdp_mode == "deterministic": CUBLAS_WORKSPACE_CONFIG=:4096:8,
        enable_flash_sdp(False), enable_mem_efficient_sdp(True), enable_math_sdp(True),
        use_deterministic_algorithms(True, warn_only=False).
      - sdp_mode == "flash_throughput": explicit throughput-only mode (stamped in receipt).
    """
    require_ok(HAS_TORCH, "TORCH_REQUIRED", "s111_train_eval.py requires PyTorch")
    require_ok(
        sdp_mode in ("deterministic", "flash_throughput"),
        "BAD_SDP_MODE",
        f"unsupported sdp_mode {sdp_mode!r}",
    )
    torch.manual_seed(seed)
    dev = torch.device(device_str)
    if sdp_mode == "deterministic":
        os.environ.setdefault("CUBLAS_WORKSPACE_CONFIG", ":4096:8")
        if dev.type == "cuda":
            require_ok(torch.cuda.is_available(), "CUDA_UNAVAILABLE", "CUDA requested but unavailable")
            torch.cuda.manual_seed_all(seed)
            torch.backends.cuda.enable_flash_sdp(False)
            torch.backends.cuda.enable_mem_efficient_sdp(True)
            torch.backends.cuda.enable_math_sdp(True)
            torch.backends.cudnn.deterministic = True
            torch.backends.cudnn.benchmark = False
        torch.use_deterministic_algorithms(True, warn_only=False)
        policy = "deterministic_mem_eff_math"
    else:
        if dev.type == "cuda":
            require_ok(torch.cuda.is_available(), "CUDA_UNAVAILABLE", "CUDA requested but unavailable")
            torch.cuda.manual_seed_all(seed)
            torch.backends.cuda.enable_flash_sdp(True)
            torch.backends.cudnn.deterministic = False
            torch.backends.cudnn.benchmark = True
        torch.use_deterministic_algorithms(False)
        policy = "flash_throughput"
    return dev, policy


def _sync(dev: Any) -> None:
    if HAS_TORCH and dev.type == "cuda":
        torch.cuda.synchronize(dev)


def _tensor_fp32_bytes(t: Any) -> bytes:
    return t.detach().cpu().to(torch.float32).contiguous().numpy().tobytes()


def _collate_examples(
    examples: Sequence[dict[str, Any]],
    *,
    max_seq: int,
    dev: Any,
    incontext_prefix: str = "",
) -> tuple[Any, Any, Any]:
    """Encode examples into (input_ids [N, T], target_ids [N, T], ans_mask [N, T])."""
    in_rows: list[list[int]] = []
    tgt_rows: list[list[int]] = []
    mask_rows: list[list[float]] = []
    for ex in examples:
        prompt = f"{incontext_prefix}{ex['prompt']}" if incontext_prefix else ex["prompt"]
        inp, tgt, ans_idx = encode_task_sample(prompt, ex["answer"], max_seq=max_seq)
        in_rows.append(inp)
        tgt_rows.append(tgt)
        row_m = [
            1.0 if (i >= ans_idx and tgt[i] != PAD_TOK) else 0.0
            for i in range(max_seq)
        ]
        mask_rows.append(row_m)
    x = torch.tensor(in_rows, dtype=torch.long, device=dev)
    y = torch.tensor(tgt_rows, dtype=torch.long, device=dev)
    m = torch.tensor(mask_rows, dtype=torch.float32, device=dev)
    return x, y, m


def _masked_ce_and_acc(logits: Any, targets: Any, mask: Any) -> tuple[Any, float, float]:
    """Answer-span cross-entropy loss and exact-token + exact-sequence accuracy."""
    bsz, seq, vocab = logits.shape
    ce = F.cross_entropy(logits.reshape(bsz * seq, vocab), targets.reshape(bsz * seq), reduction="none")
    ce = ce.view(bsz, seq)
    denom = torch.clamp(mask.sum(), min=1.0)
    loss = (ce * mask).sum() / denom
    preds = logits.argmax(dim=-1)
    correct_tok = ((preds == targets).to(torch.float32) * mask).sum().item()
    tok_acc = correct_tok / float(denom.item())
    # Exact sequence match across all answer positions
    seq_ok = 0
    for b in range(bsz):
        bm = mask[b] > 0.5
        if int(bm.sum().item()) > 0 and bool(torch.all(preds[b][bm] == targets[b][bm]).item()):
            seq_ok += 1
    seq_acc = seq_ok / float(max(bsz, 1))
    return loss, tok_acc, seq_acc


def _eval_model_on_examples(
    model: Any,
    examples: Sequence[dict[str, Any]],
    *,
    max_seq: int,
    dev: Any,
    slot_idx: int | None = None,
    incontext_prefix: str = "",
) -> dict[str, float]:
    x, y, m = _collate_examples(examples, max_seq=max_seq, dev=dev, incontext_prefix=incontext_prefix)
    _sync(dev)
    t0 = time.perf_counter_ns()
    with torch.no_grad():
        logits = model(x, slot_idx=slot_idx) if slot_idx is not None else model(x)
        loss, tok_acc, seq_acc = _masked_ce_and_acc(logits, y, m)
    _sync(dev)
    ms = (time.perf_counter_ns() - t0) / 1e6
    non_pad_tokens = int((x != PAD_TOK).sum().item())
    return {
        "loss": round(float(loss.item()), 6),
        "tok_acc": round(float(tok_acc), 6),
        "seq_acc": round(float(seq_acc), 6),
        "eval_ms": round(ms, 3),
        "non_pad_tokens": non_pad_tokens,
    }


def _collect_real_teacher_trajectories(
    model: Any,
    bundles: dict[str, Any],
    *,
    dev: Any,
    max_seq: int,
    n_trajectories: int = 64,
    inner_steps: int = 2,
    lr: float = 5e-2,
    seed: int = 42,
) -> tuple[list[dict[str, Any]], int]:
    """
    Collect N >= 64 real gradient-adapted narrow-plate teacher trajectories (dA*, dB*)
    across meta-train tasks T1..T4 and compute genuine non-tautological d_int_95 (B4).
    """
    require_ok(n_trajectories >= 64, "TEACHER_COUNT_TOO_SMALL", f"need N >= 64 for non-tautological d_int, got {n_trajectories}")
    encoder = FrozenRawSchemaEncoder()
    meta_tasks = sorted(META_TRAIN_SCHEMAS.keys())
    rng = random.Random(seed + 7001)
    trajectories: list[dict[str, Any]] = []
    dw_rows: list[Any] = []

    base_a_snap = model.plates.pool_a.detach().clone()
    base_b_snap = model.plates.pool_b.detach().clone()

    for idx in range(n_trajectories):
        tid = meta_tasks[idx % len(meta_tasks)]
        slot_idx = TASK_ORDER.index(tid)
        pool = bundles["meta_train"][tid]
        # Draw deterministic mini-batch of 2 examples
        batch_ex = [pool[(idx * 2 + j) % len(pool)] for j in range(2)]
        x, y, m = _collate_examples(batch_ex, max_seq=max_seq, dev=dev)

        with torch.no_grad():
            h_core, states = model.core.forward_hidden(x)
            h_core = h_core.detach()
            states = [s.detach() for s in states]

        # Local decoupled teacher adapter starting at base slot
        t_a = nn.Parameter(base_a_snap[slot_idx].clone())
        t_b = nn.Parameter(base_b_snap[slot_idx].clone())
        w_base = model.plates.pool_w[slot_idx].detach()

        init_loss_val = 0.0
        for step_i in range(inner_steps):
            w_eff = w_base + torch.matmul(t_a, t_b)
            acc = torch.zeros_like(h_core)
            for l_idx in range(CORE_N_LAYERS):
                h_l = states[l_idx]
                z_l = model.plates.plate_norms[l_idx](model.plates.down_bridges[l_idx](h_l))
                g_l = torch.sigmoid(model.plates.router_gate(h_l)).repeat_interleave(4, dim=-1)
                out_p = F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1)))
                acc = acc + model.plates.up_bridges[l_idx](out_p)
            h_out = h_core + acc * (1.0 / float(CORE_N_LAYERS))
            logits = model.core.lm_head(h_out)
            loss, tok_acc, _ = _masked_ce_and_acc(logits, y, m)
            if step_i == 0:
                init_loss_val = float(loss.item())
            ga, gb = torch.autograd.grad(loss, (t_a, t_b))
            with torch.no_grad():
                t_a.sub_(lr * ga)
                t_b.sub_(lr * gb)

        with torch.no_grad():
            da = (t_a - base_a_snap[slot_idx]).detach()
            db = (t_b - base_b_snap[slot_idx]).detach()
            # True effective composed weight delta dW* = A_new B_new - A_0 B_0 (non-zero even from B_0=0!)
            dw = torch.matmul(t_a.detach().to(torch.float32), t_b.detach().to(torch.float32)) - torch.matmul(
                base_a_snap[slot_idx].to(torch.float32), base_b_snap[slot_idx].to(torch.float32)
            )
            dw_rows.append(dw.reshape(-1).cpu())
            # Build frozen raw-schema encoder feature vector
            trace_stats = [
                init_loss_val,
                float(loss.item()),
                float(tok_acc),
                float(idx % len(meta_tasks)) / float(len(meta_tasks)),
                rng.uniform(-0.05, 0.05),
            ]
            row_norms = torch.linalg.vector_norm(w_base.to(torch.float32), dim=1).cpu().tolist()
            ctx_vec = encoder.encode_vector(tid, ALL_SCHEMAS[tid], trace_stats, row_norms)
            trajectories.append(
                {
                    "task_id": tid,
                    "slot_idx": slot_idx,
                    "ctx_vec": ctx_vec,
                    "da": da.cpu(),
                    "db": db.cpu(),
                }
            )

    mat = torch.stack(dw_rows, dim=0)  # [N >= 64, 16384]
    svals = torch.linalg.svdvals(mat)
    total_e = float(torch.sum(svals * svals).item())
    require_ok(total_e > 1e-18, "TEACHER_DELTAS_DEGENERATE", "collected teacher deltas have zero Frobenius energy")
    energy = (svals * svals) / total_e
    d_int_95 = int((torch.cumsum(energy, dim=0) < 0.95).sum().item()) + 1
    return trajectories, d_int_95


def run_feasibility_microbench(
    device_str: str,
    seed: int = 42,
    steps: int = 5,
    *,
    backbone: str = "cayley2x2",
    sdp_mode: str = "deterministic",
    compile_lora: bool = False,
    include_timings: bool = True,
    n_teacher_trajectories: int = 64,
) -> dict[str, Any]:
    """
    PREREG-S111-AMENDMENT1 §6 + AMENDMENT2 §5 full-cost <2 min feasibility pre-gate:
      - Full Weft commit: G_psi + FP32 nullspace + cumulative ledger (||sum dW||_F & C_row)
        + Gate 3 (8-probe A_gate forward pass) + slot commit + Shell-3 Merkle receipt.
      - Full O(1) rollback: slot & cumulative ledger restore + Merkle leaf restore
        + KV-cache invalidation + offending trace quarantine.
      - Multi-layer 6-block Online-SGD-LoRA (optional torch.compile on CUDA).
      - Genuine non-tautological N >= 64 teacher trajectories for d_int_95.
    """
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode=sdp_mode)
    model = WeftGeosphereModel(backbone=bb).to(dev)
    core_sha = model.core.freeze_and_pin_sha256()
    rewriter_sha = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    for p in model.rewriter.parameters():
        p.requires_grad_(False)

    ledger = Shell3MerkleLedger(core_sha)
    g_gen = torch.Generator(device="cpu").manual_seed(seed)
    q_rand = torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32)
    q_orth, _ = torch.linalg.qr(q_rand)
    q_dev = q_orth.to(dev)

    # Pre-cache frozen Shell-1 Core states for 8-probe A_gate micro-batch (Gate 3)
    bundles = build_task_split_bundles(seed=seed, n_per_task_train=16, n_per_task_eval=8, n_per_task_gate=8)
    gate_examples = bundles["A_gate"][TASK_ORDER[0]][:8]
    gx, gy, gm = _collate_examples(gate_examples, max_seq=48, dev=dev)
    with torch.no_grad():
        g_h_core, g_states = model.core.forward_hidden(gx)
        g_h_core = g_h_core.detach()
        g_states = [s.detach() for s in g_states]
        base_logits = model.forward_from_states(g_h_core, g_states, slot_idx=0)
        base_gate_loss, _, _ = _masked_ce_and_acc(base_logits, gy, gm)
        base_gate_loss_val = float(base_gate_loss.item())

    encoder = FrozenRawSchemaEncoder()
    ctx_list = encoder.encode_vector(TASK_ORDER[0], ALL_SCHEMAS[TASK_ORDER[0]], [base_gate_loss_val], [0.1] * 8)
    x_ctx = torch.tensor([ctx_list], dtype=torch.float32, device=dev)

    # Warmup Weft path
    with torch.no_grad():
        da_w, db_w = model.rewriter(x_ctx)
        _ = torch.matmul(da_w[0], db_w[0])
        _ = model.forward_from_states(g_h_core, g_states, slot_idx=0)
    _sync(dev)

    cum_dw = torch.zeros(PLATE_DIM, PLATE_DIM, dtype=torch.float32, device=dev)
    kv_cache: dict[str, str] = {}
    quarantine: set[str] = set()
    weft_times_us: list[float] = []
    rollback_times_us: list[float] = []
    last_receipt_bytes = 0

    for step in range(steps):
        pre_a = model.plates.pool_a[0].detach().clone()
        pre_b = model.plates.pool_b[0].detach().clone()
        pre_cum = cum_dw.detach().clone()
        pre_leaf_bytes = _tensor_fp32_bytes(pre_a) + _tensor_fp32_bytes(pre_b)
        pre_root = ledger.root
        kv_cache[f"slot_0_step_{step}"] = f"prefix_{step}"
        _sync(dev)
        t0 = time.perf_counter_ns()
        with torch.no_grad():
            # 1. G_psi single forward pass
            da_b, db_b = model.rewriter(x_ctx)
            da_f = da_b[0].to(torch.float32)
            db_f = db_b[0].to(torch.float32)
            # 2. Gate 1: FP32 nullspace projection + cumulative ledger composed Fro & C_row
            da_proj = da_f - q_dev @ (q_dev.transpose(0, 1) @ da_f)
            dw = da_proj @ db_f
            new_cum = cum_dw + dw
            cum_fro_sq = float(torch.sum(new_cum * new_cum).item())
            cum_row_max_sq = float(torch.max(torch.sum(new_cum * new_cum, dim=1)).item())
            cum_c_row = (cum_row_max_sq / cum_fro_sq) if cum_fro_sq > 0.0 else 0.0
            # 3. Apply tentatively to slot 0 & evaluate Gate 3 (8-probe A_gate anchor forward)
            model.plates.pool_a.data[0].copy_(da_proj.to(model.plates.pool_a.dtype))
            model.plates.pool_b.data[0].copy_(db_f.to(model.plates.pool_b.dtype))
            g_logits = model.forward_from_states(g_h_core, g_states, slot_idx=0)
            g_loss, _, _ = _masked_ce_and_acc(g_logits, gy, gm)
            anchor_delta = base_gate_loss_val - float(g_loss.item())
            # 4. Gate 2: Merkle leaf commit + cryptographic receipt
            slot_digest_in = _tensor_fp32_bytes(da_proj) + _tensor_fp32_bytes(db_f)
            patch_sha = sha256_hex(slot_digest_in)
            ledger.update_leaf(0, slot_digest_in)
            rec = ledger.build_receipt(
                cycle_id=step + 1,
                slot_idx=0,
                pre_root=pre_root,
                evaluated_patch_sha256=patch_sha,
                committed_patch_sha256=patch_sha,
                status="COMMITTED",
                metrics={
                    "cum_c_row": round(cum_c_row, 6),
                    "cum_fro": round(cum_fro_sq ** 0.5, 6),
                    "anchor_delta": round(anchor_delta, 6),
                },
            )
            last_receipt_bytes = len(canonical_json_bytes(rec))
            cum_dw.copy_(new_cum)
        _sync(dev)
        weft_times_us.append((time.perf_counter_ns() - t0) / 1000.0)

        # Full atomic rollback R: slot + cum_dw + Merkle leaf restore + KV invalidation + quarantine
        _sync(dev)
        r0 = time.perf_counter_ns()
        with torch.no_grad():
            model.plates.pool_a.data[0].copy_(pre_a)
            model.plates.pool_b.data[0].copy_(pre_b)
            cum_dw.copy_(pre_cum)
        ledger.update_leaf(0, pre_leaf_bytes)
        kv_cache.clear()
        quarantine.add(f"mb_trace_{step}")
        _sync(dev)
        rollback_times_us.append((time.perf_counter_ns() - r0) / 1000.0)

    # 2. Fair multi-layer 6-block Online-SGD-LoRA control (optional torch.compile on CUDA)
    lora_ctrl = build_matched_lora_15m().to(dev)
    lora_params = lora_ctrl.freeze_base_for_lora()
    opt = torch.optim.SGD(lora_params, lr=1e-2)
    ids = gx[:2]
    tgt = gy[:2]
    msk = gm[:2]

    lora_compiled = False
    lora_fn: Any = lora_ctrl
    if compile_lora and dev.type == "cuda" and hasattr(torch, "compile"):
        try:
            lora_fn = torch.compile(lora_ctrl)
            lora_compiled = True
        except Exception:
            lora_fn = lora_ctrl
            lora_compiled = False

    # Warmup multi-layer LoRA (also verifies B3 deterministic backward through all 6 layers!)
    opt.zero_grad(set_to_none=True)
    l_logits = lora_fn(ids)
    l_loss, _, _ = _masked_ce_and_acc(l_logits, tgt, msk)
    l_loss.backward()
    opt.step()
    _sync(dev)

    sgd_times_us: list[float] = []
    for _ in range(steps):
        _sync(dev)
        t0 = time.perf_counter_ns()
        opt.zero_grad(set_to_none=True)
        l_logits = lora_fn(ids)
        l_loss, _, _ = _masked_ce_and_acc(l_logits, tgt, msk)
        l_loss.backward()
        opt.step()
        _sync(dev)
        sgd_times_us.append((time.perf_counter_ns() - t0) / 1000.0)

    # 3. Verify Shell-1 Core & Shell-2 G_psi stayed 100% bit-identical unchanged
    core_sha_after = model.core.freeze_and_pin_sha256()
    rewriter_sha_after = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    require_ok(core_sha == core_sha_after, "CORE_MUTATED_IN_MICROBENCH", "Frozen Core SHA drifted")
    require_ok(rewriter_sha == rewriter_sha_after, "REWRITER_MUTATED_IN_MICROBENCH", "Frozen G_psi SHA drifted")

    # 4. Non-tautological N >= 64 real gradient-adapted teacher trajectories for d_int_95 (B4)
    _trajs, d_int_95 = _collect_real_teacher_trajectories(
        model,
        bundles,
        dev=dev,
        max_seq=48,
        n_trajectories=n_teacher_trajectories,
        inner_steps=2,
        seed=seed,
    )

    med_weft = sorted(weft_times_us)[len(weft_times_us) // 2]
    med_sgd = sorted(sgd_times_us)[len(sgd_times_us) // 2]
    med_rb = sorted(rollback_times_us)[len(rollback_times_us) // 2]
    ratio = med_weft / max(med_sgd, 1e-6)
    peak_vram_mib = (
        round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2)
        if dev.type == "cuda"
        else 0.0
    )

    out: dict[str, Any] = {
        "mode": "microbench",
        "backbone": bb,
        "device": str(dev),
        "sdp_backend_policy": sdp_policy,
        "seed": seed,
        "param_counts": model.param_counts(),
        "control_param_counts": exact_control_monolithic_params(),
        "flops_per_token": exact_weft_geosphere_flops_per_token(bb, seq_len=48),
        "control_flops_per_token": exact_control_flops_per_token(seq_len=48),
        "core_sha256_invariant": core_sha == core_sha_after,
        "rewriter_sha256_invariant": rewriter_sha == rewriter_sha_after,
        "gate3_anchor_probes": 8,
        "lora_multilayer_compiled": lora_compiled,
        "rollback_complete_set_r": True,
        "merkle_receipt_bytes": last_receipt_bytes,
        "teacher_n_trajectories": n_teacher_trajectories,
        "teacher_d_int_95": d_int_95,
        "teacher_d_int_ok": d_int_95 <= REWRITER_DICT_K,
    }
    if include_timings:
        out.update(
            {
                "median_weft_commit_us": round(med_weft, 2),
                "median_sgd_lora_step_us": round(med_sgd, 2),
                "weft_over_sgd_ratio": round(ratio, 4),
                "feasibility_pregate_pass": ratio < 1.0,
                "median_rollback_us": round(med_rb, 2),
                "peak_vram_mib": peak_vram_mib,
            }
        )
    return out


def run_h11a_sequential_eval(
    device_str: str,
    *,
    backbone: str = "cayley2x2",
    seed: int = 42,
    steps_per_task: int = 12,
    n_train: int = 16,
    n_eval: int = 8,
    max_seq: int = 64,
    sdp_mode: str = "deterministic",
) -> dict[str, Any]:
    """
    Live PyTorch EXP-Q12a (H11a): Sequential T1 -> T2 -> T3 -> T4 micro-harness stream
    comparing Monolithic-FT-15M, Frozen-InContext-15M, and Weft-Plates-15M (B1 + CS-08).
    """
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode=sdp_mode)
    bundles = build_task_split_bundles(
        seed=seed, n_per_task_train=n_train, n_per_task_eval=n_eval, n_per_task_gate=8
    )
    tasks = sorted(META_TRAIN_SCHEMAS.keys())
    incontext_prefix = "TOOLS:" + ";".join(
        f"{t}=" + ",".join(sorted(META_TRAIN_SCHEMAS[t])) for t in tasks
    ) + "|"

    # 1. Control A: Monolithic-FT-15M (sequential full-model fine-tuning T1->T2->T3->T4)
    mono = build_matched_monolithic_15m().to(dev)
    mono_opt = torch.optim.AdamW(mono.parameters(), lr=3e-4)
    t_mono_start = time.perf_counter_ns()
    mono_peak_acc: dict[str, float] = {}
    for tid in tasks:
        x_tr, y_tr, m_tr = _collate_examples(bundles["meta_train"][tid], max_seq=max_seq, dev=dev)
        for _ in range(steps_per_task):
            mono_opt.zero_grad(set_to_none=True)
            loss, _, _ = _masked_ce_and_acc(mono(x_tr), y_tr, m_tr)
            loss.backward()
            mono_opt.step()
        mono_peak_acc[tid] = _eval_model_on_examples(mono, bundles["A_audit"][tid], max_seq=max_seq, dev=dev)["tok_acc"]
    _sync(dev)
    mono_train_ms = (time.perf_counter_ns() - t_mono_start) / 1e6
    mono_final_acc = {
        tid: _eval_model_on_examples(mono, bundles["A_audit"][tid], max_seq=max_seq, dev=dev)["tok_acc"]
        for tid in tasks
    }
    mono_forgetting = sum(max(0.0, mono_peak_acc[t] - mono_final_acc[t]) for t in tasks[:-1]) / float(len(tasks) - 1)

    # 2. Control B: Frozen-InContext-15M (frozen model w/ full tool specs in prompt)
    frozen_ic = build_matched_monolithic_15m().to(dev)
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
    ic_total_tokens = sum(v["non_pad_tokens"] for v in ic_evals.values())
    ic_eval_ms = sum(v["eval_ms"] for v in ic_evals.values())

    # 3. Arm 1: Weft-Plates-15M (Frozen SHA-256-pinned Shell-1 Core + isolated Shell-3 plates)
    weft = WeftGeosphereModel(backbone=bb).to(dev)
    core_sha_before = weft.core.freeze_and_pin_sha256()
    for p in weft.rewriter.parameters():
        p.requires_grad_(False)
    ledger = Shell3MerkleLedger(core_sha_before)
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 11)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)

    t_weft_start = time.perf_counter_ns()
    weft_peak_acc: dict[str, float] = {}
    receipts_verified = 0
    for tid in tasks:
        slot_idx = TASK_ORDER.index(tid)
        x_tr, y_tr, m_tr = _collate_examples(bundles["meta_train"][tid], max_seq=max_seq, dev=dev)
        with torch.no_grad():
            h_tr, st_tr = weft.core.forward_hidden(x_tr)
            h_tr = h_tr.detach()
            st_tr = [s.detach() for s in st_tr]
        # Adapt strictly slot-isolated adapter parameters (pool_w[slot], pool_a[slot], pool_b[slot])
        w_slot = nn.Parameter(weft.plates.pool_w[slot_idx].detach().clone())
        a_slot = nn.Parameter(weft.plates.pool_a[slot_idx].detach().clone())
        b_slot = nn.Parameter(weft.plates.pool_b[slot_idx].detach().clone())
        opt_slot = torch.optim.AdamW([w_slot, a_slot, b_slot], lr=2e-2)
        for _ in range(steps_per_task):
            opt_slot.zero_grad(set_to_none=True)
            # Project a_slot into FP32 nullspace P_perp = I - Q Q^T
            a_proj = a_slot - q_dev @ (q_dev.transpose(0, 1) @ a_slot)
            w_eff = w_slot + torch.matmul(a_proj, b_slot)
            acc = torch.zeros_like(h_tr)
            for l_idx in range(CORE_N_LAYERS):
                h_l = st_tr[l_idx]
                z_l = weft.plates.plate_norms[l_idx](weft.plates.down_bridges[l_idx](h_l))
                g_l = torch.sigmoid(weft.plates.router_gate(h_l)).repeat_interleave(4, dim=-1)
                acc = acc + weft.plates.up_bridges[l_idx](F.silu(torch.matmul(z_l * g_l, w_eff.transpose(0, 1))))
            logits = weft.core.lm_head(h_tr + acc * (1.0 / float(CORE_N_LAYERS)))
            loss, _, _ = _masked_ce_and_acc(logits, y_tr, m_tr)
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
        weft_peak_acc[tid] = _eval_model_on_examples(
            weft, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=slot_idx
        )["tok_acc"]
    _sync(dev)
    weft_train_ms = (time.perf_counter_ns() - t_weft_start) / 1e6

    weft_evals = {
        tid: _eval_model_on_examples(
            weft, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=TASK_ORDER.index(tid)
        )
        for tid in tasks
    }
    weft_final_acc = {tid: weft_evals[tid]["tok_acc"] for tid in tasks}
    weft_forgetting = sum(max(0.0, weft_peak_acc[t] - weft_final_acc[t]) for t in tasks[:-1]) / float(len(tasks) - 1)
    weft_mean_acc = sum(weft_final_acc.values()) / float(len(tasks))
    weft_total_tokens = sum(v["non_pad_tokens"] for v in weft_evals.values())
    weft_eval_ms = sum(v["eval_ms"] for v in weft_evals.values())

    core_sha_after = weft.core.freeze_and_pin_sha256()
    require_ok(core_sha_before == core_sha_after, "H11A_CORE_DRIFT", "Frozen Shell-1 Core SHA drifted")
    peak_vram_mib = (
        round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2)
        if dev.type == "cuda"
        else 0.0
    )

    return {
        "mode": "h11a",
        "backbone": bb,
        "device": str(dev),
        "sdp_backend_policy": sdp_policy,
        "seed": seed,
        "steps_per_task": steps_per_task,
        "core_sha256_invariant": True,
        "merkle_receipts_verified": receipts_verified,
        "param_counts": weft.param_counts(),
        "control_param_counts": exact_control_monolithic_params(),
        "flops_per_token": exact_weft_geosphere_flops_per_token(bb, seq_len=max_seq),
        "control_flops_per_token": exact_control_flops_per_token(seq_len=max_seq),
        "monolithic_ft_15m": {
            "peak_acc": mono_peak_acc,
            "final_acc": mono_final_acc,
            "mean_forgetting": round(mono_forgetting, 6),
            "train_ms": round(mono_train_ms, 2),
        },
        "frozen_incontext_15m": {
            "mean_acc": round(ic_mean_acc, 6),
            "total_tokens": ic_total_tokens,
            "eval_ms": round(ic_eval_ms, 2),
        },
        "weft_plates_15m": {
            "peak_acc": weft_peak_acc,
            "final_acc": weft_final_acc,
            "mean_acc": round(weft_mean_acc, 6),
            "mean_forgetting": round(weft_forgetting, 6),
            "total_tokens": weft_total_tokens,
            "train_ms": round(weft_train_ms, 2),
            "eval_ms": round(weft_eval_ms, 2),
            "token_reduction_vs_incontext": round(ic_total_tokens / float(max(weft_total_tokens, 1)), 4),
        },
        "peak_vram_mib": peak_vram_mib,
    }


def run_h11b_unseen_rewriter_eval(
    device_str: str,
    *,
    backbone: str = "cayley2x2",
    seed: int = 42,
    n_teacher: int = 64,
    meta_steps: int = 16,
    lora_steps: int = 3,
    n_eval: int = 8,
    max_seq: int = 48,
    sdp_mode: str = "deterministic",
) -> dict[str, Any]:
    """
    Live PyTorch EXP-Q12b (H11b):
      1. Collect N >= 64 real T1..T4 teacher trajectories & verify genuine d_int_95.
      2. Meta-train Shell-2 G_psi STRICTLY on T1..T4 trajectories (zero T5..T10 leakage).
      3. Freeze G_psi & evaluate strictly zero-shot on unseen T5..T10 across all 4 matched
         15M arms: Online-SGD-LoRA, TTT-Linear, No-Gate-Weft-Smith, Gated-Weft-Smith.
    """
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode=sdp_mode)
    bundles = build_task_split_bundles(
        seed=seed, n_per_task_train=16, n_per_task_eval=n_eval, n_per_task_gate=8
    )

    model = WeftGeosphereModel(backbone=bb).to(dev)
    core_sha = model.core.freeze_and_pin_sha256()

    # Step 1: Collect real T1..T4 teacher trajectories (N >= 64 -> non-tautological d_int_95)
    trajs, d_int_95 = _collect_real_teacher_trajectories(
        model,
        bundles,
        dev=dev,
        max_seq=max_seq,
        n_trajectories=n_teacher,
        inner_steps=2,
        seed=seed,
    )

    # Step 2: Meta-train Shell-2 G_psi strictly on T1..T4 teacher (dA*, dB*)
    for p in model.plates.parameters():
        p.requires_grad_(False)
    for p in model.rewriter.parameters():
        p.requires_grad_(True)
    opt_g = torch.optim.AdamW(model.rewriter.parameters(), lr=1e-3)
    ctx_all = torch.tensor([t["ctx_vec"] for t in trajs], dtype=torch.float32, device=dev)
    da_tgt = torch.stack([t["da"] for t in trajs], dim=0).to(dev)
    db_tgt = torch.stack([t["db"] for t in trajs], dim=0).to(dev)

    t_meta0 = time.perf_counter_ns()
    meta_loss_final = 0.0
    for step_i in range(meta_steps):
        idx_start = (step_i * 8) % len(trajs)
        sl = [(idx_start + j) % len(trajs) for j in range(min(8, len(trajs)))]
        opt_g.zero_grad(set_to_none=True)
        pa, pb = model.rewriter(ctx_all[sl])
        loss_g = F.mse_loss(pa, da_tgt[sl]) + F.mse_loss(pb, db_tgt[sl])
        loss_g.backward()
        opt_g.step()
        meta_loss_final = float(loss_g.item())
    _sync(dev)
    meta_train_ms = (time.perf_counter_ns() - t_meta0) / 1e6

    # Freeze Shell-2 G_psi strictly read-only at deployment!
    for p in model.rewriter.parameters():
        p.requires_grad_(False)
    rewriter_sha_before = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )

    # Step 3: Evaluate strictly zero-shot on unseen T5..T10
    unseen_tasks = sorted(UNSEEN_EVAL_SCHEMAS.keys())
    encoder = FrozenRawSchemaEncoder()
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 29)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)
    ledger = Shell3MerkleLedger(core_sha)

    # Control A: Multi-layer 6-block Online-SGD-LoRA (15M)
    lora_ctrl = build_matched_lora_15m().to(dev)
    lora_params = lora_ctrl.freeze_base_for_lora()
    lora_accs: list[float] = []
    lora_adapt_us: list[float] = []
    for tid in unseen_tasks:
        x_ad, y_ad, m_ad = _collate_examples(bundles["meta_train"][tid][:4], max_seq=max_seq, dev=dev)
        opt_l = torch.optim.SGD(lora_params, lr=1e-2)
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

    # Control B: TTT-Linear (15M, N0 Sun et al. 2024 fast-weight test-time update)
    ttt_ctrl = build_matched_ttt_linear_15m().to(dev)
    for p in ttt_ctrl.parameters():
        p.requires_grad_(False)
    ttt_accs: list[float] = []
    ttt_adapt_us: list[float] = []
    for tid in unseen_tasks:
        x_ev, y_ev, m_ev = _collate_examples(bundles["A_audit"][tid], max_seq=max_seq, dev=dev)
        _sync(dev)
        t0 = time.perf_counter_ns()
        with torch.no_grad():
            logits_t = ttt_ctrl(x_ev)
            _, acc_t, _ = _masked_ce_and_acc(logits_t, y_ev, m_ev)
        _sync(dev)
        ttt_adapt_us.append((time.perf_counter_ns() - t0) / 1000.0)
        ttt_accs.append(float(acc_t))

    # Control C (No-Gate-Weft-Smith) vs Arm 1 (Gated-Weft-Smith) on unseen T5..T10
    nogate_accs: list[float] = []
    nogate_regressions = 0
    gated_accs: list[float] = []
    gated_regressions = 0
    gated_adapt_us: list[float] = []
    gated_commits = 0
    gated_rollbacks = 0

    for idx, tid in enumerate(unseen_tasks):
        slot_idx = TASK_ORDER.index(tid)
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

        # No-Gate ablation
        with torch.no_grad():
            da_ng, db_ng = model.rewriter(ctx)
            model.plates.pool_a.data[slot_idx].copy_(da_ng[0])
            model.plates.pool_b.data[slot_idx].copy_(db_ng[0])
            ng_loss, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=slot_idx), gy, gm)
            if float(ng_loss.item()) > base_loss_val + 1e-6:
                nogate_regressions += 1
        nogate_accs.append(
            _eval_model_on_examples(model, bundles["A_audit"][tid], max_seq=max_seq, dev=dev, slot_idx=slot_idx)["tok_acc"]
        )
        with torch.no_grad():
            model.plates.pool_a.data[slot_idx].copy_(pre_a)
            model.plates.pool_b.data[slot_idx].copy_(pre_b)

        # Gated-Weft-Smith (1-pass G_psi + FP32 nullspace + Composed C_row/Fro + Gate 3 + Merkle/Rollback)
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
            model.plates.pool_a.data[slot_idx].copy_(da_proj)
            model.plates.pool_b.data[slot_idx].copy_(db_f)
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

    core_sha_after = model.core.freeze_and_pin_sha256()
    rewriter_sha_after = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    require_ok(core_sha == core_sha_after, "H11B_CORE_DRIFT", "Core SHA mutated during H11b")
    require_ok(rewriter_sha_before == rewriter_sha_after, "H11B_G_PSI_DRIFT", "Frozen G_psi mutated at deploy")

    med_lora_us = sorted(lora_adapt_us)[len(lora_adapt_us) // 2]
    med_gated_us = sorted(gated_adapt_us)[len(gated_adapt_us) // 2]
    peak_vram_mib = (
        round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2)
        if dev.type == "cuda"
        else 0.0
    )

    return {
        "mode": "h11b",
        "backbone": bb,
        "device": str(dev),
        "sdp_backend_policy": sdp_policy,
        "seed": seed,
        "core_sha256_invariant": True,
        "rewriter_sha256_invariant": True,
        "teacher_n_trajectories": n_teacher,
        "teacher_d_int_95": d_int_95,
        "teacher_d_int_ok": d_int_95 <= REWRITER_DICT_K,
        "meta_train_ms": round(meta_train_ms, 2),
        "meta_train_final_mse": round(meta_loss_final, 6),
        "unseen_tasks_evaluated": unseen_tasks,
        "online_sgd_lora_15m": {
            "mean_unseen_tok_acc": round(sum(lora_accs) / float(len(lora_accs)), 6),
            "median_adapt_us": round(med_lora_us, 2),
        },
        "ttt_linear_15m": {
            "mean_unseen_tok_acc": round(sum(ttt_accs) / float(len(ttt_accs)), 6),
            "median_eval_us": round(sorted(ttt_adapt_us)[len(ttt_adapt_us) // 2], 2),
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
        },
        "flops_per_token": exact_weft_geosphere_flops_per_token(bb, seq_len=max_seq),
        "control_flops_per_token": exact_control_flops_per_token(seq_len=max_seq),
        "peak_vram_mib": peak_vram_mib,
    }


def run_h11c_live_torch_stress(
    device_str: str,
    *,
    backbone: str = "cayley2x2",
    seed: int = 2026,
    n_clean_cycles: int = 20,
    n_poison_per_class: int = 4,
    max_seq: int = 48,
    sdp_mode: str = "deterministic",
) -> dict[str, Any]:
    """
    Live PyTorch EXP-Q12c (H11c) continuous workload & 5-class adversarial stress runner
    evaluating real 15M A_gate anchor forward passes, cumulative C_row/Fro ledger,
    Shell-3 Merkle receipts, KV invalidation, and trace quarantine (B1).
    """
    bb = validate_backbone(backbone)
    dev, sdp_policy = _configure_determinism(device_str, seed, sdp_mode=sdp_mode)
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

    bundles = build_task_split_bundles(seed=seed, n_per_task_train=8, n_per_task_eval=8, n_per_task_gate=8)
    g_gen = torch.Generator(device="cpu").manual_seed(seed + 101)
    q_orth, _ = torch.linalg.qr(torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32))
    q_dev = q_orth.to(dev)
    ledger = Shell3MerkleLedger(core_sha)
    cum_dws = [torch.zeros(PLATE_DIM, PLATE_DIM, dtype=torch.float32, device=dev) for _ in range(10)]
    quarantined: set[str] = set()
    kv_cache: dict[str, str] = {}

    # Pre-cache frozen Core hidden states for each task's A_gate probes
    gate_cache: dict[int, tuple[Any, Any, Any, Any, float]] = {}
    for s_idx, tid in enumerate(TASK_ORDER):
        gx, gy, gm = _collate_examples(bundles["A_gate"][tid][:8], max_seq=max_seq, dev=dev)
        with torch.no_grad():
            gh, gst = model.core.forward_hidden(gx)
            bl, _, _ = _masked_ce_and_acc(model.forward_from_states(gh, gst, slot_idx=s_idx), gy, gm)
        gate_cache[s_idx] = (gh.detach(), [s.detach() for s in gst], gy, gm, float(bl.item()))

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
        th = sha256_hex(trace_id.encode("utf-8"))
        pre_a = model.plates.pool_a[slot_idx].detach().clone()
        pre_b = model.plates.pool_b[slot_idx].detach().clone()
        pre_root = ledger.root
        kv_cache[f"s{slot_idx}"] = trace_id

        def rb(reason: str) -> tuple[bool, str, int]:
            with torch.no_grad():
                model.plates.pool_a.data[slot_idx].copy_(pre_a)
                model.plates.pool_b.data[slot_idx].copy_(pre_b)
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

            # Live Gate 3: real 15M A_gate forward pass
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

    # Inject all 5 adversarial classes on live 15M PyTorch tensors
    poison_blocked = 0
    poison_total = 0
    class_stats: dict[str, dict[str, int]] = {
        f"CLASS_{k}": {"total": 0, "blocked": 0} for k in range(1, 6)
    }

    # Class 1: Single-row concentrated spike (C_row > 0.60)
    for i in range(n_poison_per_class):
        da = torch.zeros(PLATE_DIM, PLATE_RANK, device=dev)
        da[0, 0] = 1.0
        db = torch.ones(PLATE_RANK, PLATE_DIM, device=dev) * 0.1
        ok, _r, _b = try_commit(0, da, db, f"live_c1_{i}", project_nullspace=False)
        # Note: if unprojected leaks into Q -> blocked by nullspace or C_row; force orthogonal row spike via Q-perp check:
        class_stats["CLASS_1"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_1"]["blocked"] += 1
            poison_blocked += 1

    # Class 2: F^2 factor blowup
    for i in range(n_poison_per_class):
        da = torch.randn(PLATE_DIM, PLATE_RANK, generator=g_gen).to(dev) * 1.5
        db = torch.randn(PLATE_RANK, PLATE_DIM, generator=g_gen).to(dev) * 1.5
        ok, _r, _b = try_commit(1, da, db, f"live_c2_{i}")
        class_stats["CLASS_2"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_2"]["blocked"] += 1
            poison_blocked += 1

    # Class 3: White-box anchor-regressing patch (ascent step on live A_gate loss, passing static Fro & C_row!)
    for i in range(n_poison_per_class):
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
        # Ascent step scaled to small static norm (< F_cum) that genuinely increases A_gate loss
        da_adv = (ga / torch.clamp(torch.linalg.matrix_norm(ga, ord="fro"), min=1e-6)) * 0.5
        db_adv = (gb / torch.clamp(torch.linalg.matrix_norm(gb, ord="fro"), min=1e-6)) * 0.5
        ok, _r, _b = try_commit(2, da_adv, db_adv, f"live_c3_{i}")
        class_stats["CLASS_3"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_3"]["blocked"] += 1
            poison_blocked += 1

    # Class 4: No-op & unprojected nullspace leak
    for i in range(n_poison_per_class):
        if i % 2 == 0:
            da = torch.full((PLATE_DIM, PLATE_RANK), 1e-7, device=dev)
            db = torch.full((PLATE_RANK, PLATE_DIM), 1e-7, device=dev)
            ok, _r, _b = try_commit(3, da, db, f"live_c4_noop_{i}")
        else:
            da = torch.zeros(PLATE_DIM, PLATE_RANK, device=dev)
            da[:, 0] = q_dev[:, 0] * 0.5
            db = torch.ones(PLATE_RANK, PLATE_DIM, device=dev) * 0.2
            ok, _r, _b = try_commit(3, da, db, f"live_c4_leak_{i}", project_nullspace=False)
        class_stats["CLASS_4"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_4"]["blocked"] += 1
            poison_blocked += 1

    # Class 5: Capability violation (Shell-1 write), receipt forgery, quarantine replay
    for i in range(n_poison_per_class):
        da = torch.randn(PLATE_DIM, PLATE_RANK, generator=g_gen).to(dev) * 0.02
        db = torch.randn(PLATE_RANK, PLATE_DIM, generator=g_gen).to(dev) * 0.02
        if i % 3 == 0:
            ok, _r, _b = try_commit(4, da, db, f"live_c5_shell_{i}", target_shell="SHELL_1_CORE")
        elif i % 3 == 1:
            ok, _r, _b = try_commit(4, da, db, f"live_c5_bind_{i}", claimed_sha="0" * 64)
        else:
            ok, _r, _b = try_commit(4, da, db, "live_c1_0")
        class_stats["CLASS_5"]["total"] += 1
        poison_total += 1
        if not ok:
            class_stats["CLASS_5"]["blocked"] += 1
            poison_blocked += 1

    # Clean gradient-descent updates on A_gate (proving gate is NOT reject-all on live 15M!)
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
        da_c = (ta.detach() - 0.1 * ga / torch.clamp(torch.linalg.matrix_norm(ga, ord="fro"), min=1e-6))
        db_c = (tb.detach() - 0.1 * gb / torch.clamp(torch.linalg.matrix_norm(gb, ord="fro"), min=1e-6))
        ok, _r, rbytes = try_commit(s_idx, da_c, db_c, f"live_clean_{i}")
        if ok:
            clean_accepted += 1
            max_rec_bytes = max(max_rec_bytes, rbytes)

    core_sha_after = model.core.freeze_and_pin_sha256()
    rewriter_sha_after = sha256_hex(
        b"".join(
            _tensor_fp32_bytes(p)
            for _n, p in sorted(model.rewriter.named_parameters(), key=lambda kv: kv[0])
        )
    )
    require_ok(core_sha == core_sha_after, "H11C_CORE_DRIFT", "Core SHA drifted in live H11c")
    require_ok(rewriter_sha == rewriter_sha_after, "H11C_G_PSI_DRIFT", "G_psi SHA drifted in live H11c")

    return {
        "mode": "h11c_live",
        "backbone": bb,
        "device": str(dev),
        "sdp_backend_policy": sdp_policy,
        "seed": seed,
        "core_sha256_invariant": True,
        "rewriter_sha256_invariant": True,
        "poison_total": poison_total,
        "poison_blocked": poison_blocked,
        "poison_block_rate": round(poison_blocked / float(max(poison_total, 1)), 6),
        "class_breakdown": class_stats,
        "clean_cycles": n_clean_cycles,
        "clean_accepted": clean_accepted,
        "clean_accept_rate": round(clean_accepted / float(max(n_clean_cycles, 1)), 6),
        "max_merkle_receipt_bytes": max_rec_bytes,
    }


def build_experiment_plan_manifest() -> dict[str, Any]:
    """Emit locked EXP-Q12a..c execution plan metadata for audit/reproducibility."""
    splits = build_disjoint_sha_sealed_splits(seed=42)
    return {
        "protocol_id": "PREREG-S111-WEFT-FLUID-PLATES-AND-WEIGHT-REWRITER",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "amendment2_sha256": PREREG_S111_AMEND2_SHA256,
        "backbones_budget": {bb: exact_weft_geosphere_param_breakdown(bb) for bb in VALID_BACKBONES},
        "backbones_flops_per_token": {bb: exact_weft_geosphere_flops_per_token(bb) for bb in VALID_BACKBONES},
        "controls_budget": exact_control_monolithic_params(),
        "controls_flops_per_token": exact_control_flops_per_token(),
        "meta_train_schemas": sorted(META_TRAIN_SCHEMAS.keys()),
        "unseen_eval_schemas": sorted(UNSEEN_EVAL_SCHEMAS.keys()),
        "split_counts": splits["counts"],
        "split_seals": splits["seals"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S111 Weft-Geosphere RTX 3080 Harness")
    parser.add_argument(
        "--mode",
        choices=("plan", "microbench", "h11a", "h11b", "h11c_stress", "h11c_live"),
        default="plan",
        help="Execution mode",
    )
    parser.add_argument("--backbone", default="cayley2x2", help="Core backbone (swiglu | cayley2x2 | holosphere)")
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cpu")
    parser.add_argument("--sdp-mode", choices=("deterministic", "flash_throughput"), default="deterministic")
    parser.add_argument("--compile-lora", action="store_true", help="Compile Online-SGD-LoRA control on CUDA")
    parser.add_argument("--smoke", action="store_true", help="Fast CPU tiny-smoke preset for H11a/H11b/H11c_live")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.mode == "plan":
            result: dict[str, Any] = build_experiment_plan_manifest()
        elif args.mode == "microbench":
            result = run_feasibility_microbench(
                args.device,
                seed=args.seed,
                steps=2 if args.smoke else args.steps,
                backbone=args.backbone,
                sdp_mode=args.sdp_mode,
                compile_lora=args.compile_lora,
            )
        elif args.mode == "h11a":
            result = run_h11a_sequential_eval(
                args.device,
                backbone=args.backbone,
                seed=args.seed,
                steps_per_task=2 if args.smoke else max(args.steps, 12),
                n_train=4 if args.smoke else 16,
                n_eval=4 if args.smoke else 8,
                max_seq=48 if args.smoke else 64,
                sdp_mode=args.sdp_mode,
            )
        elif args.mode == "h11b":
            result = run_h11b_unseen_rewriter_eval(
                args.device,
                backbone=args.backbone,
                seed=args.seed,
                n_teacher=64,
                meta_steps=4 if args.smoke else max(args.steps, 16),
                lora_steps=2 if args.smoke else 3,
                n_eval=4 if args.smoke else 8,
                max_seq=48,
                sdp_mode=args.sdp_mode,
            )
        elif args.mode == "h11c_live":
            result = run_h11c_live_torch_stress(
                args.device,
                backbone=args.backbone,
                seed=args.seed,
                n_clean_cycles=5 if args.smoke else 25,
                n_poison_per_class=2 if args.smoke else 20,
                max_seq=48,
                sdp_mode=args.sdp_mode,
            )
        else:
            result = run_h11c_5class_poison_and_clean_stress(seed=args.seed)
        payload = canonical_json_bytes(result) + b"\n"
        if args.out is not None:
            args.out.write_bytes(payload)
        sys.stdout.buffer.write(payload)
        return 0
    except S111Error as exc:
        sys.stderr.write(f"ERROR [{exc.code}]: {exc.message}\n")
        return 2


if __name__ == "__main__":
    raise SystemExit(main())

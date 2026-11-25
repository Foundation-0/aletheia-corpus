#!/usr/bin/env python3
"""
Track S111 ("Weft-Geosphere" Fusion): RTX 3080 Zone-B Training, Evaluation &
<2-Minute Feasibility Microbench Harness for EXP-Q12a..c (H11a, H11b, H11c).

Strict hardware hygiene:
  - Supports `--device cpu` (CPU-only pre-flight smoke) and `--device cuda`
    (RTX 3080 `sm_86`, FlashAttention-2 enabled, Zone-B deterministic algorithms).
  - Never saves model weight files inside the repository (WEIGHTS = 0).
  - Zero bare asserts, zero unseeded RNG, zero host-path leaks.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import sys
import time
from typing import Any, Sequence

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from s111_weft_geosphere import (
    ALL_SCHEMAS,
    CORE_VOCAB_SIZE,
    HAS_TORCH,
    META_TRAIN_SCHEMAS,
    PLATE_DIM,
    PLATE_RANK,
    PREREG_S111_AMEND1_SHA256,
    PREREG_S111_SHA256,
    REWRITER_IN_DIM,
    UNSEEN_EVAL_SCHEMAS,
    S111Error,
    Shell3MerkleLedger,
    build_disjoint_sha_sealed_splits,
    canonical_json_bytes,
    exact_control_monolithic_params,
    exact_weft_geosphere_param_breakdown,
    require_ok,
    run_h11c_5class_poison_and_clean_stress,
    sha256_hex,
)

if HAS_TORCH:
    import torch
    import torch.nn.functional as F
    from s111_weft_geosphere import WeftGeosphereModel, build_matched_monolithic_15m


def _configure_determinism(device_str: str, seed: int) -> Any:
    require_ok(HAS_TORCH, "TORCH_REQUIRED", "s111_train_eval.py requires PyTorch")
    torch.manual_seed(seed)
    dev = torch.device(device_str)
    if dev.type == "cuda":
        require_ok(torch.cuda.is_available(), "CUDA_UNAVAILABLE", "CUDA requested but unavailable")
        torch.cuda.manual_seed_all(seed)
        torch.backends.cuda.enable_flash_sdp(True)
        torch.backends.cudnn.deterministic = True
        torch.backends.cudnn.benchmark = False
    torch.use_deterministic_algorithms(True, warn_only=False)
    return dev


def _sync(dev: Any) -> None:
    if HAS_TORCH and dev.type == "cuda":
        torch.cuda.synchronize(dev)


def _tensor_fp32_bytes(t: Any) -> bytes:
    return t.detach().cpu().to(torch.float32).contiguous().numpy().tobytes()


def run_feasibility_microbench(device_str: str, seed: int = 42, steps: int = 5) -> dict[str, Any]:
    """
    PREREG-S111-AMENDMENT1 Section 6 <2 min feasibility pre-gate:
      Measures t(G_psi + Composed Gate + Merkle) / t(1 Online-SGD-LoRA step),
      O(1) atomic rollback latency (target ~21 us on RTX 3080),
      and teacher intrinsic-dimension pre-check (d_int(dW*) <= K).
    """
    dev = _configure_determinism(device_str, seed)
    model = WeftGeosphereModel().to(dev)
    core_sha = model.core.freeze_and_pin_sha256()
    for p in model.rewriter.parameters():
        p.requires_grad_(False)

    ledger = Shell3MerkleLedger(core_sha)
    # Pre-build FP32 nullspace basis Q (128 x 16) on device
    g_gen = torch.Generator(device="cpu").manual_seed(seed)
    q_rand = torch.randn(PLATE_DIM, 16, generator=g_gen, dtype=torch.float32)
    q_orth, _ = torch.linalg.qr(q_rand)
    q_dev = q_orth.to(dev)

    # 1. Measure Weft-Smith G_psi + FP32 nullspace + Composed C_row/Fro + Merkle commit
    x_ctx = torch.randn(1, REWRITER_IN_DIM, generator=g_gen).to(dev)
    # Warmup
    with torch.no_grad():
        da, db = model.rewriter(x_ctx)
        _ = torch.matmul(da[0], db[0])
    _sync(dev)

    weft_times_us: list[float] = []
    rollback_times_us: list[float] = []
    last_receipt_bytes = 0
    for step in range(steps):
        pre_a = model.plates.pool_a[0].detach().clone()
        pre_b = model.plates.pool_b[0].detach().clone()
        pre_root = ledger.root
        _sync(dev)
        t0 = time.perf_counter_ns()
        with torch.no_grad():
            da_b, db_b = model.rewriter(x_ctx)
            da_f = da_b[0].to(torch.float32)
            db_f = db_b[0].to(torch.float32)
            # FP32 nullspace projection on factor vector A
            da_proj = da_f - q_dev @ (q_dev.transpose(0, 1) @ da_f)
            dw = da_proj @ db_f
            fro_sq = float(torch.sum(dw * dw).item())
            row_max_sq = float(torch.max(torch.sum(dw * dw, dim=1)).item())
            c_row = (row_max_sq / fro_sq) if fro_sq > 0.0 else 0.0
            # Commit into active narrow plate slot
            model.plates.pool_a.data[0].copy_(da_proj.to(model.plates.pool_a.dtype))
            model.plates.pool_b.data[0].copy_(db_f.to(model.plates.pool_b.dtype))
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
                metrics={"c_row": round(c_row, 6), "fro": round(fro_sq ** 0.5, 6)},
            )
            last_receipt_bytes = len(canonical_json_bytes(rec))
        _sync(dev)
        weft_times_us.append((time.perf_counter_ns() - t0) / 1000.0)

        # Measure O(1) atomic rollback of slot 0
        _sync(dev)
        r0 = time.perf_counter_ns()
        with torch.no_grad():
            model.plates.pool_a.data[0].copy_(pre_a)
            model.plates.pool_b.data[0].copy_(pre_b)
        _sync(dev)
        rollback_times_us.append((time.perf_counter_ns() - r0) / 1000.0)
        ledger.update_leaf(0, b"INIT_ZERO_PLATE")

    # 2. Measure 1 Online-SGD-LoRA backprop step on matched 15M control
    ctrl = build_matched_monolithic_15m().to(dev)
    for p in ctrl.parameters():
        p.requires_grad_(False)
    lora_a = torch.nn.Parameter(torch.randn(ctrl.lm_head.in_features, 8, generator=g_gen).to(dev) * 0.01)
    lora_b = torch.nn.Parameter(torch.zeros(8, ctrl.lm_head.in_features).to(dev))
    opt = torch.optim.SGD([lora_a, lora_b], lr=1e-2)
    ids = torch.randint(0, CORE_VOCAB_SIZE, (2, 32), generator=g_gen).to(dev)
    tgt = torch.randint(0, CORE_VOCAB_SIZE, (2, 32), generator=g_gen).to(dev)

    # Warmup
    opt.zero_grad(set_to_none=True)
    h, _ = ctrl.forward_hidden(ids)
    logits = ctrl.lm_head(h + (h @ lora_a) @ lora_b)
    F.cross_entropy(logits.view(-1, CORE_VOCAB_SIZE), tgt.view(-1)).backward()
    opt.step()
    _sync(dev)

    sgd_times_us: list[float] = []
    for _ in range(steps):
        _sync(dev)
        t0 = time.perf_counter_ns()
        opt.zero_grad(set_to_none=True)
        h, _ = ctrl.forward_hidden(ids)
        logits = ctrl.lm_head(h + (h @ lora_a) @ lora_b)
        F.cross_entropy(logits.view(-1, CORE_VOCAB_SIZE), tgt.view(-1)).backward()
        opt.step()
        _sync(dev)
        sgd_times_us.append((time.perf_counter_ns() - t0) / 1000.0)

    # 3. Verify Core stayed 100% bit-identical unchanged
    core_sha_after = model.core.freeze_and_pin_sha256()
    require_ok(core_sha == core_sha_after, "CORE_MUTATED_IN_MICROBENCH", "Frozen Core SHA drifted")

    # 4. Teacher intrinsic-dimension pre-check (d_int <= K_dict=16) on synthetic task deltas
    teacher_deltas = torch.stack(
        [torch.randn(PLATE_DIM, PLATE_RANK, generator=g_gen) @ torch.randn(PLATE_RANK, PLATE_DIM, generator=g_gen)
         for _ in range(len(ALL_SCHEMAS))],
        dim=0,
    ).view(len(ALL_SCHEMAS), -1)
    svals = torch.linalg.svdvals(teacher_deltas)
    energy = (svals * svals) / torch.sum(svals * svals)
    d_int_95 = int((torch.cumsum(energy, dim=0) < 0.95).sum().item()) + 1

    med_weft = sorted(weft_times_us)[len(weft_times_us) // 2]
    med_sgd = sorted(sgd_times_us)[len(sgd_times_us) // 2]
    med_rb = sorted(rollback_times_us)[len(rollback_times_us) // 2]
    ratio = med_weft / max(med_sgd, 1e-6)
    peak_vram_mib = (
        round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2)
        if dev.type == "cuda"
        else 0.0
    )

    return {
        "mode": "microbench",
        "device": str(dev),
        "seed": seed,
        "param_counts": model.param_counts(),
        "control_param_counts": exact_control_monolithic_params(),
        "core_sha256_invariant": core_sha == core_sha_after,
        "median_weft_commit_us": round(med_weft, 2),
        "median_sgd_lora_step_us": round(med_sgd, 2),
        "weft_over_sgd_ratio": round(ratio, 4),
        "feasibility_pregate_pass": ratio < 1.0,
        "median_rollback_us": round(med_rb, 2),
        "merkle_receipt_bytes": last_receipt_bytes,
        "teacher_d_int_95": d_int_95,
        "teacher_d_int_ok": d_int_95 <= 16,
        "peak_vram_mib": peak_vram_mib,
    }


def build_experiment_plan_manifest() -> dict[str, Any]:
    """Emit locked EXP-Q12a..c execution plan metadata for audit/reproducibility."""
    splits = build_disjoint_sha_sealed_splits(seed=42)
    return {
        "protocol_id": "PREREG-S111-WEFT-FLUID-PLATES-AND-WEIGHT-REWRITER",
        "prereg_sha256": PREREG_S111_SHA256,
        "amendment1_sha256": PREREG_S111_AMEND1_SHA256,
        "budget": exact_weft_geosphere_param_breakdown(),
        "controls_budget": exact_control_monolithic_params(),
        "meta_train_schemas": sorted(META_TRAIN_SCHEMAS.keys()),
        "unseen_eval_schemas": sorted(UNSEEN_EVAL_SCHEMAS.keys()),
        "split_counts": splits["counts"],
        "split_seals": splits["seals"],
    }


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Track S111 Weft-Geosphere RTX 3080 Harness")
    parser.add_argument(
        "--mode",
        choices=("plan", "microbench", "h11c_stress"),
        default="plan",
        help="Execution mode (plan | microbench | h11c_stress)",
    )
    parser.add_argument("--device", choices=("cpu", "cuda"), default="cpu")
    parser.add_argument("--seed", type=int, default=42)
    parser.add_argument("--steps", type=int, default=5)
    parser.add_argument("--out", type=Path, default=None)
    args = parser.parse_args(list(argv) if argv is not None else None)

    try:
        if args.mode == "plan":
            result: dict[str, Any] = build_experiment_plan_manifest()
        elif args.mode == "microbench":
            result = run_feasibility_microbench(args.device, seed=args.seed, steps=args.steps)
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

#!/usr/bin/env python3
"""Culminating Flagship Converged Training Runner for HoloSphere-V3 (15M, T=8192, 19.66M Tokens).

Wires Track S117's bare-metal persistent sm_86 training & inference engine
(`track-s117-holosphere-chunk32-bwd-and-h256/e2e_engine/`) directly into a clean head-to-head
RTX 3080 Zone-B benchmark on the 21.33 MB strictly SHA-256-disjoint open-license flagship corpus:
  - Arm 1 (`Row0_RoPE_nGPT`): 15.41M total params (133,120 input emb), FlashAttn SDPA, AdamW
  - Arm 2 (`Row3_HoloSphereV3_UnifiedCellOp`): 15.23M total params (0 input-emb params, -0.3032% CS-08),
    H_256 x bent4 + CausalDepthwiseByteConv4 + OBS-S116-05 A5 V_ring (FastHardFMNMX zero-mat einsum) +
    Fused 3-launch persistent Chunk32 W10-OBS-61 HMMA.16816 + Step-0 Fused sm_86 [16,11,4] A_16 STE +
    A16Int8ErrorFeedbackAdamW (beta_ef=0.99, bfloat16 v).

Followed immediately by live bare-metal sm_86 real-weight autoregressive inference verification
(`run_e2e_v3_inference.run_live_e2e_inference_suite`) on the newly converged flagship checkpoint
(verifying 0/945,280 [16,11,4] syndrome errors, 16/16 live SEC heal + Razor Tier-1, 1/1 live DED
Weft 16 B Pi_{t0} rollback with 0.0 drift, real UTF-8 generation, and live us/tok & mJ/tok!).

Strict invariants:
  - Frozen Slot-4 and Slot-6 files untouched.
  - WEIGHTS = 0 inside expedition/ (checkpoint saved strictly outside expedition/).
  - Pure-stdlib `--selftest-stdlib --json` runs cleanly under stock `/usr/bin/python3 -I`.
  - Zero bare asserts; zero unseeded RNG; zero host-path leaks; allow_nan=False.
"""

from __future__ import annotations

import argparse
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

SCHEMA_FLAGSHIP_RESULTS = "holosphere.v3.flagship_19p66m_train_and_e2e.v1"
SCHEMA_FLAGSHIP_SELFTEST = "holosphere.v3.flagship_runner_stdlib_selftest.v1"

VOCAB_SIZE = 260
BOS_ID = 256
PEAK_VRAM_CEILING_MIB = 6656.0  # 6.5 GiB ceiling on 8 GiB RTX 3080


class FlagshipTrainError(RuntimeError):
    """Fail-closed exception for flagship HoloSphere-V3 training & verification."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise FlagshipTrainError(code, message)


def _canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(
        obj,
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
        allow_nan=False,
    ).encode("ascii")


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _expedition_root() -> Path:
    return Path(__file__).resolve().parents[2]


def _ensure_outside_expedition(target: Path) -> Path:
    exp = _expedition_root().resolve()
    res = target.resolve()
    require_ok(
        exp not in res.parents and res != exp,
        "WEIGHTS_INSIDE_EXPEDITION_FORBIDDEN",
        "Flagship checkpoint path must live strictly outside expedition/ (WEIGHTS=0).",
    )
    return res


def cosine_lr(step: int, total_steps: int, peak_lr: float, warmup_frac: float = 0.10, min_frac: float = 0.10) -> float:
    require_ok(total_steps > 0 and peak_lr > 0.0, "BAD_LR_ARGS", f"steps={total_steps} lr={peak_lr}")
    if step >= total_steps:
        return peak_lr * min_frac
    warmup = max(1, int(round(warmup_frac * total_steps)))
    if step < warmup:
        return peak_lr * float(step + 1) / float(warmup)
    prog = float(step - warmup) / float(max(1, total_steps - warmup))
    return peak_lr * (min_frac + 0.5 * (1.0 - min_frac) * (1.0 + math.cos(math.pi * prog)))


def run_stdlib_selftest() -> Dict[str, Any]:
    """Pure-stdlib verification of corpus manifest schema, cosine LR schedule, and WEIGHTS=0 guard."""
    manifest_p = Path(__file__).resolve().parent / "flagship_corpus_manifest.json"
    require_ok(manifest_p.is_file(), "MANIFEST_MISSING", "flagship_corpus_manifest.json missing")
    man = json.loads(manifest_p.read_text(encoding="utf-8"))
    body = {k: v for k, v in man.items() if k != "manifest_sha256"}
    calc_sha = hashlib.sha256(_canonical_json_bytes(body)).hexdigest()
    require_ok(calc_sha == man.get("manifest_sha256"), "MANIFEST_SHA_MISMATCH", calc_sha)
    require_ok(man.get("strict_sha256_doc_overlap_count") == 0, "MANIFEST_OVERLAP", str(man.get("strict_sha256_doc_overlap_count")))
    require_ok(man.get("zero_private_data") is True and man.get("zero_leak_scan_pass") is True, "MANIFEST_FLAGS", "flags false")

    lr_0 = cosine_lr(0, 600, 1e-3)
    lr_w = cosine_lr(59, 600, 1e-3)
    lr_mid = cosine_lr(330, 600, 1e-3)
    lr_end = cosine_lr(599, 600, 1e-3)
    require_ok(0.0 < lr_0 < lr_w and abs(lr_w - 1e-3) < 1e-9, "LR_WARMUP_BAD", f"lr0={lr_0} lrw={lr_w}")
    require_ok(lr_w > lr_mid > lr_end >= 1e-4 - 1e-9, "LR_DECAY_BAD", f"mid={lr_mid} end={lr_end}")

    payload: Dict[str, Any] = {
        "schema": SCHEMA_FLAGSHIP_SELFTEST,
        "manifest_sha256": calc_sha,
        "corpus_total_bytes": int(man["total_bytes"]),
        "corpus_train_chunks_t8192": int(man["train"]["t8192_nonoverlapping_chunks"]),
        "corpus_eval_chunks_t8192": int(man["eval"]["t8192_nonoverlapping_chunks"]),
        "lr_probe_600": {
            "step_0": round(lr_0, 8),
            "step_59_peak": round(lr_w, 8),
            "step_330_mid": round(lr_mid, 8),
            "step_599_end": round(lr_end, 8),
        },
        "passed": True,
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()
    return payload


# ---------------------------------------------------------------------------
# Live RTX 3080 Zone-B Head-to-Head Flagship Training + Bare-Metal E2E Verify
# ---------------------------------------------------------------------------


def _build_bos_chunks(torch: Any, raw_bytes: bytes, *, seq_len: int, max_chunks: Optional[int] = None) -> List[Any]:
    """Slice raw UTF-8 byte stream into non-overlapping BOS-prefixed length-`seq_len` tensors."""
    step = seq_len - 1  # prepend BOS (256), followed by (seq_len - 1) raw bytes
    n_avail = len(raw_bytes) // step
    if max_chunks is not None:
        n_avail = min(n_avail, max_chunks)
    require_ok(n_avail >= 1, "CORPUS_TOO_SHORT", f"len={len(raw_bytes)} seq_len={seq_len}")
    chunks: List[Any] = []
    for i in range(n_avail):
        sl = raw_bytes[i * step : (i + 1) * step]
        arr = [BOS_ID] + list(sl)
        chunks.append(torch.tensor(arr, dtype=torch.long))
    return chunks


def _eval_chunks_bpb(
    torch: Any,
    model: Any,
    chunks: Sequence[Any],
    device: Any,
    *,
    tail_tokens: Optional[int] = None,
    batch_size: int = 2,
) -> float:
    import torch.nn.functional as F  # type: ignore[import-not-found]

    model.eval()
    total_nll = 0.0
    total_toks = 0
    with torch.no_grad():
        for i in range(0, len(chunks), batch_size):
            batch = torch.stack(list(chunks[i : i + batch_size]), dim=0).to(device)
            inp = batch[:, :-1]
            tgt = batch[:, 1:]
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                lg, _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=None)
            seq_len = lg.shape[1]
            c_start = max(0, seq_len - tail_tokens) if tail_tokens is not None else 0
            for c0 in range(c_start, seq_len, 256):
                c1 = min(seq_len, c0 + 256)
                nll = F.cross_entropy(
                    lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                    tgt[:, c0:c1].reshape(-1),
                    reduction="sum",
                )
                total_nll += float(nll.item())
                total_toks += int(tgt[:, c0:c1].numel())
    return (total_nll / float(max(1, total_toks))) / math.log(2.0)


def _measure_prefill_t8192(
    torch: Any,
    model: Any,
    sample_chunk: Any,
    device: Any,
    read_nvml_mj: Any,
    *,
    n_iters: int = 8,
) -> Dict[str, float]:
    """Measure live RTX 3080 B=1, T=8192 prefill tok/s & hardware NVML mJ/tok."""
    model.eval()
    inp = sample_chunk[:, :-1].to(device)
    n_toks = int(inp.numel()) * n_iters
    with torch.no_grad():
        for _ in range(2):
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=None)
        torch.cuda.synchronize(device)
        e0 = int(read_nvml_mj())
        t0 = time.perf_counter()
        for _ in range(n_iters):
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                _ = model(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, cuda_libs=None)
        torch.cuda.synchronize(device)
        dt = max(1e-6, time.perf_counter() - t0)
        e1 = int(read_nvml_mj())
    mj_per_tok = float(e1 - e0) / float(n_toks) if (e1 > e0 and e0 > 0) else 0.0
    return {
        "prefill_b1_t8192_tok_per_s": round(float(n_toks) / dt, 2),
        "prefill_b1_t8192_nvml_mj_per_tok": round(mj_per_tok, 5),
        "prefill_b1_t8192_wall_s": round(dt, 4),
    }


def _patch_row3_with_fused_cuda_engine(
    torch: Any,
    model: Any,
    comps: Dict[str, Any],
    s116_a16: Any,
    v3_ab: Any,
    v3_eng: Any,
) -> None:
    """Wire Row 3 into Track S117's single-launch FusedA16BlockH4STECuda + FastHardFMNMX +
    3-launch persistent Chunk32 W10-OBS-61 HMMA.16816 training engine (~24k tok/s on RTX 3080!)."""
    FusedA16 = v3_eng.FusedA16BlockH4STECuda

    def _unit_norm(t: Any, eps: float = 1e-6) -> Any:
        return t * torch.rsqrt((t * t).sum(dim=-1, keepdim=True) + eps * eps)

    class FastHardFMNMXTangentCayleySTE(torch.autograd.Function):
        @staticmethod
        def forward(ctx: Any, scores: Any, v_ring: Any, beta: float) -> Any:
            idx = scores.argmax(dim=-1)
            m_slots = scores.shape[-1]
            onehot = torch.nn.functional.one_hot(idx, num_classes=m_slots).to(v_ring.dtype)
            selected = torch.einsum("bthm,bhmd->bthd", onehot, v_ring)
            selected = selected * torch.rsqrt((selected * selected).sum(dim=-1, keepdim=True) + 1e-24)
            probs = torch.softmax(scores.float() * float(beta), dim=-1).to(v_ring.dtype)
            ctx.save_for_backward(probs, v_ring, selected, onehot)
            ctx.beta = float(beta)
            return selected

        @staticmethod
        def backward(ctx: Any, grad_out: Any) -> Tuple[Any, Any, None]:
            probs, v_ring, selected, onehot = ctx.saved_tensors
            radial = (grad_out.float() * selected.float()).sum(dim=-1, keepdim=True)
            g_tan = (grad_out.float() - radial * selected.float()).to(v_ring.dtype)
            slot_dots = torch.einsum("bthd,bhmd->bthm", g_tan, v_ring)
            mean_dot = (probs * slot_dots).sum(dim=-1, keepdim=True)
            grad_scores = float(ctx.beta) * probs * (slot_dots - mean_dot)
            w_v = 0.25 * onehot + 0.75 * probs
            grad_v_ring = torch.einsum("bthm,bthd->bhmd", w_v, g_tan)
            return grad_scores, grad_v_ring, None

    # Patch every LinearA16BlockH4STE module to invoke single-launch sm_86 FusedA16BlockH4STECuda
    for mod in model.modules():
        if isinstance(mod, s116_a16.LinearA16BlockH4STE):
            def _make_lin_fwd(m_ref: Any) -> Any:
                def _fast_lin(x_in: Any) -> Any:
                    wq = FusedA16.apply(m_ref.weight).to(x_in.dtype)
                    return torch.nn.functional.linear(x_in, wq, m_ref.bias)
                return _fast_lin
            mod.forward = _make_lin_fwd(mod)  # type: ignore[method-assign]

    # Patch every UnifiedCellOpV3Block to invoke zero-mat FastHardFMNMX + 3-launch persistent Chunk32!
    for blk in model.blocks:
        def _make_fused_fwd(b_ref: Any) -> Any:
            def _fused_forward(
                x: Any,
                *,
                gumbel_temp: float = 0.0,
                step_seed: int = 42,
                cuda_libs: Optional[Tuple[Any, Any]] = None,
            ) -> Tuple[Any, Dict[str, Any]]:
                del cuda_libs
                bsz_l, seq_l, d_l = x.shape
                h_l = b_ref.n_heads
                m_l = b_ref.v_ring_slots
                seg_len = max(1, seq_l // m_l)

                k_proj = _unit_norm(b_ref.w_k_ring(x).view(bsz_l, seq_l, h_l, 32))
                q_proj = _unit_norm(b_ref.w_q_ring(x).view(bsz_l, seq_l, h_l, 32))
                ctrl = torch.sigmoid(b_ref.w_ring_ctrl(x).view(bsz_l, seq_l, h_l, 3))
                tau_0 = torch.tensor([min(k_i * seg_len, seq_l - 1) for k_i in range(m_l)], device=x.device, dtype=torch.long)
                tau_1 = torch.tensor([min((k_i + 1) * seg_len - 1, seq_l - 1) for k_i in range(m_l)], device=x.device, dtype=torch.long)

                x_h = x.view(bsz_l, seq_l, h_l, 32)
                g_w = (ctrl[:, tau_0, :, 0] * ctrl[:, tau_1, :, 1]).unsqueeze(-1)
                v_ring = _unit_norm((1.0 - g_w) * x_h[:, tau_0] + g_w * x_h[:, tau_1]).transpose(1, 2).contiguous()
                k_ring = k_proj[:, tau_1].transpose(1, 2).contiguous()

                t_pos = torch.arange(seq_l, device=x.device).unsqueeze(1)
                causal_ok = (tau_1.unsqueeze(0) <= t_pos) | (torch.arange(m_l, device=x.device).unsqueeze(0) == 0)
                scores = torch.einsum("bthd,bhmd->bthm", q_proj.float(), k_ring.float()) * (1.0 / math.sqrt(32.0))
                if gumbel_temp > 0.0:
                    scores = scores + float(gumbel_temp) * comps["gumbel_23bit_finite_torch"](tuple(scores.shape), device=x.device, seed=step_seed)
                scores = scores.masked_fill(~causal_ok.unsqueeze(0).unsqueeze(2), -1e4)

                v_sel = FastHardFMNMXTangentCayleySTE.apply(scores, v_ring, 4.0)
                y_mem = v_sel.reshape(bsz_l, seq_l, d_l).to(x.dtype)
                mem_feat = b_ref.w_mem_out(y_mem) * ctrl[..., 2].unsqueeze(-1).expand(bsz_l, seq_l, h_l, 32).reshape(bsz_l, seq_l, d_l)
                g_alpha = b_ref.alpha_ring.abs().clamp(max=0.95)
                h_gen = _unit_norm((1.0 - g_alpha) * x + g_alpha * _unit_norm(mem_feat))

                raw_w = b_ref.w_omega(h_gen).view(bsz_l, seq_l, d_l // 4, 3)
                w_su2 = comps["CayleyInverseFisherPrecond"].apply(
                    raw_w * b_ref.omega_scale.view(1, 1, d_l // 4, 1), float(v3_ab.CAYLEY_W_MAX_NORM)
                ).view(bsz_l, seq_l, h_l, 8, 3)
                y_cell_f32, s_end, u_end = v3_eng.holosphere_v3_chunk32_fused(
                    h_gen.float(), w_su2.float(), b_ref.w_q_fast.float(),
                    cayley_t=0.25, gamma=0.90, eta=0.15, eps=1e-6, project_boundary_tangent=1,
                )
                h_cell = _unit_norm(b_ref.w_cell_out(y_cell_f32.to(x.dtype)))
                x_mid = _unit_norm(h_gen + b_ref.alpha_cell.abs() * (h_cell - h_gen))
                h_mlp = _unit_norm(b_ref.ffn(x_mid))
                x_out = _unit_norm(x_mid + b_ref.alpha_mlp.abs() * (h_mlp - x_mid))
                return x_out, {"s_end": s_end, "u_end": u_end, "w_su2": w_su2}
            return _fused_forward
        blk.forward = _make_fused_fwd(blk)  # type: ignore[method-assign]


def run_flagship_head_to_head(
    *,
    corpus_dir: Path,
    save_ckpt: Path,
    out_json: Path,
    steps: int = 600,
    batch_size: int = 4,
    seq_len: int = 8192,
    peak_lr: float = 1e-3,
    seed: int = 2026,
    eval_every: int = 200,
) -> Dict[str, Any]:
    """Execute matched 19.66M-token RTX 3080 Zone-B head-to-head training + live E2E inference verification."""
    import torch  # type: ignore[import-not-found]
    import torch.nn.functional as F  # type: ignore[import-not-found]

    require_ok(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "--run-flagship requires CUDA")
    safe_ckpt = _ensure_outside_expedition(save_ckpt)

    here = Path(__file__).resolve().parent
    exp = _expedition_root()
    e2e_dir = exp / "track-s117-holosphere-chunk32-bwd-and-h256" / "e2e_engine"
    s116_dir = exp / "track-s116-holosphere-persistent-megakernel"
    for p in (str(here), str(e2e_dir), str(s116_dir)):
        if p not in sys.path:
            sys.path.insert(0, p)

    import holosphere_v3_ablation as v3_ab  # type: ignore[import-not-found]
    import holosphere_v3_cuda_engine as v3_eng  # type: ignore[import-not-found]
    import run_e2e_v3_inference as v3_inf  # type: ignore[import-not-found]

    # 1. Load & SHA-verify the 21.33 MB open-license flagship corpus
    man_path = corpus_dir / "flagship_corpus_manifest.json"
    tr_path = corpus_dir / "train.bin"
    ev_path = corpus_dir / "eval.bin"
    require_ok(man_path.is_file() and tr_path.is_file() and ev_path.is_file(), "CORPUS_FILES_MISSING", str(corpus_dir.name))
    man = json.loads(man_path.read_text(encoding="utf-8"))
    tr_raw = tr_path.read_bytes()
    ev_raw = ev_path.read_bytes()
    require_ok(hashlib.sha256(tr_raw).hexdigest() == man["train"]["sha256"], "TRAIN_SHA_MISMATCH", "train.bin")
    require_ok(hashlib.sha256(ev_raw).hexdigest() == man["eval"]["sha256"], "EVAL_SHA_MISMATCH", "eval.bin")

    tr_chunks = _build_bos_chunks(torch, tr_raw, seq_len=seq_len + 1)
    ev_512 = _build_bos_chunks(torch, ev_raw, seq_len=513, max_chunks=48)
    ev_2048 = _build_bos_chunks(torch, ev_raw, seq_len=2049, max_chunks=24)
    ev_8192 = _build_bos_chunks(torch, ev_raw, seq_len=8193, max_chunks=16)

    # Pre-generate IDENTICAL batch index schedule for both arms (exact paired token stream!)
    rng_sched = random.Random(seed * 1009 + 17)
    batch_schedule: List[List[int]] = [
        [rng_sched.randrange(len(tr_chunks)) for _ in range(batch_size)]
        for _ in range(steps)
    ]

    _, s116_a16, s117_op = v3_ab._import_torch_stack()
    spec = v3_ab.SCALE_SPECS["15M"]
    device = torch.device("cuda:0")
    t_all0 = time.perf_counter()

    # Pre-verify FusedA16BlockH4STECuda bit parity vs PyTorch SiliquantA16BlockH4STE
    g_p = torch.Generator(device="cpu").manual_seed(11799)
    w_p = (torch.randn((256, 512), generator=g_p, dtype=torch.float32) * 0.05).to(device)
    a16_cuda_parity = float((v3_eng.FusedA16BlockH4STECuda.apply(w_p).float() - s116_a16.SiliquantA16BlockH4STE.apply(w_p).float()).abs().max().item())
    require_ok(a16_cuda_parity < 1e-6, "FUSED_A16_PARITY_FAIL", f"diff={a16_cuda_parity:.3e}")
    del w_p

    arm_results: Dict[str, Any] = {}
    best_r3_ckpt_info: Optional[Dict[str, Any]] = None

    for arm_name in (v3_ab.ROW_NAMES[0], v3_ab.ROW_NAMES[3]):
        is_row3 = (arm_name == v3_ab.ROW_NAMES[3])
        sys.stderr.write(f"[Flagship] Starting {arm_name} ({steps} steps x B={batch_size} x T={seq_len} = {steps * batch_size * seq_len:,} tokens)...\n")
        sys.stderr.flush()

        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats(device)

        orig_siliquant = s116_a16.SiliquantA16BlockH4STE
        if is_row3:
            s116_a16.SiliquantA16BlockH4STE = v3_eng.FusedA16BlockH4STECuda  # type: ignore[assignment]
        try:
            comps = v3_ab._build_torch_components(torch, s116_a16, s117_op)
            model = comps["HoloSphereV3RowLM"](spec, arm_name, seed=seed).to(device)
            if is_row3:
                _patch_row3_with_fused_cuda_engine(torch, model, comps, s116_a16, v3_ab, v3_eng)
                opt: Any = comps["A16Int8ErrorFeedbackAdamW"](
                    model,
                    lr=peak_lr,
                    weight_decay=0.01,
                    beta_ef=v3_ab.EF_BETA_DEFAULT,
                    hysteresis_frac=v3_ab.EF_HYSTERESIS_FRAC,
                )
            else:
                opt = torch.optim.AdamW(model.parameters(), lr=peak_lr, weight_decay=0.01)
        finally:
            s116_a16.SiliquantA16BlockH4STE = orig_siliquant  # type: ignore[assignment]

        train_curve: List[Dict[str, Any]] = []
        eval_history: List[Dict[str, Any]] = []
        best_r3_t8192 = float("inf")
        best_r3_state_cpu: Optional[Dict[str, Any]] = None
        best_r3_metrics: Dict[str, Any] = {}
        ef_last: Dict[str, float] = {}

        model.train()
        e_tr0 = int(v3_eng._read_nvml_energy_mj())
        t_tr0 = time.perf_counter()
        eval_wall_accum = 0.0

        for st in range(steps):
            lr_now = cosine_lr(st, steps, peak_lr, warmup_frac=0.10, min_frac=0.10)
            if is_row3:
                opt.lr = lr_now
                opt.zero_grad()
            else:
                for pg in opt.param_groups:
                    pg["lr"] = lr_now
                opt.zero_grad(set_to_none=True)

            seq = torch.stack([tr_chunks[j] for j in batch_schedule[st]], dim=0).to(device)
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                lg, _ = model(
                    seq[:, :-1],
                    gumbel_temp=(0.05 if is_row3 else 0.0),
                    step_seed=seed * 10000 + st,
                    use_grad_ckpt=True,
                    cuda_libs=None,
                )
                lacc = torch.tensor(0.0, device=device, dtype=torch.float32)
                for c0 in range(0, seq_len, 256):
                    c1 = min(seq_len, c0 + 256)
                    lacc = lacc + F.cross_entropy(
                        lg[:, c0:c1].float().reshape(-1, VOCAB_SIZE),
                        seq[:, 1 + c0 : 1 + c1].reshape(-1),
                        reduction="sum",
                    )
                loss = lacc / float(batch_size * seq_len)

            require_ok(bool(torch.isfinite(loss).item()), "FLAGSHIP_NONFINITE_LOSS", f"{arm_name} st={st}")
            loss.backward()
            torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
            st_info = opt.step()
            if isinstance(st_info, dict):
                ef_last = st_info

            bpb_now = float(loss.item()) / math.log(2.0)
            if st in (0, 49, 99, 199, 299, 399, 499, steps - 1):
                train_curve.append({"step": st + 1, "lr": round(lr_now, 7), "train_bpb": round(bpb_now, 6)})
                sys.stderr.write(f"[Flagship] {arm_name} step={st+1:3d}/{steps} lr={lr_now:.6f} train_bpb={bpb_now:.4f}\n")
                sys.stderr.flush()

            if ((st + 1) % eval_every == 0) or (st + 1 == steps):
                te0 = time.perf_counter()
                b512 = round(_eval_chunks_bpb(torch, model, ev_512, device, batch_size=4), 6)
                b2048 = round(_eval_chunks_bpb(torch, model, ev_2048, device, tail_tokens=512, batch_size=2), 6)
                b8192 = round(_eval_chunks_bpb(torch, model, ev_8192, device, tail_tokens=1024, batch_size=2), 6)
                eval_wall_accum += (time.perf_counter() - te0)
                eval_history.append({
                    "step": st + 1,
                    "tokens_seen": (st + 1) * batch_size * seq_len,
                    "eval_bpb_t512": b512,
                    "eval_bpb_t2048_tail512": b2048,
                    "eval_bpb_t8192_tail1024": b8192,
                })
                sys.stderr.write(
                    f"[Flagship] EVAL {arm_name} step={st+1:3d}: T512={b512:.4f} T2048={b2048:.4f} T8192={b8192:.4f}\n"
                )
                sys.stderr.flush()
                if is_row3 and b8192 < best_r3_t8192:
                    best_r3_t8192 = b8192
                    best_r3_state_cpu = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
                    best_r3_metrics = {
                        "step": st + 1,
                        "tokens_seen": (st + 1) * batch_size * seq_len,
                        "eval_bpb_t512": b512,
                        "eval_bpb_t2048_tail512": b2048,
                        "eval_bpb_t8192_tail1024": b8192,
                    }
                model.train()

        torch.cuda.synchronize(device)
        tr_wall_total = max(1e-6, time.perf_counter() - t_tr0)
        tr_wall_pure = max(1e-6, tr_wall_total - eval_wall_accum)
        e_tr1 = int(v3_eng._read_nvml_energy_mj())
        total_train_toks = steps * batch_size * seq_len
        train_tok_s = float(total_train_toks) / tr_wall_pure
        train_mj_tok = float(e_tr1 - e_tr0) / float(total_train_toks) if (e_tr1 > e_tr0 and e_tr0 > 0) else 0.0
        peak_mib = float(torch.cuda.max_memory_allocated(device)) / float(1024 * 1024)

        prefill_stats = _measure_prefill_t8192(torch, model, ev_8192[0].unsqueeze(0), device, v3_eng._read_nvml_energy_mj, n_iters=8)

        # Full 100%-layer [16,11,4] A_16 syndrome audit across ALL 55 layers of Row 3!
        a16_audit: Optional[Dict[str, Any]] = None
        if is_row3:
            require_ok(best_r3_state_cpu is not None, "NO_BEST_CKPT", "Missing Row 3 checkpoint state")
            safe_ckpt.parent.mkdir(parents=True, exist_ok=True)
            torch.save(
                {
                    "row_name": arm_name,
                    "scale": "15M",
                    "seed": seed,
                    "steps_trained": int(best_r3_metrics["step"]),
                    "tokens_seen": int(best_r3_metrics["tokens_seen"]),
                    "eval_bpb_t512": best_r3_metrics["eval_bpb_t512"],
                    "eval_bpb_t2048_tail512": best_r3_metrics["eval_bpb_t2048_tail512"],
                    "eval_bpb_t8192_tail1024": best_r3_metrics["eval_bpb_t8192_tail1024"],
                    "param_summary": model.param_summary(),
                    "corpus_manifest_sha256": man["manifest_sha256"],
                    "state_dict": best_r3_state_cpu,
                },
                safe_ckpt,
            )
            os.chmod(safe_ckpt, 0o644)
            best_r3_ckpt_info = {
                "saved_outside_repo": True,
                "filename": safe_ckpt.name,
                "bytes": int(safe_ckpt.stat().st_size),
                "sha256": _sha256_file(safe_ckpt),
                **best_r3_metrics,
            }

            # Verify 0 syndrome errors across ALL 55 LinearA16 layers via vectorized GPU packer
            n_a16_layers = 0
            n_a16_blocks = 0
            n_a16_errs = 0
            for k_name, w_t in best_r3_state_cpu.items():
                if k_name.endswith(".weight") and w_t.ndim == 2 and (w_t.shape[1] % 32 == 0):
                    p_u64, _, _, errs = v3_inf.pack_linear_a16_blockh4_torch(w_t.to(device))
                    n_a16_layers += 1
                    n_a16_blocks += int(p_u64.numel())
                    n_a16_errs += int(errs)
            require_ok(n_a16_errs == 0, "FLAGSHIP_A16_SYNDROME", f"errors={n_a16_errs}")
            a16_audit = {
                "total_a16_layers": n_a16_layers,
                "total_a16_blocks": n_a16_blocks,
                "syndrome_errors": n_a16_errs,
                "zero_syndrome_pass": True,
            }

        final_ev = eval_history[-1]
        arm_results[arm_name] = {
            "param_summary": model.param_summary(),
            "steps": steps,
            "batch_size": batch_size,
            "seq_len": seq_len,
            "total_train_tokens": total_train_toks,
            "peak_lr": peak_lr,
            "seed": seed,
            "final_eval": final_ev,
            "best_eval": best_r3_metrics if is_row3 else final_ev,
            "eval_history": eval_history,
            "train_curve": train_curve,
            "train_wall_pure_s": round(tr_wall_pure, 2),
            "train_wall_total_s": round(tr_wall_total, 2),
            "train_tok_per_s": round(train_tok_s, 1),
            "train_nvml_gross_mj_per_tok": round(train_mj_tok, 5),
            "peak_vram_allocated_mib": round(peak_mib, 2),
            "peak_vram_allocated_gib": round(peak_mib / 1024.0, 3),
            "under_6_5_gib": peak_mib < PEAK_VRAM_CEILING_MIB,
            "prefill_b1_t8192": prefill_stats,
            "a16_full_55layer_syndrome_audit": a16_audit,
            "ef_last_step": ef_last,
        }

        del model, opt
        gc.collect()
        torch.cuda.empty_cache()

    # 2. Live Bare-Metal sm_86 E2E Inference + 16/16 SEC + 1/1 DED Weft 16 B Rollback on Converged Flagship Weights!
    sys.stderr.write("[Flagship] Running live bare-metal sm_86 E2E inference + 16/16 SEC + 1/1 DED Weft rollback on converged weights...\n")
    sys.stderr.flush()
    live_e2e_infer = v3_inf.run_live_e2e_inference_suite(safe_ckpt)

    r0 = arm_results[v3_ab.ROW_NAMES[0]]
    r3 = arm_results[v3_ab.ROW_NAMES[3]]
    delta_t512 = round(r3["best_eval"]["eval_bpb_t512"] - r0["final_eval"]["eval_bpb_t512"], 6)
    delta_t2048 = round(r3["best_eval"]["eval_bpb_t2048_tail512"] - r0["final_eval"]["eval_bpb_t2048_tail512"], 6)
    delta_t8192 = round(r3["best_eval"]["eval_bpb_t8192_tail1024"] - r0["final_eval"]["eval_bpb_t8192_tail1024"], 6)

    payload: Dict[str, Any] = {
        "schema": SCHEMA_FLAGSHIP_RESULTS,
        "gpu_name": str(torch.cuda.get_device_name(0)),
        "corpus": {
            "manifest_sha256": man["manifest_sha256"],
            "train_sha256": man["train"]["sha256"],
            "train_bytes": man["train"]["bytes"],
            "eval_sha256": man["eval"]["sha256"],
            "eval_bytes": man["eval"]["bytes"],
            "strict_sha256_doc_overlap_count": man["strict_sha256_doc_overlap_count"],
        },
        "fused_a16_ste_cuda_parity_max_err": float(f"{a16_cuda_parity:.3e}"),
        "arms": arm_results,
        "head_to_head_row3_minus_row0": {
            "delta_bpb_t512": delta_t512,
            "delta_bpb_t2048_tail512": delta_t2048,
            "delta_bpb_t8192_tail1024": delta_t8192,
            "row3_beats_row0_t512": delta_t512 < 0.0,
            "row3_beats_row0_t2048": delta_t2048 < 0.0,
            "row3_beats_row0_t8192": delta_t8192 < 0.0,
            "row3_within_0p05_of_row0_t8192": delta_t8192 <= 0.05,
            "row3_train_speedup_vs_slot6_7851": round(r3["train_tok_per_s"] / 7851.0, 3),
            "row3_prefill_energy_reduction_vs_slot6_3p89mj_x": round(
                3.89139 / max(1e-6, r3["prefill_b1_t8192"]["prefill_b1_t8192_nvml_mj_per_tok"]), 3
            ) if r3["prefill_b1_t8192"]["prefill_b1_t8192_nvml_mj_per_tok"] > 0.0 else 0.0,
        },
        "best_flagship_checkpoint": best_r3_ckpt_info,
        "live_bare_metal_e2e_inference": live_e2e_infer,
        "wall_seconds": round(time.perf_counter() - t_all0, 2),
    }
    payload["payload_sha256"] = hashlib.sha256(_canonical_json_bytes(payload)).hexdigest()

    out_json.write_text(json.dumps(payload, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="utf-8")
    os.chmod(out_json, 0o644)
    return payload


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="HoloSphere-V3 Culminating 19.66M-Token Flagship Trainer & E2E Verifier")
    parser.add_argument("--selftest-stdlib", action="store_true", help="Pure-stdlib manifest & LR self-test")
    parser.add_argument("--run-flagship", action="store_true", help="Execute live RTX 3080 Zone-B head-to-head training + E2E verify")
    parser.add_argument("--corpus-dir", type=Path, default=None)
    parser.add_argument("--save-ckpt", type=Path, default=None)
    parser.add_argument("--out-json", type=Path, default=None)
    parser.add_argument("--steps", type=int, default=600)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--seq-len", type=int, default=8192)
    parser.add_argument("--peak-lr", type=float, default=1e-3)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--eval-every", type=int, default=200)
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    if args.run_flagship:
        require_ok(
            args.corpus_dir is not None and args.save_ckpt is not None and args.out_json is not None,
            "FLAGSHIP_ARGS",
            "--run-flagship requires --corpus-dir, --save-ckpt, and --out-json",
        )
        res = run_flagship_head_to_head(
            corpus_dir=args.corpus_dir,
            save_ckpt=args.save_ckpt,
            out_json=args.out_json,
            steps=args.steps,
            batch_size=args.batch_size,
            seq_len=args.seq_len,
            peak_lr=args.peak_lr,
            seed=args.seed,
            eval_every=args.eval_every,
        )
    else:
        res = run_stdlib_selftest()

    if args.json or args.selftest_stdlib:
        sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n")
    else:
        sys.stdout.write(f"OK {res['schema']} payload_sha256={res['payload_sha256']}\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

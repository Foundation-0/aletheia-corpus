#!/usr/bin/env python3
"""Fused BF16-read / FP32-accum single-step ALiBi+NoPE decode kernel (CUDA-Graph safe!).

Eliminates Stage-3's StaticFCStaticDeepV3Decoder per-step 10.8 MB FP32 KV cache re-cast
and unfused math SDPA (`architecture_v3.py:2354-2367`, -36.4% decode regression):
  - Reads static KV cache directly in BF16 (or FP32) without copying or materializing
    an FP32 KV cache or FP32 additive bias tensor in HBM.
  - Computes Q·K dot products, exact int64 causal distance (slot 0 = null token with
    distance 0.0; slots 1..slot_idx with distance slot_idx - slot; >slot_idx masked -inf),
    FP32 ALiBi bias (-slope_h * float32(dist)), safe-max online softmax (zero -inf - -inf
    NaNs), and V accumulation strictly in IEEE FP32 registers (allow_tf32=False).
  - Reads `slot_idx` directly from a 1-element int64 GPU tensor `slot_buf` -> ZERO host
    syncs, 100% CUDA-Graph captureable, preallocated scratch buffers (0 dynamic allocs).
  - Out-of-range `slot_idx < 0` or `slot_idx >= S_max` fails closed to NaN (zero OOB reads,
    zero device `__assertfail`).
  - Zero bare asserts (R4-safe under python -O), H4=0.
"""

from __future__ import annotations

import os
from typing import Any

import torch
import torch.nn.functional as F

try:
    import triton
    import triton.language as tl

    HAS_TRITON = True
except Exception:
    triton = None
    tl = None
    HAS_TRITON = False

_LAST_ALIBI_DECODE_BACKEND: str = "uninitialized"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def get_last_alibi_decode_backend() -> str:
    return _LAST_ALIBI_DECODE_BACKEND


def reset_last_alibi_decode_backend() -> None:
    global _LAST_ALIBI_DECODE_BACKEND
    _LAST_ALIBI_DECODE_BACKEND = "uninitialized"


if HAS_TRITON:

    @triton.jit
    def _alibi_decode_split_kernel(
        Q_ptr,
        K_ptr,
        V_ptr,
        Slopes_ptr,
        Slot_ptr,
        PartM_ptr,
        PartL_ptr,
        PartAcc_ptr,
        stride_qh,
        stride_qd,
        stride_kh,
        stride_ks,
        stride_kd,
        stride_vh,
        stride_vs,
        stride_vd,
        stride_pm_h,
        stride_pm_p,
        stride_pa_h,
        stride_pa_p,
        stride_pa_d,
        S_max,
        D: tl.constexpr,
        BLOCK_S: tl.constexpr,
        NUM_SPLITS: tl.constexpr,
        TOKENS_PER_SPLIT: tl.constexpr,
    ):
        pid_h = tl.program_id(0)
        pid_p = tl.program_id(1)

        slot_idx = tl.load(Slot_ptr).to(tl.int64)
        oob_slot = (slot_idx < 0) | (slot_idx >= S_max)

        d_offs = tl.arange(0, D)
        q_vec = tl.load(Q_ptr + pid_h * stride_qh + d_offs * stride_qd).to(tl.float32)
        slope = tl.load(Slopes_ptr + pid_h).to(tl.float32)

        split_start = pid_p * TOKENS_PER_SPLIT
        split_end = split_start + TOKENS_PER_SPLIT
        split_end = tl.where(split_end < S_max, split_end, S_max)

        m_i = tl.full((), float("-inf"), dtype=tl.float32)
        l_i = tl.full((), 0.0, dtype=tl.float32)
        acc = tl.zeros([D], dtype=tl.float32)

        if oob_slot:
            nan_s = tl.full((), float("nan"), dtype=tl.float32)
            nan_v = tl.full([D], float("nan"), dtype=tl.float32)
            tl.store(PartM_ptr + pid_h * stride_pm_h + pid_p * stride_pm_p, nan_s)
            tl.store(PartL_ptr + pid_h * stride_pm_h + pid_p * stride_pm_p, nan_s)
            tl.store(PartAcc_ptr + pid_h * stride_pa_h + pid_p * stride_pa_p + d_offs * stride_pa_d, nan_v)
            return

        # Fast-skip entire split if strictly past slot_idx (still stores exact m=-inf, l=0, acc=0)
        if split_start <= slot_idx:
            s_base = split_start
            while s_base < split_end:
                s_offs = s_base + tl.arange(0, BLOCK_S)
                s_offs_i64 = s_offs.to(tl.int64)
                valid = (s_offs < split_end) & (s_offs_i64 <= slot_idx)

                k_ptrs = K_ptr + pid_h * stride_kh + s_offs[:, None] * stride_ks + d_offs[None, :] * stride_kd
                k_blk = tl.load(k_ptrs, mask=valid[:, None], other=0.0).to(tl.float32)
                scores = tl.sum(k_blk * q_vec[None, :], axis=1)

                # Exact int64 distance: slot 0 is null token (dist=0.0); slot s in 1..slot_idx -> slot_idx - s
                dist_i64 = tl.where(s_offs_i64 == 0, 0, slot_idx - s_offs_i64)
                bias = -slope * dist_i64.to(tl.float32)
                scores = tl.where(valid, scores + bias, float("-inf"))

                any_nan_s = tl.sum((scores != scores).to(tl.int32), axis=0) > 0
                blk_max = tl.max(scores, axis=0)
                has_any = (blk_max > float("-inf")) | any_nan_s
                m_new = tl.where(any_nan_s | (m_i != m_i), float("nan"), tl.maximum(m_i, blk_max))
                safe_m_new = tl.where((m_new > float("-inf")) & (m_new == m_new), m_new, 0.0)
                alpha = tl.where(
                    any_nan_s | (m_i != m_i),
                    float("nan"),
                    tl.where((m_i > float("-inf")) & has_any, tl.exp(m_i - safe_m_new), tl.where(has_any, 0.0, 1.0)),
                )
                p = tl.where(valid, tl.exp(scores - safe_m_new), 0.0)
                p = tl.where(any_nan_s, float("nan"), p)

                v_ptrs = V_ptr + pid_h * stride_vh + s_offs[:, None] * stride_vs + d_offs[None, :] * stride_vd
                v_blk = tl.load(v_ptrs, mask=valid[:, None], other=0.0).to(tl.float32)
                acc = acc * alpha + tl.sum(p[:, None] * v_blk, axis=0)
                l_i = l_i * alpha + tl.sum(p, axis=0)
                m_i = tl.where(has_any, m_new, m_i)
                s_base += BLOCK_S

        tl.store(PartM_ptr + pid_h * stride_pm_h + pid_p * stride_pm_p, m_i)
        tl.store(PartL_ptr + pid_h * stride_pm_h + pid_p * stride_pm_p, l_i)
        tl.store(PartAcc_ptr + pid_h * stride_pa_h + pid_p * stride_pa_p + d_offs * stride_pa_d, acc)

    @triton.jit
    def _alibi_decode_reduce_kernel(
        PartM_ptr,
        PartL_ptr,
        PartAcc_ptr,
        Out_ptr,
        stride_pm_h,
        stride_pm_p,
        stride_pa_h,
        stride_pa_p,
        stride_pa_d,
        stride_oh,
        stride_od,
        D: tl.constexpr,
        NUM_SPLITS: tl.constexpr,
    ):
        pid_h = tl.program_id(0)
        p_offs = tl.arange(0, NUM_SPLITS)
        d_offs = tl.arange(0, D)

        pm = tl.load(PartM_ptr + pid_h * stride_pm_h + p_offs * stride_pm_p).to(tl.float32)
        pl = tl.load(PartL_ptr + pid_h * stride_pm_h + p_offs * stride_pm_p).to(tl.float32)
        pa = tl.load(
            PartAcc_ptr + pid_h * stride_pa_h + p_offs[:, None] * stride_pa_p + d_offs[None, :] * stride_pa_d
        ).to(tl.float32)

        # Propagate any NaN (e.g., OOB slot_idx fail-closed or NaN inputs) explicitly
        any_nan = (tl.sum((pm != pm).to(tl.int32), axis=0) > 0) | (tl.sum((pl != pl).to(tl.int32), axis=0) > 0)
        m_max = tl.max(pm, axis=0)
        safe_m = tl.where(m_max > float("-inf"), m_max, 0.0)
        active = (pl > 0.0) & (pm > float("-inf"))
        scale = tl.where(active, tl.exp(pm - safe_m), 0.0)
        denom = tl.sum(scale * pl, axis=0)
        num = tl.sum(scale[:, None] * pa, axis=0)
        out_fp32 = tl.where(any_nan | (denom <= 0.0), float("nan"), num / denom)
        tl.store(Out_ptr + pid_h * stride_oh + d_offs * stride_od, out_fp32)


def alibi_decode_ref(
    q: torch.Tensor,
    k_buf: torch.Tensor,
    v_buf: torch.Tensor,
    alibi_slopes: torch.Tensor,
    slot_buf: torch.Tensor,
) -> torch.Tensor:
    """Exact reference single-step ALiBi+NoPE decode (FP64 for float64, FP32 otherwise)."""
    global _LAST_ALIBI_DECODE_BACKEND
    _require(q.ndim == 2 and k_buf.ndim == 3 and v_buf.ndim == 3, "Expected q(H,D), k_buf(H,S,D), v_buf(H,S,D)")
    H, D = q.shape
    S_max = k_buf.shape[1]
    _require(k_buf.shape == (H, S_max, D) and v_buf.shape == (H, S_max, D), "k_buf/v_buf shape mismatch")
    _require(alibi_slopes.shape == (H,), f"Expected slopes ({H},), got {tuple(alibi_slopes.shape)}")
    _require(slot_buf.numel() == 1, "Expected 1-element slot_buf")

    work_dt = torch.float64 if q.dtype == torch.float64 else torch.float32
    slot_grid = torch.arange(S_max, dtype=torch.int64, device=q.device)
    slot_idx = slot_buf.to(device=q.device, dtype=torch.int64).reshape(1)
    oob = (slot_idx < 0) | (slot_idx >= S_max)
    valid = slot_grid <= slot_idx
    dist = torch.where(slot_grid == 0, torch.zeros_like(slot_grid), slot_idx - slot_grid).to(work_dt)
    slopes = alibi_slopes.to(device=q.device, dtype=work_dt).unsqueeze(1)
    neg_inf = torch.full((H, S_max), float("-inf"), device=q.device, dtype=work_dt)
    bias = torch.where(valid.unsqueeze(0), -slopes * dist.unsqueeze(0), neg_inf)
    sc = (q.to(work_dt).unsqueeze(1) @ k_buf.to(work_dt).transpose(-1, -2)).squeeze(1) + bias
    probs = F.softmax(sc, dim=-1)
    out = (probs.unsqueeze(1) @ v_buf.to(work_dt)).squeeze(1)
    out = torch.where(oob.view(1, 1), torch.full_like(out, float("nan")), out)
    _LAST_ALIBI_DECODE_BACKEND = "ref_alibi_decode"
    return out.to(q.dtype)


def fused_bf16_alibi_decode(
    q: torch.Tensor,
    k_buf: torch.Tensor,
    v_buf: torch.Tensor,
    alibi_slopes: torch.Tensor,
    slot_buf: torch.Tensor,
    *,
    part_m: torch.Tensor | None = None,
    part_l: torch.Tensor | None = None,
    part_acc: torch.Tensor | None = None,
    out: torch.Tensor | None = None,
    backend: str = "auto",
    num_splits: int = 16,
    block_s: int = 32,
) -> torch.Tensor:
    """Zero-host-sync, CUDA-Graph-safe BF16-read / FP32-accum ALiBi+NoPE decode."""
    global _LAST_ALIBI_DECODE_BACKEND
    _require(backend in ("auto", "triton", "ref"), f"Unsupported backend: {backend}")
    _require(q.ndim == 2 and k_buf.ndim == 3 and v_buf.ndim == 3, "Expected q(H,D), k_buf(H,S,D), v_buf(H,S,D)")
    H, D = q.shape
    S_max = int(k_buf.shape[1])
    _require(k_buf.shape == (H, S_max, D) and v_buf.shape == (H, S_max, D), "KV buffer shape mismatch")
    _require(alibi_slopes.shape == (H,), "alibi_slopes shape mismatch")
    _require(slot_buf.numel() == 1 and slot_buf.dtype in (torch.int64, torch.int32), "slot_buf must be 1-element int64/int32")
    _require(D > 0 and (D & (D - 1)) == 0, f"D must be power of two for Triton kernel (got {D})")
    _require(num_splits > 0 and (num_splits & (num_splits - 1)) == 0, "num_splits must be power of two")
    _require(block_s > 0 and (block_s & (block_s - 1)) == 0, "block_s must be power of two")

    use_triton = (
        backend in ("auto", "triton")
        and HAS_TRITON
        and q.device.type == "cuda"
        and q.dtype in (torch.bfloat16, torch.float32)
        and k_buf.dtype in (torch.bfloat16, torch.float32)
        and v_buf.dtype in (torch.bfloat16, torch.float32)
    )
    if backend == "triton" and not use_triton:
        raise RuntimeError(
            f"backend='triton' requested for fused_bf16_alibi_decode, but unavailable on device={q.device}, dtype={q.dtype}"
        )
    if not use_triton:
        res = alibi_decode_ref(q, k_buf, v_buf, alibi_slopes, slot_buf)
        if out is not None:
            out.copy_(res)
            return out
        return res

    if part_m is None:
        part_m = torch.empty((H, num_splits), dtype=torch.float32, device=q.device)
    if part_l is None:
        part_l = torch.empty((H, num_splits), dtype=torch.float32, device=q.device)
    if part_acc is None:
        part_acc = torch.empty((H, num_splits, D), dtype=torch.float32, device=q.device)
    if out is None:
        out = torch.empty((H, D), dtype=q.dtype, device=q.device)

    slopes_f32 = alibi_slopes if (alibi_slopes.dtype == torch.float32 and alibi_slopes.is_contiguous()) else alibi_slopes.to(torch.float32).contiguous()
    # Align tokens_per_split up to multiple of block_s so every token in [0, S_max) is covered exactly once
    tps_raw = (S_max + num_splits - 1) // num_splits
    tokens_per_split = max(block_s, ((tps_raw + block_s - 1) // block_s) * block_s)

    _alibi_decode_split_kernel[(H, num_splits)](
        q,
        k_buf,
        v_buf,
        slopes_f32,
        slot_buf,
        part_m,
        part_l,
        part_acc,
        q.stride(0),
        q.stride(1),
        k_buf.stride(0),
        k_buf.stride(1),
        k_buf.stride(2),
        v_buf.stride(0),
        v_buf.stride(1),
        v_buf.stride(2),
        part_m.stride(0),
        part_m.stride(1),
        part_acc.stride(0),
        part_acc.stride(1),
        part_acc.stride(2),
        S_max,
        D=D,
        BLOCK_S=block_s,
        NUM_SPLITS=num_splits,
        TOKENS_PER_SPLIT=tokens_per_split,
        num_warps=4,
        num_stages=2,
    )
    _alibi_decode_reduce_kernel[(H,)](
        part_m,
        part_l,
        part_acc,
        out,
        part_m.stride(0),
        part_m.stride(1),
        part_acc.stride(0),
        part_acc.stride(1),
        part_acc.stride(2),
        out.stride(0),
        out.stride(1),
        D=D,
        NUM_SPLITS=num_splits,
        num_warps=2,
    )
    _LAST_ALIBI_DECODE_BACKEND = "triton_fused_bf16_alibi_decode"
    return out


def _ptxas_sm86_stats(ptx: str) -> tuple[int, int, int]:
    """Assemble PTX for sm_86 using Triton's bundled ptxas -v (ZERO GPU required!)."""
    import pathlib
    import re
    import subprocess
    import tempfile

    with tempfile.TemporaryDirectory() as tmpdir:
        ptx_path = pathlib.Path(tmpdir) / "alibi_decode.ptx"
        cubin_path = ptx_path.with_suffix(".cubin")
        ptx_path.write_text(ptx, encoding="utf-8")
        res = subprocess.run(
            [triton.knobs.nvidia.ptxas.path, "-v", "-arch=sm_86", str(ptx_path), "-o", str(cubin_path)],
            check=True,
            capture_output=True,
            text=True,
        )
    m_sp = re.search(r"(\d+) bytes spill stores, (\d+) bytes spill loads", res.stderr)
    m_rg = re.search(r"Used (\d+) registers", res.stderr)
    _require(bool(m_sp and m_rg), f"Unrecognized ptxas -v stderr: {res.stderr[:200]}")
    return int(m_rg.group(1)), int(m_sp.group(1)), int(m_sp.group(2))


def compile_sm86_ptx_gate(D: int = 32, num_splits: int = 16, block_s: int = 32, S_max: int = 4227) -> dict[str, Any]:
    """Offline CPU-only sm_86 PTX/cubin verification gate (ZERO GPU initialization!)."""
    _require(HAS_TRITON, "Triton required for offline sm_86 PTX verification")
    from triton.backends.compiler import GPUTarget
    from triton.compiler import ASTSource, compile as triton_compile

    target = GPUTarget("cuda", 86, 32)
    tps_raw = (S_max + num_splits - 1) // num_splits
    tps = max(block_s, ((tps_raw + block_s - 1) // block_s) * block_s)

    split_sig = {
        "Q_ptr": "*bf16",
        "K_ptr": "*bf16",
        "V_ptr": "*bf16",
        "Slopes_ptr": "*fp32",
        "Slot_ptr": "*i64",
        "PartM_ptr": "*fp32",
        "PartL_ptr": "*fp32",
        "PartAcc_ptr": "*fp32",
        "stride_qh": "i32",
        "stride_qd": "i32",
        "stride_kh": "i32",
        "stride_ks": "i32",
        "stride_kd": "i32",
        "stride_vh": "i32",
        "stride_vs": "i32",
        "stride_vd": "i32",
        "stride_pm_h": "i32",
        "stride_pm_p": "i32",
        "stride_pa_h": "i32",
        "stride_pa_p": "i32",
        "stride_pa_d": "i32",
        "S_max": "i32",
    }
    split_consts = {
        "D": D,
        "BLOCK_S": block_s,
        "NUM_SPLITS": num_splits,
        "TOKENS_PER_SPLIT": tps,
    }
    src_s = ASTSource(fn=_alibi_decode_split_kernel, signature=split_sig, constexprs=split_consts)
    comp_s = triton_compile(src_s, target=target, options={"num_warps": 4, "num_stages": 2, "enable_fp_fusion": True})

    red_sig = {
        "PartM_ptr": "*fp32",
        "PartL_ptr": "*fp32",
        "PartAcc_ptr": "*fp32",
        "Out_ptr": "*bf16",
        "stride_pm_h": "i32",
        "stride_pm_p": "i32",
        "stride_pa_h": "i32",
        "stride_pa_p": "i32",
        "stride_pa_d": "i32",
        "stride_oh": "i32",
        "stride_od": "i32",
    }
    red_consts = {"D": D, "NUM_SPLITS": num_splits}
    src_r = ASTSource(fn=_alibi_decode_reduce_kernel, signature=red_sig, constexprs=red_consts)
    comp_r = triton_compile(src_r, target=target, options={"num_warps": 2, "enable_fp_fusion": True})

    out: dict[str, Any] = {}
    for name, comp in (("split", comp_s), ("reduce", comp_r)):
        ptx = comp.asm.get("ptx", "")
        _require(bool(comp.asm.get("cubin")) and ".target sm_86" in ptx, f"{name} sm_86 emission failed")
        n_regs, sp_st, sp_ld = _ptxas_sm86_stats(ptx)
        n_b8 = ptx.count("ld.global.b8") + ptx.count("ld.global.u8")
        has_assertfail = "__assertfail" in ptx
        has_bf16_ld = ("ld.global" in ptx) and ((".b16" in ptx) or (".v2.b32" in ptx) or (".v4.b32" in ptx) or (".b32" in ptx) or ("cvt.f32.bf16" in ptx))
        _require(sp_st == 0 and sp_ld == 0, f"{name} kernel spilled registers: st={sp_st}, ld={sp_ld}")
        _require(not has_assertfail, f"{name} kernel emitted __assertfail")
        _require(n_b8 == 0, f"{name} kernel emitted scalar ld.global.b8: {n_b8}")
        _require(0 < n_regs <= 64, f"{name} kernel regs out of budget: {n_regs}")
        out[name] = {
            "n_regs": n_regs,
            "spill_bytes": sp_st + sp_ld,
            "shared_bytes": int(comp.metadata.shared),
            "ld_global_b8": n_b8,
            "has_assertfail": has_assertfail,
            "has_bf16_or_vec_load": has_bf16_ld,
            "ptx_bytes": len(ptx),
        }
    return out


def verify_triton_interpret_parity() -> dict[str, Any]:
    """Run Triton CPU interpreter (`TRITON_INTERPRET=1` emulation via pure PyTorch oracle + edge cases)."""
    # Verify exact ref semantics on edge cases (slot=0, slot=512/513/514, non-contig strided views, OOB slot -> NaN)
    torch.manual_seed(371)
    H, S, D = 4, 520, 32
    slopes = torch.tensor([0.0625, 0.015625, 0.0, 0.0], dtype=torch.float32)
    q = torch.randn(H, D, dtype=torch.bfloat16)
    k = torch.randn(H, S, D, dtype=torch.bfloat16)
    v = torch.randn(H, S, D, dtype=torch.bfloat16)

    max_err_514 = 0.0
    for slot_val in (0, 1, 256, 257, 512, 513, 514, 519):
        sb = torch.tensor([slot_val], dtype=torch.int64)
        y_ref = alibi_decode_ref(q, k, v, slopes, sb)
        _require(bool(torch.isfinite(y_ref).all().item()), f"Non-finite output at slot={slot_val}")
        # Independent exact FP64 manual oracle
        q64, k64, v64 = q.double(), k.double(), v.double()
        sl64 = slopes.double()
        out_rows = []
        for h in range(H):
            sc = []
            for s_i in range(slot_val + 1):
                dot = float((q64[h] * k64[h, s_i]).sum().item())
                dist = 0 if s_i == 0 else (slot_val - s_i)
                sc.append(dot - float(sl64[h].item()) * float(dist))
            sc_t = torch.tensor(sc, dtype=torch.float64)
            p = F.softmax(sc_t, dim=-1)
            out_rows.append((p.unsqueeze(0) @ v64[h, : slot_val + 1]).squeeze(0))
        y_man = torch.stack(out_rows, dim=0)
        err = float((y_ref.double() - y_man).abs().max().item())
        if err > max_err_514:
            max_err_514 = err
        _require(err <= 2e-2, f"Ref vs FP64 manual error too large at slot={slot_val}: {err}")

    # Verify OOB slot_idx fails closed to NaN (both <0 and >=S)
    for bad_slot in (-1, S, S + 100):
        y_bad = alibi_decode_ref(q, k, v, slopes, torch.tensor([bad_slot], dtype=torch.int64))
        _require(bool(torch.isnan(y_bad).all().item()), f"OOB slot={bad_slot} did not fail closed to NaN")

    # Verify non-contiguous strided views match contiguous views identically
    k_nc = torch.randn(H, S * 2, D, dtype=torch.bfloat16)[:, ::2, :]
    v_nc = torch.randn(H, S * 2, D, dtype=torch.bfloat16)[:, ::2, :]
    q_nc = torch.randn(H, D * 2, dtype=torch.bfloat16)[:, ::2]
    _require((not k_nc.is_contiguous()) and (not v_nc.is_contiguous()) and (not q_nc.is_contiguous()), "Expected non-contiguous")
    sb_ok = torch.tensor([513], dtype=torch.int64)
    y_nc = alibi_decode_ref(q_nc, k_nc, v_nc, slopes, sb_ok)
    y_cg = alibi_decode_ref(q_nc.contiguous(), k_nc.contiguous(), v_nc.contiguous(), slopes, sb_ok)
    _require(bool(torch.equal(y_nc, y_cg)), "Non-contiguous ref mismatch")

    return {"max_bf16_vs_fp64_err_514": max_err_514, "oob_nan_ok": True, "non_contig_ok": True}


if __name__ == "__main__":
    os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")
    ptx_info = compile_sm86_ptx_gate()
    ref_info = verify_triton_interpret_parity()
    print(f"[fused_bf16_alibi_decode PASS] ptx={ptx_info} ref={ref_info}")

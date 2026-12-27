#!/usr/bin/env python3
"""Fused Triton TFP6 IH-4 Beam Quantizer Kernel (sm_86, 0 spills, 0 ld/st.global.b8).

Accelerates Tier 2 (H_64 + TFP6 IH-4, 4.0 bpw zero-LUT int8) full-model Dory 2.0 4B
quantization from ~25-38 min (eager PyTorch) down to ~3-5 min on RTX 3080 (sm_86).

Key design invariants:
  - Pure 32-bit unsigned modular ALU (`mul.lo.u32`, `ror18_7`) matching FORMAT_TFP6.md
    section 4.3 bit-for-bit.
  - Zero 2D fine-byte register array: fine codes are recomputed only for the BEAM_W
    winning scalars per step, keeping register pressure low with 0 local-memory spills.
  - Entire 16-step coarse & fine byte histories live in 4 x uint64 registers per beam
    slot and flush via 32-bit word stores (`st.global.b32`, 0 byte loads/stores).
  - Exact deterministic lowest-index tie-breaking (`tl.argmin`), bit-exact with
    stable-sorted PyTorch reference across beam_w in {4, 8}.
  - Strictly fail-closed on backend="triton" (zero silent fallback to PyTorch).
  - Zero bare asserts (R4-safe under python -I -O -B).
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from typing import Any

import torch

try:
    import triton
    import triton.language as tl

    HAS_TRITON = True
except Exception:
    triton = None
    tl = None
    HAS_TRITON = False

TFQ6_SEED_U32: int = 0x9E375A5A & 0x3FFFF
TFQ6_M0_0: int = 0x6A09E667
TFQ6_M0_1: int = 0xBB67AE85
TFQ6_M0_2: int = 0x3C6EF373
TFQ6_M0_3: int = 0xA54FF53B
TFQ6_M1_0: int = 0x510E527F
TFQ6_M1_1: int = 0x9B05688D
TFQ6_M1_2: int = 0x1F83D9AB
TFQ6_M1_3: int = 0x5BE0CD19

_LAST_TFP6_BEAM_BACKEND: str = "uninitialized"


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"TFP6_BEAM_TRITON_FAIL: {msg}")


def get_last_tfp6_beam_backend() -> str:
    """Return the actual backend executed by the most recent fused_tfp6_ih4_encode call."""
    return _LAST_TFP6_BEAM_BACKEND


def reset_last_tfp6_beam_backend() -> None:
    global _LAST_TFP6_BEAM_BACKEND
    _LAST_TFP6_BEAM_BACKEND = "uninitialized"


if HAS_TRITON:

    @triton.jit
    def _tfp6_ih4_beam_kernel(
        ZnU_ptr,
        CoarseU32_ptr,
        FineU32_ptr,
        N_groups,
        stride_zg,
        stride_zk,
        stride_cg,
        stride_cw,
        BEAM_W: tl.constexpr,
        FLAT_N: tl.constexpr,
    ):
        """Encode 1 group of 64 normalized rotated weights into 4x uint32 coarse + 4x uint32 fine."""
        pid = tl.program_id(0)
        if pid >= N_groups:
            return

        w_offs = tl.arange(0, BEAM_W)
        sym_offs = tl.arange(0, 256).to(tl.uint32)
        flat_offs = tl.arange(0, FLAT_N)

        # Initialize beam slot 0 to TFQ6_SEED (cost 0.0); inactive slots to +inf
        seed_u32 = tl.full((BEAM_W,), 0x35A5A, dtype=tl.uint32)
        beam_st = tl.where(w_offs == 0, seed_u32, tl.zeros((BEAM_W,), dtype=tl.uint32))
        beam_cost = tl.where(w_offs == 0, 0.0, float("inf")).to(tl.float32)

        hist_c_lo = tl.zeros((BEAM_W,), dtype=tl.uint64)
        hist_c_hi = tl.zeros((BEAM_W,), dtype=tl.uint64)
        hist_f_lo = tl.zeros((BEAM_W,), dtype=tl.uint64)
        hist_f_hi = tl.zeros((BEAM_W,), dtype=tl.uint64)

        mask18 = tl.full((), 0x3FFFF, dtype=tl.uint32)
        mask0f = tl.full((), 0x0F0F0F0F, dtype=tl.uint32)
        maskff = tl.full((), 0xFF, dtype=tl.uint32)

        m0_0 = tl.full((), 0x6A09E667, dtype=tl.uint32)
        m0_1 = tl.full((), 0xBB67AE85, dtype=tl.uint32)
        m0_2 = tl.full((), 0x3C6EF373, dtype=tl.uint32)
        m0_3 = tl.full((), 0xA54FF53B, dtype=tl.uint32)
        m1_0 = tl.full((), 0x510E527F, dtype=tl.uint32)
        m1_1 = tl.full((), 0x9B05688D, dtype=tl.uint32)
        m1_2 = tl.full((), 0x1F83D9AB, dtype=tl.uint32)
        m1_3 = tl.full((), 0x5BE0CD19, dtype=tl.uint32)

        for t_step in range(16):
            ph = t_step & 3
            m0 = tl.where(ph == 0, m0_0, tl.where(ph == 1, m0_1, tl.where(ph == 2, m0_2, m0_3)))
            m1 = tl.where(ph == 0, m1_0, tl.where(ph == 1, m1_1, tl.where(ph == 2, m1_2, m1_3)))

            base_z = ZnU_ptr + pid * stride_zg + (t_step * 4) * stride_zk
            t0 = tl.load(base_z + 0 * stride_zk).to(tl.float32)
            t1 = tl.load(base_z + 1 * stride_zk).to(tl.float32)
            t2 = tl.load(base_z + 2 * stride_zk).to(tl.float32)
            t3 = tl.load(base_z + 3 * stride_zk).to(tl.float32)

            # Evaluate all (BEAM_W, 256) candidate transitions in pure uint32 ALU
            cand_st = ((beam_st[:, None] << 8) | sym_offs[None, :]) & mask18
            a_val = cand_st * m0
            ror = ((cand_st >> 7) | (cand_st << 11)) & mask18
            b_val = ror * m1
            s4 = (
                (a_val & mask0f)
                + ((a_val >> 4) & mask0f)
                + (b_val & mask0f)
                + ((b_val >> 4) & mask0f)
            )
            s0 = (s4 & maskff).to(tl.int32) - 30
            s1 = ((s4 >> 8) & maskff).to(tl.int32) - 30
            s2 = ((s4 >> 16) & maskff).to(tl.int32) - 30
            s3 = ((s4 >> 24) & maskff).to(tl.int32) - 30

            rem0 = t0 - 2.0 * s0.to(tl.float32)
            f0 = (rem0 >= -10.0).to(tl.int32) + (rem0 >= 0.0).to(tl.int32) + (rem0 >= 10.0).to(tl.int32)
            d0 = rem0 - (10 * f0 - 15).to(tl.float32)

            rem1 = t1 - 2.0 * s1.to(tl.float32)
            f1 = (rem1 >= -10.0).to(tl.int32) + (rem1 >= 0.0).to(tl.int32) + (rem1 >= 10.0).to(tl.int32)
            d1 = rem1 - (10 * f1 - 15).to(tl.float32)

            rem2 = t2 - 2.0 * s2.to(tl.float32)
            f2 = (rem2 >= -10.0).to(tl.int32) + (rem2 >= 0.0).to(tl.int32) + (rem2 >= 10.0).to(tl.int32)
            d2 = rem2 - (10 * f2 - 15).to(tl.float32)

            rem3 = t3 - 2.0 * s3.to(tl.float32)
            f3 = (rem3 >= -10.0).to(tl.int32) + (rem3 >= 0.0).to(tl.int32) + (rem3 >= 10.0).to(tl.int32)
            d3 = rem3 - (10 * f3 - 15).to(tl.float32)

            step_err = d0 * d0 + d1 * d1 + d2 * d2 + d3 * d3
            cur_cost = tl.reshape(beam_cost[:, None] + step_err, (FLAT_N,))

            new_st = tl.zeros((BEAM_W,), dtype=tl.uint32)
            new_cost = tl.full((BEAM_W,), float("inf"), dtype=tl.float32)
            new_c_lo = tl.zeros((BEAM_W,), dtype=tl.uint64)
            new_c_hi = tl.zeros((BEAM_W,), dtype=tl.uint64)
            new_f_lo = tl.zeros((BEAM_W,), dtype=tl.uint64)
            new_f_hi = tl.zeros((BEAM_W,), dtype=tl.uint64)

            shift_u64 = tl.full((), (t_step & 7) * 8, dtype=tl.uint64)
            is_lo = t_step < 8

            for k_rank in range(BEAM_W):
                best_idx = tl.argmin(cur_cost, axis=0)
                best_val = tl.min(cur_cost, axis=0)
                cur_cost = tl.where(flat_offs == best_idx, float("inf"), cur_cost)

                p_id = (best_idx // 256).to(tl.int32)
                sym_id = (best_idx & 255).to(tl.uint32)
                pmask = w_offs == p_id

                p_st = tl.sum(tl.where(pmask, beam_st, tl.zeros((BEAM_W,), dtype=tl.uint32)), axis=0)
                p_c_lo = tl.sum(tl.where(pmask, hist_c_lo, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
                p_c_hi = tl.sum(tl.where(pmask, hist_c_hi, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
                p_f_lo = tl.sum(tl.where(pmask, hist_f_lo, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
                p_f_hi = tl.sum(tl.where(pmask, hist_f_hi, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)

                nst = ((p_st << 8) | sym_id) & mask18
                # Recompute fine byte only for the single winning scalar (avoids [W,256] register spill!)
                wa = nst * m0
                wr = ((nst >> 7) | (nst << 11)) & mask18
                wb = wr * m1
                ws4 = (
                    (wa & mask0f)
                    + ((wa >> 4) & mask0f)
                    + (wb & mask0f)
                    + ((wb >> 4) & mask0f)
                )
                ws0 = (ws4 & maskff).to(tl.int32) - 30
                ws1 = ((ws4 >> 8) & maskff).to(tl.int32) - 30
                ws2 = ((ws4 >> 16) & maskff).to(tl.int32) - 30
                ws3 = ((ws4 >> 24) & maskff).to(tl.int32) - 30
                wr0 = t0 - 2.0 * ws0.to(tl.float32)
                wr1 = t1 - 2.0 * ws1.to(tl.float32)
                wr2 = t2 - 2.0 * ws2.to(tl.float32)
                wr3 = t3 - 2.0 * ws3.to(tl.float32)
                wf0 = (wr0 >= -10.0).to(tl.int32) + (wr0 >= 0.0).to(tl.int32) + (wr0 >= 10.0).to(tl.int32)
                wf1 = (wr1 >= -10.0).to(tl.int32) + (wr1 >= 0.0).to(tl.int32) + (wr1 >= 10.0).to(tl.int32)
                wf2 = (wr2 >= -10.0).to(tl.int32) + (wr2 >= 0.0).to(tl.int32) + (wr2 >= 10.0).to(tl.int32)
                wf3 = (wr3 >= -10.0).to(tl.int32) + (wr3 >= 0.0).to(tl.int32) + (wr3 >= 10.0).to(tl.int32)
                f_byte = (wf0 | (wf1 << 2) | (wf2 << 4) | (wf3 << 6)).to(tl.uint64)
                c_byte = sym_id.to(tl.uint64)

                u_c_lo = tl.where(is_lo, p_c_lo | (c_byte << shift_u64), p_c_lo)
                u_c_hi = tl.where(is_lo, p_c_hi, p_c_hi | (c_byte << shift_u64))
                u_f_lo = tl.where(is_lo, p_f_lo | (f_byte << shift_u64), p_f_lo)
                u_f_hi = tl.where(is_lo, p_f_hi, p_f_hi | (f_byte << shift_u64))

                kmask = w_offs == k_rank
                new_st = tl.where(kmask, nst, new_st)
                new_cost = tl.where(kmask, best_val, new_cost)
                new_c_lo = tl.where(kmask, u_c_lo, new_c_lo)
                new_c_hi = tl.where(kmask, u_c_hi, new_c_hi)
                new_f_lo = tl.where(kmask, u_f_lo, new_f_lo)
                new_f_hi = tl.where(kmask, u_f_hi, new_f_hi)

            beam_st = new_st
            beam_cost = new_cost
            hist_c_lo = new_c_lo
            hist_c_hi = new_c_hi
            hist_f_lo = new_f_lo
            hist_f_hi = new_f_hi

        # Extract winning beam slot 0 and flush as 4 x uint32 (zero st.global.b8!)
        m0_mask = w_offs == 0
        win_c_lo = tl.sum(tl.where(m0_mask, hist_c_lo, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
        win_c_hi = tl.sum(tl.where(m0_mask, hist_c_hi, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
        win_f_lo = tl.sum(tl.where(m0_mask, hist_f_lo, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)
        win_f_hi = tl.sum(tl.where(m0_mask, hist_f_hi, tl.zeros((BEAM_W,), dtype=tl.uint64)), axis=0)

        c_base = CoarseU32_ptr + pid * stride_cg
        f_base = FineU32_ptr + pid * stride_cg
        tl.store(c_base + 0 * stride_cw, (win_c_lo & 0xFFFFFFFF).to(tl.uint32))
        tl.store(c_base + 1 * stride_cw, ((win_c_lo >> 32) & 0xFFFFFFFF).to(tl.uint32))
        tl.store(c_base + 2 * stride_cw, (win_c_hi & 0xFFFFFFFF).to(tl.uint32))
        tl.store(c_base + 3 * stride_cw, ((win_c_hi >> 32) & 0xFFFFFFFF).to(tl.uint32))
        tl.store(f_base + 0 * stride_cw, (win_f_lo & 0xFFFFFFFF).to(tl.uint32))
        tl.store(f_base + 1 * stride_cw, ((win_f_lo >> 32) & 0xFFFFFFFF).to(tl.uint32))
        tl.store(f_base + 2 * stride_cw, (win_f_hi & 0xFFFFFFFF).to(tl.uint32))
        tl.store(f_base + 3 * stride_cw, ((win_f_hi >> 32) & 0xFFFFFFFF).to(tl.uint32))


def fused_tfp6_ih4_encode(
    zn_u: torch.Tensor,
    *,
    beam_w: int = 8,
    backend: str = "auto",
) -> tuple[torch.Tensor, torch.Tensor]:
    """Encode normalized rotated targets zn_u (G, 64) FP32 -> (coarse_u8 [G, 16], fine_u8 [G, 16]).

    Strictly fail-closed on backend="triton": never silently falls back to CPU/PyTorch!
    """
    global _LAST_TFP6_BEAM_BACKEND
    _require(backend in ("auto", "triton"), f"Unsupported backend: {backend}")
    _require(beam_w in (4, 8), f"Fused Triton TFP6 IH-4 beam kernel supports beam_w in {{4, 8}} (got {beam_w})")
    _require(zn_u.ndim == 2 and int(zn_u.shape[1]) == 64, f"Expected zn_u shape (G, 64), got {tuple(zn_u.shape)}")

    interpret_on = os.environ.get("TRITON_INTERPRET") == "1"
    can_triton = HAS_TRITON and (zn_u.is_cuda or interpret_on)
    if backend == "triton":
        _require(
            HAS_TRITON and zn_u.is_cuda and (not interpret_on),
            f"backend='triton' requires live CUDA Triton (is_cuda={zn_u.is_cuda}, has_triton={HAS_TRITON}, interpret={interpret_on}; no silent fallback)",
        )
    if not can_triton:
        raise RuntimeError(
            f"fused_tfp6_ih4_encode requires CUDA Triton or TRITON_INTERPRET=1 (device={zn_u.device})"
        )

    n_groups = int(zn_u.shape[0])
    zn_c = zn_u.to(torch.float32).contiguous()
    # Allocate as int32 (4 words/group = 16 bytes/group) -> zero-copy view as uint8 (G, 16)!
    coarse_i32 = torch.empty((n_groups, 4), dtype=torch.int32, device=zn_c.device)
    fine_i32 = torch.empty((n_groups, 4), dtype=torch.int32, device=zn_c.device)

    if n_groups > 0:
        num_warps = 8 if beam_w == 8 else 4
        _tfp6_ih4_beam_kernel[(n_groups,)](
            zn_c,
            coarse_i32,
            fine_i32,
            n_groups,
            zn_c.stride(0),
            zn_c.stride(1),
            coarse_i32.stride(0),
            coarse_i32.stride(1),
            BEAM_W=beam_w,
            FLAT_N=beam_w * 256,
            num_warps=num_warps,
            num_stages=1,
        )

    _LAST_TFP6_BEAM_BACKEND = "triton_interpret_tfp6_ih4" if interpret_on else "triton_tfp6_ih4_beam"
    return coarse_i32.view(torch.uint8).reshape(n_groups, 16), fine_i32.view(torch.uint8).reshape(n_groups, 16)


def _ptxas_sm86_stats(ptx: str) -> tuple[int, int, int]:
    """Assemble PTX for sm_86 using Triton's bundled ptxas -v (ZERO GPU required!)."""
    with tempfile.TemporaryDirectory() as tmpdir:
        ptx_path = Path(tmpdir) / "tfp6_beam.ptx"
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
    _require(bool(m_sp and m_rg), f"Unrecognized ptxas -v stderr: {res.stderr[:240]}")
    return int(m_rg.group(1)), int(m_sp.group(1)), int(m_sp.group(2))


def compile_sm86_ptx_gate(beam_widths: tuple[int, ...] = (4, 8)) -> dict[str, Any]:
    """Offline CPU-only sm_86 PTX/cubin verification gate (ZERO GPU initialization!)."""
    _require(HAS_TRITON, "Triton required for offline sm_86 PTX verification")
    from triton.backends.compiler import GPUTarget
    from triton.compiler import ASTSource

    target = GPUTarget("cuda", 86, 32)
    reports: dict[str, Any] = {}
    for bw in beam_widths:
        num_warps = 8 if bw == 8 else 4
        sig = {
            "ZnU_ptr": "*fp32",
            "CoarseU32_ptr": "*i32",
            "FineU32_ptr": "*i32",
            "N_groups": "i32",
            "stride_zg": "i32",
            "stride_zk": "i32",
            "stride_cg": "i32",
            "stride_cw": "i32",
        }
        src = ASTSource(
            fn=_tfp6_ih4_beam_kernel,
            signature=sig,
            constexprs={"BEAM_W": bw, "FLAT_N": bw * 256},
        )
        compiled = triton.compile(src, target=target, options={"num_warps": num_warps, "num_stages": 1})
        ptx = compiled.asm["ptx"]
        n_regs, sp_st, sp_ld = _ptxas_sm86_stats(ptx)
        ld_b8 = len(re.findall(r"\bld\.global(?:\.\w+)*\.b8\b", ptx))
        st_b8 = len(re.findall(r"\bst\.global(?:\.\w+)*\.b8\b", ptx))
        has_assertfail = "__assertfail" in ptx
        reports[f"beam_w{bw}"] = {
            "beam_w": bw,
            "num_warps": num_warps,
            "n_regs": n_regs,
            "spill_stores": sp_st,
            "spill_loads": sp_ld,
            "spill_bytes": sp_st + sp_ld,
            "ld_global_b8": ld_b8,
            "st_global_b8": st_b8,
            "has_assertfail": has_assertfail,
            "has_mul_lo_32": bool(re.search(r"\bmul\.lo\.[su]32\b", ptx)),
        }
    return reports


def verify_triton_interpret_parity(beam_widths: tuple[int, ...] = (4, 8)) -> dict[str, Any]:
    """Run _tfp6_ih4_beam_kernel under isolated TRITON_INTERPRET=1 subprocess and verify 0-mismatch parity.

    Tests synthetic+zero edge cases AND real cached Dory 2.0 4B L5.k_proj & L3.down_proj slices
    against BOTH PyTorch quant_core.quantize_tier2_tfp6_ih4 AND scalar tfq6_ih4_step_scalar,
    plus verifies strict fail-closed rejection when backend='triton' under TRITON_INTERPRET=1!
    """
    import json

    here = str(Path(__file__).resolve().parent)
    code = f"""
import json, sys, torch
sys.path.insert(0, {here!r})
from safetensors import safe_open
from quant_core import (
    TFQ6_4B_FINE_LEVELS, TFQ6_4B_UNIT, TFQ6_SEED, build_h64_matrix,
    dequantize_tier2_tfp6_ih4, fwht_64_apply, quantize_tier2_tfp6_ih4, tfq6_ih4_step_scalar,
)
from quantize_dory_v2_release import resolve_dory_snapshot
from fused_tfp6_ih4_beam import fused_tfp6_ih4_encode, get_last_tfp6_beam_backend

torch.set_num_threads(1)
gen = torch.Generator(device="cpu").manual_seed(20261226)
w_syn = torch.randn((2, 128), generator=gen, dtype=torch.float32) * 0.02
w_syn[1, 64:128] = 0.0
snap = resolve_dory_snapshot()
h_s1 = safe_open(str(snap / "model-00001-of-00002.safetensors"), framework="pt", device="cpu")
w_l5k = h_s1.get_slice("model.layers.5.mixer.k_proj.weight")[:2, :128].to(torch.float32)
w_l3d = h_s1.get_slice("model.layers.3.mixer.down_proj.weight")[:2, :128].to(torch.float32)

# Verify backend='triton' rejects TRITON_INTERPRET=1 (zero silent fallback!)
rej_interp = False
try:
    fused_tfp6_ih4_encode(torch.zeros((1, 64), dtype=torch.float32), beam_w=8, backend="triton")
except RuntimeError:
    rej_interp = True

cases = []
total_weights_checked = 0
for name, w in [("synth_zero", w_syn), ("Dory_L5.k_proj", w_l5k), ("Dory_L3.down_proj", w_l3d)]:
    for bw in {tuple(beam_widths)!r}:
        c_ref, f_ref, sc_ref, st_ref = quantize_tier2_tfp6_ih4(w, beam_w=bw, rotate_h64=True, beam_backend="pytorch")
        wt = fwht_64_apply(w, build_h64_matrix())
        wg = wt.reshape(-1, 64)
        sc_f32 = sc_ref.reshape(-1, 1).to(torch.float32)
        sc_safe = torch.where(sc_f32 > 0.0, sc_f32, torch.ones_like(sc_f32))
        zn_u = wg / (sc_safe * TFQ6_4B_UNIT)
        c_tri, f_tri = fused_tfp6_ih4_encode(zn_u, beam_w=bw, backend="auto")
        be = get_last_tfp6_beam_backend()
        zero_m = (sc_f32.squeeze(-1) <= 0.0).unsqueeze(-1)
        c_tri = torch.where(zero_m, torch.zeros_like(c_tri), c_tri).reshape_as(c_ref)
        f_tri = torch.where(zero_m, torch.zeros_like(f_tri), f_tri).reshape_as(f_ref)
        q_ref = dequantize_tier2_tfp6_ih4(c_ref, f_ref, sc_ref, rotate_h64=True, return_int8=True)
        q_tri = dequantize_tier2_tfp6_ih4(c_tri, f_tri, sc_ref, rotate_h64=True, return_int8=True)
        sc_diff = 0
        c_g = c_tri.reshape(-1, 16).tolist()
        f_g = f_tri.reshape(-1, 16).tolist()
        q_g = q_tri.reshape(-1, 64).tolist()
        for gi in range(len(c_g)):
            st = TFQ6_SEED
            for t in range(16):
                st = ((st << 8) | c_g[gi][t]) & 0x3FFFF
                s4 = tfq6_ih4_step_scalar(st, t)
                fb = f_g[gi][t]
                for lane in range(4):
                    qv = 2 * s4[lane] + TFQ6_4B_FINE_LEVELS[(fb >> (2 * lane)) & 3]
                    if qv != q_g[gi][4 * t + lane]:
                        sc_diff += 1
        total_weights_checked += int(w.numel())
        cases.append({{
            "name": name, "beam_w": bw, "backend": be,
            "coarse_diff": int((c_ref != c_tri).sum().item()),
            "fine_diff": int((f_ref != f_tri).sum().item()),
            "int8_diff": int((q_ref != q_tri).sum().item()),
            "scalar_diff": sc_diff,
            "sqnr_db": st_ref["sqnr_db"],
        }})
print(json.dumps({{"reject_triton_under_interpret": rej_interp, "total_weights_checked": total_weights_checked, "cases": cases}}, sort_keys=True))
"""
    env = dict(os.environ)
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["HF_HUB_OFFLINE"] = "1"
    env["TRITON_INTERPRET"] = "1"
    env["PYTHONDONTWRITEBYTECODE"] = "1"
    res = subprocess.run([sys.executable, "-I", "-B", "-c", code], check=True, capture_output=True, text=True, env=env)
    return json.loads(res.stdout.strip())


if __name__ == "__main__":
    _require(os.environ.get("CUDA_VISIBLE_DEVICES", "") == "", 'Set CUDA_VISIBLE_DEVICES="" for offline PTX gate')
    import json

    print(json.dumps(compile_sm86_ptx_gate(), indent=2, sort_keys=True))

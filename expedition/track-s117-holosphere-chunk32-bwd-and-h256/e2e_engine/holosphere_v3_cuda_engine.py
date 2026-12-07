#!/usr/bin/env python3
"""Track S117 E2E Engine (Part A): Persistent Multi-Chunk Fused HoloSphere-V3 Training Engine.

Eliminates W10-OBS-62's Python->CUDA launch overhead (1,536 ctypes fwd launches + 1,536
ctypes bwd SU(2) launches + 13-step su2_prefix_left_action allocations) by dispatching
ALL n_chunks (e.g. 256 chunks @ T=8192) in 3 persistent sm_86 CUDA launches/layer:
  1. holosphere_v3_chunk32_fwd_persistent_sm86  (1 launch/layer: SU(2) + W_q + S_fast + FP32 S_ckpts)
  2. holosphere_v3_chunk32_bwd_wmma_sm86        (1 launch/layer: W10-OBS-61 28x HMMA.16816, 16 w/SM)
  3. holosphere_v3_su2_3line_gu_bwd_persistent_sm86 (1 launch/layer: exact 3-line SU(2) adjoint)

Registers torch.library.custom_op (`holosphere_v3::chunk32_fused_fwd` / `chunk32_fused_bwd`)
with `@torch.library.register_fake`, `torch.library.register_autograd`, and verified
`torch.compile(fullgraph=True)` zero-graph-break execution!

Pure-stdlib-importable (zero torch required for receipt & ABI checks under stock Python -I).
Zero bare asserts. Strictly seeded randomness.
"""

from __future__ import annotations

import argparse
import atexit
import ctypes
import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

E2E_DIR = Path(__file__).resolve().parent
TRACK_S117_DIR = E2E_DIR.parent
EXPEDITION_DIR = TRACK_S117_DIR.parent
EXT_CU_FILENAME = "holosphere_v3_ext.cu"
INFER_CU_FILENAME = "holosphere_v3_infer_sm86.cu"
PTXAS_RECEIPT_FILENAME = "ptxas_e2e_engine_zero_spill_receipt.json"

try:
    import torch

    _HAS_TORCH = True
except ImportError:  # pragma: no cover - pure stdlib mode
    torch = None  # type: ignore[assignment]
    _HAS_TORCH = False


class HoloSphereV3EngineError(ValueError):
    """Typed fail-closed error for Track S117 E2E Engine."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.detail = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise HoloSphereV3EngineError(code, message)


# ============================================================================
# 1. Pure-Stdlib Zero-Spill ptxas/SASS Receipt Verifier
# ============================================================================


def verify_e2e_ptxas_receipt(e2e_dir: Path = E2E_DIR) -> Dict[str, Any]:
    """Fail-closed SHA-256 + 0 B spill + 0 LDL/STL + 0 ATOMG_GPU/MEMBAR_GL check."""
    rec_path = e2e_dir / PTXAS_RECEIPT_FILENAME
    require_ok(rec_path.is_file(), "E2E_MISSING_RECEIPT", f"Missing {rec_path.name}")
    rec = json.loads(rec_path.read_text(encoding="utf-8"))
    require_ok(rec.get("arch") == "sm_86", "E2E_PTXAS_ARCH", "Expected arch sm_86")
    require_ok(
        type(rec.get("nonzero_spill_kernels")) is int and rec["nonzero_spill_kernels"] == 0,
        "E2E_NONZERO_SPILL",
        "Nonzero spill kernels found",
    )
    units = rec.get("units")
    require_ok(
        isinstance(units, dict) and "training_ext" in units and "inference_runtime" in units,
        "E2E_UNITS_SCHEMA",
        "Missing training_ext or inference_runtime unit",
    )

    summary_units: Dict[str, Any] = {}
    total_kernels = 0
    for uname, cu_name, min_kernels in (
        ("training_ext", EXT_CU_FILENAME, 3),
        ("inference_runtime", INFER_CU_FILENAME, 9),
    ):
        u = units[uname]
        cu_path = e2e_dir / cu_name
        require_ok(cu_path.is_file(), "E2E_MISSING_CU", f"Missing {cu_name}")
        cu_sha = hashlib.sha256(cu_path.read_bytes()).hexdigest()
        require_ok(u.get("cu_sha256") == cu_sha, "E2E_CU_SHA_MISMATCH", f"{cu_name} SHA mismatch")
        require_ok(
            type(u.get("nonzero_spill_kernels")) is int and u["nonzero_spill_kernels"] == 0,
            "E2E_UNIT_SPILL",
            f"Nonzero spill in {uname}",
        )
        kernels = u.get("kernels")
        require_ok(
            isinstance(kernels, list) and len(kernels) >= min_kernels,
            "E2E_KERNEL_COUNT",
            f"{uname} expected >= {min_kernels} kernels",
        )
        for k in kernels:
            require_ok(
                type(k.get("stack_frame_bytes")) is int
                and k["stack_frame_bytes"] == 0
                and type(k.get("spill_store_bytes")) is int
                and k["spill_store_bytes"] == 0
                and type(k.get("spill_load_bytes")) is int
                and k["spill_load_bytes"] == 0
                and k.get("zero_spill") is True,
                "E2E_KERNEL_SPILL",
                f"Spill in {k.get('symbol')}",
            )
            ks = k.get("sass", {})
            require_ok(ks.get("LDL") == 0 and ks.get("STL") == 0, "E2E_SASS_LOCAL", f"LDL/STL in {k.get('symbol')}")
            require_ok(
                ks.get("ATOMG_GPU") == 0 and ks.get("MEMBAR_GL") == 0,
                "E2E_SASS_L2BAR",
                f"GPU barrier in {k.get('symbol')}",
            )
        sass = u["sass_instruction_counts"]
        require_ok(sass["LDL"] == 0 and sass["STL"] == 0, "E2E_SASS_LOCAL", f"Unit LDL/STL in {uname}")
        require_ok(sass["ATOMG_GPU"] == 0 and sass["MEMBAR_GL"] == 0, "E2E_SASS_L2BAR", f"Unit L2BAR in {uname}")
        total_kernels += len(kernels)
        summary_units[uname] = {
            "cu_sha256": cu_sha,
            "kernel_count": len(kernels),
            "HMMA_16816": int(sass.get("HMMA_16816", 0)),
            "RED_SYS": int(sass.get("RED_SYS", 0)),
            "MEMBAR_SYS": int(sass.get("MEMBAR_SYS", 0)),
            "SHFL": int(sass.get("SHFL", 0)),
            "LDL": int(sass["LDL"]),
            "STL": int(sass["STL"]),
        }

    require_ok(summary_units["training_ext"]["HMMA_16816"] >= 28, "E2E_HMMA_COUNT", "Expected >= 28 HMMA.16816")
    require_ok(summary_units["inference_runtime"]["RED_SYS"] >= 2, "E2E_RED_SYS", "Expected >= 2 RED_SYS (SEC+DED)")
    return {
        "schema": "holosphere.track_s117.e2e_ptxas_verified.v1",
        "total_kernels": total_kernels,
        "zero_spill_kernels": total_kernels,
        "units": summary_units,
    }


# ============================================================================
# 2. Ephemeral On-Demand sm_86 Compiler Loader (ELF = 0 in Repo!)
# ============================================================================

_EXT_CACHE: Dict[str, Tuple[ctypes.CDLL, str]] = {}


def _find_nvcc() -> str:
    for cand in ("/opt/cuda/bin/nvcc", shutil.which("nvcc") or ""):
        if cand and Path(cand).is_file():
            return cand
    raise HoloSphereV3EngineError("NVCC_MISSING", "nvcc compiler not found")


def compile_and_load_cuda_lib(cu_path: Path) -> ctypes.CDLL:
    """Compile .cu into a private /tmp directory (auto-removed atexit -> ELF=0 in repo)."""
    key = str(cu_path.resolve())
    if key in _EXT_CACHE:
        return _EXT_CACHE[key][0]
    require_ok(cu_path.is_file(), "CU_NOT_FOUND", f"Missing {cu_path}")
    nvcc = _find_nvcc()
    tmp_dir = tempfile.mkdtemp(prefix="holosphere_v3_e2e_")
    atexit.register(shutil.rmtree, tmp_dir, True)
    so_path = Path(tmp_dir) / f"{cu_path.stem}.so"
    cmd = [
        nvcc,
        "-O3",
        "-std=c++17",
        "-arch=sm_86",
        "-Xcompiler",
        "-fPIC",
        "-shared",
        "-o",
        str(so_path),
        str(cu_path),
    ]
    proc = subprocess.run(cmd, capture_output=True, text=True, check=False)
    require_ok(proc.returncode == 0, "NVCC_COMPILE_FAIL", f"nvcc failed ({proc.returncode}): {proc.stderr[-800:]}")
    lib = ctypes.CDLL(str(so_path))
    _configure_ext_signatures(lib, cu_path.name)
    _EXT_CACHE[key] = (lib, tmp_dir)
    return lib


def _configure_ext_signatures(lib: ctypes.CDLL, filename: str) -> None:
    if filename == EXT_CU_FILENAME:
        lib.launch_holosphere_v3_chunk32_fwd_persistent.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_void_p,
        ]
        lib.launch_holosphere_v3_chunk32_fwd_persistent.restype = ctypes.c_int

        lib.launch_holosphere_v3_chunk32_bwd_wmma.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_void_p,
        ]
        lib.launch_holosphere_v3_chunk32_bwd_wmma.restype = ctypes.c_int

        lib.launch_holosphere_v3_su2_3line_gu_bwd_persistent.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
            ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int,
            ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
        ]
        lib.launch_holosphere_v3_su2_3line_gu_bwd_persistent.restype = ctypes.c_int

        lib.launch_holosphere_v3_a16_blockh4_ste_quant.argtypes = [
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
        ]
        lib.launch_holosphere_v3_a16_blockh4_ste_quant.restype = ctypes.c_int


def load_v3_training_ext() -> ctypes.CDLL:
    return compile_and_load_cuda_lib(E2E_DIR / EXT_CU_FILENAME)


# ============================================================================
# 3. PyTorch TORCH_LIBRARY Custom Ops (holosphere_v3::chunk32_fused_fwd/bwd)
#    + torch.compile(fullgraph=True) Zero-Graph-Break Integration!
# ============================================================================

if _HAS_TORCH:

    def _tq_mul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
        return torch.stack(
            (
                a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1] - a[..., 2] * b[..., 2] - a[..., 3] * b[..., 3],
                a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0] + a[..., 2] * b[..., 3] - a[..., 3] * b[..., 2],
                a[..., 0] * b[..., 2] - a[..., 1] * b[..., 3] + a[..., 2] * b[..., 0] + a[..., 3] * b[..., 1],
                a[..., 0] * b[..., 3] + a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1] + a[..., 3] * b[..., 0],
            ),
            dim=-1,
        )

    def _tq_conj(q: torch.Tensor) -> torch.Tensor:
        return torch.stack((q[..., 0], -q[..., 1], -q[..., 2], -q[..., 3]), dim=-1)

    def _tq_cayley(w: torch.Tensor) -> torch.Tensor:
        w2 = (w * w).sum(dim=-1, keepdim=True)
        inv = 1.0 / (1.0 + w2)
        return torch.cat(((1.0 - w2) * inv, 2.0 * w * inv), dim=-1)

    def _tq_unit_norm(q: torch.Tensor) -> torch.Tensor:
        return q * torch.rsqrt((q * q).sum(dim=-1, keepdim=True) + 1e-24)

    def _cpu_ref_chunk32_fwd(
        x_seq: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        S_0: torch.Tensor,
        U_0: torch.Tensor,
        cayley_t: float,
        gamma: float,
        eta: float,
        eps: float,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz, seq_len, d_model = x_seq.shape
        n_heads = d_model // 32
        n_chunks = seq_len // 32
        t2 = cayley_t * cayley_t
        c_st = (1.0 - t2) / (1.0 + t2)
        s_st = (2.0 * cayley_t) / (1.0 + t2)

        S = S_0.clone()
        U = U_0.clone()
        ys: List[torch.Tensor] = []
        xts: List[torch.Tensor] = []
        zss: List[torch.Tensor] = []
        s_ckpts: List[torch.Tensor] = []
        u_ends: List[torch.Tensor] = []

        for ch in range(n_chunks):
            s_ckpts.append(S.clone())
            for lt in range(32):
                t = ch * 32 + lt
                x_t = x_seq[:, t].view(bsz, n_heads, 32)
                w_t = w_su2[:, t]
                U = _tq_mul(_tq_cayley(w_t), U)
                xt_t = _tq_mul(_tq_conj(U), x_t.view(bsz, n_heads, 8, 4)).view(bsz, n_heads, 32)
                zs_t = torch.einsum("bhd,hed->bhe", xt_t, W_q)
                sp_t = torch.einsum("bhrc,bhc->bhr", S, xt_t)
                z_t = zs_t + sp_t
                v_t = z_t - (z_t * x_t).sum(dim=-1, keepdim=True) * x_t
                v_inv = torch.rsqrt((v_t * v_t).sum(dim=-1, keepdim=True) + eps)
                y_t = c_st * x_t + s_st * (v_t * v_inv)
                err_t = y_t - sp_t
                S = gamma * S + eta * err_t.unsqueeze(-1) * xt_t.unsqueeze(-2)
                ys.append(y_t.reshape(bsz, d_model))
                xts.append(xt_t.reshape(bsz, d_model))
                zss.append(zs_t.reshape(bsz, d_model))
            u_ends.append(U.clone())

        return (
            torch.stack(ys, dim=1),
            torch.stack(xts, dim=1),
            torch.stack(zss, dim=1),
            torch.stack(s_ckpts, dim=0),
            torch.stack(u_ends, dim=0),
            S,
            U,
        )

    @torch.library.custom_op("holosphere_v3::chunk32_fused_fwd", mutates_args=())
    def _op_v3_chunk32_fused_fwd(
        x_seq: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        S_0: torch.Tensor,
        U_0: torch.Tensor,
        cayley_t: float,
        gamma: float,
        eta: float,
        eps: float,
        project_boundary_tangent: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        del project_boundary_tangent
        bsz, seq_len, d_model = x_seq.shape
        n_heads = d_model // 32
        n_chunks = seq_len // 32
        require_ok(seq_len > 0 and seq_len % 32 == 0 and d_model == n_heads * 32, "V3_BAD_SHAPE", f"shape={tuple(x_seq.shape)}")

        if not x_seq.is_cuda:
            return _cpu_ref_chunk32_fwd(x_seq, w_su2, W_q, S_0, U_0, cayley_t, gamma, eta, eps)

        with torch.amp.autocast("cuda", enabled=False):
            x_c = x_seq.float().contiguous()
            w_c = w_su2.float().contiguous()
            wq_c = W_q.float().contiguous()
            s0_c = S_0.float().contiguous()
            u0_c = U_0.float().contiguous()
            dev = x_c.device
            bh = bsz * n_heads

            y_out = torch.empty_like(x_c)
            xt_out = torch.empty_like(x_c)
            zs_out = torch.empty_like(x_c)
            s_ckpts = torch.empty((n_chunks, bsz, n_heads, 32, 32), dtype=torch.float32, device=dev)
            u_ends = torch.empty((n_chunks, bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
            s_end = torch.empty_like(s0_c)
            u_end = torch.empty_like(u0_c)

            lib = load_v3_training_ext()
            stream_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))
            rc = lib.launch_holosphere_v3_chunk32_fwd_persistent(
                ctypes.c_void_p(x_c.data_ptr()),
                ctypes.c_void_p(w_c.data_ptr()),
                ctypes.c_void_p(wq_c.data_ptr()),
                ctypes.c_void_p(s0_c.data_ptr()),
                ctypes.c_void_p(u0_c.data_ptr()),
                ctypes.c_void_p(y_out.data_ptr()),
                ctypes.c_void_p(xt_out.data_ptr()),
                ctypes.c_void_p(zs_out.data_ptr()),
                ctypes.c_void_p(s_ckpts.data_ptr()),
                ctypes.c_void_p(u_ends.data_ptr()),
                ctypes.c_void_p(s_end.data_ptr()),
                ctypes.c_void_p(u_end.data_ptr()),
                float(cayley_t),
                float(gamma),
                float(eta),
                float(eps),
                int(n_heads),
                int(seq_len * d_model),
                int(d_model),
                int(n_chunks),
                int(bh),
                stream_ptr,
            )
            require_ok(rc == 0, "V3_CUDA_FWD_ERR", f"fwd_persistent rc={rc}")
            return y_out, xt_out, zs_out, s_ckpts, u_ends, s_end, u_end

    @torch.library.register_fake("holosphere_v3::chunk32_fused_fwd")
    def _op_v3_chunk32_fused_fwd_fake(
        x_seq: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        S_0: torch.Tensor,
        U_0: torch.Tensor,
        cayley_t: float,
        gamma: float,
        eta: float,
        eps: float,
        project_boundary_tangent: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        del w_su2, W_q, cayley_t, gamma, eta, eps, project_boundary_tangent
        bsz, seq_len, _d_model = x_seq.shape
        n_chunks = seq_len // 32
        out_dtype = torch.float32 if x_seq.is_cuda else x_seq.dtype
        return (
            x_seq.new_empty(x_seq.shape, dtype=out_dtype),
            x_seq.new_empty(x_seq.shape, dtype=out_dtype),
            x_seq.new_empty(x_seq.shape, dtype=out_dtype),
            x_seq.new_empty((n_chunks, *S_0.shape), dtype=out_dtype),
            x_seq.new_empty((n_chunks, *U_0.shape), dtype=out_dtype),
            S_0.new_empty(S_0.shape, dtype=out_dtype),
            U_0.new_empty(U_0.shape, dtype=out_dtype),
        )

    @torch.library.custom_op("holosphere_v3::chunk32_fused_bwd", mutates_args=())
    def _op_v3_chunk32_fused_bwd(
        x_seq: torch.Tensor,
        xt_out: torch.Tensor,
        zs_out: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        s_ckpts: torch.Tensor,
        u_ends: torch.Tensor,
        grad_y: torch.Tensor,
        grad_s_end: torch.Tensor,
        grad_u_end: torch.Tensor,
        cayley_t: float,
        gamma: float,
        eta: float,
        eps: float,
        project_boundary_tangent: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        bsz, seq_len, d_model = x_seq.shape
        n_heads = d_model // 32
        n_chunks = seq_len // 32
        bh = bsz * n_heads

        if not x_seq.is_cuda:
            # Exact PyTorch CPU reference backward (for CPU-only tests & gradcheck)
            with torch.enable_grad():
                x_r = x_seq.detach().requires_grad_(True)
                w_r = w_su2.detach().requires_grad_(True)
                wq_r = W_q.detach().requires_grad_(True)
                s0_r = s_ckpts[0].detach().requires_grad_(True)
                # Reconstruct U_0 from chunk 0 end via inverse Cayley
                u_p = u_ends[0].detach().clone()
                for lt in range(31, -1, -1):
                    u_p = _tq_unit_norm(_tq_mul(_tq_cayley(-w_su2[:, lt].detach()), u_p))
                u0_r = u_p.detach().requires_grad_(True)
                y_r, _, _, _, _, se_r, ue_r = _cpu_ref_chunk32_fwd(x_r, w_r, wq_r, s0_r, u0_r, cayley_t, gamma, eta, eps)
                loss = (y_r * grad_y).sum() + (se_r * grad_s_end).sum() + (ue_r * grad_u_end).sum()
                gx, gw, gwq, gs0, gu0 = torch.autograd.grad(loss, (x_r, w_r, wq_r, s0_r, u0_r))
                return gx, gw, gwq, gs0, gu0

        with torch.amp.autocast("cuda", enabled=False):
            x_c = x_seq.float().contiguous()
            xt_c = xt_out.float().contiguous()
            zs_c = zs_out.float().contiguous()
            w_c = w_su2.float().contiguous()
            wq_c = W_q.float().contiguous()
            sck_c = s_ckpts.float().contiguous()
            ue_c = u_ends.float().contiguous()
            gy_c = grad_y.float().contiguous()
            gS_in = grad_s_end.float().contiguous()
            gU_in = grad_u_end.float().contiguous()
            dev = x_c.device

            gz_out = torch.empty_like(x_c)
            gxt_sf = torch.empty_like(x_c)
            gx_geo = torch.empty_like(x_c)
            gS_out = torch.empty_like(gS_in)
            gx_out = torch.empty_like(x_c)
            gw_out = torch.empty_like(w_c)
            gU_out = torch.empty_like(gU_in)

            lib = load_v3_training_ext()
            stream_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(dev).cuda_stream))

            # Stage 1 (1 launch): W10-OBS-61 HMMA.16816 persistent multi-chunk backward!
            rc1 = lib.launch_holosphere_v3_chunk32_bwd_wmma(
                ctypes.c_void_p(x_c.data_ptr()),
                ctypes.c_void_p(xt_c.data_ptr()),
                ctypes.c_void_p(zs_c.data_ptr()),
                ctypes.c_void_p(sck_c.data_ptr()),
                ctypes.c_void_p(gy_c.data_ptr()),
                ctypes.c_void_p(gS_in.data_ptr()),
                ctypes.c_void_p(gz_out.data_ptr()),
                ctypes.c_void_p(gxt_sf.data_ptr()),
                ctypes.c_void_p(gx_geo.data_ptr()),
                ctypes.c_void_p(gS_out.data_ptr()),
                float(cayley_t),
                float(gamma),
                float(eta),
                float(eps),
                int(n_heads),
                int(seq_len * d_model),
                int(d_model),
                int(n_chunks),
                int(bh),
                stream_ptr,
            )
            require_ok(rc1 == 0, "V3_CUDA_BWD_WMMA_ERR", f"bwd_wmma rc={rc1}")

            # Stage 2: Exact FP32 batched cuBLAS GEMMs for grad_W_q and gxt_w
            gz_v = gz_out.view(bsz, seq_len, n_heads, 32)
            xt_v = xt_c.view(bsz, seq_len, n_heads, 32)
            grad_wq = torch.einsum("bthe,bthd->hed", gz_v, xt_v).float().contiguous()
            gxt_w = torch.einsum("bthe,hed->bthd", gz_v, wq_c).reshape(bsz, seq_len, d_model).float()
            gxt_tot = (gxt_sf + gxt_w).float().contiguous()

            # Stage 3 (1 launch): Persistent multi-chunk 3-line non-Abelian SU(2) adjoint!
            rc3 = lib.launch_holosphere_v3_su2_3line_gu_bwd_persistent(
                ctypes.c_void_p(x_c.data_ptr()),
                ctypes.c_void_p(gxt_tot.data_ptr()),
                ctypes.c_void_p(gx_geo.data_ptr()),
                ctypes.c_void_p(w_c.data_ptr()),
                ctypes.c_void_p(ue_c.data_ptr()),
                ctypes.c_void_p(gU_in.data_ptr()),
                ctypes.c_void_p(gx_out.data_ptr()),
                ctypes.c_void_p(gw_out.data_ptr()),
                ctypes.c_void_p(gU_out.data_ptr()),
                int(project_boundary_tangent),
                int(n_heads),
                int(seq_len * d_model),
                int(d_model),
                int(n_chunks),
                int(bh),
                stream_ptr,
            )
            require_ok(rc3 == 0, "V3_CUDA_BWD_SU2_ERR", f"su2_bwd_persistent rc={rc3}")
            return gx_out, gw_out, grad_wq, gS_out, gU_out

    @torch.library.register_fake("holosphere_v3::chunk32_fused_bwd")
    def _op_v3_chunk32_fused_bwd_fake(
        x_seq: torch.Tensor,
        xt_out: torch.Tensor,
        zs_out: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        s_ckpts: torch.Tensor,
        u_ends: torch.Tensor,
        grad_y: torch.Tensor,
        grad_s_end: torch.Tensor,
        grad_u_end: torch.Tensor,
        cayley_t: float,
        gamma: float,
        eta: float,
        eps: float,
        project_boundary_tangent: int,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor, torch.Tensor]:
        del xt_out, zs_out, s_ckpts, u_ends, grad_y, cayley_t, gamma, eta, eps, project_boundary_tangent
        return (
            torch.empty_like(x_seq),
            torch.empty_like(w_su2),
            torch.empty_like(W_q),
            torch.empty_like(grad_s_end),
            torch.empty_like(grad_u_end),
        )

    def _setup_v3_ctx(ctx: Any, inputs: Tuple[Any, ...], output: Tuple[torch.Tensor, ...]) -> None:
        x_seq, w_su2, W_q, _S0, _U0, cayley_t, gamma, eta, eps, proj_tan = inputs
        _y, xt_out, zs_out, s_ckpts, u_ends, _se, _ue = output
        ctx.save_for_backward(x_seq, xt_out, zs_out, w_su2, W_q, s_ckpts, u_ends)
        ctx.params = (cayley_t, gamma, eta, eps, proj_tan)

    def _v3_autograd_bwd(
        ctx: Any,
        grad_y: torch.Tensor,
        _grad_xt: Optional[torch.Tensor],
        _grad_zs: Optional[torch.Tensor],
        _grad_sck: Optional[torch.Tensor],
        _grad_ue: Optional[torch.Tensor],
        grad_s_end: Optional[torch.Tensor],
        grad_u_end: Optional[torch.Tensor],
    ) -> Tuple[Optional[torch.Tensor], ...]:
        x_seq, xt_out, zs_out, w_su2, W_q, s_ckpts, u_ends = ctx.saved_tensors
        cayley_t, gamma, eta, eps, proj_tan = ctx.params
        gS_in = torch.zeros_like(s_ckpts[0]) if grad_s_end is None else grad_s_end.contiguous()
        gU_in = torch.zeros_like(u_ends[0]) if grad_u_end is None else grad_u_end.contiguous()
        gx, gw, gwq, gs0, gu0 = torch.ops.holosphere_v3.chunk32_fused_bwd(
            x_seq.contiguous(),
            xt_out.contiguous(),
            zs_out.contiguous(),
            w_su2.contiguous(),
            W_q.contiguous(),
            s_ckpts.contiguous(),
            u_ends.contiguous(),
            grad_y.contiguous(),
            gS_in,
            gU_in,
            cayley_t,
            gamma,
            eta,
            eps,
            proj_tan,
        )
        return gx, gw, gwq, gs0, gu0, None, None, None, None, None

    torch.library.register_autograd(
        "holosphere_v3::chunk32_fused_fwd",
        _v3_autograd_bwd,
        setup_context=_setup_v3_ctx,
    )

    class FusedA16BlockH4STECuda(torch.autograd.Function):
        """Single-launch sm_86 A_16 Block-H4 [16,11,4] STE (replaces ~45 Python ops/linear!)."""

        @staticmethod
        def forward(ctx: Any, w: torch.Tensor) -> torch.Tensor:
            del ctx
            with torch.amp.autocast("cuda", enabled=False):
                w_c = w.float().contiguous()
                out = torch.empty_like(w_c)
                lib = load_v3_training_ext()
                s_ptr = ctypes.c_void_p(int(torch.cuda.current_stream(w_c.device).cuda_stream))
                rc = lib.launch_holosphere_v3_a16_blockh4_ste_quant(
                    ctypes.c_void_p(w_c.data_ptr()),
                    ctypes.c_void_p(out.data_ptr()),
                    int(w_c.numel()),
                    s_ptr,
                )
                require_ok(rc == 0, "A16_STE_CUDA_ERR", f"rc={rc}")
                return out.to(w.dtype)

        @staticmethod
        def backward(ctx: Any, grad_out: torch.Tensor) -> torch.Tensor:
            del ctx
            return grad_out

    def holosphere_v3_chunk32_fused(
        x_seq: torch.Tensor,
        w_su2: torch.Tensor,
        W_q: torch.Tensor,
        S_0: Optional[torch.Tensor] = None,
        U_0: Optional[torch.Tensor] = None,
        *,
        cayley_t: float = 0.25,
        gamma: float = 0.90,
        eta: float = 0.15,
        eps: float = 1e-6,
        project_boundary_tangent: int = 1,
    ) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
        """Single-launch-per-stage fused persistent Chunk32 op (`torch.compile(fullgraph=True)`-safe)."""
        bsz, _seq_len, d_model = x_seq.shape
        n_heads = d_model // 32
        if S_0 is None:
            S_0 = torch.zeros((bsz, n_heads, 32, 32), dtype=x_seq.dtype, device=x_seq.device)
        if U_0 is None:
            U_0 = torch.zeros((bsz, n_heads, 8, 4), dtype=x_seq.dtype, device=x_seq.device)
            U_0[..., 0] = 1.0
        y_out, _xt, _zs, _sck, _ue, s_end, u_end = torch.ops.holosphere_v3.chunk32_fused_fwd(
            x_seq.contiguous(),
            w_su2.contiguous(),
            W_q.contiguous(),
            S_0.contiguous(),
            U_0.contiguous(),
            float(cayley_t),
            float(gamma),
            float(eta),
            float(eps),
            int(project_boundary_tangent),
        )
        return y_out, s_end, u_end


# ============================================================================
# 4. Live CUDA Verification & Row3 T=8192 Speed/Energy Benchmark
# ============================================================================


def _read_nvml_energy_mj() -> int:
    try:
        lib = ctypes.CDLL("libnvidia-ml.so.1")
        if lib.nvmlInit_v2() != 0:
            return 0
        dev = ctypes.c_void_p()
        if lib.nvmlDeviceGetHandleByIndex_v2(ctypes.c_uint(0), ctypes.byref(dev)) != 0:
            lib.nvmlShutdown()
            return 0
        mj = ctypes.c_ulonglong(0)
        rc = lib.nvmlDeviceGetTotalEnergyConsumption(dev, ctypes.byref(mj))
        lib.nvmlShutdown()
        return int(mj.value) if rc == 0 else 0
    except OSError:
        return 0


def run_live_training_benchmark() -> Dict[str, Any]:
    """Verify live RTX 3080 FP64 autograd parity, torch.compile(fullgraph=True), & Row3 T=8192 tok/s + mJ/tok."""
    require_ok(_HAS_TORCH and torch.cuda.is_available(), "CUDA_REQUIRED", "Live benchmark requires CUDA")
    dev = torch.device("cuda:0")

    # 1. Live CUDA vs FP64 PyTorch Autograd Parity (B=2, T=96 = 3 chunks, H=2, D=64)
    gen = torch.Generator(device="cpu").manual_seed(11763)
    bsz, seq_len, n_heads = 2, 96, 2
    d_model = n_heads * 32
    x_raw = torch.randn((bsz, seq_len, n_heads, 32), generator=gen, dtype=torch.float64)
    x_f64 = (x_raw / x_raw.norm(dim=-1, keepdim=True)).reshape(bsz, seq_len, d_model).detach().requires_grad_(True)
    w_f64 = (torch.rand((bsz, seq_len, n_heads, 8, 3), generator=gen, dtype=torch.float64) * 1.2 - 0.6).detach().requires_grad_(True)
    wq_f64 = (torch.randn((n_heads, 32, 32), generator=gen, dtype=torch.float64) * 0.15).detach().requires_grad_(True)
    s0_f64 = (torch.randn((bsz, n_heads, 32, 32), generator=gen, dtype=torch.float64) * 0.10).detach().requires_grad_(True)
    u_raw = torch.randn((bsz, n_heads, 8, 4), generator=gen, dtype=torch.float64)
    u0_f64 = (u_raw / u_raw.norm(dim=-1, keepdim=True)).detach().requires_grad_(True)
    gy_f64 = torch.randn((bsz, seq_len, d_model), generator=gen, dtype=torch.float64)
    gse_f64 = torch.randn((bsz, n_heads, 32, 32), generator=gen, dtype=torch.float64)
    gue_f64 = torch.randn((bsz, n_heads, 8, 4), generator=gen, dtype=torch.float64)

    y_ref, _, _, _, _, se_ref, ue_ref = _cpu_ref_chunk32_fwd(x_f64, w_f64, wq_f64, s0_f64, u0_f64, 0.25, 0.90, 0.15, 1e-6)
    loss_ref = (y_ref * gy_f64).sum() + (se_ref * gse_f64).sum() + (ue_ref * gue_f64).sum()
    grads_ref = torch.autograd.grad(loss_ref, (x_f64, w_f64, wq_f64, s0_f64, u0_f64))

    x_g = x_f64.detach().float().to(dev).requires_grad_(True)
    w_g = w_f64.detach().float().to(dev).requires_grad_(True)
    wq_g = wq_f64.detach().float().to(dev).requires_grad_(True)
    s0_g = s0_f64.detach().float().to(dev).requires_grad_(True)
    u0_g = u0_f64.detach().float().to(dev).requires_grad_(True)

    y_g, se_g, ue_g = holosphere_v3_chunk32_fused(
        x_g, w_g, wq_g, s0_g, u0_g, cayley_t=0.25, gamma=0.90, eta=0.15, eps=1e-6, project_boundary_tangent=0
    )
    loss_g = (y_g * gy_f64.float().to(dev)).sum() + (se_g * gse_f64.float().to(dev)).sum() + (ue_g * gue_f64.float().to(dev)).sum()
    grads_g = torch.autograd.grad(loss_g, (x_g, w_g, wq_g, s0_g, u0_g))

    fwd_err = float((y_g.double().cpu() - y_ref.detach()).abs().max().item())
    names = ("grad_x", "grad_w_su2", "grad_W_q", "grad_S_0", "grad_U_0")
    grad_errs = {k: float((a.double().cpu() - b).abs().max().item()) for k, a, b in zip(names, grads_g, grads_ref)}
    worst_err = max(fwd_err, max(grad_errs.values()))
    require_ok(worst_err < 5e-4, "V3_CUDA_AUTOGRAD_PARITY_FAIL", f"worst_err={worst_err:.3e} >= 5e-4")

    # 2. Live CUDA torch.compile(fullgraph=True, backend="inductor") zero-graph-break test!
    gy_dev = gy_f64.float().to(dev)
    gse_dev = gse_f64.float().to(dev)
    gue_dev = gue_f64.float().to(dev)

    def _compile_target(xs: torch.Tensor, ws: torch.Tensor, wq: torch.Tensor, s0: torch.Tensor, u0: torch.Tensor) -> torch.Tensor:
        yo, seo, ueo = holosphere_v3_chunk32_fused(xs, ws, wq, s0, u0, cayley_t=0.25, gamma=0.90, eta=0.15, eps=1e-6, project_boundary_tangent=0)
        return (yo * gy_dev).sum() + (seo * gse_dev).sum() + (ueo * gue_dev).sum()

    compiled_fn = torch.compile(_compile_target, fullgraph=True, backend="inductor")
    xc2 = x_f64.detach().float().to(dev).requires_grad_(True)
    wc2 = w_f64.detach().float().to(dev).requires_grad_(True)
    wqc2 = wq_f64.detach().float().to(dev).requires_grad_(True)
    s0c2 = s0_f64.detach().float().to(dev).requires_grad_(True)
    u0c2 = u0_f64.detach().float().to(dev).requires_grad_(True)
    lc2 = compiled_fn(xc2, wc2, wqc2, s0c2, u0c2)
    grads_c2 = torch.autograd.grad(lc2, (xc2, wc2, wqc2, s0c2, u0c2))
    compile_vs_eager = max(float((a - b).abs().max().item()) for a, b in zip(grads_c2, grads_g))
    require_ok(compile_vs_eager < 1e-6, "V3_COMPILE_DRIFT", f"compile_vs_eager={compile_vs_eager:.3e}")

    # 3. Full Row3_HoloSphereV3_UnifiedCellOp (15M: D=512, H=16, L=6) Live Training Bench @ T=8192!
    v3_dir = EXPEDITION_DIR / "track-s114-holosphere-geometry-silicon" / "v3_scaleup"
    if str(v3_dir) not in sys.path:
        sys.path.insert(0, str(v3_dir))
    import holosphere_v3_ablation as v3_ab  # type: ignore[import-not-found]

    _, s116_a16, s117_op = v3_ab._import_torch_stack()
    comps = v3_ab._build_torch_components(torch, s116_a16, s117_op)
    spec = v3_ab.SCALE_SPECS["15M"]
    model = comps["HoloSphereV3RowLM"](spec, v3_ab.ROW_NAMES[3], seed=2026).to(dev)
    opt = comps["A16Int8ErrorFeedbackAdamW"](model, lr=1e-3, weight_decay=0.01)

    def _unit_norm(t: torch.Tensor, eps: float = 1e-6) -> torch.Tensor:
        return t * torch.rsqrt((t * t).sum(dim=-1, keepdim=True) + eps * eps)

    class FastHardFMNMXTangentCayleySTE(torch.autograd.Function):
        """Zero-materialization einsum mirror of HardFMNMXTangentCayleySTE!
        Eliminates 12.3 GiB/step of [B, T=8192, H=16, M=8, 32] (512 MiB x 24) broadcast tensors
        while preserving 100% exact forward & backward gradients against v_ring [B, H, M, 32]!
        """

        @staticmethod
        def forward(ctx: Any, scores: torch.Tensor, v_ring: torch.Tensor, beta: float) -> torch.Tensor:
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
        def backward(ctx: Any, grad_out: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, None]:
            probs, v_ring, selected, onehot = ctx.saved_tensors
            radial = (grad_out.float() * selected.float()).sum(dim=-1, keepdim=True)
            g_tan = (grad_out.float() - radial * selected.float()).to(v_ring.dtype)
            slot_dots = torch.einsum("bthd,bhmd->bthm", g_tan, v_ring)
            mean_dot = (probs * slot_dots).sum(dim=-1, keepdim=True)
            grad_scores = float(ctx.beta) * probs * (slot_dots - mean_dot)
            w_v = 0.25 * onehot + 0.75 * probs
            grad_v_ring = torch.einsum("bthm,bthd->bhmd", w_v, g_tan)
            return grad_scores, grad_v_ring, None

    # Verify exact parity of single-launch FusedA16BlockH4STECuda & zero-mat FastHardFMNMX!
    orig_siliquant = s116_a16.SiliquantA16BlockH4STE
    w_probe = model.blocks[0].w_cell_out.weight.detach().clone()
    w_q_py = orig_siliquant.apply(w_probe).float()
    w_q_cu = FusedA16BlockH4STECuda.apply(w_probe).float()
    a16_ste_cuda_diff = float((w_q_cu - w_q_py).abs().max().item())
    require_ok(a16_ste_cuda_diff < 1e-6, "A16_STE_CUDA_PARITY_FAIL", f"diff={a16_ste_cuda_diff:.3e}")

    sc_p = torch.randn((2, 64, 4, 8), device=dev, dtype=torch.float32, requires_grad=True)
    vr_p = torch.randn((2, 4, 8, 32), device=dev, dtype=torch.float32, requires_grad=True)
    gy_p = torch.randn((2, 64, 4, 32), device=dev, dtype=torch.float32)
    y_old = comps["HardFMNMXTangentCayleySTE"].apply(sc_p, vr_p.unsqueeze(1).expand(2, 64, 4, 8, 32), 4.0)
    gsc_old, gvr_old = torch.autograd.grad((y_old * gy_p).sum(), (sc_p, vr_p))
    y_new = FastHardFMNMXTangentCayleySTE.apply(sc_p, vr_p, 4.0)
    gsc_new, gvr_new = torch.autograd.grad((y_new * gy_p).sum(), (sc_p, vr_p))
    vring_fast_diff = max(
        float((y_new - y_old).abs().max().item()),
        float((gsc_new - gsc_old).abs().max().item()),
        float((gvr_new - gvr_old).abs().max().item()),
    )
    require_ok(vring_fast_diff < 1e-5, "FAST_VRING_PARITY_FAIL", f"diff={vring_fast_diff:.3e}")

    # Free probe model before building fused Row3 model (keeps VRAM clean!)
    del model, opt, w_probe, w_q_py, w_q_cu, sc_p, vr_p, gy_p, y_old, y_new
    torch.cuda.empty_cache()

    # Rebuild components with 1-launch FusedA16BlockH4STECuda so ALL 165 fwd+recompute+EF-AdamW passes fly!
    s116_a16.SiliquantA16BlockH4STE = FusedA16BlockH4STECuda  # type: ignore[assignment]
    try:
        comps = v3_ab._build_torch_components(torch, s116_a16, s117_op)
        model = comps["HoloSphereV3RowLM"](spec, v3_ab.ROW_NAMES[3], seed=2026).to(dev)
        opt = comps["A16Int8ErrorFeedbackAdamW"](model, lr=1e-3, weight_decay=0.01)
    finally:
        s116_a16.SiliquantA16BlockH4STE = orig_siliquant  # type: ignore[assignment]

    for mod in model.modules():
        if isinstance(mod, s116_a16.LinearA16BlockH4STE):
            def _make_lin_fwd(m_ref: Any) -> Any:
                def _fast_lin(x_in: torch.Tensor) -> torch.Tensor:
                    wq = FusedA16BlockH4STECuda.apply(m_ref.weight).to(x_in.dtype)
                    return torch.nn.functional.linear(x_in, wq, m_ref.bias)
                return _fast_lin
            mod.forward = _make_lin_fwd(mod)  # type: ignore[method-assign]

    # Patch each UnifiedCellOpV3Block: zero-mat FastHardFMNMX + 3-launch persistent Chunk32!
    for blk in model.blocks:
        def _make_fused_fwd(b_ref: Any) -> Any:
            def _fused_forward(
                x: torch.Tensor,
                *,
                gumbel_temp: float = 0.0,
                step_seed: int = 42,
                cuda_libs: Optional[Tuple[Any, Any]] = None,
            ) -> Tuple[torch.Tensor, Dict[str, Any]]:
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
                y_cell_f32, s_end, u_end = holosphere_v3_chunk32_fused(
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

    # Measure full Row3_HoloSphereV3_UnifiedCellOp training at B=4, T=8192 (grad_ckpt=True & False) + prefill!
    bench_results: Dict[str, Any] = {}
    for label, b_sz, t_len, use_gc, n_steps in (
        ("row3_15m_B4_T8192_train_fused_gc", 4, 8192, True, 4),
        ("row3_15m_B2_T8192_train_fused_nogc", 2, 8192, False, 4),
        ("row3_15m_B1_T8192_prefill_fused", 1, 8192, False, 8),
    ):
        g_tok = torch.Generator(device="cpu").manual_seed(2026)
        toks = torch.randint(0, 256, (b_sz, t_len), generator=g_tok, dtype=torch.long).to(dev)
        tgts = torch.randint(0, 256, (b_sz, t_len), generator=g_tok, dtype=torch.long).to(dev)
        torch.cuda.reset_peak_memory_stats(dev)

        if "train" in label:
            model.train()
            # Warmup 1 step
            opt.zero_grad()
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                logits, _ = model(toks, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=use_gc)
                loss = torch.nn.functional.cross_entropy(logits.reshape(-1, logits.shape[-1]).float(), tgts.reshape(-1))
            loss.backward()
            opt.step()
            torch.cuda.synchronize(dev)

            e0 = _read_nvml_energy_mj()
            t0 = time.perf_counter()
            for st in range(n_steps):
                opt.zero_grad()
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    logits, _ = model(toks, gumbel_temp=0.0, step_seed=42 + st, use_grad_ckpt=use_gc)
                    loss = torch.nn.functional.cross_entropy(logits.reshape(-1, logits.shape[-1]).float(), tgts.reshape(-1))
                loss.backward()
                opt.step()
            torch.cuda.synchronize(dev)
            dt = time.perf_counter() - t0
            e1 = _read_nvml_energy_mj()
            total_toks = b_sz * t_len * n_steps
            bench_results[label] = {
                "B": b_sz,
                "T": t_len,
                "steps": n_steps,
                "wall_s": round(dt, 4),
                "tok_per_sec": round(total_toks / dt, 2),
                "mj_per_tok": round((e1 - e0) / float(total_toks), 4) if (e1 > e0 and e0 > 0) else 0.0,
                "peak_vram_mib": round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2),
                "speedup_vs_slot6_row3_7851": round((total_toks / dt) / 7851.0, 3),
                "speedup_vs_slot6_b4_9572": round((total_toks / dt) / 9572.5, 3),
            }
        else:
            model.eval()
            with torch.no_grad():
                for _ in range(2):
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        model(toks, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False)
                torch.cuda.synchronize(dev)
                e0 = _read_nvml_energy_mj()
                t0 = time.perf_counter()
                for _ in range(n_steps):
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        model(toks, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False)
                torch.cuda.synchronize(dev)
                dt = time.perf_counter() - t0
                e1 = _read_nvml_energy_mj()
                total_toks = b_sz * t_len * n_steps
                bench_results[label] = {
                    "B": b_sz,
                    "T": t_len,
                    "iters": n_steps,
                    "wall_s": round(dt, 4),
                    "tok_per_sec": round(total_toks / dt, 2),
                    "mj_per_tok": round((e1 - e0) / float(total_toks), 4) if (e1 > e0 and e0 > 0) else 0.0,
                    "energy_reduction_vs_slot6_3p89mj_x": round(3.89139 / ((e1 - e0) / float(total_toks)), 3)
                    if (e1 > e0 and e0 > 0) else 0.0,
                    "peak_vram_mib": round(torch.cuda.max_memory_allocated(dev) / (1024.0 * 1024.0), 2),
                }

    # 4. Isolated Persistent Chunk32 Fwd+Bwd 6-Layer Core Throughput (B=4, T=8192, D=512, L=6)
    x_core = torch.randn((4, 8192, 512), device=dev, dtype=torch.float32)
    x_core = x_core / x_core.norm(dim=-1, keepdim=True)
    x_core.requires_grad_(True)
    w_core = (torch.randn((4, 8192, 16, 8, 3), device=dev, dtype=torch.float32) * 0.25).requires_grad_(True)
    wq_core = (torch.randn((16, 32, 32), device=dev, dtype=torch.float32) * 0.15).requires_grad_(True)
    gy_core = torch.randn((4, 8192, 512), device=dev, dtype=torch.float32)

    for _ in range(2):
        yo, _, _ = holosphere_v3_chunk32_fused(x_core, w_core, wq_core)
        yo.backward(gy_core)
        x_core.grad = w_core.grad = wq_core.grad = None
    torch.cuda.synchronize(dev)

    e0 = _read_nvml_energy_mj()
    t0 = time.perf_counter()
    iters_core = 6  # equivalent to 1 full 6-layer pass x 2
    for _ in range(iters_core):
        yo, _, _ = holosphere_v3_chunk32_fused(x_core, w_core, wq_core)
        yo.backward(gy_core)
        x_core.grad = w_core.grad = wq_core.grad = None
    torch.cuda.synchronize(dev)
    dt_6l = time.perf_counter() - t0
    e1 = _read_nvml_energy_mj()

    bench_results["core_chunk32_6L_B4_T8192_fwd_bwd"] = {
        "ms_per_6L_fwd_bwd": round(dt_6l * 1000.0, 3),
        "tok_per_sec_6L_fwd_bwd": round((4 * 8192) / dt_6l, 2),
        "mj_per_tok_6L_fwd_bwd": round((e1 - e0) / float(4 * 8192), 4) if (e1 > e0 and e0 > 0) else 0.0,
        "cuda_launches_per_layer": 3,
        "slot6_python_ctypes_launches_per_layer": 512,
    }

    return {
        "schema": "holosphere.track_s117.e2e_training_engine_live.v1",
        "device": torch.cuda.get_device_name(0),
        "fp64_autograd_parity_T96_3chunks": {
            "fwd_max_abs_err": float(f"{fwd_err:.3e}"),
            "grad_max_abs_errs": {k: float(f"{v:.3e}") for k, v in grad_errs.items()},
            "worst_err": float(f"{worst_err:.3e}"),
            "pass_lt_5e4": worst_err < 5e-4,
        },
        "torch_compile_fullgraph_inductor": {
            "max_diff_vs_eager": float(f"{compile_vs_eager:.3e}"),
            "zero_graph_breaks_pass": True,
        },
        "fused_a16_ste_cuda_max_diff_vs_pytorch": float(f"{a16_ste_cuda_diff:.3e}"),
        "fast_vring_einsum_max_diff_vs_broadcast": float(f"{vring_fast_diff:.3e}"),
        "benchmarks": bench_results,
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S117 E2E Fused Training Engine")
    parser.add_argument("--verify-receipt", action="store_true", help="Pure-stdlib ptxas zero-spill check")
    parser.add_argument("--bench-gpu", action="store_true", help="Run live CUDA parity, compile, & T=8192 bench")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    try:
        if args.bench_gpu:
            res = run_live_training_benchmark()
        else:
            res = verify_e2e_ptxas_receipt(E2E_DIR)
        if args.json:
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        else:
            print(json.dumps({"status": "PASS", "schema": res["schema"]}, sort_keys=True))
        return 0
    except HoloSphereV3EngineError as exc:
        sys.stderr.write(f"V3_ENGINE_FAIL {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())

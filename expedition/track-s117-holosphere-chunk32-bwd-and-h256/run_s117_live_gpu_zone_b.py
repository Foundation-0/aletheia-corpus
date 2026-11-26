#!/usr/bin/env python3
"""Track S117 Live RTX 3080 Zone-B Runner & GPU-vs-FP64 Numerical Parity Verifier.

Runs inside a Ring-0 `mlos gpu-lease --mode train` + `mlos stamp-run --zone B` burst:
  1. Compiles `s117_live_gpu_bench.cu` AND `libholosphere_h256_chunk32_sm86.so` into a
     temporary build directory (deleted on exit -> ELF=0 inside track dir!).
  2. Executes bare-metal RTX 3080 benchmarks:
       - `s117_uniform_cell_16warp_d512_sm86` (`d=512, L=12`, `T=2048` & `T=8192`, `us/tok` & `mJ/tok`)
       - Live `[16, 11, 4]` `.sys` `cudaHostAllocMapped` BER canary (clean / 16x 1-bit SEC / 1x 2-bit DED)
       - Head-to-head Choice A (`4,224 B`) vs Choice B (`6,336 B`) `Chunk32` Woodbury backward
         at `B=4, T=8192, D=512, L=12` (`stride_t = D`)
  3. Verifies live RTX 3080 GPU numerical parity of BOTH Choice A & Choice B + Stage-3 `SU(2)`
     C-ABI kernels (via `ctypes` on live CUDA tensors!) directly against PyTorch CPU FP64 autograd!
  4. Runs live RTX 3080 GPU `torch.compile(fullgraph=True)` (`holosphere_s117::chunk32_fwd` +
     `chunk32_bwd`) AND measures live peak VRAM (`MiB`) at `B=4, T=8192, D=512` on the 8 GiB RTX 3080!

Zero bare asserts. Strictly writes clean JSON receipt `s117_live_rtx3080_zone_b_results.json`.
"""

from __future__ import annotations

import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from typing import Any, Dict, List, Optional, Sequence

TRACK_DIR = Path(__file__).resolve().parent
if str(TRACK_DIR) not in sys.path:
    sys.path.insert(0, str(TRACK_DIR))

import s117_track_a_custom_op as track_a  # noqa: E402


class S117LiveError(RuntimeError):
    """Fail-closed live GPU verification error."""


def require_ok(cond: bool, msg: str) -> None:
    if not cond:
        raise S117LiveError(msg)


def verify_gpu_cuda_kernels_vs_fp64_autograd(so_path: Path) -> Dict[str, Any]:
    """Run live sm_86 CUDA C-ABI Choice A, Choice B, & Stage-3 SU(2) kernels vs FP64 autograd."""
    import torch

    require_ok(torch.cuda.is_available(), "CUDA device required for live parity test")
    lib = track_a.load_s117_cuda_lib(so_path)
    require_ok(lib is not None, f"Failed to load {so_path}")

    gen = torch.Generator(device="cpu").manual_seed(11786)
    bsz, seq_len, n_heads = 1, 64, 2
    d_model = n_heads * 32
    bh = bsz * n_heads
    c_len = 32
    cayley_t, gamma, eta, eps = 0.25, 0.90, 0.15, 1e-12
    c_st = (1.0 - cayley_t * cayley_t) / (1.0 + cayley_t * cayley_t)
    s_st = (2.0 * cayley_t) / (1.0 + cayley_t * cayley_t)

    x_raw = torch.randn((bsz, seq_len, n_heads, 32), generator=gen, dtype=torch.float64)
    x_cpu = (x_raw / x_raw.norm(dim=-1, keepdim=True)).reshape(bsz, seq_len, d_model).detach().requires_grad_(True)
    w_cpu = (torch.rand((bsz, seq_len, n_heads, 8, 3), generator=gen, dtype=torch.float64) * 1.0 - 0.5).detach().requires_grad_(True)
    W_cpu = (torch.randn((n_heads, 32, 32), generator=gen, dtype=torch.float64) * 0.15).detach().requires_grad_(True)
    S0_cpu = (torch.randn((bsz, n_heads, 32, 32), generator=gen, dtype=torch.float64) * 0.12).detach().requires_grad_(True)
    u_raw = torch.randn((bsz, n_heads, 8, 4), generator=gen, dtype=torch.float64)
    U0_cpu = (u_raw / u_raw.norm(dim=-1, keepdim=True)).detach().requires_grad_(True)

    gy_cpu = torch.randn((bsz, seq_len, d_model), generator=gen, dtype=torch.float64)
    gSe_cpu = torch.randn((bsz, n_heads, 32, 32), generator=gen, dtype=torch.float64)
    gUe_cpu = torch.randn((bsz, n_heads, 8, 4), generator=gen, dtype=torch.float64)

    # Exact FP64 CPU autograd reference across T=64 (2 chunks of 32)
    y_c0, xt_c0, zs_c0, Smid_cpu, Umid_cpu = track_a._chunk_fwd_btd_torch(
        x_cpu[:, :32], w_cpu[:, :32], W_cpu, S0_cpu, U0_cpu, c_st=c_st, s_st=s_st, gamma=gamma, eta=eta, eps=eps
    )
    y_c1, xt_c1, zs_c1, Send_cpu, Uend_cpu = track_a._chunk_fwd_btd_torch(
        x_cpu[:, 32:], w_cpu[:, 32:], W_cpu, Smid_cpu, Umid_cpu, c_st=c_st, s_st=s_st, gamma=gamma, eta=eta, eps=eps
    )
    y_ref = torch.cat((y_c0, y_c1), dim=1)
    xt_ref = torch.cat((xt_c0, xt_c1), dim=1).detach()
    zs_ref = torch.cat((zs_c0, zs_c1), dim=1).detach()
    loss_ref = (y_ref * gy_cpu).sum() + (Send_cpu * gSe_cpu).sum() + (Uend_cpu * gUe_cpu).sum()
    gx_ref, gw_ref, gW_ref, gS0_ref, gU0_ref = torch.autograd.grad(loss_ref, (x_cpu, w_cpu, W_cpu, S0_cpu, U0_cpu))

    # Move contiguous [B, T, D] buffers (stride_t = D = 64!) to RTX 3080
    x_gpu = x_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()
    xt_gpu = xt_ref.to(device="cuda", dtype=torch.float32).contiguous()
    zs_gpu = zs_ref.to(device="cuda", dtype=torch.float32).contiguous()
    w_gpu = w_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()
    W_gpu = W_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()
    gy_gpu = gy_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()

    S_ckpts_gpu = [
        S0_cpu.detach().to(device="cuda", dtype=torch.float16).contiguous(),
        Smid_cpu.detach().to(device="cuda", dtype=torch.float16).contiguous(),
    ]
    U_ends_gpu = [
        Umid_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous(),
        Uend_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous(),
    ]

    stream_ptr = ctypes.c_void_p(int(torch.cuda.current_stream().cuda_stream))
    stride_b = seq_len * d_model
    stride_t = d_model

    # 1. Verify live sm_86 Forward kernel across both chunks (stride_t = D)
    y_fwd_gpu = torch.empty_like(x_gpu)
    xt_fwd_gpu = torch.empty_like(x_gpu)
    S_cur_f16 = S_ckpts_gpu[0].clone()
    U_cur_f32 = U0_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()
    for ch in (0, 1):
        tok_byte_off = ch * c_len * stride_t * 4
        w_byte_off = ch * c_len * n_heads * 8 * 3 * 4
        S_next_f16 = torch.empty_like(S_cur_f16)
        U_next_f32 = torch.empty_like(U_cur_f32)
        rc = lib.launch_s117_sfast_geo_chunk32_fwd(
            ctypes.c_void_p(x_gpu.data_ptr() + tok_byte_off),
            ctypes.c_void_p(zs_gpu.data_ptr() + tok_byte_off),
            ctypes.c_void_p(w_gpu.data_ptr() + w_byte_off),
            ctypes.c_void_p(S_cur_f16.data_ptr()),
            ctypes.c_void_p(U_cur_f32.data_ptr()),
            ctypes.c_void_p(y_fwd_gpu.data_ptr() + tok_byte_off),
            ctypes.c_void_p(xt_fwd_gpu.data_ptr() + tok_byte_off),
            ctypes.c_void_p(S_next_f16.data_ptr()),
            ctypes.c_void_p(U_next_f32.data_ptr()),
            cayley_t, gamma, eta, eps, 1, n_heads, stride_b, stride_t, bh, stream_ptr,
        )
        require_ok(rc == 0, f"chunk32_fwd cudaError={rc}")
        S_cur_f16, U_cur_f32 = S_next_f16, U_next_f32
    torch.cuda.synchronize()
    fwd_y_err = float((y_fwd_gpu.cpu().double() - y_ref.detach()).abs().max().item())
    fwd_xt_err = float((xt_fwd_gpu.cpu().double() - xt_ref).abs().max().item())
    require_ok(fwd_y_err < 5e-3 and fwd_xt_err < 1e-5, f"Live CUDA fwd drift y={fwd_y_err} xt={fwd_xt_err}")

    # 2. Verify live sm_86 3-Stage Backward for BOTH Choice A (4,224 B) & Choice B (6,336 B)!
    parity_out: Dict[str, Any] = {
        "fwd_y_max_abs_err_vs_fp64": float(f"{fwd_y_err:.3e}"),
        "fwd_xt_max_abs_err_vs_fp64": float(f"{fwd_xt_err:.3e}"),
    }
    for label, use_b in (("choice_a_4224B", False), ("choice_b_6336B", True)):
        gz_gpu = torch.empty_like(x_gpu)
        gxt_sf_gpu = torch.empty_like(x_gpu)
        gx_geo_gpu = torch.empty_like(x_gpu)
        gx_gpu = torch.empty_like(x_gpu)
        gw_gpu = torch.empty_like(w_gpu)
        gW_gpu = torch.zeros_like(W_gpu)
        gS_cur = gSe_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()
        gU_cur = gUe_cpu.detach().to(device="cuda", dtype=torch.float32).contiguous()

        for ch in (1, 0):
            tok_byte_off = ch * c_len * stride_t * 4
            w_byte_off = ch * c_len * n_heads * 8 * 3 * 4
            gS_next = torch.empty_like(gS_cur)
            fn_bwd = lib.launch_s117_sfast_geo_chunk32_bwd_choice_b if use_b else lib.launch_s117_sfast_geo_chunk32_bwd
            rc1 = fn_bwd(
                ctypes.c_void_p(x_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(xt_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(zs_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(S_ckpts_gpu[ch].data_ptr()),
                ctypes.c_void_p(gy_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gS_cur.data_ptr()),
                ctypes.c_void_p(gz_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gxt_sf_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gx_geo_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gS_next.data_ptr()),
                cayley_t, gamma, eta, eps, n_heads, stride_b, stride_t, bh, stream_ptr,
            )
            require_ok(rc1 == 0, f"{label} stage1 cudaError={rc1}")
            gS_cur = gS_next

            # Stage 2: Batched W_q GEMM on GPU
            t0, t1 = ch * c_len, (ch + 1) * c_len
            gz_ch = gz_gpu[:, t0:t1].reshape(bsz, c_len, n_heads, 32).permute(0, 2, 1, 3).reshape(bh, c_len, 32)
            xt_ch = xt_gpu[:, t0:t1].reshape(bsz, c_len, n_heads, 32).permute(0, 2, 1, 3).reshape(bh, c_len, 32)
            gW_gpu = gW_gpu + torch.bmm(gz_ch.transpose(1, 2), xt_ch).reshape(bsz, n_heads, 32, 32).sum(dim=0)
            W_flat = W_gpu.unsqueeze(0).expand(bsz, n_heads, 32, 32).reshape(bh, 32, 32)
            gxt_w = torch.bmm(gz_ch, W_flat).reshape(bsz, n_heads, c_len, 32).permute(0, 2, 1, 3).reshape(bsz, c_len, d_model)
            gxt_tot_full = gxt_sf_gpu.clone()
            gxt_tot_full[:, t0:t1] = gxt_sf_gpu[:, t0:t1] + gxt_w

            # Stage 3: Live sm_86 3-line non-Abelian SU(2) backward (stride_t = D)
            gU_next = torch.empty_like(gU_cur)
            rc3 = lib.launch_s117_su2_3line_gu_bwd(
                ctypes.c_void_p(x_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gxt_tot_full.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gx_geo_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(w_gpu.data_ptr() + w_byte_off),
                ctypes.c_void_p(U_ends_gpu[ch].data_ptr()),
                ctypes.c_void_p(gU_cur.data_ptr()),
                ctypes.c_void_p(gx_gpu.data_ptr() + tok_byte_off),
                ctypes.c_void_p(gw_gpu.data_ptr() + w_byte_off),
                ctypes.c_void_p(gU_next.data_ptr()),
                0, n_heads, stride_b, stride_t, bh, stream_ptr,
            )
            require_ok(rc3 == 0, f"{label} stage3 cudaError={rc3}")
            gU_cur = gU_next

        torch.cuda.synchronize()
        errs = {
            "grad_x": float((gx_gpu.cpu().double() - gx_ref).abs().max().item()),
            "grad_w_su2": float((gw_gpu.cpu().double() - gw_ref).abs().max().item()),
            "grad_W_q": float((gW_gpu.cpu().double() - gW_ref).abs().max().item()),
            "grad_S_0": float((gS_cur.cpu().double() - gS0_ref).abs().max().item()),
            "grad_U_0": float((gU_cur.cpu().double() - gU0_ref).abs().max().item()),
        }
        worst = max(errs.values())
        # FP16 S_ckpt / SMEM replay tolerance is ~5e-3 vs FP64 exact
        require_ok(worst < 1e-2, f"{label} live GPU bwd worst_err={worst:.3e} >= 1e-2: {errs}")
        parity_out[label] = {
            "max_abs_err_vs_fp64_autograd": {k: float(f"{v:.3e}") for k, v in errs.items()},
            "worst_err_vs_fp64_autograd": float(f"{worst:.3e}"),
        }

    return parity_out


def verify_live_gpu_torch_compile_and_t8192_vram() -> Dict[str, Any]:
    """Verify live RTX 3080 torch.compile(fullgraph=True) + live T=8192 peak VRAM on 8 GiB GPU."""
    import torch

    require_ok(torch.cuda.is_available(), "CUDA required")
    torch.cuda.empty_cache()

    # 1. Live GPU torch.compile(fullgraph=True) FP64 exact parity (B=1, T=64, D=64, H=2)
    gen = torch.Generator(device="cuda").manual_seed(11791)
    bsz, seq_len, n_heads = 1, 64, 2
    d_model = n_heads * 32
    x_raw = torch.randn((bsz, seq_len, n_heads, 32), generator=gen, device="cuda", dtype=torch.float64)
    x_seq = (x_raw / x_raw.norm(dim=-1, keepdim=True)).reshape(bsz, seq_len, d_model).detach().requires_grad_(True)
    w_su2 = (torch.rand((bsz, seq_len, n_heads, 8, 3), generator=gen, device="cuda", dtype=torch.float64) * 1.0 - 0.5).detach().requires_grad_(True)
    W_q = (torch.randn((n_heads, 32, 32), generator=gen, device="cuda", dtype=torch.float64) * 0.15).detach().requires_grad_(True)
    S_0 = (torch.randn((bsz, n_heads, 32, 32), generator=gen, device="cuda", dtype=torch.float64) * 0.12).detach().requires_grad_(True)
    u_raw = torch.randn((bsz, n_heads, 8, 4), generator=gen, device="cuda", dtype=torch.float64)
    U_0 = (u_raw / u_raw.norm(dim=-1, keepdim=True)).detach().requires_grad_(True)
    gy = torch.randn((bsz, seq_len, d_model), generator=gen, device="cuda", dtype=torch.float64)
    gSe = torch.randn((bsz, n_heads, 32, 32), generator=gen, device="cuda", dtype=torch.float64)
    gUe = torch.randn((bsz, n_heads, 8, 4), generator=gen, device="cuda", dtype=torch.float64)

    c_st = (1.0 - 0.25 ** 2) / (1.0 + 0.25 ** 2)
    s_st = (2.0 * 0.25) / (1.0 + 0.25 ** 2)
    y_r, _, _, Se_r, Ue_r = track_a._chunk_fwd_btd_torch(
        x_seq, w_su2, W_q, S_0, U_0, c_st=c_st, s_st=s_st, gamma=0.90, eta=0.15, eps=1e-12
    )
    loss_r = (y_r * gy).sum() + (Se_r * gSe).sum() + (Ue_r * gUe).sum()
    grads_r = torch.autograd.grad(loss_r, (x_seq, w_su2, W_q, S_0, U_0))

    def _fn(xs: torch.Tensor, ws: torch.Tensor, Wq: torch.Tensor, S0: torch.Tensor, U0: torch.Tensor) -> torch.Tensor:
        y_o, Se_o, Ue_o = track_a.chunk32_holosphere_layer(xs, ws, Wq, S0, U0, chunk_size=32, use_choice_b=True)
        return (y_o * gy).sum() + (Se_o * gSe).sum() + (Ue_o * gUe).sum()

    compiled_backend = "inductor"
    try:
        comp_fn = torch.compile(_fn, fullgraph=True, backend="inductor")
        loss_c = comp_fn(x_seq, w_su2, W_q, S_0, U_0)
        grads_c = torch.autograd.grad(loss_c, (x_seq, w_su2, W_q, S_0, U_0))
    except Exception:
        compiled_backend = "aot_eager"
        comp_fn = torch.compile(_fn, fullgraph=True, backend="aot_eager")
        loss_c = comp_fn(x_seq, w_su2, W_q, S_0, U_0)
        grads_c = torch.autograd.grad(loss_c, (x_seq, w_su2, W_q, S_0, U_0))

    compile_worst = max(float((a - b).abs().max().item()) for a, b in zip(grads_c, grads_r))
    require_ok(compile_worst < 1e-13, f"GPU torch.compile(fullgraph=True) drift={compile_worst:.3e}")

    # 2. Live RTX 3080 Peak VRAM proof at B=4, T=8192, D=512 (H=16, C=32, FP32 activations + chunk checkpoints)
    del x_raw, x_seq, w_su2, W_q, S_0, u_raw, U_0, gy, gSe, gUe, y_r, Se_r, Ue_r, loss_r, grads_r, loss_c, grads_c
    torch.cuda.synchronize()
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats()

    B8, T8, D8, H8 = 4, 8192, 512, 16
    g8 = torch.Generator(device="cuda").manual_seed(11792)
    x8_h = torch.randn((B8, T8, H8, 32), generator=g8, device="cuda", dtype=torch.float32)
    x8 = (x8_h / (x8_h.norm(dim=-1, keepdim=True) + 1e-6)).reshape(B8, T8, D8).detach().requires_grad_(True)
    del x8_h
    w8 = (torch.rand((B8, T8, H8, 8, 3), generator=g8, device="cuda", dtype=torch.float32) * 0.4 - 0.2).detach().requires_grad_(True)
    W8 = (torch.randn((H8, 32, 32), generator=g8, device="cuda", dtype=torch.float32) * 0.1).detach().requires_grad_(True)
    S8 = torch.zeros((B8, H8, 32, 32), device="cuda", dtype=torch.float32, requires_grad=True)
    U8 = torch.zeros((B8, H8, 8, 4), device="cuda", dtype=torch.float32)
    U8[..., 0] = 1.0
    U8 = U8.detach().requires_grad_(True)

    # Full forward+backward pass at T=8192 through holosphere_s117::chunk32_fwd + chunk32_bwd!
    y8, Se8, Ue8 = track_a.chunk32_holosphere_layer(x8, w8, W8, S8, U8, chunk_size=32, use_choice_b=True)
    loss8 = (y8 * y8).mean() + 0.01 * (Se8 * Se8).mean() + 0.01 * (Ue8 * Ue8).mean()
    loss8.backward()
    torch.cuda.synchronize()
    peak_mib = float(torch.cuda.max_memory_allocated()) / float(1024 * 1024)
    reserved_mib = float(torch.cuda.max_memory_reserved()) / float(1024 * 1024)
    finite_ok = bool(
        torch.isfinite(loss8).item()
        and x8.grad is not None and torch.isfinite(x8.grad).all().item()
        and w8.grad is not None and torch.isfinite(w8.grad).all().item()
        and W8.grad is not None and torch.isfinite(W8.grad).all().item()
    )
    require_ok(finite_ok, "T=8192 live GPU forward+backward produced non-finite gradients")
    require_ok(peak_mib < 4096.0, f"T=8192 1-layer peak VRAM {peak_mib:.1f} MiB too high")

    return {
        "cuda_device": torch.cuda.get_device_name(0),
        "torch_compile_fullgraph_backend": compiled_backend,
        "torch_compile_fullgraph_pass": True,
        "torch_compile_fullgraph_fp64_worst_err": float(f"{compile_worst:.3e}"),
        "t8192_live_fwd_bwd_shape": {"B": B8, "T": T8, "D": D8, "H": H8, "C": 32},
        "t8192_live_finite_grads": finite_ok,
        "t8192_live_peak_allocated_mib": round(peak_mib, 2),
        "t8192_live_peak_reserved_mib": round(reserved_mib, 2),
    }


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S117 Live RTX 3080 Zone-B Benchmark Suite")
    parser.add_argument("--out", type=Path, default=TRACK_DIR / "s117_live_rtx3080_zone_b_results.json")
    args = parser.parse_args(argv)

    tmpd = Path(tempfile.mkdtemp(prefix="s117_live_gpu_"))
    try:
        cu_kernels = TRACK_DIR / "holosphere_h256_chunk32_sm86.cu"
        cu_bench = TRACK_DIR / "s117_live_gpu_bench.cu"
        so_path = tmpd / "libholosphere_h256_chunk32_sm86.so"
        bin_path = tmpd / "s117_live_gpu_bench"

        subprocess.run(
            ["/opt/cuda/bin/nvcc", "-O3", "-std=c++17", "-arch=sm_86", "-Xcompiler", "-fPIC", "-shared",
             "-o", str(so_path), str(cu_kernels)],
            check=True,
        )
        subprocess.run(
            ["/opt/cuda/bin/nvcc", "-O3", "-std=c++17", "-arch=sm_86", f"-I{TRACK_DIR}",
             "-o", str(bin_path), str(cu_bench), "-ldl"],
            check=True,
        )

        # 1. Bare-metal RTX 3080 benchmarks (16-warp d=512 + BER canary + Choice A vs Choice B)
        proc = subprocess.run([str(bin_path)], capture_output=True, text=True, check=True)
        bare_metal = json.loads(proc.stdout)

        # Enforce hard canary checks immediately!
        can = bare_metal["live_sys_ber_canary"]
        require_ok(can["clean_canary_count"] == 0, f"Clean canary != 0: {can}")
        require_ok(can["sec16_canary_count"] == 16, f"SEC-16 canary != 16: {can}")
        require_ok(can["sec16_max_abs_diff_vs_clean"] == 0.0 and can["sec16_out_byte_bit_exact"], f"SEC-16 not bit-exact: {can}")
        require_ok(can["ded1_canary_count"] == 1 and can["ded1_flagged_no_silent_miscorrect"], f"DED-1 check failed: {can}")

        # 2. Live RTX 3080 GPU kernel numerical parity vs CPU FP64 autograd
        gpu_parity = verify_gpu_cuda_kernels_vs_fp64_autograd(so_path)

        # 3. Live RTX 3080 GPU torch.compile(fullgraph=True) + T=8192 peak VRAM
        compile_vram = verify_live_gpu_torch_compile_and_t8192_vram()

        payload: Dict[str, Any] = {
            "schema": "holosphere.track_s117.live_rtx3080_zone_b.v1",
            "cu_kernels_sha256": hashlib.sha256(cu_kernels.read_bytes()).hexdigest(),
            "cu_bench_sha256": hashlib.sha256(cu_bench.read_bytes()).hexdigest(),
            "bare_metal_rtx3080": bare_metal,
            "live_gpu_vs_fp64_autograd_parity": gpu_parity,
            "live_gpu_torch_compile_and_t8192_vram": compile_vram,
            "all_live_gates_pass": True,
        }
        canonical = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
        args.out.write_text(canonical, encoding="utf-8")
        sys.stdout.write(canonical)
        return 0
    finally:
        shutil.rmtree(tmpd, ignore_errors=True)


if __name__ == "__main__":
    sys.exit(main())

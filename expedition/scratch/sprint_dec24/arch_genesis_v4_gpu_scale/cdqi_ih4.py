"""Vendored Dory v2 IH-4 reference only, PyTorch beam search.
Source quant_core.py SHA256 6d183370a223e9bfc17cea62e7dc1cef3c559087207676fc075c3fd93c73010e.
No external dispatch, weight files, LUT or training.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterator
from functools import partial
from typing import Any

import torch

from cdqi_1m_protocol import require

# Verbatim TFP6 IH-4 zero-LUT ALU constants (FORMAT_TFP6.md section 4.3, rate=4.0 bpw)
TFQ6_SEED: int = 0x9E375A5A & 0x3FFFF
TFQ6_M0: tuple[int, int, int, int] = (0x6A09E667, 0xBB67AE85, 0x3C6EF373, 0xA54FF53B)
TFQ6_M1: tuple[int, int, int, int] = (0x510E527F, 0x9B05688D, 0x1F83D9AB, 0x5BE0CD19)
TFQ6_4B_UNIT: float = 0.0520
TFQ6_4B_FINE_LEVELS: tuple[int, int, int, int] = (-15, -5, 5, 15)


def build_h64_matrix(device: torch.device | str = "cpu", dtype: torch.dtype = torch.float32) -> torch.Tensor:
    """Build exact orthonormal 64x64 Walsh-Hadamard matrix (H_64 @ H_64 == I_64)."""
    h = torch.tensor([[1.0]], dtype=torch.float64)
    for _ in range(6):
        h = torch.cat([torch.cat([h, h], dim=1), torch.cat([h, -h], dim=1)], dim=0)
    return (h / 8.0).to(device=device, dtype=dtype).contiguous()


def fwht_64_apply(x: torch.Tensor, h64: torch.Tensor | None = None) -> torch.Tensor:
    """Apply block-diagonal H_64 along the last dimension (must be divisible by 64)."""
    require(x.shape[-1] % 64 == 0, f"last dim {x.shape[-1]} not divisible by 64")
    if h64 is None:
        h64 = build_h64_matrix(device=x.device, dtype=x.dtype)
    orig_shape = x.shape
    xg = x.reshape(-1, 64)
    yg = xg @ h64
    return yg.reshape(orig_shape)


SQNR_CHUNK_ELEMS = 1_048_576
QUANT_CHUNK_ELEMS = 1_048_576
QUANT_CHUNK_ROWS = 4096


def _sqnr_chunks(
    ref: torch.Tensor,
    approx: torch.Tensor,
    chunk_elems: int,
) -> Iterator[tuple[torch.Tensor, torch.Tensor]]:
    if ref.numel() <= chunk_elems:
        yield ref, approx
    elif ref.is_contiguous() and approx.is_contiguous():
        ref, approx = ref.view(-1), approx.view(-1)
        for start in range(0, ref.numel(), chunk_elems):
            yield ref[start : start + chunk_elems], approx[start : start + chunk_elems]
    else:
        # Slice strided inputs before casting. Reshaping them first can copy the whole tensor.
        row_elems = ref[0].numel()
        if row_elems > chunk_elems:
            for i in range(len(ref)):
                yield from _sqnr_chunks(ref[i], approx[i], chunk_elems)
        else:
            rows = chunk_elems // row_elems
            for start in range(0, len(ref), rows):
                yield ref[start : start + rows], approx[start : start + rows]


def _sqnr_sums(
    ref: torch.Tensor,
    approx: torch.Tensor,
    chunk_elems: int = SQNR_CHUNK_ELEMS,
) -> tuple[float, float]:
    ref, approx = ref.detach(), approx.detach()
    same_shape = ref.shape == approx.shape
    sig_sq = err_sq = 0.0
    for r, a in _sqnr_chunks(*torch.broadcast_tensors(ref, approx), chunk_elems):
        r64 = r.to(torch.float64)
        if same_shape:
            sig_sq += r64.square().sum().item()
        err_sq += (r64 - a.to(torch.float64)).square_().sum().item()
        del r64
    if not same_shape:
        # The original signal energy counts each reference element once under broadcasting.
        sig_sq = sum(
            r.to(torch.float64).square().sum().item() for r, _ in _sqnr_chunks(ref, ref, chunk_elems)
        )
    return sig_sq, err_sq


def _sqnr_db(sig_sq: float, err_sq: float) -> float:
    # Preserve the zero-error floor and log10's zero-signal and non-finite behavior.
    return 10.0 * math.log10(sig_sq / max(err_sq, 1e-30))


def compute_sqnr_db(ref: torch.Tensor, approx: torch.Tensor, chunk_elems: int = SQNR_CHUNK_ELEMS) -> float:
    """Reduce all signal and error in FP64 with at most 8 MiB per FP64 temporary."""
    require(chunk_elems > 0, "SQNR chunk_elems must be positive")
    return _sqnr_db(*_sqnr_sums(ref, approx, min(chunk_elems, SQNR_CHUNK_ELEMS)))


_QuantizedBlock = tuple[tuple[torch.Tensor, ...], tuple[float, float], dict[str, Any]]


def _quantize_blocks(
    w: torch.Tensor,
    group_size: int,
    output_divisors: tuple[int, ...],
    quantize: Callable[[torch.Tensor], _QuantizedBlock],
    compute_device: torch.device | str | None,
) -> tuple[tuple[torch.Tensor, ...], float, dict[str, Any]]:
    """Quantize group-aligned blocks and store each result on the source device."""
    w = w.detach()
    compute_device = w.device if compute_device is None else torch.device(compute_device)
    n_rows, n_cols = w.shape
    if w.numel() == 0 or (n_rows <= QUANT_CHUNK_ROWS and w.numel() <= QUANT_CHUNK_ELEMS):
        packed, energies, stats = quantize(w.to(device=compute_device, dtype=torch.float32))
        return tuple(t.to(w.device) for t in packed), _sqnr_db(*energies), stats

    # Keep complete rows together, splitting columns on group boundaries for unusually wide rows.
    cols = min(n_cols, max(1, QUANT_CHUNK_ELEMS // group_size) * group_size)
    rows = min(QUANT_CHUNK_ROWS, max(1, QUANT_CHUNK_ELEMS // max(1, cols)))
    outputs: tuple[torch.Tensor, ...] = ()
    sig_sqs, err_sqs = [], []
    for r0 in range(0, n_rows, rows):
        r1 = min(n_rows, r0 + rows)
        for c0 in range(0, n_cols, cols):
            c1 = min(n_cols, c0 + cols)
            block = w[r0:r1, c0:c1].to(device=compute_device, dtype=torch.float32)
            packed, (sig_sq, err_sq), stats = quantize(block)
            if not outputs:
                outputs = tuple(
                    torch.empty((n_rows, n_cols // d), dtype=t.dtype, device=w.device)
                    for t, d in zip(packed, output_divisors)
                )
            for dst, part, d in zip(outputs, packed, output_divisors):
                dst[r0:r1, c0 // d : c1 // d].copy_(part)
            del block, packed, part
            sig_sqs.append(sig_sq)
            err_sqs.append(err_sq)
    return outputs, _sqnr_db(sum(sig_sqs), sum(err_sqs)), stats


def tfq6_ih4_step_scalar(st: int, step_t: int) -> tuple[int, int, int, int]:
    """Verbatim scalar reference for FORMAT_TFP6.md section 4.3 IH-4 ALU step."""
    ph = step_t & 3
    a_val = (st * TFQ6_M0[ph]) & 0xFFFFFFFF
    ror = ((st >> 7) | (st << 11)) & 0x3FFFF
    b_val = (ror * TFQ6_M1[ph]) & 0xFFFFFFFF
    s4 = (
        (a_val & 0x0F0F0F0F)
        + ((a_val >> 4) & 0x0F0F0F0F)
        + (b_val & 0x0F0F0F0F)
        + ((b_val >> 4) & 0x0F0F0F0F)
    )
    return (
        (s4 & 0xFF) - 30,
        ((s4 >> 8) & 0xFF) - 30,
        ((s4 >> 16) & 0xFF) - 30,
        ((s4 >> 24) & 0xFF) - 30,
    )


def tfq6_ih4_step_torch(st_i64: torch.Tensor, step_t: int) -> torch.Tensor:
    """Vectorized PyTorch IH-4 ALU step -> returns int16 tensor (..., 4) in [-30, +30]."""
    ph = step_t & 3
    m0 = TFQ6_M0[ph]
    m1 = TFQ6_M1[ph]
    mask32 = 0xFFFFFFFF
    mask0f = 0x0F0F0F0F
    a_val = (st_i64 * m0) & mask32
    ror = ((st_i64 >> 7) | (st_i64 << 11)) & 0x3FFFF
    b_val = (ror * m1) & mask32
    s4 = (a_val & mask0f) + ((a_val >> 4) & mask0f) + (b_val & mask0f) + ((b_val >> 4) & mask0f)
    s0 = (s4 & 0xFF) - 30
    s1 = ((s4 >> 8) & 0xFF) - 30
    s2 = ((s4 >> 16) & 0xFF) - 30
    s3 = ((s4 >> 24) & 0xFF) - 30
    return torch.stack((s0, s1, s2, s3), dim=-1).to(torch.int16)


def quantize_tier2_tfp6_ih4(
    w: torch.Tensor,
    *,
    beam_w: int = 8,
    rotate_h64: bool = True,
    group_size: int = 64,
    batch_groups: int = 1024,
    beam_backend: str = "pytorch",
    compute_device: torch.device | str | None = None,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, dict[str, Any]]:
    """Quantize 2D matrix W (R, K) to Tier 2 H_64 + TFP6 IH-4 (4.0b zero-LUT int8 + 0.25b FP16 scale).

    Returns on w.device:
      - coarse_u8: uint8 (R, K//4)  — 1 byte per 4-weight trellis step (2.0 bpw)
      - fine_u8:   uint8 (R, K//4)  — 4 packed 2-bit fine codes per 4 weights (2.0 bpw)
      - scales_f16: float16 (R, K//64) — per-group RMS scale (0.25 bpw)
      - stats dict (bpw=4.25, sqnr_db, payload_bytes, beam_backend_used)
    """
    require(w.ndim == 2 and group_size == 64 and beam_w >= 1, "Tier 2 requires 2D matrix, g=64, beam_w>=1")
    require(beam_backend in ("pytorch", "triton", "auto"), f"Unsupported beam_backend: {beam_backend}")
    r_dim, k_dim = int(w.shape[0]), int(w.shape[1])
    require(k_dim % group_size == 0, f"K={k_dim} not divisible by 64")
    quantize = partial(
        _quantize_tier2_block,
        beam_w=beam_w,
        rotate_h64=rotate_h64,
        group_size=group_size,
        batch_groups=batch_groups,
        beam_backend=beam_backend,
    )
    (coarse_u8, fine_u8, scales_f16), sqnr, stats = _quantize_blocks(
        w,
        group_size,
        (4, 4, group_size),
        quantize,
        compute_device,
    )
    return (
        coarse_u8,
        fine_u8,
        scales_f16,
        {
            "format": "tier2_tfp6_ih4_4b_g64",
            "rotate_h64": rotate_h64,
            "beam_w": beam_w,
            **stats,
            "shape": [r_dim, k_dim],
            "group_size": group_size,
            "bpw": 4.25,
            "payload_bytes": coarse_u8.numel() + fine_u8.numel() + scales_f16.numel() * 2,
            "sqnr_db": round(sqnr, 4),
        },
    )


def _quantize_tier2_block(
    wf: torch.Tensor,
    *,
    beam_w: int,
    rotate_h64: bool,
    group_size: int,
    batch_groups: int,
    beam_backend: str,
) -> _QuantizedBlock:
    r_dim, k_dim = wf.shape
    dev = wf.device
    h64 = build_h64_matrix(device=dev, dtype=torch.float32) if rotate_h64 else None
    wt = fwht_64_apply(wf, h64) if rotate_h64 else wf

    n_grp_row = k_dim // group_size
    n_tot_grp = r_dim * n_grp_row
    wg = wt.reshape(n_tot_grp, group_size)
    rms = wg.pow(2).mean(dim=-1, keepdim=True).sqrt()
    scales_f16 = rms.to(torch.float16)
    scales_f32 = scales_f16.to(torch.float32)
    sc_safe = torch.where(scales_f32 > 0.0, scales_f32, torch.ones_like(scales_f32))
    zn_flat = wg / (sc_safe * TFQ6_4B_UNIT)  # (G, 64)

    require(beam_backend == "pytorch", "reference only")
    zn_u = zn_flat.reshape(n_tot_grp, 16, 4)
    coarse_out = torch.zeros((n_tot_grp, 16), dtype=torch.uint8, device=dev)
    fine_out = torch.zeros((n_tot_grp, 16), dtype=torch.uint8, device=dev)
    syms = torch.arange(256, dtype=torch.int64, device=dev)  # (256,)
    fine_tbl = torch.tensor(TFQ6_4B_FINE_LEVELS, dtype=torch.float32, device=dev)  # (-15, -5, +5, +15)

    for g0 in range(0, n_tot_grp, batch_groups):
        g1 = min(n_tot_grp, g0 + batch_groups)
        bsz = g1 - g0
        tgt = zn_u[g0:g1]  # (B, 16, 4)

        beam_st = torch.full((bsz, 1), TFQ6_SEED, dtype=torch.int64, device=dev)
        beam_cost = torch.zeros((bsz, 1), dtype=torch.float32, device=dev)
        hist_coarse = torch.zeros((bsz, 1, 16), dtype=torch.uint8, device=dev)
        hist_fine = torch.zeros((bsz, 1, 16), dtype=torch.uint8, device=dev)

        for t_step in range(16):
            w_cur = int(beam_st.shape[1])
            cand_st = ((beam_st.unsqueeze(-1) << 8) | syms.view(1, 1, 256)) & 0x3FFFF
            s_vec = tfq6_ih4_step_torch(cand_st, t_step).to(torch.float32)  # (B, W_cur, 256, 4)
            rem = tgt[:, t_step, :].view(bsz, 1, 1, 4) - 2.0 * s_vec
            f_idx = (
                (rem >= -10.0).to(torch.int64) + (rem >= 0.0).to(torch.int64) + (rem >= 10.0).to(torch.int64)
            )
            f_val = fine_tbl[f_idx]
            step_err = (rem - f_val).pow(2).sum(dim=-1)  # (B, W_cur, 256)
            tot_cost = beam_cost.unsqueeze(-1) + step_err

            # Stable sort enforces exact lowest-index tie-breaking matching Triton tl.argmin bit-for-bit!
            flat_cost = tot_cost.reshape(bsz, w_cur * 256)
            k_keep = min(beam_w, w_cur * 256)
            sorted_costs, sorted_idx = torch.sort(flat_cost, dim=-1, stable=True)
            top_costs = sorted_costs[:, :k_keep]
            top_flat = sorted_idx[:, :k_keep]

            parent_idx = top_flat // 256  # (B, k_keep)
            chosen_sym = (top_flat % 256).to(torch.uint8)  # (B, k_keep)
            flat_st = cand_st.reshape(bsz, w_cur * 256)
            beam_st = flat_st.gather(1, top_flat)
            beam_cost = top_costs

            f_packed = (
                (f_idx[..., 0] | (f_idx[..., 1] << 2) | (f_idx[..., 2] << 4) | (f_idx[..., 3] << 6))
                .to(torch.uint8)
                .reshape(bsz, w_cur * 256)
            )
            chosen_fine = f_packed.gather(1, top_flat)

            p_exp = parent_idx.unsqueeze(-1).expand(bsz, k_keep, 16)
            hist_coarse = hist_coarse.gather(1, p_exp).clone()
            hist_fine = hist_fine.gather(1, p_exp).clone()
            hist_coarse[:, :, t_step] = chosen_sym
            hist_fine[:, :, t_step] = chosen_fine

        coarse_out[g0:g1] = hist_coarse[:, 0, :]
        fine_out[g0:g1] = hist_fine[:, 0, :]
    backend_used = "pytorch_tfp6_ih4_beam"

    # Zero out scales==0 groups cleanly
    zero_m = (scales_f32.squeeze(-1) <= 0.0).unsqueeze(-1)
    coarse_out = torch.where(zero_m, torch.zeros_like(coarse_out), coarse_out)
    fine_out = torch.where(zero_m, torch.zeros_like(fine_out), fine_out)

    coarse_2d = coarse_out.reshape(r_dim, k_dim // 4).contiguous()
    fine_2d = fine_out.reshape(r_dim, k_dim // 4).contiguous()
    scales_2d = scales_f16.reshape(r_dim, n_grp_row).contiguous()
    dq_native = dequantize_tier2_tfp6_ih4(coarse_2d, fine_2d, scales_2d, rotate_h64=rotate_h64)
    return (coarse_2d, fine_2d, scales_2d), _sqnr_sums(wf, dq_native), {"beam_backend_used": backend_used}


def dequantize_tier2_tfp6_ih4(
    coarse_u8: torch.Tensor,
    fine_u8: torch.Tensor,
    scales_f16: torch.Tensor,
    *,
    rotate_h64: bool = True,
    group_size: int = 64,
    out_dtype: torch.dtype = torch.float32,
    return_int8: bool = False,
) -> torch.Tensor:
    """Decode Tier 2 TFP6 IH-4 via pure-ALU arithmetic directly to int8 [-125,+125] or native float."""
    require(
        coarse_u8.dtype == torch.uint8 and fine_u8.dtype == torch.uint8, "expected uint8 coarse/fine streams"
    )
    require(coarse_u8.shape == fine_u8.shape and coarse_u8.ndim == 2, "coarse/fine shape mismatch")
    r_dim = int(coarse_u8.shape[0])
    k_dim = int(coarse_u8.shape[1]) * 4
    n_grp_row = k_dim // group_size
    require(k_dim % group_size == 0 and scales_f16.shape == (r_dim, n_grp_row), "Tier 2 scale shape mismatch")
    dev = coarse_u8.device
    n_tot_grp = r_dim * n_grp_row

    c_grp = coarse_u8.reshape(n_tot_grp, 16).to(torch.int64)
    f_grp = fine_u8.reshape(n_tot_grp, 16).to(torch.int64)
    fine_tbl = torch.tensor(TFQ6_4B_FINE_LEVELS, dtype=torch.int16, device=dev)

    st = torch.full((n_tot_grp,), TFQ6_SEED, dtype=torch.int64, device=dev)
    q_int16 = torch.empty((n_tot_grp, 16, 4), dtype=torch.int16, device=dev)
    for t_step in range(16):
        st = ((st << 8) | c_grp[:, t_step]) & 0x3FFFF
        s_vec = tfq6_ih4_step_torch(st, t_step)  # (G, 4) in [-30, +30]
        fb = f_grp[:, t_step]
        f_idx = torch.stack((fb & 3, (fb >> 2) & 3, (fb >> 4) & 3, (fb >> 6) & 3), dim=-1)
        q_int16[:, t_step, :] = 2 * s_vec + fine_tbl[f_idx]

    q_flat = q_int16.reshape(r_dim, k_dim)
    require(int(q_flat.min().item()) >= -125 and int(q_flat.max().item()) <= 125, "IH-4 int8 range violated")
    if return_int8:
        return q_flat.to(torch.int8)

    sc = scales_f16.to(torch.float32).unsqueeze(-1)
    dq_rot = q_flat.reshape(r_dim, n_grp_row, group_size).to(torch.float32) * (sc * TFQ6_4B_UNIT)
    dq_rot = torch.where(sc > 0.0, dq_rot, torch.zeros_like(dq_rot)).reshape(r_dim, k_dim)
    if rotate_h64:
        dq_native = fwht_64_apply(dq_rot, build_h64_matrix(device=dev, dtype=torch.float32))
    else:
        dq_native = dq_rot
    return dq_native.to(out_dtype)

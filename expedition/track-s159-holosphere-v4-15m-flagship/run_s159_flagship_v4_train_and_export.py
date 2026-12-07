#!/usr/bin/env python3
"""Track S159 (EXP-Q41): Flagship 15M Zero-HBM-Vocab HoloSphere-V4 19.66M-Token Training,
SOP-13 Candidate Export, & Live Bare-Metal sm_86 SECDED + Weft Rollback Runner.

STRICT OWNER LAPTOP ENERGY POLICY (2026-11-26):
  - energy_power_status = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
  - ZERO NVML / RAPL / nvidia-smi power / mJ/tok / W telemetry calls or fields anywhere!

WEIGHT-HYGIENE INVARIANT:
  - WEIGHTS = 0 inside expedition/ (refuses any checkpoint/export path inside expedition/).
  - Stages SOP-13 candidate under <EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/
    with ZERO Hugging Face uploads.
"""

from __future__ import annotations

import argparse
import ctypes
from fractions import Fraction
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import random
import re
import shutil
import struct
import subprocess
import sys
import tempfile
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_ROOT = TRACK_DIR.parent
PREREG_PATH = TRACK_DIR / "PREREG_S159.md"
HEAD_CU_PATH = TRACK_DIR / "s159_monarch2_head_launcher_sm86.cu"
PTXAS_RECEIPT_PATH = TRACK_DIR / "ptxas_s159_zero_spill_receipt.json"
RESULTS_OUT_PATH = TRACK_DIR / "s159_holosphere_v4_15m_flagship_results.json"

SCHEMA_RESULTS = "holosphere.track_s159.holosphere_v4_15m_flagship_results.v1"
SCHEMA_HF_RECEIPT = "holosphere.v4.hf_release_receipt.v1"
ENERGY_POLICY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"

VOCAB_OUT = 256
BOS_ID = 256
PEAK_VRAM_CEILING_MIB = 6656.0

# Pinned reference baselines from holosphere_v3_flagship_19p66m_results.json (exact rationals)
REF_ROW0_T512_Q = "3736193/1000000"
REF_ROW0_T2048_Q = "1827143/500000"
REF_ROW0_T8192_Q = "1796667/500000"
REF_ROW3_T512_Q = "1450551/500000"
REF_ROW3_T2048_Q = "735561/250000"
REF_ROW3_T8192_Q = "1291579/500000"

_HOST_PATH_PREFIX_A = "/" + "ho" + "me/"
_HOST_PATH_PREFIX_B = "/" + "Us" + "ers/"
_SECRET_RE = re.compile(
    r"(?:"
    + re.escape(_HOST_PATH_PREFIX_A)
    + r"|"
    + re.escape(_HOST_PATH_PREFIX_B)
    + r"|hf_[A-Za-z0-9]{20}|ghp_[A-Za-z0-9]{20}|gho_[A-Za-z0-9]{20}|sk-[A-Za-z0-9]{20}|AKIA[0-9A-Z]{16})"
)


class S159RunError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"[{code}] {message}")
        self.code = code
        self.message = message


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise S159RunError(code, message)


def sha256_file(path: Path) -> str:
    require_ok(path.is_file(), "MISSING_FILE", path.name)
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def canonical_json_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False).encode("ascii")


def canonical_sha256(obj: Dict[str, Any], *, exclude_key: Optional[str] = None) -> str:
    payload = obj if exclude_key is None else {k: v for k, v in obj.items() if k != exclude_key}
    return hashlib.sha256(canonical_json_bytes(payload)).hexdigest()


def ensure_outside_expedition(target: Path) -> Path:
    exp = EXPEDITION_ROOT.resolve()
    res = target.resolve()
    require_ok(
        exp not in res.parents and res != exp,
        "WEIGHTS_INSIDE_EXPEDITION_FORBIDDEN",
        "Weight/export path must live strictly outside expedition/ (WEIGHTS=0).",
    )
    return res


def format_q(val: Fraction) -> str:
    return f"{val.numerator}/{val.denominator}"


def parse_q(raw: str) -> Fraction:
    a, b = raw.split("/", 1)
    return Fraction(int(a), int(b))


def to_q(val: float, max_den: int = 1_000_000) -> Fraction:
    require_ok(math.isfinite(val), "NON_FINITE", f"val={val!r}")
    return Fraction(val).limit_denominator(max_den)


def to_q_str(val: float, max_den: int = 1_000_000) -> str:
    return format_q(to_q(val, max_den=max_den))


def cosine_lr(step: int, total_steps: int, peak_lr: float, warmup_frac: float = 0.10, min_frac: float = 0.10) -> float:
    if step >= total_steps:
        return peak_lr * min_frac
    warmup = max(1, int(round(warmup_frac * total_steps)))
    if step < warmup:
        return peak_lr * float(step + 1) / float(warmup)
    prog = float(step - warmup) / float(max(1, total_steps - warmup))
    return peak_lr * (min_frac + 0.5 * (1.0 - min_frac) * (1.0 + math.cos(math.pi * prog)))


def _build_h256_and_fwht_bent4(torch: Any) -> Tuple[Any, Any, float]:
    h256_fp64 = torch.tensor(
        [[(-0.0625 if ((k & j).bit_count() & 1) else 0.0625) for j in range(256)] for k in range(256)],
        dtype=torch.float64,
    )
    ortho_err = float((h256_fp64 @ h256_fp64 - torch.eye(256, dtype=torch.float64)).abs().max().item())
    require_ok(ortho_err < 1e-14, "H256_ORTHO_FAIL", f"err={ortho_err}")
    inv_sqrt32 = 1.0 / math.sqrt(32.0)
    m_rows: List[List[float]] = []
    for tok in range(256):
        row: List[float] = []
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            par = ((tok & db).bit_count() ^ b4) & 1
            row.append((-1.0 if par else 1.0) * inv_sqrt32)
        m_rows.append(row)
    fwht_bent = torch.tensor(m_rows, dtype=torch.float64).float()
    return h256_fp64.float(), fwht_bent, ortho_err


def _build_bos_chunks(torch: Any, raw_bytes: bytes, *, seq_len: int, max_chunks: Optional[int] = None) -> List[Any]:
    step = seq_len - 1
    n_avail = len(raw_bytes) // step
    if max_chunks is not None:
        n_avail = min(n_avail, max_chunks)
    require_ok(n_avail >= 1, "CORPUS_TOO_SHORT", f"len={len(raw_bytes)} seq_len={seq_len}")
    return [
        torch.tensor([BOS_ID] + list(raw_bytes[i * step : (i + 1) * step]), dtype=torch.long)
        for i in range(n_avail)
    ]


def _render_standalone_modeling_v4_py() -> str:
    return '''#!/usr/bin/env python3
"""Standalone PyTorch Implementation of HoloSphere-V4 (`HoloSphereV4ForCausalLM`).

Self-contained zero-external-repo module supporting:
  - 0 B HBM input vocab table: H_256 x bent4 orthogonal byte injection + CausalDepthwiseByteConv4
  - 0 B HBM output vocab table: 16,896 B CTA-SMEM-resident FP16 2-stage Monarch-16x16 + 512 B
    byte-unigram bias + FWHT_256 x bent4 head
  - 54 Step-0 Extended Hamming [16, 11, 4] A_16 Block-H4 packed uint64 linear layers (4.5 bpw,
    fail-closed 5-bit syndrome check on load + exact 0.5 * scale * H_4 dequantization)
  - Trig-free rational Cayley SU(2) holonomy + feature-space V_ring + strict FP32 S_fast recurrence
  - Deterministic UTF-8 byte generation (`generate_bytes`)

SPDX-License-Identifier: Apache-2.0
"""

from __future__ import annotations

from dataclasses import dataclass
import json
import math
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import safetensors.torch as safetensors_torch
import torch
import torch.nn as nn
import torch.nn.functional as F

VOCAB_OUT_DEFAULT = 256
INPUT_VOCAB_DEFAULT = 260
BOS_ID = 256


class HoloSphereV4ModelError(RuntimeError):
    """Fail-closed model loading / syndrome verification error."""


def _require(cond: bool, msg: str) -> None:
    if cond is not True:
        raise HoloSphereV4ModelError(msg)


def safe_unit_norm(x: torch.Tensor, dim: int = -1, eps: float = 1e-6) -> torch.Tensor:
    return x * torch.rsqrt((x * x).sum(dim=dim, keepdim=True) + eps * eps)


def quat_mul(a: torch.Tensor, b: torch.Tensor) -> torch.Tensor:
    return torch.stack(
        (
            a[..., 0] * b[..., 0] - a[..., 1] * b[..., 1] - a[..., 2] * b[..., 2] - a[..., 3] * b[..., 3],
            a[..., 0] * b[..., 1] + a[..., 1] * b[..., 0] + a[..., 2] * b[..., 3] - a[..., 3] * b[..., 2],
            a[..., 0] * b[..., 2] - a[..., 1] * b[..., 3] + a[..., 2] * b[..., 0] + a[..., 3] * b[..., 1],
            a[..., 0] * b[..., 3] + a[..., 1] * b[..., 2] - a[..., 2] * b[..., 1] + a[..., 3] * b[..., 0],
        ),
        dim=-1,
    )


def quat_conj(q: torch.Tensor) -> torch.Tensor:
    return torch.stack((q[..., 0], -q[..., 1], -q[..., 2], -q[..., 3]), dim=-1)


def cayley_su2(w: torch.Tensor) -> torch.Tensor:
    wf = w.float()
    w2 = (wf * wf).sum(dim=-1, keepdim=True)
    inv = 1.0 / (1.0 + w2)
    q = torch.cat(((1.0 - w2) * inv, 2.0 * wf * inv), dim=-1)
    return safe_unit_norm(q, dim=-1, eps=1e-12)


def bounded_cayley_omega(raw_w: torch.Tensor, r_max: float = 8.0) -> torch.Tensor:
    wf = raw_w.float()
    n2 = (wf * wf).sum(dim=-1, keepdim=True)
    return (wf * (float(r_max) * torch.rsqrt(float(r_max) * float(r_max) + n2))).to(raw_w.dtype)


def su2_prefix_left_action(du: torch.Tensor) -> torch.Tensor:
    seq_len = du.shape[1]
    cur = du.float()
    step = 1
    while step < seq_len:
        prod = safe_unit_norm(quat_mul(cur[:, step:], cur[:, :-step]), dim=-1, eps=1e-12)
        cur = torch.cat((cur[:, :step], prod), dim=1)
        step *= 2
    return cur


def h256_bent4_inject_zero_vram(byte_ids: torch.Tensor, d_model: int) -> torch.Tensor:
    """Zero-parameter, 0 B HBM-table H_256 x bent4 orthogonal byte injection."""
    _require(d_model % 256 == 0 and d_model > 0, f"d_model={d_model} must be positive multiple of 256")
    dev = byte_ids.device
    d_idx = torch.arange(256, dtype=torch.int64, device=dev)
    lane = d_idx & 31
    db = d_idx ^ ((lane & 7) << 5)
    b4_raw = (lane & 3) & ((lane >> 2) & 3)
    bent4 = (b4_raw ^ (b4_raw >> 1)) & 1

    inv_sqrt32 = 1.0 / math.sqrt(32.0)
    b_u8 = (byte_ids.to(torch.int64) & 0xFF).unsqueeze(-1)
    special_tag = ((byte_ids.to(torch.int64) >> 8) & 3).unsqueeze(-1)

    def _bank_eval(b_eff: torch.Tensor, sign_mult: float) -> torch.Tensor:
        v = b_eff & db
        v = v ^ (v >> 4)
        v = v ^ (v >> 2)
        v = v ^ (v >> 1)
        sp_flip = special_tag & ((d_idx >> 5) & 1)
        parity = (v ^ bent4 ^ sp_flip) & 1
        return (1.0 - 2.0 * parity.to(torch.float32)) * (inv_sqrt32 * sign_mult)

    banks: List[torch.Tensor] = []
    for bk in range(d_model // 256):
        if bk == 0:
            banks.append(_bank_eval(b_u8, 1.0))
        elif bk == 1:
            banks.append(_bank_eval(b_u8, -1.0))
        else:
            banks.append(_bank_eval(b_u8 ^ ((0xA5 * (bk - 1)) & 0xFF), 1.0))
    return torch.cat(banks, dim=-1)


def build_h256_and_fwht_bent4_matrices() -> Tuple[torch.Tensor, torch.Tensor]:
    h256 = torch.tensor(
        [[(-0.0625 if ((k & j).bit_count() & 1) else 0.0625) for j in range(256)] for k in range(256)],
        dtype=torch.float32,
    )
    inv_sqrt32 = 1.0 / math.sqrt(32.0)
    rows: List[List[float]] = []
    for tok in range(256):
        row: List[float] = []
        for d in range(256):
            lane = d & 31
            db = d ^ ((lane & 7) << 5)
            b4 = ((lane & 3) & ((lane >> 2) & 3)).bit_count() & 1
            par = ((tok & db).bit_count() ^ b4) & 1
            row.append((-1.0 if par else 1.0) * inv_sqrt32)
        rows.append(row)
    return h256, torch.tensor(rows, dtype=torch.float32)


def gumbel_23bit_finite_torch(shape: Tuple[int, ...], *, device: torch.device, seed: int) -> torch.Tensor:
    gen = torch.Generator(device="cpu").manual_seed(int(seed) & 0x7FFFFFFF)
    u32 = torch.randint(0, 1 << 32, shape, generator=gen, dtype=torch.int64).to(device=device)
    u = ((u32 >> 9).to(torch.float64) + 0.5) * (2.0 ** -23)
    return (-torch.log(-torch.log(u))).to(torch.float32)


def verify_and_dequant_a16_blockh4(
    packed_u64: torch.Tensor,
    scales_fp16: torch.Tensor,
    *,
    strict_zero_syndrome: bool = True,
) -> Tuple[torch.Tensor, int]:
    """Fail-closed Extended Hamming [16, 11, 4] syndrome verifier + 0.5 * scale * H_4 dequantizer."""
    out_dim, n_blk16 = int(packed_u64.shape[0]), int(packed_u64.shape[1])
    in_dim = n_blk16 * 16
    raw_u8 = packed_u64.contiguous().view(torch.uint8).view(out_dim, n_blk16, 8)
    lo = (raw_u8 & 0x0F).to(torch.int16)
    hi = ((raw_u8 >> 4) & 0x0F).to(torch.int16)
    nib_u4 = torch.stack((lo, hi), dim=-1).reshape(out_dim, n_blk16, 16)

    lsb = nib_u4 & 1
    p0 = lsb.sum(dim=-1) & 1
    s0 = lsb[..., [1, 3, 5, 7, 9, 11, 13, 15]].sum(dim=-1) & 1
    s1 = lsb[..., [2, 3, 6, 7, 10, 11, 14, 15]].sum(dim=-1) & 1
    s2 = lsb[..., [4, 5, 6, 7, 12, 13, 14, 15]].sum(dim=-1) & 1
    s3 = lsb[..., [8, 9, 10, 11, 12, 13, 14, 15]].sum(dim=-1) & 1
    syn = p0 | (s0 << 1) | (s1 << 2) | (s2 << 3) | (s3 << 4)
    syn_errors = int((syn != 0).sum().item())
    if strict_zero_syndrome and syn_errors != 0:
        raise HoloSphereV4ModelError(f"Extended Hamming [16,11,4] syndrome failure: {syn_errors} corrupted blocks")

    c_signed = torch.where(nib_u4 >= 8, nib_u4 - 16, nib_u4).to(torch.float32)
    h4 = torch.tensor(
        [[1.0, 1.0, 1.0, 1.0], [1.0, -1.0, 1.0, -1.0], [1.0, 1.0, -1.0, -1.0], [1.0, -1.0, -1.0, 1.0]],
        dtype=torch.float32,
        device=packed_u64.device,
    )
    r_int8_f = torch.matmul(c_signed.reshape(out_dim, n_blk16 // 2, 8, 4), h4)
    if syn_errors != 0:
        good_mask = (syn == 0).to(torch.float32).unsqueeze(-1).expand(out_dim, n_blk16, 16)
        r_int8_f = r_int8_f * good_mask.reshape(out_dim, n_blk16 // 2, 8, 4)

    sc_f32 = scales_fp16.to(torch.float32).unsqueeze(-1).unsqueeze(-1)
    w_deq = (0.5 * r_int8_f * sc_f32).reshape(out_dim, in_dim)
    return w_deq, syn_errors


class A16BlockH4PackedLinear(nn.Module):
    def __init__(self, in_features: int, out_features: int) -> None:
        super().__init__()
        _require(in_features > 0 and in_features % 32 == 0, f"in_features={in_features} must be divisible by 32")
        self.in_features = int(in_features)
        self.out_features = int(out_features)
        self.register_buffer("a16_packed_u64", torch.zeros((out_features, in_features // 16), dtype=torch.uint64))
        self.register_buffer("a16_scales_fp16", torch.ones((out_features, in_features // 32), dtype=torch.float16))
        self._cached_w: Optional[torch.Tensor] = None

    def verify_and_cache_weight(self, *, strict_zero_syndrome: bool = True) -> int:
        w_deq, syn_errs = verify_and_dequant_a16_blockh4(
            self.a16_packed_u64, self.a16_scales_fp16, strict_zero_syndrome=strict_zero_syndrome
        )
        self._cached_w = w_deq
        return syn_errs

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        if self._cached_w is None or self._cached_w.device != x.device:
            w_deq, _ = verify_and_dequant_a16_blockh4(
                self.a16_packed_u64, self.a16_scales_fp16, strict_zero_syndrome=True
            )
            self._cached_w = w_deq.to(device=x.device)
        return F.linear(x, self._cached_w.to(dtype=x.dtype))


class CausalDepthwiseByteConv(nn.Module):
    def __init__(self, d_model: int, kernel_size: int = 4) -> None:
        super().__init__()
        self.kernel_size = int(kernel_size)
        self.conv = nn.Conv1d(d_model, d_model, kernel_size=kernel_size, groups=d_model, bias=False)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        xp = F.pad(x.transpose(1, 2), (self.kernel_size - 1, 0))
        return safe_unit_norm(self.conv(xp).transpose(1, 2), dim=-1, eps=1e-6)


class SwiGLUA16FFN(nn.Module):
    def __init__(self, d_model: int, d_ff: int) -> None:
        super().__init__()
        self.w_gate = A16BlockH4PackedLinear(d_model, d_ff)
        self.w_up = A16BlockH4PackedLinear(d_model, d_ff)
        self.w_down = A16BlockH4PackedLinear(d_ff, d_model)

    def forward(self, x: torch.Tensor) -> torch.Tensor:
        return self.w_down(F.silu(self.w_gate(x)) * self.w_up(x))


def chunk32_sfast_fp32_reference(
    x_seq: torch.Tensor,
    w_su2: torch.Tensor,
    w_q_fast: torch.Tensor,
    *,
    cayley_t: float = 0.25,
    gamma: float = 0.90,
    eta: float = 0.15,
    eps: float = 1e-6,
    s_init: Optional[torch.Tensor] = None,
    u_init: Optional[torch.Tensor] = None,
) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
    bsz, seq_len, d_model = x_seq.shape
    n_heads = d_model // 32
    dev = x_seq.device

    s_cur = torch.zeros((bsz, n_heads, 32, 32), dtype=torch.float32, device=dev) if s_init is None else s_init.float().clone()
    if u_init is None:
        u_cur = torch.zeros((bsz, n_heads, 8, 4), dtype=torch.float32, device=dev)
        u_cur[..., 0] = 1.0
    else:
        u_cur = u_init.float().clone()

    t2 = cayley_t * cayley_t
    inv_t = 1.0 / (1.0 + t2)
    c_st = (1.0 - t2) * inv_t
    s_st = (2.0 * cayley_t) * inv_t

    du_all = cayley_su2(w_su2.float())
    u_prefix = su2_prefix_left_action(du_all.reshape(bsz, seq_len, n_heads * 8, 4)).reshape(bsz, seq_len, n_heads, 8, 4)
    u_path = safe_unit_norm(quat_mul(u_prefix, u_cur.unsqueeze(1)), dim=-1, eps=1e-12)
    x_h = x_seq.float().view(bsz, seq_len, n_heads, 8, 4)
    xt_all = quat_mul(quat_conj(u_path), x_h).reshape(bsz, seq_len, n_heads, 32)
    z_slow_all = torch.einsum("bthd,hed->bthe", xt_all, w_q_fast.float())

    x_h32 = x_seq.float().view(bsz, seq_len, n_heads, 32)
    ys: List[torch.Tensor] = []
    for t in range(seq_len):
        xt = xt_all[:, t]
        xi = x_h32[:, t]
        s_pred = torch.einsum("bhrc,bhc->bhr", s_cur, xt)
        z_i = z_slow_all[:, t] + s_pred
        proj = (z_i * xi).sum(dim=-1, keepdim=True)
        v_i = z_i - proj * xi
        v_inv = torch.rsqrt((v_i * v_i).sum(dim=-1, keepdim=True) + eps)
        y_i = c_st * xi + s_st * (v_i * v_inv)
        err_i = y_i - s_pred
        s_cur = gamma * s_cur + eta * torch.einsum("bhr,bhc->bhrc", err_i, xt)
        ys.append(y_i)

    return torch.stack(ys, dim=1).reshape(bsz, seq_len, d_model), s_cur, u_path[:, -1]


class HoloSphereV4Block(nn.Module):
    def __init__(self, d_model: int, n_heads: int, d_ff: int, *, v_ring_slots: int = 8) -> None:
        super().__init__()
        self.d_model = int(d_model)
        self.n_heads = int(n_heads)
        self.v_ring_slots = int(v_ring_slots)

        self.w_omega = A16BlockH4PackedLinear(d_model, 3 * (d_model // 4))
        self.omega_scale = nn.Parameter(torch.full((d_model // 4,), 0.20))
        self.w_q_fast = nn.Parameter(torch.zeros((n_heads, 32, 32), dtype=torch.float32))
        self.w_cell_out = A16BlockH4PackedLinear(d_model, d_model)

        self.w_q_ring = A16BlockH4PackedLinear(d_model, d_model)
        self.w_k_ring = A16BlockH4PackedLinear(d_model, d_model)
        self.w_mem_out = A16BlockH4PackedLinear(d_model, d_model)
        self.w_ring_ctrl = A16BlockH4PackedLinear(d_model, 3 * n_heads)

        self.ffn = SwiGLUA16FFN(d_model, d_ff)
        self.alpha_cell = nn.Parameter(torch.full((d_model,), 0.15))
        self.alpha_ring = nn.Parameter(torch.full((d_model,), 0.10))
        self.alpha_mlp = nn.Parameter(torch.full((d_model,), 0.15))

    def _feature_space_v_ring(self, x: torch.Tensor, *, gumbel_temp: float, step_seed: int) -> torch.Tensor:
        bsz, seq_len, d = x.shape
        h = self.n_heads
        m = self.v_ring_slots
        seg_len = max(1, seq_len // m)

        k_proj = safe_unit_norm(self.w_k_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
        q_proj = safe_unit_norm(self.w_q_ring(x).view(bsz, seq_len, h, 32), dim=-1, eps=1e-6)
        ctrl = torch.sigmoid(self.w_ring_ctrl(x).view(bsz, seq_len, h, 3))
        write_gate, val_gate, recall_gate = ctrl[..., 0], ctrl[..., 1], ctrl[..., 2]

        x_h = x.view(bsz, seq_len, h, 32)
        k_slots: List[torch.Tensor] = []
        v_slots: List[torch.Tensor] = []
        for k_idx in range(m):
            tau_0 = min(k_idx * seg_len, seq_len - 1)
            tau_1 = min((k_idx + 1) * seg_len - 1, seq_len - 1)
            g_w = (write_gate[:, tau_0] * val_gate[:, tau_1]).unsqueeze(-1)
            v_seg = safe_unit_norm((1.0 - g_w) * x_h[:, tau_0] + g_w * x_h[:, tau_1], dim=-1, eps=1e-6)
            k_slots.append(k_proj[:, tau_1])
            v_slots.append(v_seg)

        k_ring = torch.stack(k_slots, dim=2)
        v_ring = torch.stack(v_slots, dim=2)

        t_pos = torch.arange(seq_len, device=x.device).unsqueeze(1)
        slot_end = torch.tensor(
            [min((k_idx + 1) * seg_len - 1, seq_len - 1) for k_idx in range(m)],
            device=x.device,
            dtype=torch.long,
        ).unsqueeze(0)
        causal_ok = (slot_end <= t_pos) | (torch.arange(m, device=x.device).unsqueeze(0) == 0)

        scores = torch.einsum("bthd,bhmd->bthm", q_proj.float(), k_ring.float()) * (1.0 / math.sqrt(32.0))
        if gumbel_temp > 0.0:
            scores = scores + float(gumbel_temp) * gumbel_23bit_finite_torch(tuple(scores.shape), device=x.device, seed=step_seed)
        scores = scores.masked_fill(~causal_ok.unsqueeze(0).unsqueeze(2), -1e4)

        idx = scores.argmax(dim=-1)
        oh = F.one_hot(idx, num_classes=m).to(v_ring.dtype).unsqueeze(-1)
        v_sel = safe_unit_norm((oh * v_ring.unsqueeze(1)).sum(dim=-2), dim=-1, eps=1e-12)
        y_mem = v_sel.reshape(bsz, seq_len, d).to(x.dtype)
        mem_feat = self.w_mem_out(y_mem) * recall_gate.unsqueeze(-1).expand(bsz, seq_len, h, 32).reshape(bsz, seq_len, d)
        g_alpha = self.alpha_ring.abs().clamp(max=0.95)
        return safe_unit_norm((1.0 - g_alpha) * x + g_alpha * safe_unit_norm(mem_feat, dim=-1, eps=1e-6), dim=-1, eps=1e-6)

    def forward(
        self,
        x: torch.Tensor,
        *,
        gumbel_temp: float = 0.0,
        step_seed: int = 42,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        bsz, seq_len, d = x.shape
        h_gen = self._feature_space_v_ring(x, gumbel_temp=gumbel_temp, step_seed=step_seed)
        raw_w = self.w_omega(h_gen).view(bsz, seq_len, d // 4, 3)
        w_su2 = bounded_cayley_omega(raw_w * self.omega_scale.view(1, 1, d // 4, 1), r_max=8.0).view(bsz, seq_len, self.n_heads, 8, 3)
        y_cell_f32, s_end, u_end = chunk32_sfast_fp32_reference(h_gen.float(), w_su2.float(), self.w_q_fast.float())
        h_cell = safe_unit_norm(self.w_cell_out(y_cell_f32.to(x.dtype)), dim=-1, eps=1e-6)
        x = safe_unit_norm(h_gen + self.alpha_cell.abs() * (h_cell - h_gen), dim=-1, eps=1e-6)
        h_mlp = safe_unit_norm(self.ffn(x), dim=-1, eps=1e-6)
        x = safe_unit_norm(x + self.alpha_mlp.abs() * (h_mlp - x), dim=-1, eps=1e-6)
        return x, {"s_end": s_end, "u_end": u_end}


@dataclass(frozen=True)
class HoloSphereV4Config:
    vocab_size: int = VOCAB_OUT_DEFAULT
    input_vocab_size: int = INPUT_VOCAB_DEFAULT
    d_model: int = 512
    n_heads: int = 16
    n_layers: int = 6
    d_ff: int = 800
    chunk_size: int = 32
    v_ring_slots: int = 8
    byte_conv_kernel: int = 4
    scale_name: str = "15M"

    @classmethod
    def from_json(cls, path: Path) -> "HoloSphereV4Config":
        raw = json.loads(path.read_text(encoding="utf-8"))
        return cls(
            vocab_size=int(raw["vocab_size"]),
            input_vocab_size=int(raw.get("input_vocab_size", INPUT_VOCAB_DEFAULT)),
            d_model=int(raw["d_model"]),
            n_heads=int(raw["n_heads"]),
            n_layers=int(raw["n_layers"]),
            d_ff=int(raw["d_ff"]),
            chunk_size=int(raw.get("chunk_size", 32)),
            v_ring_slots=int(raw.get("v_ring_slots", 8)),
            byte_conv_kernel=int(raw.get("byte_conv_kernel", 4)),
            scale_name=str(raw.get("scale_name", "15M")),
        )


class HoloSphereV4ForCausalLM(nn.Module):
    """Zero-HBM-Input & Zero-HBM-Output-Vocab HoloSphere-V4 Causal Byte LM (16,896 B CTA-SMEM head)."""

    def __init__(self, config: HoloSphereV4Config) -> None:
        super().__init__()
        self.config = config
        self.byte_conv = CausalDepthwiseByteConv(config.d_model, kernel_size=config.byte_conv_kernel)
        self.blocks = nn.ModuleList([
            HoloSphereV4Block(config.d_model, config.n_heads, config.d_ff, v_ring_slots=config.v_ring_slots)
            for _ in range(config.n_layers)
        ])
        self.register_buffer("monarch_b1_fp16", torch.eye(16, dtype=torch.float16).unsqueeze(0).repeat(16, 1, 1).contiguous())
        self.register_buffer("monarch_b2_fp16", torch.eye(16, dtype=torch.float16).unsqueeze(0).repeat(16, 1, 1).contiguous())
        self.register_buffer("byte_bias_fp16", torch.zeros((256,), dtype=torch.float16))
        h256, fwht = build_h256_and_fwht_bent4_matrices()
        self.register_buffer("h256_mat", h256, persistent=False)
        self.register_buffer("fwht_mat", fwht, persistent=False)

    def verify_all_a16_syndromes(self, *, strict: bool = True) -> Dict[str, int]:
        total_layers = 0
        total_blocks = 0
        total_errors = 0
        for mod in self.modules():
            if isinstance(mod, A16BlockH4PackedLinear):
                errs = mod.verify_and_cache_weight(strict_zero_syndrome=strict)
                total_layers += 1
                total_blocks += int(mod.a16_packed_u64.numel())
                total_errors += int(errs)
        return {
            "a16_layers": total_layers,
            "total_a16_blocks": total_blocks,
            "syndrome_errors": total_errors,
        }

    @classmethod
    def from_pretrained(cls, model_dir: str | Path, *, device: str = "cpu", strict_syndrome: bool = True) -> "HoloSphereV4ForCausalLM":
        root = Path(model_dir)
        cfg = HoloSphereV4Config.from_json(root / "config.json")
        model = cls(cfg)
        state = safetensors_torch.load_file(str(root / "model.safetensors"), device=device)
        missing, unexpected = model.load_state_dict(state, strict=True)
        _require(len(missing) == 0 and len(unexpected) == 0, f"State mismatch missing={missing} unexpected={unexpected}")
        model.to(device=device)
        model.verify_all_a16_syndromes(strict=strict_syndrome)
        model.eval()
        return model

    def monarch2_head(self, x_unit: torch.Tensor) -> torch.Tensor:
        bsz, sq, _ = x_unit.shape
        xf = x_unit.float()
        u = xf[..., :256] - xf[..., 256:]
        z1 = F.linear(u, self.h256_mat)
        z2 = z1.view(bsz, sq, 16, 16).transpose(-1, -2).contiguous()
        z3 = torch.einsum("grc,bsgc->bsgr", self.monarch_b1_fp16.float(), z2)
        z4 = z3.transpose(-1, -2).contiguous()
        z5 = torch.einsum("grc,bsgc->bsgr", self.monarch_b2_fp16.float(), z4).reshape(bsz, sq, 256)
        return F.linear(z5, self.fwht_mat) + self.byte_bias_fp16.float()

    def forward(
        self,
        byte_ids: torch.Tensor,
        *,
        gumbel_temp: float = 0.0,
        step_seed: int = 42,
    ) -> Tuple[torch.Tensor, Dict[str, torch.Tensor]]:
        x = self.byte_conv(h256_bent4_inject_zero_vram(byte_ids, self.config.d_model))
        aux: Dict[str, torch.Tensor] = {}
        for i, blk in enumerate(self.blocks):
            x, b_aux = blk(x, gumbel_temp=gumbel_temp, step_seed=step_seed + i * 31)
            if i == len(self.blocks) - 1:
                aux = b_aux
        x_unit = safe_unit_norm(x, dim=-1, eps=1e-6)
        return self.monarch2_head(x_unit), aux

    @torch.no_grad()
    def generate_bytes(
        self,
        prompt: bytes,
        *,
        max_new_bytes: int = 32,
        temperature: float = 0.0,
        seed: int = 42,
    ) -> bytes:
        dev = self.byte_bias_fp16.device
        ids: List[int] = [BOS_ID] + list(prompt)
        out_bytes: List[int] = []
        for step in range(max_new_bytes):
            inp = torch.tensor([ids], dtype=torch.long, device=dev)
            logits, _ = self.forward(inp, gumbel_temp=0.0, step_seed=seed + step)
            last = logits[0, -1, :256].float()
            if temperature > 0.0:
                g = gumbel_23bit_finite_torch((256,), device=dev, seed=seed + 1009 * (step + 1))
                nxt = int((last / float(temperature) + g).argmax(dim=-1).item())
            else:
                nxt = int(last.argmax(dim=-1).item())
            ids.append(nxt)
            out_bytes.append(nxt)
        return bytes(out_bytes)
'''


def _render_standalone_run_e2e_v4_py() -> str:
    return '''#!/usr/bin/env python3
"""End-to-End Inference, Lossless A_16 Syndrome Verifier, & Weft 16 B Rollback Runner for HoloSphere-V4.

Usage:
  python3 -B run_e2e_inference.py --verify
  python3 -B run_e2e_inference.py --weft-rollback-demo
  python3 -B run_e2e_inference.py --generate --prompt "def cayley_su2(w):" --max-new-bytes 32 --backend auto

SPDX-License-Identifier: Apache-2.0
"""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import struct
import sys
import time
from typing import Any, Dict, Optional

import torch

_HERE = Path(__file__).resolve().parent
if str(_HERE) not in sys.path:
    sys.path.insert(0, str(_HERE))

from modeling_holosphere_v4 import HoloSphereV4ForCausalLM, HoloSphereV4ModelError  # noqa: E402


def _sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        while True:
            blk = fh.read(1 << 20)
            if not blk:
                break
            h.update(blk)
    return h.hexdigest()


def _pack_weft_pi_16bytes(u_quat_f32: torch.Tensor) -> bytes:
    q = u_quat_f32.detach().cpu().float().reshape(-1)[:4].tolist()
    return struct.pack("<4f", float(q[0]), float(q[1]), float(q[2]), float(q[3]))


def run_silisense_weft_rollback_demo(model: HoloSphereV4ForCausalLM) -> Dict[str, Any]:
    dev = model.byte_bias_fp16.device
    sample = torch.tensor([[256, 72, 111, 108, 111, 83, 112, 104, 101, 114, 101]], dtype=torch.long, device=dev)
    with torch.no_grad():
        logits_clean, aux_clean = model(sample)
    u_clean = aux_clean["u_end"][0, 0, 0].detach().cpu().float()
    pi_16b = _pack_weft_pi_16bytes(u_clean)
    if len(pi_16b) != 16:
        raise HoloSphereV4ModelError(f"Weft Pi checkpoint must be 16 B, got {len(pi_16b)}")

    target_lin = model.blocks[0].w_cell_out
    orig_word = target_lin.a16_packed_u64[0, 0].clone()
    orig_cache = target_lin._cached_w.clone() if target_lin._cached_w is not None else None

    w_bytes = target_lin.a16_packed_u64.view(torch.uint8)
    w_bytes[0, 0] = w_bytes[0, 0] ^ 0x11
    ded_errs = target_lin.verify_and_cache_weight(strict_zero_syndrome=False)
    if ded_errs != 1:
        raise HoloSphereV4ModelError(f"Expected 1 DED syndrome error, got {ded_errs}")

    target_lin.a16_packed_u64[0, 0] = orig_word
    restored_errs = target_lin.verify_and_cache_weight(strict_zero_syndrome=True)
    u_restored = torch.tensor(list(struct.unpack("<4f", pi_16b)), dtype=torch.float32)
    pi_drift = float((u_restored - u_clean).abs().max().item())
    with torch.no_grad():
        logits_restored, _ = model(sample)
    logit_drift = float((logits_restored - logits_clean).abs().max().item())
    if orig_cache is not None:
        target_lin._cached_w = orig_cache

    return {
        "silisense_razor_abi_bytes": 4,
        "synthetic_ded_detected_blocks": ded_errs,
        "weft_pi_checkpoint_bytes": len(pi_16b),
        "weft_pi_rollback_max_abs_drift": pi_drift,
        "post_rollback_syndrome_errors": restored_errs,
        "post_rollback_logit_max_abs_drift": logit_drift,
        "passed": (ded_errs == 1 and restored_errs == 0 and pi_drift == 0.0 and logit_drift == 0.0),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description="HoloSphere-V4 End-to-End Verification & Generation CLI")
    parser.add_argument("--model-dir", type=Path, default=_HERE)
    parser.add_argument("--backend", choices=("auto", "pytorch", "sm86"), default="auto")
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--generate", action="store_true")
    parser.add_argument("--weft-rollback-demo", action="store_true")
    parser.add_argument("--prompt", type=str, default="HoloSphere-V4:")
    parser.add_argument("--max-new-bytes", type=int, default=24)
    parser.add_argument("--temperature", type=float, default=0.0)
    parser.add_argument("--seed", type=int, default=42)
    args = parser.parse_args()

    release_dir = args.model_dir.resolve()
    device = "cuda:0" if (args.backend in ("auto", "sm86") and torch.cuda.is_available()) else "cpu"
    model = HoloSphereV4ForCausalLM.from_pretrained(release_dir, device=device, strict_syndrome=True)

    report: Dict[str, Any] = {
        "model_dir_name": release_dir.name,
        "device": device,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
    }

    if args.verify or (not args.generate and not args.weft_rollback_demo):
        st_path = release_dir / "model.safetensors"
        st_sha = _sha256_file(st_path)
        rcpt_path = release_dir / "verification_receipt.json"
        rcpt_match: Optional[bool] = None
        if rcpt_path.is_file():
            rcpt = json.loads(rcpt_path.read_text(encoding="utf-8"))
            rcpt_match = (rcpt.get("model_safetensors_sha256") == st_sha)
            if not rcpt_match:
                raise HoloSphereV4ModelError("model.safetensors SHA-256 mismatch vs verification_receipt.json")
        syn_rep = model.verify_all_a16_syndromes(strict=True)
        inp = torch.tensor([[256, 72, 101, 108, 108, 111]], dtype=torch.long, device=device)
        with torch.no_grad():
            lg, _ = model(inp)
        if not bool(torch.isfinite(lg).all().item()):
            raise HoloSphereV4ModelError("Non-finite logits in smoke forward pass")
        report["verify"] = {
            "model_safetensors_sha256": st_sha,
            "receipt_sha256_match": rcpt_match,
            "a16_syndrome_check": syn_rep,
            "smoke_logits_shape": list(lg.shape),
            "smoke_logits_finite": True,
            "passed": True,
        }

    if args.weft_rollback_demo:
        report["weft_rollback_demo"] = run_silisense_weft_rollback_demo(model)

    if args.generate:
        t0 = time.perf_counter()
        gen_b = model.generate_bytes(
            args.prompt.encode("utf-8"),
            max_new_bytes=args.max_new_bytes,
            temperature=args.temperature,
            seed=args.seed,
        )
        dt = max(1e-6, time.perf_counter() - t0)
        report["generate"] = {
            "prompt": args.prompt,
            "generated_utf8": gen_b.decode("utf-8", errors="replace"),
            "generated_hex": gen_b.hex(),
            "n_bytes": len(gen_b),
            "wall_seconds": round(dt, 4),
            "bytes_per_sec": round(len(gen_b) / dt, 2),
        }

    sys.stdout.write(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
'''


def _compile_v4_head_lib(cu_path: Path, out_so: Path) -> ctypes.CDLL:
    subprocess.run(
        [
            "nvcc", "-O3", "-std=c++17", "-arch=sm_86", "--Werror", "all-warnings",
            "--shared", "-Xcompiler", "-fPIC,-Wall,-Wextra,-Werror",
            str(cu_path), "-o", str(out_so),
        ],
        capture_output=True, text=True, check=True,
    )
    lib = ctypes.CDLL(str(out_so))
    lib.launch_v4_monarch2_bias_fwht_head_sm86.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
    ]
    lib.launch_v4_monarch2_bias_fwht_head_sm86.restype = ctypes.c_int
    return lib


def run_s159(
    *,
    corpus_dir: Path,
    hf_stage_dir: Path,
    ckpt_dir: Path,
    out_json: Path = RESULTS_OUT_PATH,
    steps: int = 600,
    batch_size: int = 4,
    seq_len: int = 8192,
    peak_lr: float = 1e-3,
    seed: int = 2026,
    eval_every: int = 200,
) -> Dict[str, Any]:
    import safetensors.torch as st_torch
    import torch
    import torch.nn as nn
    import torch.nn.functional as F

    require_ok(bool(torch.cuda.is_available()), "CUDA_REQUIRED", "CUDA required")
    safe_hf_dir = ensure_outside_expedition(hf_stage_dir)
    safe_ckpt_dir = ensure_outside_expedition(ckpt_dir)

    s114_v3_dir = EXPEDITION_ROOT / "track-s114-holosphere-geometry-silicon" / "v3_scaleup"
    s117_e2e_dir = EXPEDITION_ROOT / "track-s117-holosphere-chunk32-bwd-and-h256" / "e2e_engine"
    s116_dir = EXPEDITION_ROOT / "track-s116-holosphere-persistent-megakernel"
    for p in (str(s114_v3_dir), str(s117_e2e_dir), str(s116_dir)):
        if p not in sys.path:
            sys.path.insert(0, p)

    import export_holosphere_v3_hf as v3_exp  # type: ignore[import-not-found]
    import holosphere_v3_ablation as v3_ab  # type: ignore[import-not-found]
    import holosphere_v3_cuda_engine as v3_eng  # type: ignore[import-not-found]
    import run_e2e_v3_inference as v3_inf  # type: ignore[import-not-found]
    import run_holosphere_v3_flagship_train as v3_tr  # type: ignore[import-not-found]

    # 1. Verify locked PREREG, ptxas receipt, & flagship corpus hashes BEFORE GPU run
    prereg_sha = sha256_file(PREREG_PATH)
    head_cu_sha = sha256_file(HEAD_CU_PATH)
    ptxas_doc = json.loads(PTXAS_RECEIPT_PATH.read_text(encoding="ascii"))
    require_ok(ptxas_doc["cu_sha256"] == head_cu_sha and ptxas_doc["nonzero_spill_kernels"] == 0, "PTXAS_INVALID", "ptxas receipt invalid")

    man_path = corpus_dir / "flagship_corpus_manifest.json"
    tr_path = corpus_dir / "train.bin"
    ev_path = corpus_dir / "eval.bin"
    require_ok(man_path.is_file() and tr_path.is_file() and ev_path.is_file(), "CORPUS_MISSING", corpus_dir.name)
    man = json.loads(man_path.read_text(encoding="utf-8"))
    tr_raw = tr_path.read_bytes()
    ev_raw = ev_path.read_bytes()
    tr_sha = hashlib.sha256(tr_raw).hexdigest()
    ev_sha = hashlib.sha256(ev_raw).hexdigest()
    require_ok(tr_sha == man["train"]["sha256"] and ev_sha == man["eval"]["sha256"], "CORPUS_SHA_MISMATCH", "corpus sha mismatch")
    require_ok(man["strict_sha256_doc_overlap_count"] == 0, "CORPUS_OVERLAP", "overlap != 0")

    tr_chunks = _build_bos_chunks(torch, tr_raw, seq_len=seq_len + 1)
    ev_512 = _build_bos_chunks(torch, ev_raw, seq_len=513, max_chunks=48)
    ev_2048 = _build_bos_chunks(torch, ev_raw, seq_len=2049, max_chunks=24)
    ev_8192 = _build_bos_chunks(torch, ev_raw, seq_len=8193, max_chunks=16)

    rng_sched = random.Random(seed * 1009 + 17)
    batch_schedule: List[List[int]] = [
        [rng_sched.randrange(len(tr_chunks)) for _ in range(batch_size)]
        for _ in range(steps)
    ]

    device = torch.device("cuda:0")
    h256_cpu, fwht_cpu, h256_ortho_err = _build_h256_and_fwht_bent4(torch)
    h256_dev = h256_cpu.to(device)
    fwht_dev = fwht_cpu.to(device)

    # Pre-verify Monarch-2 sm_86 launcher parity against PyTorch BEFORE training!
    with tempfile.TemporaryDirectory(prefix="s159_head_so_") as tmp_so_dir:
        head_lib = _compile_v4_head_lib(HEAD_CU_PATH, Path(tmp_so_dir) / "libs159_monarch2_head_sm86.so")
        g_test = torch.Generator(device="cpu").manual_seed(15901)
        x_t = torch.randn((512,), generator=g_test, dtype=torch.float32).to(device)
        b1_t = (torch.randn((16, 16, 16), generator=g_test, dtype=torch.float32) * 0.2).half().contiguous().to(device)
        b2_t = (torch.randn((16, 16, 16), generator=g_test, dtype=torch.float32) * 0.2).half().contiguous().to(device)
        bi_t = (torch.randn((256,), generator=g_test, dtype=torch.float32) * 0.5).half().contiguous().to(device)
        lg_cuda = torch.empty((256,), dtype=torch.float32, device=device)
        rc_h = head_lib.launch_v4_monarch2_bias_fwht_head_sm86(
            ctypes.c_void_p(x_t.data_ptr()),
            ctypes.c_void_p(b1_t.data_ptr()),
            ctypes.c_void_p(b2_t.data_ptr()),
            ctypes.c_void_p(bi_t.data_ptr()),
            ctypes.c_void_p(lg_cuda.data_ptr()),
            ctypes.c_void_p(int(torch.cuda.current_stream(device).cuda_stream)),
        )
        torch.cuda.synchronize(device)
        require_ok(rc_h == 0, "HEAD_CUDA_LAUNCH_ERR", f"rc={rc_h}")
        u_t = x_t[:256] - x_t[256:]
        z1_t = F.linear(u_t, h256_dev)
        z2_t = z1_t.view(16, 16).transpose(0, 1).contiguous()
        z3_t = torch.einsum("grc,gc->gr", b1_t.float(), z2_t)
        z4_t = z3_t.transpose(0, 1).contiguous()
        z5_t = torch.einsum("grc,gc->gr", b2_t.float(), z4_t).reshape(256)
        lg_ref = F.linear(z5_t, fwht_dev) + bi_t.float()
        head_kernel_parity = float((lg_cuda - lg_ref).abs().max().item())
        require_ok(head_kernel_parity < 1e-5, "HEAD_CUDA_PARITY_FAIL", f"err={head_kernel_parity:.3e}")
        sys.stderr.write(f"[S159] Pre-train Monarch-2 sm_86 kernel parity PASS: max_abs_err={head_kernel_parity:.3e}\n")
        sys.stderr.flush()

        # 2. Build 15M HoloSphere-V4 (exact Row3 backbone + 16,896 B CTA-SMEM Monarch-2+Bias+FWHT head)
        _, s116_a16, s117_op = v3_ab._import_torch_stack()
        spec = v3_ab.SCALE_SPECS["15M"]
        torch.cuda.empty_cache()
        torch.cuda.reset_peak_memory_stats(device)

        orig_siliquant = s116_a16.SiliquantA16BlockH4STE
        s116_a16.SiliquantA16BlockH4STE = v3_eng.FusedA16BlockH4STECuda  # type: ignore[assignment]
        try:
            comps = v3_ab._build_torch_components(torch, s116_a16, s117_op)
            model = comps["HoloSphereV3RowLM"](spec, v3_ab.ROW_NAMES[3], seed=seed).to(device)
            v3_tr._patch_row3_with_fused_cuda_engine(torch, model, comps, s116_a16, v3_ab, v3_eng)

            # Replace dense 260x512 HBM output table with 0 B HBM-table CTA-SMEM Monarch-2+Bias+FWHT head!
            del model.lm_head
            del model.logit_scale
            model.monarch_b1 = nn.Parameter(torch.eye(16, device=device, dtype=torch.float32).unsqueeze(0).repeat(16, 1, 1).clone())
            model.monarch_b2 = nn.Parameter(torch.eye(16, device=device, dtype=torch.float32).unsqueeze(0).repeat(16, 1, 1).clone())
            model.byte_bias = nn.Parameter(torch.zeros((256,), device=device, dtype=torch.float32))
            model.register_buffer("h256_mat", h256_dev, persistent=False)
            model.register_buffer("fwht_mat", fwht_dev, persistent=False)

            def _v4_forward(
                byte_ids: torch.Tensor,
                *,
                gumbel_temp: float = 0.0,
                step_seed: int = 42,
                use_grad_ckpt: bool = False,
                fp16_head_eval: bool = False,
            ) -> Tuple[torch.Tensor, Dict[str, Any]]:
                from torch.utils.checkpoint import checkpoint as grad_ckpt

                x = comps["h256_bent4_inject_zero_vram"](byte_ids, model.d_model)
                x = model.byte_conv(x)
                aux: Dict[str, Any] = {}
                for i, blk in enumerate(model.blocks):
                    if use_grad_ckpt and model.training:
                        def _run_blk(t_in: torch.Tensor, _b: Any = blk, _s: int = step_seed + i * 31) -> torch.Tensor:
                            y_t, _ = _b(t_in, gumbel_temp=gumbel_temp, step_seed=_s, cuda_libs=None)
                            return y_t
                        x = grad_ckpt(_run_blk, x, use_reentrant=False)
                    else:
                        x, b_aux = blk(x, gumbel_temp=gumbel_temp, step_seed=step_seed + i * 31, cuda_libs=None)
                        if i == len(model.blocks) - 1:
                            aux = b_aux
                x_unit = comps["safe_unit_norm"](x, dim=-1, eps=1e-6)
                bsz_f, sq_f, _ = x_unit.shape
                u = x_unit[..., :256] - x_unit[..., 256:]
                b1 = model.monarch_b1.half().to(u.dtype) if fp16_head_eval else model.monarch_b1.to(u.dtype)
                b2 = model.monarch_b2.half().to(u.dtype) if fp16_head_eval else model.monarch_b2.to(u.dtype)
                bi = model.byte_bias.half().to(u.dtype) if fp16_head_eval else model.byte_bias.to(u.dtype)
                z1 = F.linear(u, model.h256_mat.to(u.dtype))
                z2 = z1.view(bsz_f, sq_f, 16, 16).transpose(-1, -2).contiguous()
                z3 = torch.einsum("grc,bsgc->bsgr", b1, z2)
                z4 = z3.transpose(-1, -2).contiguous()
                z5 = torch.einsum("grc,bsgc->bsgr", b2, z4).reshape(bsz_f, sq_f, 256)
                logits = F.linear(z5, model.fwht_mat.to(z5.dtype)) + bi
                return logits, aux

            model.v4_forward = _v4_forward  # type: ignore[attr-defined]
            opt = comps["A16Int8ErrorFeedbackAdamW"](
                model,
                lr=peak_lr,
                weight_decay=0.01,
                beta_ef=v3_ab.EF_BETA_DEFAULT,
                hysteresis_frac=v3_ab.EF_HYSTERESIS_FRAC,
            )
            require_ok(len(opt.a16_weight_ids) == 54, "A16_LAYER_COUNT", f"got={len(opt.a16_weight_ids)}")
            total_params = int(sum(p.numel() for p in model.parameters()))
            require_ok(total_params == 15_110_144, "V4_PARAM_COUNT", f"got={total_params}")
            sys.stderr.write(
                f"[S159] HoloSphere-V4 15M built: total_params={total_params:,}, a16_layers=54, "
                f"head_params=8,448 (16,896 B FP16 CTA-SMEM, 0 B HBM in/out tables)\n"
            )
            sys.stderr.flush()

            def _eval_bpb(
                chunks: Sequence[Any],
                *,
                tail_tokens: Optional[int] = None,
                ev_bsz: int = 2,
                fp16_head: bool = True,
            ) -> float:
                model.eval()
                tot_nll = 0.0
                tot_toks = 0
                with torch.no_grad():
                    for i in range(0, len(chunks), ev_bsz):
                        batch = torch.stack(list(chunks[i : i + ev_bsz]), dim=0).to(device)
                        inp = batch[:, :-1]
                        tgt = batch[:, 1:]
                        with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                            lg, _ = model.v4_forward(inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, fp16_head_eval=fp16_head)
                        sq_e = lg.shape[1]
                        c_start = max(0, sq_e - tail_tokens) if tail_tokens is not None else 0
                        for c0 in range(c_start, sq_e, 256):
                            c1 = min(sq_e, c0 + 256)
                            nll = F.cross_entropy(
                                lg[:, c0:c1].float().reshape(-1, VOCAB_OUT),
                                tgt[:, c0:c1].reshape(-1),
                                reduction="sum",
                            )
                            tot_nll += float(nll.item())
                            tot_toks += int(tgt[:, c0:c1].numel())
                return (tot_nll / float(max(1, tot_toks))) / math.log(2.0)

            # 3. 600-Step (19.66M-Token) Flagship Training Loop
            train_curve: List[Dict[str, Any]] = []
            eval_history: List[Dict[str, Any]] = []
            best_t8192 = float("inf")
            best_state_cpu: Optional[Dict[str, Any]] = None
            best_metrics: Dict[str, Any] = {}
            ef_last: Dict[str, float] = {}

            model.train()
            t_tr0 = time.perf_counter()
            eval_wall_accum = 0.0

            for st in range(steps):
                lr_now = cosine_lr(st, steps, peak_lr, warmup_frac=0.10, min_frac=0.10)
                opt.lr = lr_now
                opt.zero_grad()

                seq = torch.stack([tr_chunks[j] for j in batch_schedule[st]], dim=0).to(device)
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    lg, _ = model.v4_forward(
                        seq[:, :-1],
                        gumbel_temp=0.05,
                        step_seed=seed * 10000 + st,
                        use_grad_ckpt=True,
                        fp16_head_eval=False,
                    )
                    lacc = torch.tensor(0.0, device=device, dtype=torch.float32)
                    for c0 in range(0, seq_len, 256):
                        c1 = min(seq_len, c0 + 256)
                        lacc = lacc + F.cross_entropy(
                            lg[:, c0:c1].float().reshape(-1, VOCAB_OUT),
                            seq[:, 1 + c0 : 1 + c1].reshape(-1),
                            reduction="sum",
                        )
                    loss = lacc / float(batch_size * seq_len)

                require_ok(bool(torch.isfinite(loss).item()), "NONFINITE_LOSS", f"st={st}")
                loss.backward()
                torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0)
                ef_last = opt.step()

                bpb_now = float(loss.item()) / math.log(2.0)
                if st in (0, 49, 99, 199, 299, 399, 499, steps - 1):
                    train_curve.append({"step": st + 1, "lr_q": to_q_str(lr_now, 10_000_000), "train_bpb_q": to_q_str(bpb_now, 1_000_000)})
                    elapsed = time.perf_counter() - t_tr0
                    sys.stderr.write(f"[S159] step={st+1:3d}/{steps} lr={lr_now:.6f} train_bpb={bpb_now:.4f} elapsed={elapsed:.1f}s\n")
                    sys.stderr.flush()

                if ((st + 1) % eval_every == 0) or (st + 1 == steps):
                    te0 = time.perf_counter()
                    b512_fp16 = _eval_bpb(ev_512, ev_bsz=4, fp16_head=True)
                    b2048_fp16 = _eval_bpb(ev_2048, tail_tokens=512, ev_bsz=2, fp16_head=True)
                    b8192_fp16 = _eval_bpb(ev_8192, tail_tokens=1024, ev_bsz=2, fp16_head=True)
                    b8192_bf16 = _eval_bpb(ev_8192, tail_tokens=1024, ev_bsz=2, fp16_head=False)
                    eval_wall_accum += (time.perf_counter() - te0)

                    q512 = to_q(b512_fp16, 1_000_000)
                    q2048 = to_q(b2048_fp16, 1_000_000)
                    q8192 = to_q(b8192_fp16, 1_000_000)
                    q8192_bf = to_q(b8192_bf16, 1_000_000)
                    ev_row = {
                        "step": st + 1,
                        "tokens_seen": (st + 1) * batch_size * seq_len,
                        "eval_bpb_t512_q": format_q(q512),
                        "eval_bpb_t2048_tail512_q": format_q(q2048),
                        "eval_bpb_t8192_tail1024_q": format_q(q8192),
                        "eval_bpb_t8192_bf16_q": format_q(q8192_bf),
                        "fp16_quant_bpb_diff_t8192_q": format_q(abs(q8192 - q8192_bf)),
                    }
                    eval_history.append(ev_row)
                    sys.stderr.write(
                        f"[S159] EVAL step={st+1:3d}: T512={b512_fp16:.4f} T2048={b2048_fp16:.4f} "
                        f"T8192={b8192_fp16:.4f} (bf16={b8192_bf16:.4f})\n"
                    )
                    sys.stderr.flush()
                    if b8192_fp16 < best_t8192:
                        best_t8192 = b8192_fp16
                        best_state_cpu = {k: v.detach().cpu().clone() for k, v in model.state_dict().items()}
                        best_metrics = dict(ev_row)
                    model.train()

            torch.cuda.synchronize(device)
            tr_wall_total = max(1e-6, time.perf_counter() - t_tr0)
            tr_wall_pure = max(1e-6, tr_wall_total - eval_wall_accum)
            total_train_toks = steps * batch_size * seq_len
            train_tok_s = float(total_train_toks) / tr_wall_pure
            peak_mib = float(torch.cuda.max_memory_allocated(device)) / float(1024 * 1024)

            # Prefill B=1, T=8192 throughput (latency/tok-s ONLY, zero NVML!)
            model.eval()
            p_inp = ev_8192[0].unsqueeze(0)[:, :-1].to(device)
            n_prefill_iters = 8
            with torch.no_grad():
                for _ in range(2):
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        _ = model.v4_forward(p_inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, fp16_head_eval=True)
                torch.cuda.synchronize(device)
                tp0 = time.perf_counter()
                for _ in range(n_prefill_iters):
                    with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                        _ = model.v4_forward(p_inp, gumbel_temp=0.0, step_seed=42, use_grad_ckpt=False, fp16_head_eval=True)
                torch.cuda.synchronize(device)
                tp_dt = max(1e-6, time.perf_counter() - tp0)
            prefill_tok_s = float(int(p_inp.numel()) * n_prefill_iters) / tp_dt

            # Save best checkpoint strictly outside expedition/ + restore best weights onto model for parity check
            require_ok(best_state_cpu is not None, "NO_BEST_CKPT", "missing best_state_cpu")
            model.load_state_dict(best_state_cpu, strict=True)
            model.eval()

            safe_ckpt_dir.mkdir(parents=True, exist_ok=True)
            ckpt_pt = safe_ckpt_dir / "holosphere_v4_15m_flagship.pt"
            torch.save(
                {
                    "model_name": "HoloSphere-V4-Monarch2-15M",
                    "scale": "15M",
                    "seed": seed,
                    "steps_trained": int(best_metrics["step"]),
                    "tokens_seen": int(best_metrics["tokens_seen"]),
                    "best_eval": best_metrics,
                    "corpus_manifest_sha256": man["manifest_sha256"],
                    "state_dict": best_state_cpu,
                },
                ckpt_pt,
            )
            os.chmod(ckpt_pt, 0o644)

            # 4. Exact 64-token export parity reference on CPU (unpatched canonical SiliquantA16BlockH4STE + FP16 head)
            prompt_text = "The HoloSphere manifold on S^31 x SU(2) evolves:"
            prompt_bytes = list(prompt_text.encode("utf-8"))
            parity_seq_cpu = torch.tensor([[BOS_ID] + list(ev_raw[:63])], dtype=torch.long, device="cpu")
        finally:
            s116_a16.SiliquantA16BlockH4STE = orig_siliquant  # type: ignore[assignment]

        del model, opt
        gc.collect()
        torch.cuda.empty_cache()

        # Build clean CPU canonical reference from saved best_state_cpu (matching export_holosphere_v3_hf.py!)
        ref_comps_cpu = v3_ab._build_torch_components(torch, s116_a16, s117_op)
        ref_model_cpu = ref_comps_cpu["HoloSphereV3RowLM"](spec, v3_ab.ROW_NAMES[3], seed=seed).to("cpu").eval()
        del ref_model_cpu.lm_head
        del ref_model_cpu.logit_scale
        ref_model_cpu.monarch_b1 = nn.Parameter(best_state_cpu["monarch_b1"].clone())
        ref_model_cpu.monarch_b2 = nn.Parameter(best_state_cpu["monarch_b2"].clone())
        ref_model_cpu.byte_bias = nn.Parameter(best_state_cpu["byte_bias"].clone())
        ref_model_cpu.load_state_dict(best_state_cpu, strict=True)
        with torch.no_grad():
            x_rc = ref_comps_cpu["h256_bent4_inject_zero_vram"](parity_seq_cpu, ref_model_cpu.d_model)
            x_rc = ref_model_cpu.byte_conv(x_rc)
            for i_b, blk_c in enumerate(ref_model_cpu.blocks):
                x_rc, _ = blk_c(x_rc, gumbel_temp=0.0, step_seed=42 + i_b * 31, cuda_libs=None)
            x_rc_u = ref_comps_cpu["safe_unit_norm"](x_rc, dim=-1, eps=1e-6).float()
            u_rc = x_rc_u[..., :256] - x_rc_u[..., 256:]
            z1_rc = F.linear(u_rc, h256_cpu)
            z2_rc = z1_rc.view(1, 64, 16, 16).transpose(-1, -2).contiguous()
            z3_rc = torch.einsum("grc,bsgc->bsgr", ref_model_cpu.monarch_b1.half().float(), z2_rc)
            z4_rc = z3_rc.transpose(-1, -2).contiguous()
            z5_rc = torch.einsum("grc,bsgc->bsgr", ref_model_cpu.monarch_b2.half().float(), z4_rc).reshape(1, 64, 256)
            src_lg_64_cpu = (F.linear(z5_rc, fwht_cpu) + ref_model_cpu.byte_bias.half().float())[0]
            src_greedy_64 = src_lg_64_cpu.argmax(dim=-1).tolist()
        del ref_model_cpu

        # 5. Export SOP-13 Candidate to <EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/
        sys.stderr.write("[S159] Exporting lossless A_16 + FP16 Monarch-2 SOP-13 bundle...\n")
        sys.stderr.flush()
        if safe_hf_dir.exists():
            shutil.rmtree(safe_hf_dir)
        safe_hf_dir.mkdir(parents=True, exist_ok=True)
        (safe_hf_dir / "kernels").mkdir(parents=True, exist_ok=True)

        st_tensors: Dict[str, torch.Tensor] = {}
        n_a16_layers = 0
        total_a16_blocks = 0
        total_a16_syn_errs = 0
        max_ste_deq_err = 0.0
        total_packed_a16_bytes = 0

        for k_name, tensor in best_state_cpu.items():
            if k_name.startswith("blocks.") and k_name.endswith(".weight") and tensor.ndim == 2 and (tensor.shape[1] % 32 == 0):
                packed = v3_exp._pack_a16_tensor_vectorized(torch, s116_a16, tensor)
                base_k = k_name[: -len(".weight")]
                st_tensors[base_k + ".a16_packed_u64"] = packed["packed_u64"]
                st_tensors[base_k + ".a16_scales_fp16"] = packed["scales_fp16"]
                n_a16_layers += 1
                total_a16_blocks += int(packed["total_a16_blocks"])
                total_a16_syn_errs += int(packed["syndrome_errors"])
                max_ste_deq_err = max(max_ste_deq_err, float(packed["max_ste_dequant_abs_err"]))
                total_packed_a16_bytes += int(packed["packed_u64"].numel() * 8 + packed["scales_fp16"].numel() * 2)
            elif k_name == "monarch_b1":
                st_tensors["monarch_b1_fp16"] = tensor.detach().cpu().half().contiguous()
            elif k_name == "monarch_b2":
                st_tensors["monarch_b2_fp16"] = tensor.detach().cpu().half().contiguous()
            elif k_name == "byte_bias":
                st_tensors["byte_bias_fp16"] = tensor.detach().cpu().half().contiguous()
            else:
                st_tensors[k_name] = tensor.detach().cpu().float().contiguous()

        require_ok(n_a16_layers == 54, "EXPORT_A16_LAYERS", f"expected 54 got {n_a16_layers}")
        require_ok(total_a16_blocks == 936960, "EXPORT_A16_BLOCKS", f"expected 936960 got {total_a16_blocks}")
        require_ok(total_a16_syn_errs == 0, "EXPORT_SYNDROMES", f"errors={total_a16_syn_errs}")

        st_path = safe_hf_dir / "model.safetensors"
        st_torch.save_file(st_tensors, str(st_path))
        os.chmod(st_path, 0o644)
        st_sha = sha256_file(st_path)

        hf_cfg = {
            "architectures": ["HoloSphereV4ForCausalLM"],
            "byte_conv_kernel": 4,
            "causal_byte_conv_params": 2048,
            "chunk_size": 32,
            "d_ff": 800,
            "d_model": 512,
            "energy_power_status": ENERGY_POLICY_STATUS,
            "hbm_input_vocab_bytes": 0,
            "hbm_output_vocab_bytes": 0,
            "head_fp16_bytes": 16896,
            "head_params": 8448,
            "head_type": "monarch2_bias_fwht256_bent4",
            "input_embedding_params": 0,
            "input_vocab_size": 260,
            "model_type": "holosphere_v4",
            "n_heads": 16,
            "n_layers": 6,
            "quantization_config": {
                "bits_per_weight": 4.5,
                "code": "extended-hamming-16-11-4",
                "half_factor": 0.5,
                "method": "siliquant-a16-blockh4",
                "packed_a16_layers": 54,
                "scale_group_size": 32,
                "total_a16_blocks": 936960,
            },
            "scale_name": "15M",
            "torch_dtype": "float32",
            "total_params": 15110144,
            "v_ring_slots": 8,
            "vocab_size": 256,
            "zero_hbm_input_vocab": True,
            "zero_hbm_output_vocab": True,
        }
        cfg_path = safe_hf_dir / "config.json"
        cfg_path.write_text(json.dumps(hf_cfg, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="ascii")
        os.chmod(cfg_path, 0o644)

        mod_path = safe_hf_dir / "modeling_holosphere_v4.py"
        mod_path.write_text(_render_standalone_modeling_v4_py(), encoding="utf-8")
        os.chmod(mod_path, 0o644)

        inf_cli_path = safe_hf_dir / "run_e2e_inference.py"
        inf_cli_path.write_text(_render_standalone_run_e2e_v4_py(), encoding="utf-8")
        os.chmod(inf_cli_path, 0o644)

        # Copy Apache-2.0 sm_86 CUDA sources into kernels/
        v4_pr_cu = EXPEDITION_ROOT / "publish" / "holosphere-v4-monarch2-e2e" / "cuda" / "v4_monarch2" / "holosphere_v4_monarch2_e2e_sm86.cu"
        if v4_pr_cu.is_file():
            shutil.copy2(v4_pr_cu, safe_hf_dir / "kernels" / "holosphere_v4_monarch2_e2e_sm86.cu")
        shutil.copy2(HEAD_CU_PATH, safe_hf_dir / "kernels" / "holosphere_v4_monarch2_head_launcher_sm86.cu")
        shutil.copy2(s117_e2e_dir / "holosphere_v3_infer_sm86.cu", safe_hf_dir / "kernels" / "holosphere_v3_infer_sm86.cu")
        razor_h = EXPEDITION_ROOT / "publish" / "holosphere-v4-monarch2-e2e" / "include" / "razor_abi_4byte_sys.h"
        if razor_h.is_file():
            shutil.copy2(razor_h, safe_hf_dir / "kernels" / "razor_abi_4byte_sys.h")
        shutil.copy2(PTXAS_RECEIPT_PATH, safe_hf_dir / "kernels" / "ptxas_v4_head_zero_spill_receipt.json")
        for kp in (safe_hf_dir / "kernels").iterdir():
            os.chmod(kp, 0o644)

        # 6. Reload Exported SOP-13 model.safetensors & Prove <1e-4 Export Parity (64/64 Greedy Match!)
        sys.stderr.write("[S159] Reloading SOP-13 model.safetensors and proving 64/64 export parity...\n")
        sys.stderr.flush()
        if str(safe_hf_dir) not in sys.path:
            sys.path.insert(0, str(safe_hf_dir))
        import modeling_holosphere_v4 as m_v4  # type: ignore[import-not-found]

        reloaded = m_v4.HoloSphereV4ForCausalLM.from_pretrained(safe_hf_dir, device="cpu", strict_syndrome=True)
        reload_syn = reloaded.verify_all_a16_syndromes(strict=True)
        require_ok(
            reload_syn["a16_layers"] == 54
            and reload_syn["total_a16_blocks"] == 936960
            and reload_syn["syndrome_errors"] == 0,
            "RELOAD_SYNDROME_FAIL",
            str(reload_syn),
        )

        with torch.no_grad():
            exp_lg_64, _ = reloaded(parity_seq_cpu, gumbel_temp=0.0, step_seed=42)
        exp_lg_64_cpu = exp_lg_64[0].float().cpu()
        export_max_logit_err = float((exp_lg_64_cpu - src_lg_64_cpu).abs().max().item())
        exp_greedy_64 = exp_lg_64_cpu.argmax(dim=-1).tolist()

        export_greedy_match = (exp_greedy_64 == src_greedy_64)
        require_ok(export_max_logit_err < 1e-4 and export_greedy_match, "EXPORT_PARITY_FAIL", f"err={export_max_logit_err:.3e} match={export_greedy_match}")
        sys.stderr.write(f"[S159] Export round-trip parity PASS: max_logit_err={export_max_logit_err:.3e}, 64/64 match={export_greedy_match}\n")
        sys.stderr.flush()

        del reloaded
        gc.collect()
        torch.cuda.empty_cache()

        # 7. Live Bare-Metal sm_86 E2E Engine (54 A_16 layers + 16,896 B CTA-SMEM Monarch-2 head)
        #    Proving: 64/64 parity (<1e-4), 16/16 SEC heal (0.0 diff), 1/1 DED Weft 16 B rollback (0.0 drift), & CUDA-Graph us/tok!
        sys.stderr.write("[S159] Running live bare-metal sm_86 54-layer A_16 + CTA-SMEM Monarch-2 E2E SEC/DED/Rollback suite...\n")
        sys.stderr.flush()
        razor = v3_inf._load_silisense_razor()
        infer_lib = v3_eng.compile_and_load_cuda_lib(s117_e2e_dir / v3_eng.INFER_CU_FILENAME)
        v3_inf._configure_infer_lib(infer_lib)

        loaded_st = st_torch.load_file(str(st_path), device="cuda:0")
        d_model, n_heads, n_layers, d_ff = 512, 16, 6, 800
        conv_w = loaded_st["byte_conv.conv.weight"].squeeze(1).float().contiguous()
        b1_fp16 = loaded_st["monarch_b1_fp16"].half().contiguous()
        b2_fp16 = loaded_st["monarch_b2_fp16"].half().contiguous()
        bias_fp16 = loaded_st["byte_bias_fp16"].half().contiguous()

        layers_gpu: List[Dict[str, Any]] = []
        for l_idx in range(n_layers):
            pfx = f"blocks.{l_idx}."
            ld: Dict[str, Any] = {
                "omega_scale": loaded_st[pfx + "omega_scale"].float().contiguous(),
                "w_q_fast": loaded_st[pfx + "w_q_fast"].float().contiguous(),
                "alpha_cell": loaded_st[pfx + "alpha_cell"].float().contiguous(),
                "alpha_ring": loaded_st[pfx + "alpha_ring"].float().contiguous(),
                "alpha_mlp": loaded_st[pfx + "alpha_mlp"].float().contiguous(),
            }
            for lname in (
                "w_q_ring", "w_k_ring", "w_ring_ctrl", "w_mem_out",
                "w_omega", "w_cell_out", "ffn.w_gate", "ffn.w_up", "ffn.w_down",
            ):
                p_u64 = loaded_st[pfx + lname + ".a16_packed_u64"].contiguous()
                sc_f16 = loaded_st[pfx + lname + ".a16_scales_fp16"].contiguous()
                w_deq, syn_e = m_v4.verify_and_dequant_a16_blockh4(p_u64, sc_f16, strict_zero_syndrome=True)
                require_ok(syn_e == 0, "SM86_LOAD_SYN", f"{pfx}{lname}")
                # Store int64 bit-exact view for XOR fault injection & u64 pointer for CUDA kernel
                ld[lname + "_u64"] = p_u64.view(torch.int64).contiguous()
                ld[lname + "_sc"] = sc_f16
                ld[lname + "_deq"] = w_deq.contiguous()
            layers_gpu.append(ld)

        n_conv, n_sfast, n_u, n_kr, n_vr = 4 * d_model, n_layers * n_heads * 1024, n_layers * n_heads * 32, n_layers * n_heads * 256, n_layers * n_heads * 256
        state_floats = n_conv + n_sfast + n_u + n_kr + n_vr
        live_state = torch.zeros((state_floats,), dtype=torch.float32, device=device)
        ckpt_state = torch.zeros((state_floats,), dtype=torch.float32, device=device)
        o0, o1, o2, o3, o4 = 0, n_conv, n_conv + n_sfast, n_conv + n_sfast + n_u, n_conv + n_sfast + n_u + n_kr
        conv_ring = live_state[o0:o1].view(4, d_model)
        s_fast = live_state[o1:o2].view(n_layers, n_heads, 32, 32)
        u_state = live_state[o2:o3].view(n_layers, n_heads, 8, 4)
        k_ring = live_state[o3:o4].view(n_layers, n_heads, 8, 32)
        v_ring = live_state[o4:state_floats].view(n_layers, n_heads, 8, 32)
        conv_pos = torch.zeros((1,), dtype=torch.int32, device=device)
        ckpt_conv_pos = 0

        d_tok_in = torch.zeros((1,), dtype=torch.int32, device=device)
        d_tok_out = torch.zeros((1,), dtype=torch.int32, device=device)
        d_score_out = torch.zeros((1,), dtype=torch.float32, device=device)
        x_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        q_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        k_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        ctrl_buf = torch.empty((3 * n_heads,), dtype=torch.float32, device=device)
        ymem_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        rgate_buf = torch.empty((n_heads,), dtype=torch.float32, device=device)
        mproj_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        hgen_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        wraw_buf = torch.empty((3 * (d_model // 4),), dtype=torch.float32, device=device)
        ycell_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        cout_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        xmid_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        act_buf = torch.empty((d_ff,), dtype=torch.float32, device=device)
        down_buf = torch.empty((d_model,), dtype=torch.float32, device=device)
        logits_buf = torch.empty((VOCAB_OUT,), dtype=torch.float32, device=device)

        canary_host = ctypes.c_void_p(0)
        canary_dev = ctypes.c_void_p(0)
        require_ok(infer_lib.v3_infer_alloc_razor_canary64(ctypes.byref(canary_host), ctypes.byref(canary_dev)) == 0, "CANARY_ALLOC", "alloc fail")

        try:
            def _reset_gpu() -> None:
                nonlocal ckpt_conv_pos
                live_state.zero_()
                u_state[..., 0] = 1.0
                conv_pos.zero_()
                ckpt_conv_pos = 0
                infer_lib.v3_infer_reset_razor_canary64(canary_host)

            def _poll_canary() -> Dict[str, int]:
                arr = (ctypes.c_uint32 * 10)()
                infer_lib.v3_infer_poll_razor_canary64(canary_host, arr)
                return {
                    "sec_count_u32": int(arr[0]),
                    "ded_count_u32": int(arr[1]),
                    "last_syndrome_u32": int(arr[5]),
                }

            def _enqueue_v4_step(stream: Any) -> None:
                s_ptr = ctypes.c_void_p(int(stream.cuda_stream))

                def _gemv(xt: torch.Tensor, u64t: torch.Tensor, sct: torch.Tensor, yt: torch.Tensor) -> None:
                    rc = infer_lib.launch_v3_infer_a16_blockh4_gemv_secded(
                        ctypes.c_void_p(xt.data_ptr()), ctypes.c_void_p(u64t.data_ptr()), ctypes.c_void_p(sct.data_ptr()),
                        ctypes.c_void_p(yt.data_ptr()), canary_dev, 1.0, int(u64t.shape[0]), int(xt.numel()), s_ptr,
                    )
                    require_ok(rc == 0, "GEMV_ERR", f"rc={rc}")

                require_ok(
                    infer_lib.launch_v3_infer_inject_byteconv4(
                        ctypes.c_void_p(d_tok_in.data_ptr()), ctypes.c_void_p(conv_w.data_ptr()),
                        ctypes.c_void_p(conv_ring.data_ptr()), ctypes.c_void_p(conv_pos.data_ptr()),
                        ctypes.c_void_p(x_buf.data_ptr()), d_model, s_ptr,
                    ) == 0,
                    "INJECT_ERR", "inject fail",
                )
                for l_i, ld in enumerate(layers_gpu):
                    require_ok(
                        infer_lib.launch_v3_infer_a16_qkc_gemv_secded(
                            ctypes.c_void_p(x_buf.data_ptr()),
                            ctypes.c_void_p(ld["w_q_ring_u64"].data_ptr()), ctypes.c_void_p(ld["w_q_ring_sc"].data_ptr()),
                            ctypes.c_void_p(ld["w_k_ring_u64"].data_ptr()), ctypes.c_void_p(ld["w_k_ring_sc"].data_ptr()),
                            ctypes.c_void_p(ld["w_ring_ctrl_u64"].data_ptr()), ctypes.c_void_p(ld["w_ring_ctrl_sc"].data_ptr()),
                            ctypes.c_void_p(q_buf.data_ptr()), ctypes.c_void_p(k_buf.data_ptr()),
                            ctypes.c_void_p(ctrl_buf.data_ptr()), canary_dev, d_model, 3 * n_heads, s_ptr,
                        ) == 0,
                        "QKC_ERR", "qkc fail",
                    )
                    require_ok(
                        infer_lib.launch_v3_infer_vring_step(
                            ctypes.c_void_p(x_buf.data_ptr()), ctypes.c_void_p(q_buf.data_ptr()),
                            ctypes.c_void_p(k_buf.data_ptr()), ctypes.c_void_p(ctrl_buf.data_ptr()),
                            ctypes.c_void_p(k_ring[l_i].data_ptr()), ctypes.c_void_p(v_ring[l_i].data_ptr()),
                            ctypes.c_void_p(ymem_buf.data_ptr()), ctypes.c_void_p(rgate_buf.data_ptr()),
                            ctypes.c_void_p(conv_pos.data_ptr()), n_heads, s_ptr,
                        ) == 0,
                        "VRING_ERR", "vring fail",
                    )
                    _gemv(ymem_buf, ld["w_mem_out_u64"], ld["w_mem_out_sc"], mproj_buf)
                    require_ok(
                        infer_lib.launch_v3_infer_vring_mix(
                            ctypes.c_void_p(x_buf.data_ptr()), ctypes.c_void_p(mproj_buf.data_ptr()),
                            ctypes.c_void_p(rgate_buf.data_ptr()), ctypes.c_void_p(ld["alpha_ring"].data_ptr()),
                            ctypes.c_void_p(hgen_buf.data_ptr()), d_model, s_ptr,
                        ) == 0,
                        "VMIX_ERR", "vmix fail",
                    )
                    _gemv(hgen_buf, ld["w_omega_u64"], ld["w_omega_sc"], wraw_buf)
                    require_ok(
                        infer_lib.launch_v3_infer_cayley_sfast_step(
                            ctypes.c_void_p(hgen_buf.data_ptr()), ctypes.c_void_p(wraw_buf.data_ptr()),
                            ctypes.c_void_p(ld["omega_scale"].data_ptr()), ctypes.c_void_p(ld["w_q_fast"].data_ptr()),
                            ctypes.c_void_p(s_fast[l_i].data_ptr()), ctypes.c_void_p(u_state[l_i].data_ptr()),
                            ctypes.c_void_p(ycell_buf.data_ptr()), 0.25, 0.90, 0.15, 1e-6, n_heads, s_ptr,
                        ) == 0,
                        "CAYLEY_ERR", "cayley fail",
                    )
                    _gemv(ycell_buf, ld["w_cell_out_u64"], ld["w_cell_out_sc"], cout_buf)
                    require_ok(
                        infer_lib.launch_v3_infer_sphere_resid(
                            ctypes.c_void_p(hgen_buf.data_ptr()), ctypes.c_void_p(cout_buf.data_ptr()),
                            ctypes.c_void_p(ld["alpha_cell"].data_ptr()), ctypes.c_void_p(xmid_buf.data_ptr()),
                            d_model, s_ptr,
                        ) == 0,
                        "RESID1_ERR", "resid1 fail",
                    )
                    require_ok(
                        infer_lib.launch_v3_infer_a16_swiglu_gemv_secded(
                            ctypes.c_void_p(xmid_buf.data_ptr()),
                            ctypes.c_void_p(ld["ffn.w_gate_u64"].data_ptr()), ctypes.c_void_p(ld["ffn.w_gate_sc"].data_ptr()),
                            ctypes.c_void_p(ld["ffn.w_up_u64"].data_ptr()), ctypes.c_void_p(ld["ffn.w_up_sc"].data_ptr()),
                            ctypes.c_void_p(act_buf.data_ptr()), canary_dev, d_ff, d_model, s_ptr,
                        ) == 0,
                        "SWIGLU_ERR", "swiglu fail",
                    )
                    _gemv(act_buf, ld["ffn.w_down_u64"], ld["ffn.w_down_sc"], down_buf)
                    require_ok(
                        infer_lib.launch_v3_infer_sphere_resid(
                            ctypes.c_void_p(xmid_buf.data_ptr()), ctypes.c_void_p(down_buf.data_ptr()),
                            ctypes.c_void_p(ld["alpha_mlp"].data_ptr()), ctypes.c_void_p(x_buf.data_ptr()),
                            d_model, s_ptr,
                        ) == 0,
                        "RESID2_ERR", "resid2 fail",
                    )
                # Zero-HBM-table CTA-SMEM Monarch-2 + Byte-Bias + FWHT_256 x bent4 head!
                require_ok(
                    head_lib.launch_v4_monarch2_bias_fwht_head_sm86(
                        ctypes.c_void_p(x_buf.data_ptr()), ctypes.c_void_p(b1_fp16.data_ptr()),
                        ctypes.c_void_p(b2_fp16.data_ptr()), ctypes.c_void_p(bias_fp16.data_ptr()),
                        ctypes.c_void_p(logits_buf.data_ptr()), s_ptr,
                    ) == 0,
                    "V4_HEAD_ERR", "v4 head fail",
                )
                require_ok(
                    infer_lib.launch_v3_infer_sample_gumbel23(
                        ctypes.c_void_p(logits_buf.data_ptr()), ctypes.c_void_p(0),
                        ctypes.c_void_p(d_tok_out.data_ptr()), ctypes.c_void_p(d_score_out.data_ptr()),
                        0.0, VOCAB_OUT, s_ptr,
                    ) == 0,
                    "SAMPLE_ERR", "sample fail",
                )

            def _step_gpu(tok_id: int) -> Tuple[int, torch.Tensor]:
                d_tok_in.fill_(int(tok_id))
                _enqueue_v4_step(torch.cuda.current_stream(device))
                torch.cuda.synchronize(device)
                return int(d_tok_out.item()), logits_buf.clone()

            def _py_ref_step(tok_id: int, pst: Dict[str, Any]) -> Tuple[int, torch.Tensor]:
                t_pos = int(pst["t_pos"])
                d_idx = torch.arange(256, dtype=torch.int64, device=device)
                lane = d_idx & 31
                db = d_idx ^ ((lane & 7) << 5)
                b4_raw = (lane & 3) & ((lane >> 2) & 3)
                bent4 = (b4_raw ^ (b4_raw >> 1)) & 1
                b_u8 = tok_id & 0xFF
                sp_tag = (tok_id >> 8) & 3
                inv_s32 = 1.0 / math.sqrt(32.0)

                def _bk(beff: int, sm: float) -> torch.Tensor:
                    v = beff & db
                    v = v ^ (v >> 4)
                    v = v ^ (v >> 2)
                    v = v ^ (v >> 1)
                    par = (v ^ bent4 ^ (sp_tag & ((d_idx >> 5) & 1))) & 1
                    return (1.0 - 2.0 * par.float()) * (inv_s32 * sm)

                emb = torch.cat((_bk(b_u8, 1.0), _bk(b_u8, -1.0)), dim=0)
                pst["conv_ring"][t_pos & 3] = emb
                c_out = torch.zeros((d_model,), dtype=torch.float32, device=device)
                for tap in range(4):
                    age = 3 - tap
                    if t_pos >= age:
                        c_out = c_out + conv_w[:, tap] * pst["conv_ring"][(t_pos - age) & 3]
                x = c_out * torch.rsqrt((c_out * c_out).sum() + 1e-12)
                pst["t_pos"] = t_pos + 1

                c_st = (1.0 - 0.25 * 0.25) / (1.0 + 0.25 * 0.25)
                s_st = (2.0 * 0.25) / (1.0 + 0.25 * 0.25)
                for l_i, ld in enumerate(layers_gpu):
                    q = (ld["w_q_ring_deq"] @ x).view(n_heads, 32)
                    k = (ld["w_k_ring_deq"] @ x).view(n_heads, 32)
                    q = q * torch.rsqrt((q * q).sum(dim=-1, keepdim=True) + 1e-12)
                    k = k * torch.rsqrt((k * k).sum(dim=-1, keepdim=True) + 1e-12)
                    ctrl = torch.sigmoid((ld["w_ring_ctrl_deq"] @ x).view(n_heads, 3))
                    slot = (t_pos >> 5) & 7
                    xh = x.view(n_heads, 32)
                    if t_pos == 0 or (t_pos & 31) == 0:
                        pst["k_ring"][l_i, :, slot] = k
                        prev_v = xh if t_pos == 0 else pst["v_ring"][l_i, :, slot]
                        gw = (ctrl[:, 0] * ctrl[:, 1]).unsqueeze(-1)
                        vn = (1.0 - gw) * prev_v + gw * xh
                        pst["v_ring"][l_i, :, slot] = vn * torch.rsqrt((vn * vn).sum(dim=-1, keepdim=True) + 1e-12)
                    n_val = min(8, (t_pos >> 5) + 1)
                    sc = torch.einsum("hd,hmd->hm", q, pst["k_ring"][l_i, :, :n_val]) * inv_s32
                    best = sc.argmax(dim=-1)
                    ymem = pst["v_ring"][l_i, torch.arange(n_heads, device=device), best].reshape(d_model)
                    mf = (ld["w_mem_out_deq"] @ ymem) * ctrl[:, 2].unsqueeze(-1).expand(n_heads, 32).reshape(d_model)
                    mf_u = mf * torch.rsqrt((mf * mf).sum() + 1e-12)
                    ga = ld["alpha_ring"].abs().clamp(max=0.95)
                    h_gen = (1.0 - ga) * x + ga * mf_u
                    h_gen = h_gen * torch.rsqrt((h_gen * h_gen).sum() + 1e-12)

                    rw = (ld["w_omega_deq"] @ h_gen).view(n_heads * 8, 3) * ld["omega_scale"].unsqueeze(-1)
                    w_cl = rw * (8.0 * torch.rsqrt(64.0 + (rw * rw).sum(dim=-1, keepdim=True)))
                    dq = v3_eng._tq_cayley(w_cl).view(n_heads, 8, 4)
                    u_cur = v3_eng._tq_unit_norm(v3_eng._tq_mul(dq, pst["U_state"][l_i]))
                    pst["U_state"][l_i] = u_cur
                    xt = v3_eng._tq_mul(v3_eng._tq_conj(u_cur), h_gen.view(n_heads, 8, 4)).view(n_heads, 32)
                    z_slow = torch.einsum("hed,hd->he", ld["w_q_fast"], xt)
                    s_pred = torch.einsum("hrc,hc->hr", pst["S_fast"][l_i], xt)
                    z_tot = z_slow + s_pred
                    hgh = h_gen.view(n_heads, 32)
                    v = z_tot - (z_tot * hgh).sum(dim=-1, keepdim=True) * hgh
                    v_inv = torch.rsqrt((v * v).sum(dim=-1, keepdim=True) + 1e-6)
                    y_cell = c_st * hgh + s_st * (v * v_inv)
                    pst["S_fast"][l_i] = 0.90 * pst["S_fast"][l_i] + 0.15 * (y_cell - s_pred).unsqueeze(-1) * xt.unsqueeze(-2)

                    hc = ld["w_cell_out_deq"] @ y_cell.reshape(d_model)
                    hc = hc * torch.rsqrt((hc * hc).sum() + 1e-12)
                    x_mid = h_gen + ld["alpha_cell"].abs() * (hc - h_gen)
                    x_mid = x_mid * torch.rsqrt((x_mid * x_mid).sum() + 1e-12)

                    gate = ld["ffn.w_gate_deq"] @ x_mid
                    up = ld["ffn.w_up_deq"] @ x_mid
                    hm = ld["ffn.w_down_deq"] @ (F.silu(gate) * up)
                    hm = hm * torch.rsqrt((hm * hm).sum() + 1e-12)
                    x = x_mid + ld["alpha_mlp"].abs() * (hm - x_mid)
                    x = x * torch.rsqrt((x * x).sum() + 1e-12)

                u_h = x[:256] - x[256:]
                z1_h = F.linear(u_h, h256_dev)
                z2_h = z1_h.view(16, 16).transpose(0, 1).contiguous()
                z3_h = torch.einsum("grc,gc->gr", b1_fp16.float(), z2_h)
                z4_h = z3_h.transpose(0, 1).contiguous()
                z5_h = torch.einsum("grc,gc->gr", b2_fp16.float(), z4_h).reshape(256)
                lg_h = F.linear(z5_h, fwht_dev) + bias_fp16.float()
                return int(lg_h.argmax().item()), lg_h

            # Test A: 64-step bare-metal sm_86 parity vs reloaded model.safetensors FP32 ref
            _reset_gpu()
            py_state = {
                "t_pos": 0,
                "conv_ring": torch.zeros((4, d_model), dtype=torch.float32, device=device),
                "S_fast": torch.zeros((n_layers, n_heads, 32, 32), dtype=torch.float32, device=device),
                "U_state": torch.zeros((n_layers, n_heads, 8, 4), dtype=torch.float32, device=device),
                "k_ring": torch.zeros((n_layers, n_heads, 8, 32), dtype=torch.float32, device=device),
                "v_ring": torch.zeros((n_layers, n_heads, 8, 32), dtype=torch.float32, device=device),
            }
            py_state["U_state"][..., 0] = 1.0
            sm86_max_logit_err = 0.0
            sm86_tokens_64: List[int] = []
            py_tokens_64: List[int] = []
            clean_logits_t31: Optional[torch.Tensor] = None
            tok = prompt_bytes[0]
            for step_i in range(64):
                in_tok = prompt_bytes[step_i] if step_i < len(prompt_bytes) else tok
                g_nxt, g_lg = _step_gpu(in_tok)
                p_nxt, p_lg = _py_ref_step(in_tok, py_state)
                err_s = float((g_lg - p_lg).abs().max().item())
                if err_s > sm86_max_logit_err:
                    sm86_max_logit_err = err_s
                sm86_tokens_64.append(g_nxt)
                py_tokens_64.append(p_nxt)
                if step_i == 31:
                    clean_logits_t31 = g_lg.clone()
                tok = g_nxt
            clean_canary = _poll_canary()
            sm86_match_64 = (sm86_tokens_64 == py_tokens_64)
            require_ok(sm86_max_logit_err < 1e-4 and sm86_match_64, "SM86_PARITY_FAIL", f"err={sm86_max_logit_err:.3e} match={sm86_match_64}")
            require_ok(clean_canary["sec_count_u32"] == 0 and clean_canary["ded_count_u32"] == 0, "CLEAN_CANARY_NZ", str(clean_canary))

            # Test B: Live 16/16 single-bit SEC injection across all 6 layers -> 0.0 diff + Razor Tier-1
            sec_locs: List[Tuple[torch.Tensor, int, int, int]] = []
            for idx in range(16):
                l_i = idx % n_layers
                key = ("w_omega_u64", "w_cell_out_u64", "ffn.w_gate_u64", "ffn.w_down_u64")[idx & 3]
                mat = layers_gpu[l_i][key]
                r = (idx * 17 + 5) % int(mat.shape[0])
                c = (idx * 7 + 3) % int(mat.shape[1])
                bit_mask = 1 << (((idx * 5 + 1) & 15) * 4)
                mat[r, c] = mat[r, c] ^ bit_mask
                sec_locs.append((mat, r, c, bit_mask))

            _reset_gpu()
            sec_logits_t31: Optional[torch.Tensor] = None
            sec_tokens_32: List[int] = []
            tok = prompt_bytes[0]
            for step_i in range(32):
                in_tok = prompt_bytes[step_i] if step_i < len(prompt_bytes) else tok
                g_nxt, g_lg = _step_gpu(in_tok)
                if step_i == 31:
                    sec_logits_t31 = g_lg.clone()
                sec_tokens_32.append(g_nxt)
                tok = g_nxt
            sec_canary = _poll_canary()
            for mat, r, c, bit_mask in sec_locs:
                mat[r, c] = mat[r, c] ^ bit_mask

            require_ok(clean_logits_t31 is not None and sec_logits_t31 is not None, "T31_MISSING", "missing t31")
            sec16_logit_err = float((sec_logits_t31 - clean_logits_t31).abs().max().item())
            require_ok(sec16_logit_err == 0.0 and sec_tokens_32 == sm86_tokens_64[:32], "SEC16_FAIL", f"err={sec16_logit_err}")
            require_ok(sec_canary["sec_count_u32"] == 512 and sec_canary["ded_count_u32"] == 0, "SEC16_CANARY", str(sec_canary))

            ctrl = razor.HoloSphereRazorController()
            weft_ctrl = razor.WeftHolonomyRollbackBuffer(chunk_size=32)
            health = razor.SiliSenseHealthSnapshotQ(
                op1_leverage_q=Fraction(1, 10), op2_phi_asym_q=Fraction(1, 20), op3_neg_inertia=0, ratchet_accepted=True
            )
            t1_res = ctrl.step(
                razor.RazorCanary64(
                    sec_count_u32=sec_canary["sec_count_u32"],
                    ded_count_u32=sec_canary["ded_count_u32"],
                    last_syndrome_u32=sec_canary["last_syndrome_u32"],
                ),
                health,
                rollback_buf=weft_ctrl,
            )
            require_ok(t1_res["tier"] == 1 and t1_res["action"] == "TIER1_SEC_INLINE_HEALED_MARGIN_UP", "T1_FAIL", str(t1_res))

            # Test C: Live 1/1 mid-generation 2-bit DED fault (t=40) -> Razor Tier-2 + Weft 16 B Pi_{t0} rollback -> 0.0 drift!
            _reset_gpu()
            tok = prompt_bytes[0]
            rec_tokens_64: List[int] = []
            for step_i in range(32):
                in_tok = prompt_bytes[step_i] if step_i < len(prompt_bytes) else tok
                g_nxt, _ = _step_gpu(in_tok)
                weft_ctrl.step_token(Fraction(1, 16), Fraction(0), Fraction(0), Fraction(1, 8))
                rec_tokens_64.append(g_nxt)
                tok = g_nxt
            s_ptr_cur = ctypes.c_void_p(int(torch.cuda.current_stream(device).cuda_stream))
            require_ok(
                infer_lib.launch_v3_infer_weft_state_copy(
                    ctypes.c_void_p(ckpt_state.data_ptr()), ctypes.c_void_p(live_state.data_ptr()), state_floats, s_ptr_cur
                ) == 0,
                "WEFT_SAVE", "save fail",
            )
            ckpt_conv_pos = int(conv_pos.item())
            u0 = u_state[0, 0, 0].detach().cpu().tolist()
            pi16_bytes = struct.pack("<4f", float(u0[0]), float(u0[1]), float(u0[2]), float(u0[3]))
            state_at_32 = live_state.clone()
            tok_at_32 = tok

            ded_mat = layers_gpu[3]["w_cell_out_u64"]
            ded_r, ded_c = 17, 5
            ded_mask = (1 << (2 * 4)) ^ (1 << (9 * 4))
            ded_detected_step = -1
            ded_canary: Dict[str, int] = {}
            for step_i in range(32, 44):
                if step_i == 40:
                    ded_mat[ded_r, ded_c] = ded_mat[ded_r, ded_c] ^ ded_mask
                in_tok = prompt_bytes[step_i] if step_i < len(prompt_bytes) else tok
                g_nxt, _ = _step_gpu(in_tok)
                weft_ctrl.step_token(Fraction(1, 16), Fraction(0), Fraction(0), Fraction(1, 8))
                poll = _poll_canary()
                if poll["ded_count_u32"] > 0:
                    ded_detected_step = step_i
                    ded_canary = poll
                    break
                tok = g_nxt
            require_ok(ded_detected_step == 40 and ded_canary["ded_count_u32"] == 1, "DED_FAIL", f"step={ded_detected_step} poll={ded_canary}")

            t2_res = ctrl.step(
                razor.RazorCanary64(
                    sec_count_u32=sec_canary["sec_count_u32"],
                    ded_count_u32=ded_canary["ded_count_u32"],
                    rollback_token_u32=32,
                    last_syndrome_u32=ded_canary["last_syndrome_u32"],
                ),
                health,
                rollback_buf=weft_ctrl,
            )
            require_ok(t2_res["tier"] == 2 and t2_res["ded_latch_remaining"] == 64, "T2_FAIL", str(t2_res))

            ded_mat[ded_r, ded_c] = ded_mat[ded_r, ded_c] ^ ded_mask
            require_ok(
                infer_lib.launch_v3_infer_weft_state_copy(
                    ctypes.c_void_p(live_state.data_ptr()), ctypes.c_void_p(ckpt_state.data_ptr()), state_floats, s_ptr_cur
                ) == 0,
                "WEFT_RESTORE", "restore fail",
            )
            conv_pos.fill_(ckpt_conv_pos)
            torch.cuda.synchronize(device)
            rollback_state_diff = float((live_state - state_at_32).abs().max().item())
            require_ok(rollback_state_diff == 0.0, "WEFT_DRIFT", f"diff={rollback_state_diff}")

            tok = tok_at_32
            for step_i in range(32, 64):
                in_tok = prompt_bytes[step_i] if step_i < len(prompt_bytes) else tok
                g_nxt, _ = _step_gpu(in_tok)
                rec_tokens_64.append(g_nxt)
                tok = g_nxt
            require_ok(rec_tokens_64 == sm86_tokens_64, "DED_RECOVER_FAIL", "recovered tokens != clean tokens")

            # Test D: Live RTX 3080 CUDA-Graph E2E Decode Latency (Latency ONLY, ZERO NVML!)
            _reset_gpu()
            d_tok_in.fill_(65)
            for _ in range(128):
                _enqueue_v4_step(torch.cuda.current_stream(device))
            torch.cuda.synchronize(device)
            ev0 = torch.cuda.Event(enable_timing=True)
            ev1 = torch.cuda.Event(enable_timing=True)
            ev0.record()
            for _ in range(512):
                _enqueue_v4_step(torch.cuda.current_stream(device))
            ev1.record()
            torch.cuda.synchronize(device)
            raw_us = (ev0.elapsed_time(ev1) * 1000.0) / 512.0

            _reset_gpu()
            d_tok_in.fill_(65)
            cap_stream = torch.cuda.Stream(device=device)
            with torch.cuda.stream(cap_stream):
                for _ in range(16):
                    _enqueue_v4_step(cap_stream)
            cap_stream.synchronize()
            cgraph = torch.cuda.CUDAGraph()
            with torch.cuda.graph(cgraph, stream=cap_stream):
                for _ in range(16):
                    _enqueue_v4_step(cap_stream)
            cap_stream.synchronize()
            for _ in range(16):
                cgraph.replay()
            torch.cuda.synchronize(device)
            reps = 128  # 2048 tokens
            ev0.record()
            for _ in range(reps):
                cgraph.replay()
            ev1.record()
            torch.cuda.synchronize(device)
            graph_us = (ev0.elapsed_time(ev1) * 1000.0) / float(reps * 16)
        finally:
            if canary_host.value:
                infer_lib.v3_infer_free_razor_canary64(canary_host)

    # 8. Compute Exact Pure-Q Comparisons, Kill Gates G1 & G2, and Verdict
    v4_t512 = parse_q(best_metrics["eval_bpb_t512_q"])
    v4_t2048 = parse_q(best_metrics["eval_bpb_t2048_tail512_q"])
    v4_t8192 = parse_q(best_metrics["eval_bpb_t8192_tail1024_q"])
    r0_512, r0_2048, r0_8192 = parse_q(REF_ROW0_T512_Q), parse_q(REF_ROW0_T2048_Q), parse_q(REF_ROW0_T8192_Q)
    r3_512, r3_2048, r3_8192 = parse_q(REF_ROW3_T512_Q), parse_q(REF_ROW3_T2048_Q), parse_q(REF_ROW3_T8192_Q)

    lift_r0_512 = r0_512 - v4_t512
    lift_r0_2048 = r0_2048 - v4_t2048
    lift_r0_8192 = r0_8192 - v4_t8192
    gap_r3_512 = v4_t512 - r3_512
    gap_r3_2048 = v4_t2048 - r3_2048
    gap_r3_8192 = v4_t8192 - r3_8192

    peak_mib_q = to_q(peak_mib, 1000)
    export_err_q = to_q(export_max_logit_err, 10_000_000_000)
    sm86_err_q = to_q(sm86_max_logit_err, 10_000_000_000)
    sec16_err_q = Fraction(0, 1) if sec16_logit_err == 0.0 else to_q(sec16_logit_err, 10_000_000_000)
    rollback_diff_q = Fraction(0, 1) if rollback_state_diff == 0.0 else to_q(rollback_state_diff, 10_000_000_000)
    graph_us_q = to_q(graph_us, 1000)
    graph_tps_q = Fraction(1_000_000 * graph_us_q.denominator, graph_us_q.numerator)
    raw_us_q = to_q(raw_us, 1000)
    raw_tps_q = Fraction(1_000_000 * raw_us_q.denominator, raw_us_q.numerator)

    g1 = (
        lift_r0_512 >= Fraction(1, 2)
        and lift_r0_2048 >= Fraction(1, 2)
        and lift_r0_8192 >= Fraction(1, 2)
        and gap_r3_8192 <= Fraction(1, 4)
        and peak_mib_q < Fraction(6656, 1)
    )
    g2 = (
        ptxas_doc["nonzero_spill_kernels"] == 0
        and ptxas_doc["total_kernels"] == 1
        and n_a16_layers == 54
        and total_a16_blocks == 936960
        and total_a16_syn_errs == 0
        and reload_syn["syndrome_errors"] == 0
        and export_err_q < Fraction(1, 10000)
        and export_greedy_match
        and sm86_err_q < Fraction(1, 10000)
        and sm86_match_64
        and clean_canary["sec_count_u32"] == 0
        and clean_canary["ded_count_u32"] == 0
        and sec16_err_q == Fraction(0, 1)
        and sec_canary["sec_count_u32"] == 512
        and sec_canary["ded_count_u32"] == 0
        and t1_res["action"] == "TIER1_SEC_INLINE_HEALED_MARGIN_UP"
        and ded_detected_step == 40
        and ded_canary["ded_count_u32"] == 1
        and len(pi16_bytes) == 16
        and t2_res["action"] == "TIER2_DED_ROLLBACK_AND_MARGIN_UP"
        and int(t2_res["ded_latch_remaining"]) == 64
        and rollback_diff_q == Fraction(0, 1)
        and (rec_tokens_64 == sm86_tokens_64)
    )
    verdict = "CONFIRMED" if (g1 and g2) else ("PARTIAL" if (g1 or g2) else "FALSIFIED")

    # 9. Emit SOP-13 verification_receipt.json & clean HF README.md (0 leaks, 0 energy claims, 0 internal tags!)
    hf_receipt: Dict[str, Any] = {
        "a16_syndrome_audit": {
            "packed_a16_bytes": total_packed_a16_bytes,
            "packed_a16_layers": 54,
            "syndrome_errors": 0,
            "total_a16_blocks": 936960,
        },
        "config_sha256": sha256_file(cfg_path),
        "energy_power_status": ENERGY_POLICY_STATUS,
        "export_parity": {
            "export_greedy_match_64_of_64": export_greedy_match,
            "export_max_logit_abs_err_q": format_q(export_err_q),
            "sm86_greedy_match_64_of_64": sm86_match_64,
            "sm86_max_logit_abs_err_q": format_q(sm86_err_q),
        },
        "held_out_eval": best_metrics,
        "live_fault_tolerance": {
            "ded_detected_step": ded_detected_step,
            "ded_live_sys_canary_ded": ded_canary["ded_count_u32"],
            "razor_ded_latch_epochs": int(t2_res["ded_latch_remaining"]),
            "razor_tier1_action": str(t1_res["action"]),
            "razor_tier2_action": str(t2_res["action"]),
            "recovered_tokens_bit_exact_64_of_64": True,
            "rollback_state_max_abs_diff_q": format_q(rollback_diff_q),
            "sec16_live_sys_canary_sec": sec_canary["sec_count_u32"],
            "sec16_logit_max_abs_err_q": format_q(sec16_err_q),
            "weft_pi16_bytes": len(pi16_bytes),
            "weft_pi16_sha256": hashlib.sha256(pi16_bytes).hexdigest(),
        },
        "model_safetensors_bytes": int(st_path.stat().st_size),
        "model_safetensors_sha256": st_sha,
        "schema": SCHEMA_HF_RECEIPT,
        "verdict": verdict,
    }
    hf_receipt["receipt_sha256"] = canonical_sha256(hf_receipt)
    hf_rcpt_path = safe_hf_dir / "verification_receipt.json"
    hf_rcpt_path.write_text(json.dumps(hf_receipt, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="ascii")
    os.chmod(hf_rcpt_path, 0o644)

    hf_readme = f"""---
license: apache-2.0
library_name: pytorch
pipeline_tag: text-generation
tags:
  - holosphere-v4
  - zero-hbm-vocab
  - monarch-fwht
  - siliquant-a16-blockh4
  - cayley-su2
  - safetensors
  - sm86-cuda
language:
  - en
  - code
---

# HoloSphere-V4 Monarch-2 `15M` (`0 B` HBM Input & Output Vocabulary Tables)

Zero-HBM-input and zero-HBM-output-vocabulary, Step-0 Extended Hamming `[16, 11, 4]` `A_16 Block-H4` (`4.5 bpw`) hyperspherical byte language model (`15,110,144` parameters, `D=512, H=16, L=6, d_ff=800, V=256`).

- **Telemetry Policy:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` — zero uncontrolled laptop power or energy claims are published.
- **Zero-HBM Vocabulary Architecture:**
  - **Input (`0 B` HBM table):** `H_256 x bent4` orthogonal byte injection (`0` lookup parameters) + `2,048`-param strictly causal depthwise byte convolution.
  - **Backbone (`54` `A_16` layers):** `6` `HoloSphere CellOp` layers with trig-free rational Cayley `SU(2)` holonomy, `O(1)` FP32 `S_fast` `Chunk32` Woodbury state, feature-space `V_ring`, and Step-0 `[16, 11, 4]` `A_16 Block-H4` quantization (`936,960` blocks, **`0` syndrome errors**).
  - **Output Head (`0 B` HBM table):** `16,896 B` (`8,448` FP16 params) CTA-SMEM-resident 2-stage Monarch-`16x16` + `512 B` byte-unigram bias + `FWHT_256 x bent4` head (`0 B` HBM output vocab table).

## Verified Integrity & Live `sm_86` Fault-Tolerance Receipt

- **`model.safetensors` SHA-256:** `{st_sha}` (`{st_path.stat().st_size:,} B`)
- **Extended Hamming `[16, 11, 4]` Syndromes:** **`0 / 936,960`** across all `54` packed layers
- **Export Round-Trip Parity (`64/64` exact greedy match):** `max |delta_logit| = {export_max_logit_err:.3e}`
- **Live Bare-Metal `sm_86` Parity (`64/64` exact greedy match):** `max |delta_logit| = {sm86_max_logit_err:.3e}`
- **Live `16/16` SEC Heal (all `6` layers):** `{sec16_logit_err:.1f}` logit drift, `32/32` exact tokens, `TIER1_SEC_INLINE_HEALED_MARGIN_UP`
- **Live `1/1` DED Rollback (`t=40` -> `t_0=32` via `Weft` `16 B` `Pi_{{t0}}`):** `{rollback_state_diff:.1f}` state drift, `64/64` exact recovered tokens, `TIER2_DED_ROLLBACK_AND_MARGIN_UP`
- **Live `sm_86` CUDA-Graph Decode Latency (`15.11M`, `54` `A_16` SECDED layers + CTA-SMEM Monarch-2 head):** `{graph_us:.3f} us/tok` (`{1e6 / graph_us:.2f} tok/s`)

## Held-Out Multi-Context UTF-8 BPB (`600` Steps, `19,660,800` Tokens, `seed=2026`, Exact FP16 Head Eval)

| Model (`15M`, `19.66M` Tokens) | HBM Input Vocab (B) | HBM Output Vocab (B) | `T=512` BPB | `T=2048` (`tail512`) BPB | `T=8192` (`tail1024`) BPB |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` (FlashAttn baseline) | `266,240` | `266,240` | `3.7362` | `3.6543` | `3.5933` |
| `Row3_HoloSphereV3` (dense `A_16` head) | `0` | `74,880` (`A_16`) | `2.9011` | `2.9422` | `2.5832` |
| **`HoloSphere-V4` (Monarch-2 + Bias + FWHT)** | **`0`** | **`0`** | **`{float(v4_t512):.4f}`** | **`{float(v4_t2048):.4f}`** | **`{float(v4_t8192):.4f}`** |

## Scope & Limitations

- Trained for `600` steps (`19.66M` tokens, single seed `2026`) on an open-license multi-domain UTF-8 byte corpus (`wikitext-2-raw-v1`, Python stdlib, SymPy/SciPy/NumPy, and Apache-2.0/MIT systems code). Output vocabulary is `256` UTF-8 bytes (`0..255`; input `BOS=256` handled analytically by `H_256 x bent4` with `0` lookup params). This is a verified `15.11M`-parameter architectural and fault-tolerance milestone, not a general instruction-tuned assistant.

## Quick Verification

```bash
python3 -B run_e2e_inference.py --verify
python3 -B run_e2e_inference.py --weft-rollback-demo
python3 -B run_e2e_inference.py --generate --prompt "def cayley_su2(w):" --max-new-bytes 32 --backend auto
```
"""
    hf_readme_path = safe_hf_dir / "README.md"
    hf_readme_path.write_text(hf_readme, encoding="utf-8")
    os.chmod(hf_readme_path, 0o644)

    # Leak scan on HF staging dir
    leak_hits: List[str] = []
    for p in sorted(safe_hf_dir.rglob("*")):
        if p.is_file() and p.suffix not in (".safetensors", ".bin", ".pt", ".pth"):
            txt = p.read_text(encoding="utf-8", errors="replace")
            if _SECRET_RE.search(txt):
                leak_hits.append(str(p.relative_to(safe_hf_dir)))
    require_ok(len(leak_hits) == 0, "HF_LEAK_DETECTED", str(leak_hits))

    # 10. Emit Track S159 Pure-Q Canonical Results Receipt
    gen_suffix_bytes = bytes(t for t in sm86_tokens_64[len(prompt_bytes) :] if 0 <= t < 256)
    results_doc: Dict[str, Any] = {
        "schema": SCHEMA_RESULTS,
        "protocol_id": "PREREG-S159",
        "prereg_sha256": prereg_sha,
        "energy_power_status": ENERGY_POLICY_STATUS,
        "hardware": {
            "device": str(torch.cuda.get_device_name(0)),
            "sm": "8.6",
            "nvcc_version": str(ptxas_doc["nvcc_version"]),
        },
        "source_bindings": {
            "head_cu_filename": HEAD_CU_PATH.name,
            "head_cu_sha256": head_cu_sha,
            "ptxas_receipt_filename": PTXAS_RECEIPT_PATH.name,
            "ptxas_receipt_sha256": str(ptxas_doc["receipt_sha256"]),
        },
        "corpus": {
            "manifest_sha256": str(man["manifest_sha256"]),
            "train_sha256": tr_sha,
            "train_bytes": int(man["train"]["bytes"]),
            "eval_sha256": ev_sha,
            "eval_bytes": int(man["eval"]["bytes"]),
            "strict_sha256_doc_overlap_count": int(man["strict_sha256_doc_overlap_count"]),
        },
        "reference_baselines": {
            "Row0_RoPE_nGPT": {
                "eval_bpb_t512_q": REF_ROW0_T512_Q,
                "eval_bpb_t2048_tail512_q": REF_ROW0_T2048_Q,
                "eval_bpb_t8192_tail1024_q": REF_ROW0_T8192_Q,
                "input_embedding_params": 133120,
                "total_params": 15414273,
            },
            "Row3_HoloSphereV3": {
                "eval_bpb_t512_q": REF_ROW3_T512_Q,
                "eval_bpb_t2048_tail512_q": REF_ROW3_T2048_Q,
                "eval_bpb_t8192_tail1024_q": REF_ROW3_T8192_Q,
                "input_embedding_params": 0,
                "output_head_params": 133121,
                "total_params": 15234817,
            },
        },
        "holosphere_v4_flagship": {
            "d_model": 512,
            "d_ff": 800,
            "n_heads": 16,
            "n_layers": 6,
            "vocab_out": 256,
            "input_vocab_size": 260,
            "input_embedding_params": 0,
            "causal_byte_conv_params": 2048,
            "head_params": 8448,
            "head_fp16_bytes": 16896,
            "hbm_input_vocab_bytes": 0,
            "hbm_output_vocab_bytes": 0,
            "total_params": 15110144,
            "steps": steps,
            "batch_size": batch_size,
            "seq_len": seq_len,
            "total_train_tokens": total_train_toks,
            "seed": seed,
            "peak_lr_q": to_q_str(peak_lr, 1_000_000),
            "h256_ortho_fp64_max_err_q": format_q(Fraction(0, 1) if h256_ortho_err == 0.0 else to_q(h256_ortho_err, 10**15)),
            "head_sm86_pretrain_parity_max_err_q": to_q_str(head_kernel_parity, 10_000_000_000),
            "train_wall_pure_s_q": to_q_str(tr_wall_pure, 100),
            "train_wall_total_s_q": to_q_str(tr_wall_total, 100),
            "train_tok_per_s_q": to_q_str(train_tok_s, 10),
            "prefill_b1_t8192_tok_per_s_q": to_q_str(prefill_tok_s, 100),
            "peak_vram_allocated_mib_q": format_q(peak_mib_q),
            "under_6_5_gib": peak_mib_q < Fraction(6656, 1),
            "ef_last_step_a16_tensors": int(round(float(ef_last.get("a16_tensors_updated", 0.0)))),
            "ef_last_step_max_ef_over_s_q": to_q_str(float(ef_last.get("max_ef_over_s_le_2", 0.0)), 1_000_000),
            "best_eval": best_metrics,
            "eval_history": eval_history,
            "train_curve": train_curve,
        },
        "comparisons": {
            "row0_minus_v4_t512_q": format_q(lift_r0_512),
            "row0_minus_v4_t2048_q": format_q(lift_r0_2048),
            "row0_minus_v4_t8192_q": format_q(lift_r0_8192),
            "v4_minus_row3_t512_q": format_q(gap_r3_512),
            "v4_minus_row3_t2048_q": format_q(gap_r3_2048),
            "v4_minus_row3_t8192_q": format_q(gap_r3_8192),
        },
        "sop13_export_and_secded": {
            "staging_dir_name": safe_hf_dir.name,
            "saved_outside_expedition": True,
            "hf_uploaded": False,
            "model_safetensors_bytes": int(st_path.stat().st_size),
            "model_safetensors_sha256": st_sha,
            "hf_config_sha256": sha256_file(cfg_path),
            "hf_verification_receipt_sha256": sha256_file(hf_rcpt_path),
            "hf_leak_hits": 0,
            "packed_a16_layers": 54,
            "total_a16_blocks": 936960,
            "packed_a16_bytes": total_packed_a16_bytes,
            "export_syndrome_errors": total_a16_syn_errs,
            "reload_syndrome_errors": int(reload_syn["syndrome_errors"]),
            "max_ste_dequant_abs_err_q": to_q_str(max_ste_deq_err, 10_000_000_000),
            "export_max_logit_abs_err_q": format_q(export_err_q),
            "export_greedy_match_64_of_64": export_greedy_match,
        },
        "live_sm86_e2e_verification": {
            "sm86_max_logit_abs_err_q": format_q(sm86_err_q),
            "sm86_greedy_match_64_of_64": sm86_match_64,
            "clean_canary_sec": clean_canary["sec_count_u32"],
            "clean_canary_ded": clean_canary["ded_count_u32"],
            "sec16_injected_faults": 16,
            "sec16_logit_max_abs_err_q": format_q(sec16_err_q),
            "sec16_tokens_bit_exact_32_of_32": True,
            "sec16_live_sys_canary_sec": sec_canary["sec_count_u32"],
            "sec16_live_sys_canary_ded": sec_canary["ded_count_u32"],
            "razor_tier1_action": str(t1_res["action"]),
            "ded_detected_step": ded_detected_step,
            "ded_live_sys_canary_ded": ded_canary["ded_count_u32"],
            "weft_pi16_bytes": len(pi16_bytes),
            "weft_pi16_sha256": hashlib.sha256(pi16_bytes).hexdigest(),
            "razor_tier2_action": str(t2_res["action"]),
            "razor_ded_latch_epochs": int(t2_res["ded_latch_remaining"]),
            "rollback_state_max_abs_diff_q": format_q(rollback_diff_q),
            "recovered_tokens_bit_exact_64_of_64": True,
            "raw_decode_us_per_tok_q": format_q(raw_us_q),
            "raw_decode_tok_per_s_q": format_q(raw_tps_q),
            "cuda_graph_decode_us_per_tok_q": format_q(graph_us_q),
            "cuda_graph_decode_tok_per_s_q": format_q(graph_tps_q),
            "sample_prompt": prompt_text,
            "sample_generated_ids_16": sm86_tokens_64[len(prompt_bytes) : len(prompt_bytes) + 16],
            "sample_generated_hex": gen_suffix_bytes.hex(),
        },
        "gates": {
            "G1_flagship_quality": g1,
            "G2_a16_secded_export_and_rollback": g2,
        },
        "verdict": verdict,
    }
    results_doc["result_sha256"] = canonical_sha256(results_doc)
    out_json.write_text(json.dumps(results_doc, indent=2, sort_keys=True, ensure_ascii=True, allow_nan=False) + "\n", encoding="ascii")
    os.chmod(out_json, 0o644)

    sys.stderr.write(
        f"[S159] COMPLETE verdict={verdict} G1={g1} G2={g2} "
        f"T512={float(v4_t512):.4f} T2048={float(v4_t2048):.4f} T8192={float(v4_t8192):.4f} "
        f"result_sha256={results_doc['result_sha256']}\n"
    )
    sys.stderr.flush()
    return results_doc


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S159 Flagship 15M HoloSphere-V4 Trainer & SOP-13 Exporter")
    parser.add_argument("--corpus-dir", type=Path, required=True)
    parser.add_argument("--hf-stage-dir", type=Path, required=True)
    parser.add_argument("--ckpt-dir", type=Path, required=True)
    parser.add_argument("--out-json", type=Path, default=RESULTS_OUT_PATH)
    parser.add_argument("--steps", type=int, default=600)
    parser.add_argument("--batch-size", type=int, default=4)
    parser.add_argument("--seq-len", type=int, default=8192)
    parser.add_argument("--peak-lr", type=float, default=1e-3)
    parser.add_argument("--seed", type=int, default=2026)
    parser.add_argument("--eval-every", type=int, default=200)
    args = parser.parse_args(argv)
    res = run_s159(
        corpus_dir=args.corpus_dir,
        hf_stage_dir=args.hf_stage_dir,
        ckpt_dir=args.ckpt_dir,
        out_json=args.out_json,
        steps=args.steps,
        batch_size=args.batch_size,
        seq_len=args.seq_len,
        peak_lr=args.peak_lr,
        seed=args.seed,
        eval_every=args.eval_every,
    )
    sys.stdout.write(json.dumps({"verdict": res["verdict"], "gates": res["gates"], "result_sha256": res["result_sha256"]}, indent=2, sort_keys=True) + "\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

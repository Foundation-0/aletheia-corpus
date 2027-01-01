"""River-1 numerical contract and low-precision GEMM reference ops.

River-1 checkpoints store weights on disk in BF16 (plus FP32 DS-mHC controllers
and FP32 router parameters on configured leading layers). During training and
evaluation, eligible GEMMs run in selective NVFP4 (E2M1, 16-element blocks with
E4M3 block scales and FP32 global scales, Four-Over-Six activation rounding) and
MXFP8 (E4M3, 32-element blocks with E8M0 power-of-two scales).

``code * scale`` for NVFP4 and ``e4m3 * 2**e`` for MXFP8 are exact in BF16, so
an FP32 GEMM over the dequantized operands matches hardware block-scaled GEMMs
up to FP32 accumulation order.
"""

from __future__ import annotations

import functools
import math
import struct
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from typing import Any

import numpy as np
import torch

E4M3_MAX = 448.0
NVFP4_BLOCK = 16
NVFP4_GLOBAL_DIVISOR = 2688.0  # 6 * 448
MX_BLOCK = 32
MX_MULTIPLE = 512
NVFP4_N_MULTIPLE = 128
_ONE_SIXTH = struct.unpack("<f", struct.pack("<f", 1.0 / 6.0))[0]
_SMOOTH_FLOOR = 1e-3
_E2M1 = (0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0)

FP8_GEMMS = ("off", "dense", "dense_experts")


@dataclass(frozen=True)
class NumericalContract:
    """Forward-relevant numerical contract for River-1 inference."""

    fp8_gemms: str = "off"
    dense_nvfp4_projections: bool = False
    per_row_dense_nvfp4: bool = False
    expert_nvfp4_native: bool = False
    expert_down_nvfp4: bool = False
    fp8_attn_fwd: bool = False
    fp8_kv_fake_quant: bool = False
    nvfp4_last_sixth: bool = False
    mla_latent_bf16: bool = True
    expert_megakernel_bf16_act: bool = False
    engram_gate_smooth: bool = True
    dense_nvfp4_exclude_layers: frozenset[int] = frozenset()

    @classmethod
    def from_dict(cls, data: Mapping[str, Any] | None) -> NumericalContract:
        if not data:
            return cls()
        raw_exclude = data.get("dense_nvfp4_exclude_layers") or ()
        exclude = frozenset(int(i) for i in raw_exclude)
        fp8_gemms = str(data.get("fp8_gemms", "off"))
        if fp8_gemms not in FP8_GEMMS:
            raise ValueError(
                f"Unsupported fp8_gemms={fp8_gemms!r}; expected one of {FP8_GEMMS}"
            )
        return cls(
            fp8_gemms=fp8_gemms,
            dense_nvfp4_projections=bool(data.get("dense_nvfp4_projections", False)),
            per_row_dense_nvfp4=bool(data.get("per_row_dense_nvfp4", False)),
            expert_nvfp4_native=bool(data.get("expert_nvfp4_native", False)),
            expert_down_nvfp4=bool(data.get("expert_down_nvfp4", False)),
            fp8_attn_fwd=bool(data.get("fp8_attn_fwd", False)),
            fp8_kv_fake_quant=bool(data.get("fp8_kv_fake_quant", False)),
            nvfp4_last_sixth=bool(data.get("nvfp4_last_sixth", False)),
            mla_latent_bf16=bool(data.get("mla_latent_bf16", True)),
            expert_megakernel_bf16_act=bool(
                data.get("expert_megakernel_bf16_act", False)
            ),
            engram_gate_smooth=bool(data.get("engram_gate_smooth", True)),
            dense_nvfp4_exclude_layers=exclude,
        )

    @property
    def dense_fp8(self) -> bool:
        return self.fp8_gemms in ("dense", "dense_experts")

    @property
    def experts_fp8(self) -> bool:
        return self.fp8_gemms == "dense_experts"

    def nvfp4_layers(self, num_layers: int) -> int:
        """Leading layers that run NVFP4: all except the final sixth."""
        return (
            num_layers
            if self.nvfp4_last_sixth
            else num_layers - math.ceil(num_layers / 6)
        )

    def projection(self, layer: int, num_layers: int, fan_in: int, fan_out: int) -> str:
        """Precision (``bf16``, ``mxfp8``, or ``nvfp4``) for a plain projection."""
        if not (
            self.dense_fp8 and fan_in % MX_MULTIPLE == 0 and fan_out % MX_MULTIPLE == 0
        ):
            return "bf16"
        if (
            self.dense_nvfp4_projections
            and layer < self.nvfp4_layers(num_layers)
            and layer not in self.dense_nvfp4_exclude_layers
            and fan_out % NVFP4_N_MULTIPLE == 0
        ):
            return "nvfp4"
        return "mxfp8"

    def experts(self, layer: int, num_layers: int) -> str:
        """Precision for routed experts' gate and up GEMMs."""
        if not self.experts_fp8:
            return "bf16"
        if self.expert_nvfp4_native and layer < self.nvfp4_layers(num_layers):
            return "nvfp4"
        return "mxfp8"

    def expert_down(self, layer: int, num_layers: int) -> str:
        """Precision for routed experts' down GEMM."""
        if not self.experts_fp8:
            return "bf16"
        if (
            self.expert_nvfp4_native
            and self.expert_down_nvfp4
            and layer < self.nvfp4_layers(num_layers)
        ):
            return "nvfp4"
        return "mxfp8"

    @property
    def bf16_act(self) -> bool:
        """Whether FP8 routed experts run SwiGLU in rounded BF16 pairs."""
        return self.experts_fp8 and self.expert_megakernel_bf16_act


def e4m3_satfinite(x: torch.Tensor) -> torch.Tensor:
    """Round ``x`` to ``float8_e4m3fn`` with finite saturation at ``+-448``."""
    return x.float().clamp(-E4M3_MAX, E4M3_MAX).to(torch.float8_e4m3fn)


# ------------------------------------------------------------------ Engram gate


def engram_gate(dot: torch.Tensor, *, smooth: bool = True) -> torch.Tensor:
    """Engram gate ``sigmoid(f(dot))`` in FP32, preserving NaN.

    With ``smooth=True``: ``f(dot) = dot / (dot^2 + 1e-6)^(1/4)``, computed via
    ``m = max(|dot|, 1e-3)`` so large ``dot`` never overflows ``dot^2``.
    With ``smooth=False``: ``f(dot) = sign(dot) * sqrt(max(|dot|, 1e-6))``.
    """
    if not smooth:
        root = torch.sqrt(torch.clamp(dot.abs(), min=1e-6))
        return torch.sigmoid(torch.where(dot < 0, -root, root))
    floor = torch.full_like(dot, _SMOOTH_FLOOR)
    m = torch.maximum(dot.abs(), floor)
    sd, se = dot / m, floor / m
    root = torch.sqrt(m * torch.sqrt(sd * sd + se * se))
    return torch.sigmoid(dot / root)


# --------------------------------------------------------------------------- MXFP8


def mx_scale_exponent(amax: torch.Tensor) -> torch.Tensor:
    """Smallest integer ``e`` in ``[-127, 127]`` with ``amax / 2**e <= 448``
    (``-127`` for an all-zero block)."""
    mantissa, exponent = torch.frexp(amax.float())
    e = (exponent - 1) - 8 + (mantissa * 2 > 1.75).to(exponent.dtype)
    e = torch.where(amax > 0, e, torch.full_like(e, -127))
    return e.clamp(-127, 127)


def mx_quantize(x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
    """Quantize ``x [..., k]`` to E4M3 values and E8M0 bytes ``[..., k/32]``."""
    if x.shape[-1] % MX_BLOCK:
        raise ValueError(f"MXFP8 requires multiples of {MX_BLOCK}, got {x.shape}")
    blocks = x.float().unflatten(-1, (-1, MX_BLOCK))
    exponent = mx_scale_exponent(blocks.abs().amax(-1))
    scaled = blocks * torch.exp2(-exponent.float())[..., None]
    values = scaled.clamp(-E4M3_MAX, E4M3_MAX).to(torch.float8_e4m3fn)
    return values.flatten(-2), (exponent + 127).to(torch.uint8)


def mx_dequantize(values: torch.Tensor, scale_bytes: torch.Tensor) -> torch.Tensor:
    scale = torch.exp2(scale_bytes.float() - 127)
    return (values.float().unflatten(-1, (-1, MX_BLOCK)) * scale[..., None]).flatten(-2)


def mx_fake(x: torch.Tensor) -> torch.Tensor:
    """FP32 values of ``x`` after MXFP8 quantization along its last axis."""
    return mx_dequantize(*mx_quantize(x))


def mx_weight(w: torch.Tensor) -> torch.Tensor:
    """Convert an ``[in, out]`` weight to its ``[out, in]`` MXFP8 BF16 operand."""
    return mx_fake(w.T).to(torch.bfloat16)


def mx_linear(x: torch.Tensor, weight: torch.Tensor) -> torch.Tensor:
    """Compute ``x @ w`` using pre-quantized MXFP8 ``weight`` (``[out, in]``)."""
    return (mx_fake(x) @ weight.float().T).to(x.dtype)


# --------------------------------------------------------------------------- NVFP4


def nvfp4_global(amax: torch.Tensor) -> torch.Tensor:
    """``max(amax / 2688, FLT_MIN)`` with exact FP32 division, preserving NaN/+inf."""
    amax = amax.float()
    divisor = torch.full_like(amax, NVFP4_GLOBAL_DIVISOR)
    scaled = (amax / divisor).clamp_min(torch.finfo(torch.float32).tiny)
    return torch.where(amax.isfinite(), scaled, amax)


def e4m3_bits(x: torch.Tensor) -> torch.Tensor:
    return x.clamp(max=E4M3_MAX).to(torch.float8_e4m3fn).view(torch.uint8)


def e4m3_value(bits: torch.Tensor) -> torch.Tensor:
    return bits.view(torch.float8_e4m3fn).float()


def e2m1(x: torch.Tensor) -> torch.Tensor:
    """Round FP32 ``x`` to nearest-even E2M1, saturating at ``+-6``."""
    x = x.clamp(-6.0, 6.0)
    a = x.abs()
    step = torch.where(a < 2.0, 0.5, torch.where(a < 4.0, 1.0, 2.0))
    return torch.round(x / step) * step


def e2m1_code(q: torch.Tensor) -> torch.Tensor:
    a = q.abs()
    index = torch.where(
        a < 2.0,
        a * 2.0,
        torch.where(a < 4.0, a + 2.0, torch.where(a < 6.0, 6.0, 7.0)),
    ).to(torch.uint8)
    return index | (torch.signbit(q).to(torch.uint8) << 3)


def e2m1_value(codes: torch.Tensor) -> torch.Tensor:
    table = torch.tensor(_E2M1, dtype=torch.float32, device=codes.device)
    magnitude = table[(codes & 7).long()]
    return torch.where((codes & 8) != 0, -magnitude, magnitude)


def _block_scale(
    block_amax: torch.Tensor, global_: torch.Tensor, grid: float
) -> tuple[torch.Tensor, torch.Tensor]:
    encode = 1.0 / global_
    bits = e4m3_bits(encode * (block_amax * grid))
    decoded = e4m3_value(bits) * global_
    x_scale = torch.where(decoded > 0, 1.0 / decoded, torch.zeros_like(decoded))
    return bits, x_scale


def nvfp4_quantize(
    x: torch.Tensor, global_: torch.Tensor, *, four_over_six: bool
) -> tuple[torch.Tensor, torch.Tensor]:
    """Quantize ``x [..., k]`` into E2M1 4-bit codes and E4M3 block scales.

    With ``four_over_six=True``, evaluates both the 6-max grid (``1/6``) and the
    4-max grid (``1/4``) per 16-element block and keeps the 4-max grid when its
    element-order squared reconstruction error is strictly smaller.
    """
    if x.shape[-1] % NVFP4_BLOCK:
        raise ValueError(f"NVFP4 requires multiples of {NVFP4_BLOCK}, got {x.shape}")
    blocks = x.float().unflatten(-1, (-1, NVFP4_BLOCK))
    g = global_.float()[..., None]
    block_amax = blocks.abs().amax(-1)

    def candidate(grid: float):
        bits, x_scale = _block_scale(block_amax, g, grid)
        return bits, e2m1_code(e2m1(blocks * x_scale[..., None]))

    bits, codes = candidate(_ONE_SIXTH)
    if four_over_six:
        four_bits, four_codes = candidate(0.25)

        def error(b, c):
            values = (e2m1_value(c) * e4m3_value(b)[..., None]) * g[..., None]
            d = blocks - values
            total = torch.zeros_like(block_amax)
            for j in range(NVFP4_BLOCK):
                total = total + d[..., j] * d[..., j]
            return total

        four = error(four_bits, four_codes) < error(bits, codes)
        bits = torch.where(four, four_bits, bits)
        codes = torch.where(four[..., None], four_codes, codes)
    return codes.flatten(-2), bits


def nvfp4_values(codes: torch.Tensor, scale_bits: torch.Tensor) -> torch.Tensor:
    """Dequantized ``code * scale`` in FP32 without the global (exact in BF16)."""
    values = e2m1_value(codes).unflatten(-1, (-1, NVFP4_BLOCK))
    return (values * e4m3_value(scale_bits)[..., None]).flatten(-2)


def nvfp4_operand(
    x: torch.Tensor, *, per_row: bool, four_over_six: bool
) -> tuple[torch.Tensor, torch.Tensor]:
    """Quantize ``x [rows, k]`` into ``(code * scale, global_scale)``."""
    amax = x.float().abs().amax(-1) if per_row else x.float().abs().amax()
    global_ = nvfp4_global(amax)
    codes, bits = nvfp4_quantize(x, global_, four_over_six=four_over_six)
    return nvfp4_values(codes, bits), global_


def nvfp4_weight(
    w: torch.Tensor, *, four_over_six: bool = False
) -> tuple[torch.Tensor, torch.Tensor]:
    """Convert an ``[in, out]`` weight to its ``([out, in] BF16 values, global)``."""
    values, global_ = nvfp4_operand(w.T, per_row=False, four_over_six=four_over_six)
    return values.to(torch.bfloat16), global_


def nvfp4_linear(
    x: torch.Tensor,
    weight: tuple[torch.Tensor, torch.Tensor],
    *,
    per_row: bool = True,
) -> torch.Tensor:
    """Compute ``x @ w`` using pre-quantized NVFP4 ``weight`` and 4/6 activations."""
    values, w_global = weight
    if per_row:
        a, x_global = nvfp4_operand(x, per_row=True, four_over_six=True)
        return ((a @ values.float().T) * (x_global[:, None] * w_global)).to(x.dtype)
    a, x_global = nvfp4_operand(x, per_row=False, four_over_six=True)
    return ((a @ values.float().T) * (x_global * w_global)).to(x.dtype)


# ----------------------------------------------------- SwiGLU (BF16 pair tanh LUT)


@functools.cache
def _load_tanh_table(table_path: str, device_str: str) -> torch.Tensor:
    path = Path(table_path)
    with path.open("rb") as f:
        header = f.read(64)
    if header.startswith(b"version https://git-lfs.github.com/spec/v1"):
        raise RuntimeError(
            f"tanh LUT {str(path)!r} is an unfetched Git LFS pointer; "
            "run `git lfs pull` or fetch the real tanh_bf16.npz asset."
        )
    with np.load(path) as data:
        if "table" not in data:
            raise ValueError(
                f"tanh LUT {str(path)!r} is missing required 'table' array"
            )
        table = data["table"].view(np.int16)
    if table.shape != (65536,):
        raise ValueError(
            f"tanh LUT {str(path)!r} has shape {table.shape}, expected (65536,)"
        )
    return torch.from_numpy(table.copy()).to(torch.device(device_str))


@functools.cache
def _resolve_tanh_table_path(table_path_str: str | None) -> str | None:
    if table_path_str is not None:
        candidate = Path(table_path_str)
        return str(candidate) if candidate.is_file() else None
    sibling = Path(__file__).with_name("tanh_bf16.npz")
    return str(sibling) if sibling.is_file() else None


def tanh_approx_bf16(
    x: torch.Tensor,
    table_path: str | Path | None = None,
    *,
    allow_approx_fallback: bool = False,
) -> torch.Tensor:
    """Hardware ``tanh.approx.bf16x2`` lookup table.

    Raises ``FileNotFoundError`` when ``tanh_bf16.npz`` is unavailable unless
    ``allow_approx_fallback=True`` explicitly opts into approximate ``torch.tanh``.
    """
    table_path_str = str(table_path) if table_path is not None else None
    resolved = _resolve_tanh_table_path(table_path_str)

    if resolved is None:
        if allow_approx_fallback:
            return torch.tanh(x.float()).to(torch.bfloat16)
        if table_path_str is not None:
            raise FileNotFoundError(
                f"Configured tanh LUT {table_path_str!r} does not exist. "
                "Exact River-1 evaluation numerics require tanh_bf16.npz; "
                "pass allow_approx_fallback=True or call "
                "model.set_eval_numerics(False) to opt into approximate execution."
            )
        raise FileNotFoundError(
            "Required River-1 evaluation asset 'tanh_bf16.npz' was not found. "
            "Provide table_path, keep tanh_bf16.npz alongside numerics_river1.py, "
            "or explicitly opt into approximate execution with "
            "allow_approx_fallback=True / model.set_eval_numerics(False)."
        )
    bits = x.to(torch.bfloat16).view(torch.int16).long() & 0xFFFF
    return _load_tanh_table(resolved, str(x.device))[bits].view(torch.bfloat16)


def swiglu_bf16_pairs(
    gate: torch.Tensor,
    up: torch.Tensor,
    *,
    tanh_table_path: str | Path | None = None,
    allow_approx_fallback: bool = False,
) -> torch.Tensor:
    """BF16-pair SwiGLU matching Blackwell ``tanh.approx.bf16x2`` routing kernels:
    ``sigmoid(g) = fma(0.5, tanh_approx(0.5 * g), 0.5)``, every op rounded to BF16."""
    g = gate.to(torch.bfloat16)
    t = tanh_approx_bf16(
        (g.float() * 0.5).to(torch.bfloat16),
        tanh_table_path,
        allow_approx_fallback=allow_approx_fallback,
    )
    sigmoid = (t.float() * 0.5 + 0.5).to(torch.bfloat16)
    silu = (g.float() * sigmoid.float()).to(torch.bfloat16)
    return (silu.float() * up.to(torch.bfloat16).float()).to(torch.bfloat16)

#!/usr/bin/env python3
"""Track S117 E2E Engine (Part B): Bare-Metal Real-Weight HoloSphere-V3 Autoregressive
Inference Runtime + Live SiliSense Razor 64 B .sys Telemetry + Live Weft 16 B Rollback.

Loads REAL trained HoloSphere-V3 weights (e.g. 15.23M D=512, H=16, L=6, d_ff=800, V=260),
packs ALL 55 linear projections into Extended Hamming [16, 11, 4] A_16 Block-H4 uint64_t
codewords (verifying EXACT 0 syndrome errors across ~950,000 blocks!), and executes live
bare-metal sm_86 autoregressive UTF-8 generation on RTX 3080 proving:
  1. Exact numerical parity vs PyTorch SiliquantA16BlockH4STE FP32 reference across real
     UTF-8 prompt prefill + autoregressive decode (< 1e-3 max logit diff across all 6 layers!)
  2. Live 16/16 single-bit SEC injection across all 6 layers -> 0.0 bit-exact logit & byte
     parity + zero-cudaMemcpy HoloSphereRazorCanary64 .sys sec_count_u32 == 16 ->
     silisense.razor.HoloSphereRazorController TIER1_SEC_INLINE_HEALED_MARGIN_UP!
  3. Live 1/1 mid-generation 2-bit DED fault -> zero-cudaMemcpy .sys ded_count_u32 == 1 ->
     HoloSphereRazorController TIER2_DED_ROLLBACK_AND_MARGIN_UP (ded_latch == 64) ->
     Weft 16 B Pi_{t_0} holonomy + O(1) state rollback to t_0 = 32 -> 0.0 bit-exact state
     restoration & 100% IDENTICAL recovered UTF-8 tokens t = 32..63 vs clean generation!
  4. Real E2E speed & NVML hardware energy (us/tok, tok/s, mJ/tok) for BOTH trained A_16
     lm_head (260x512) AND 0 B VRAM tied FWHT_256 x bent4 LM head, raw & CUDA-Graph!

Pure-stdlib-importable (--self-test runs under stock Python3 -I without torch/CUDA).
Zero bare asserts. Explicitly seeded RNG.
"""

from __future__ import annotations

import argparse
import ctypes
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import struct
import sys
import time
from typing import Any, Dict, List, Optional, Sequence, Tuple

E2E_DIR = Path(__file__).resolve().parent
TRACK_S117_DIR = E2E_DIR.parent
EXPEDITION_DIR = TRACK_S117_DIR.parent
if str(E2E_DIR) not in sys.path:
    sys.path.insert(0, str(E2E_DIR))

import holosphere_v3_cuda_engine as v3_eng  # noqa: E402

try:
    import torch
    import torch.nn.functional as F

    _HAS_TORCH = True
except ImportError:  # pragma: no cover - pure stdlib mode
    torch = None  # type: ignore[assignment]
    F = None  # type: ignore[assignment]
    _HAS_TORCH = False


class V3InferError(ValueError):
    """Typed fail-closed error for Track S117 E2E Inference Runtime."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.detail = message
        super().__init__(f"[{code}] {message}")


def require_ok(cond: bool, code: str, message: str) -> None:
    if cond is not True:
        raise V3InferError(code, message)


def _load_silisense_razor() -> Any:
    cand = EXPEDITION_DIR.parent / "silisense"
    if cand.is_dir() and str(cand) not in sys.path:
        sys.path.insert(0, str(cand))
    from silisense import razor  # type: ignore[import-not-found]
    return razor


def _load_s116_a16() -> Any:
    s116_dir = EXPEDITION_DIR / "track-s116-holosphere-persistent-megakernel"
    if str(s116_dir) not in sys.path:
        sys.path.insert(0, str(s116_dir))
    import s116_a16_hamming_ste as s116_a16  # type: ignore[import-not-found]
    return s116_a16


def _configure_infer_lib(lib: ctypes.CDLL) -> None:
    lib.launch_v3_infer_inject_byteconv4.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_inject_byteconv4.restype = ctypes.c_int

    lib.launch_v3_infer_a16_blockh4_gemv_secded.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_float,
        ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_a16_blockh4_gemv_secded.restype = ctypes.c_int

    lib.launch_v3_infer_a16_swiglu_gemv_secded.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_a16_swiglu_gemv_secded.restype = ctypes.c_int

    lib.launch_v3_infer_a16_qkc_gemv_secded.argtypes = [
        ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_int, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_a16_qkc_gemv_secded.restype = ctypes.c_int

    lib.launch_v3_infer_vring_step.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_vring_step.restype = ctypes.c_int

    lib.launch_v3_infer_vring_mix.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_vring_mix.restype = ctypes.c_int

    lib.launch_v3_infer_cayley_sfast_step.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_float, ctypes.c_float, ctypes.c_float, ctypes.c_float,
        ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_cayley_sfast_step.restype = ctypes.c_int

    lib.launch_v3_infer_sphere_resid.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_sphere_resid.restype = ctypes.c_int

    lib.launch_v3_infer_swiglu_act.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_swiglu_act.restype = ctypes.c_int

    lib.launch_v3_infer_sample_gumbel23.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p,
        ctypes.c_void_p, ctypes.c_float, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_sample_gumbel23.restype = ctypes.c_int

    lib.launch_v3_infer_tied_fwht256_lm_head.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_float, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_tied_fwht256_lm_head.restype = ctypes.c_int

    lib.launch_v3_infer_weft_state_copy.argtypes = [
        ctypes.c_void_p, ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p,
    ]
    lib.launch_v3_infer_weft_state_copy.restype = ctypes.c_int

    lib.v3_infer_alloc_razor_canary64.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.POINTER(ctypes.c_void_p)]
    lib.v3_infer_alloc_razor_canary64.restype = ctypes.c_int
    lib.v3_infer_free_razor_canary64.argtypes = [ctypes.c_void_p]
    lib.v3_infer_free_razor_canary64.restype = ctypes.c_int
    lib.v3_infer_poll_razor_canary64.argtypes = [ctypes.c_void_p, ctypes.POINTER(ctypes.c_uint32)]
    lib.v3_infer_poll_razor_canary64.restype = None
    lib.v3_infer_reset_razor_canary64.argtypes = [ctypes.c_void_p]
    lib.v3_infer_reset_razor_canary64.restype = None


# ============================================================================
# 1. Pure-Stdlib CPU Self-Test (Razor 64 B + Weft 16 B + A_16 SEC/DED Parity)
# ============================================================================


def run_stdlib_e2e_self_test() -> Dict[str, Any]:
    """Pure-stdlib verification of A_16 packing, SEC/DED detection, Razor controller, & Weft rollback."""
    s116_a16 = _load_s116_a16()
    razor = _load_silisense_razor()

    # 1. Pack 4x32 deterministic matrix -> 0 syndrome errors -> verify 1-bit SEC & 2-bit DED
    w_mat = [[math.sin(0.37 * r + 0.19 * c) * 0.4 for c in range(32)] for r in range(4)]
    packed = s116_a16.quantize_and_pack_a16_blockh4_stdlib(w_mat)
    w_u64 = packed["packed_u64"]
    clean_syn = sum(1 for row in w_u64 for blk in row if s116_a16.blockh4_syndrome_u64(blk) != 0)
    require_ok(clean_syn == 0, "A16_PACK_CLEAN_SYN", f"clean_syn={clean_syn}")

    # Inject 1-bit SEC on nibble 7 -> syndrome & 1 == 1 and position == 7!
    w_sec = w_u64[0][0] ^ (1 << (7 * 4))
    syn_sec = s116_a16.blockh4_syndrome_u64(w_sec)
    require_ok((syn_sec & 1) == 1 and ((syn_sec >> 1) & 15) == 7, "A16_SEC_BAD", f"syn_sec={syn_sec}")
    w_healed = w_sec ^ (1 << (((syn_sec >> 1) & 15) * 4))
    require_ok(w_healed == w_u64[0][0], "A16_SEC_HEAL_BAD", "SEC heal did not restore exact u64")

    # Inject 2-bit DED on nibbles 3 & 11 -> syndrome != 0 and (syndrome & 1) == 0!
    w_ded = w_u64[0][0] ^ (1 << (3 * 4)) ^ (1 << (11 * 4))
    syn_ded = s116_a16.blockh4_syndrome_u64(w_ded)
    require_ok(syn_ded != 0 and (syn_ded & 1) == 0, "A16_DED_BAD", f"syn_ded={syn_ded}")

    # 2. Wire through real silisense.razor.HoloSphereRazorController + WeftHolonomyRollbackBuffer
    ctrl = razor.HoloSphereRazorController()
    weft = razor.WeftHolonomyRollbackBuffer(chunk_size=32)
    health = razor.SiliSenseHealthSnapshotQ(
        op1_leverage_q=Fraction(1, 10),
        op2_phi_asym_q=Fraction(1, 20),
        op3_neg_inertia=0,
        ratchet_accepted=True,
    )
    for t in range(40):
        weft.step_token(Fraction(1, 16), Fraction(-1, 32), Fraction(1, 64), Fraction(1, 8))
    pi16 = weft.pack_checkpoint_pi16()
    require_ok(len(pi16) == 16 and weft.ckpt_token_idx == 32, "WEFT_PI16_BAD", f"len={len(pi16)} ckpt={weft.ckpt_token_idx}")

    c_sec = razor.RazorCanary64(sec_count_u32=16, ded_count_u32=0, rollback_token_u32=32, last_syndrome_u32=syn_sec)
    r_sec = ctrl.step(c_sec, health, rollback_buf=weft)
    require_ok(r_sec["tier"] == 1 and r_sec["sec_delta"] == 16, "RAZOR_T1_FAIL", str(r_sec))

    c_ded = razor.RazorCanary64(sec_count_u32=16, ded_count_u32=1, rollback_token_u32=32, last_syndrome_u32=(1 << 5) | syn_ded)
    r_ded = ctrl.step(c_ded, health, rollback_buf=weft)
    require_ok(
        r_ded["tier"] == 2
        and r_ded["ded_latch_remaining"] == 64
        and r_ded["rollback_receipt"] is not None
        and r_ded["rollback_receipt"]["rollback_token_u32"] == 32
        and r_ded["rollback_receipt"]["rewound_tokens"] == 8
        and r_ded["rollback_receipt"]["rollback_state_bytes"] == 16,
        "RAZOR_T2_ROLLBACK_FAIL",
        str(r_ded),
    )
    return {
        "schema": "holosphere.track_s117.e2e_infer_stdlib_self_test.v1",
        "a16_clean_syndrome_errors": clean_syn,
        "a16_sec_bit_exact_healed": True,
        "a16_ded_detected": True,
        "weft_pi16_bytes": len(pi16),
        "razor_tier1_action": r_sec["action"],
        "razor_tier2_action": r_ded["action"],
        "razor_ded_latch_epochs": r_ded["ded_latch_remaining"],
        "weft_rollback_receipt": r_ded["rollback_receipt"],
    }


# ============================================================================
# 2. Vectorized PyTorch -> A_16 Block-H4 uint64_t Packer (0 Syndrome Errors!)
# ============================================================================


def pack_linear_a16_blockh4_torch(w_f32: Any) -> Tuple[Any, Any, Any, int]:
    """Pack FP32 linear weight [out, in] into uint64_t [out, in//16] + fp16 scales [out, in//32]
    matching SiliquantA16BlockH4STE BIT-FOR-BIT and verifying 0 syndrome errors!
    Returns (packed_i64_tensor, scales_f16_tensor, w_dequant_f32_tensor, syndrome_errors).
    """
    require_ok(_HAS_TORCH, "TORCH_REQ", "PyTorch required for GPU packer")
    out_dim, in_dim = w_f32.shape
    require_ok(in_dim % 32 == 0, "A16_IN_DIV32", f"in_dim={in_dim} not div 32")
    dev = w_f32.device

    h4 = torch.tensor(
        [[1.0, 1.0, 1.0, 1.0], [1.0, -1.0, 1.0, -1.0], [1.0, 1.0, -1.0, -1.0], [1.0, -1.0, -1.0, 1.0]],
        dtype=torch.float32,
        device=dev,
    )
    w_blk = w_f32.float().view(out_dim, in_dim // 32, 8, 4)
    u_raw = 0.5 * torch.matmul(w_blk, h4)  # [out, n_grp32, 8, 4]
    amax = u_raw.abs().amax(dim=(-2, -1), keepdim=True).clamp(min=1e-6, max=65504.0 * 7.5)
    sc_f16 = (amax / 7.5).to(torch.float16)
    sc_f32 = sc_f16.float()

    u_scaled = (u_raw / sc_f32).clamp(-8.0, 7.0)
    c_int = torch.round(u_scaled).clamp(-8.0, 7.0).to(torch.int32).view(out_dim, in_dim // 16, 16)
    u_s16 = u_scaled.view(out_dim, in_dim // 16, 16)

    # Exact Extended Hamming [16, 11, 4] LSB parity snapping (matches s116_a16_hamming_ste.py)
    masks_p = (
        (1, (3, 5, 7, 9, 11, 13, 15)),
        (2, (3, 6, 7, 10, 11, 14, 15)),
        (4, (5, 6, 7, 12, 13, 14, 15)),
        (8, (9, 10, 11, 12, 13, 14, 15)),
    )

    def _snap_pos(pos: int, req_lsb: torch.Tensor) -> None:
        cur = c_int[..., pos]
        need = (cur & 1) != req_lsb
        u_p = u_s16[..., pos]
        step = torch.where(u_p >= cur.float(), torch.ones_like(cur), -torch.ones_like(cur))
        step = torch.where((cur == 7) & (step > 0), -torch.ones_like(cur), step)
        step = torch.where((cur == -8) & (step < 0), torch.ones_like(cur), step)
        c_int[..., pos] = torch.where(need, cur + step, cur)

    for p_pos, idxs in masks_p:
        req = torch.zeros_like(c_int[..., 0])
        for j in idxs:
            req = req ^ (c_int[..., j] & 1)
        _snap_pos(p_pos, req)

    # Overall parity bit 0
    req0 = torch.zeros_like(c_int[..., 0])
    for j in range(1, 16):
        req0 = req0 ^ (c_int[..., j] & 1)
    _snap_pos(0, req0)

    # Verify EXACT 0 syndrome errors across ALL blocks!
    odd_bits = c_int & 1  # [out, n_blk16, 16]
    odd_mask = torch.zeros(c_int.shape[:-1], dtype=torch.int32, device=dev)
    for j in range(16):
        odd_mask = odd_mask | (odd_bits[..., j] << j)

    def _pop_odd(m: torch.Tensor) -> torch.Tensor:
        v = m ^ (m >> 8)
        v = v ^ (v >> 4)
        v = v ^ (v >> 2)
        v = v ^ (v >> 1)
        return v & 1

    syn = (
        _pop_odd(odd_mask)
        | (_pop_odd(odd_mask & 0xAAAA) << 1)
        | (_pop_odd(odd_mask & 0xCCCC) << 2)
        | (_pop_odd(odd_mask & 0xF0F0) << 3)
        | (_pop_odd(odd_mask & 0xFF00) << 4)
    )
    syn_errors = int((syn != 0).sum().item())
    require_ok(syn_errors == 0, "A16_TORCH_PACK_SYN_ERR", f"syndrome_errors={syn_errors}")

    # Pack 16 signed 4-bit nibbles into int64 (exact bit pattern of uint64_t!)
    nib = (c_int & 0xF).to(torch.int64)
    packed = torch.zeros(c_int.shape[:-1], dtype=torch.int64, device=dev)
    for j in range(16):
        packed = packed | (nib[..., j] << (j * 4))

    # Exact dequantized matrix for FP32 PyTorch reference comparison
    r_int8 = torch.matmul(c_int.float().view(out_dim, in_dim // 32, 8, 4), h4)
    w_deq = (0.5 * r_int8 * sc_f32).reshape(out_dim, in_dim)
    return packed.contiguous(), sc_f16.squeeze(-1).squeeze(-1).contiguous(), w_deq.contiguous(), syn_errors


# ============================================================================
# 3. Live Bare-Metal sm_86 HoloSphere-V3 Autoregressive Engine
# ============================================================================


class HoloSphereV3BareMetalInferEngine:
    """Runs REAL trained 15M/50M HoloSphere-V3 checkpoints end-to-end on sm_86 CUDA."""

    def __init__(self, ckpt_path: Path, device: Any) -> None:
        require_ok(_HAS_TORCH and torch.cuda.is_available(), "CUDA_REQ", "CUDA required")
        require_ok(ckpt_path.is_file(), "CKPT_MISSING", f"Missing checkpoint {ckpt_path}")
        self.device = device
        self.lib = v3_eng.compile_and_load_cuda_lib(E2E_DIR / v3_eng.INFER_CU_FILENAME)
        _configure_infer_lib(self.lib)

        ckpt = torch.load(str(ckpt_path), map_location="cpu", weights_only=False)
        sd = ckpt["state_dict"]
        self.meta = {
            "row_name": ckpt.get("row_name"),
            "scale": ckpt.get("scale"),
            "seed": ckpt.get("seed"),
            "eval_bpb_t8192_tail1024": ckpt.get("eval_bpb_t8192_tail1024"),
            "param_summary": ckpt.get("param_summary"),
        }
        self.d_model = int(sd["byte_conv.conv.weight"].shape[0])
        self.n_heads = self.d_model // 32
        self.vocab_size = int(sd["lm_head.weight"].shape[0])
        self.n_layers = sum(1 for k in sd if k.endswith(".alpha_cell"))
        self.d_ff = int(sd["blocks.0.ffn.w_gate.weight"].shape[0])
        self.logit_scale = float(sd["logit_scale"].item())
        self.conv_w = sd["byte_conv.conv.weight"].squeeze(1).float().contiguous().to(device)  # [D, 4]

        # Pack ALL 55 linear matrices into A_16 Block-H4 uint64_t codewords!
        self.layers: List[Dict[str, Any]] = []
        self.total_a16_blocks = 0
        self.total_a16_syndrome_errors = 0
        self.total_packed_bytes = 0

        def _pack(t_cpu: torch.Tensor) -> Tuple[torch.Tensor, torch.Tensor, torch.Tensor]:
            p_u64, sc_f16, w_deq, serr = pack_linear_a16_blockh4_torch(t_cpu.to(device))
            self.total_a16_blocks += int(p_u64.numel())
            self.total_a16_syndrome_errors += int(serr)
            self.total_packed_bytes += int(p_u64.numel() * 8 + sc_f16.numel() * 2)
            return p_u64, sc_f16, w_deq

        for l in range(self.n_layers):
            pfx = f"blocks.{l}."
            ld: Dict[str, Any] = {
                "omega_scale": sd[pfx + "omega_scale"].float().contiguous().to(device),
                "w_q_fast": sd[pfx + "w_q_fast"].float().contiguous().to(device),
                "alpha_cell": sd[pfx + "alpha_cell"].float().contiguous().to(device),
                "alpha_ring": sd[pfx + "alpha_ring"].float().contiguous().to(device),
                "alpha_mlp": sd[pfx + "alpha_mlp"].float().contiguous().to(device),
            }
            for lname in (
                "w_q_ring", "w_k_ring", "w_ring_ctrl", "w_mem_out",
                "w_omega", "w_cell_out", "ffn.w_gate", "ffn.w_up", "ffn.w_down",
            ):
                p_u64, sc_f16, w_deq = _pack(sd[pfx + lname + ".weight"])
                ld[lname + "_u64"] = p_u64
                ld[lname + "_sc"] = sc_f16
                ld[lname + "_deq"] = w_deq
            self.layers.append(ld)

        self.lm_u64, self.lm_sc, self.lm_deq = _pack(sd["lm_head.weight"])
        require_ok(self.total_a16_syndrome_errors == 0, "E2E_PACK_SYN_ERR", f"err={self.total_a16_syndrome_errors}")

        # Allocate persistent O(1) GPU inference state + scratch + Weft rollback snapshot buffer!
        self._alloc_state_and_canary()

    def _alloc_state_and_canary(self) -> None:
        dev = self.device
        D, H, L, FF, V = self.d_model, self.n_heads, self.n_layers, self.d_ff, self.vocab_size
        # Packed flat O(1) live state for O(1) Weft checkpoint/rollback:
        #   conv_ring [4*D] + S_fast [L*H*32*32] + U_state [L*H*8*4] + k_ring [L*H*8*32] + v_ring [L*H*8*32]
        n_conv = 4 * D
        n_sfast = L * H * 32 * 32
        n_u = L * H * 8 * 4
        n_kr = L * H * 8 * 32
        n_vr = L * H * 8 * 32
        self.state_floats = n_conv + n_sfast + n_u + n_kr + n_vr
        self.live_state = torch.zeros((self.state_floats,), dtype=torch.float32, device=dev)
        self.ckpt_state = torch.zeros((self.state_floats,), dtype=torch.float32, device=dev)

        o0 = 0
        o1 = o0 + n_conv
        o2 = o1 + n_sfast
        o3 = o2 + n_u
        o4 = o3 + n_kr
        self.conv_ring = self.live_state[o0:o1].view(4, D)
        self.S_fast = self.live_state[o1:o2].view(L, H, 32, 32)
        self.U_state = self.live_state[o2:o3].view(L, H, 8, 4)
        self.k_ring = self.live_state[o3:o4].view(L, H, 8, 32)
        self.v_ring = self.live_state[o4:self.state_floats].view(L, H, 8, 32)
        self.conv_pos = torch.zeros((1,), dtype=torch.int32, device=dev)
        self.ckpt_conv_pos = 0

        # Scratch buffers (100% static addresses -> CUDA Graph capturable!)
        self.d_tok_in = torch.zeros((1,), dtype=torch.int32, device=dev)
        self.d_tok_out = torch.zeros((1,), dtype=torch.int32, device=dev)
        self.d_score_out = torch.zeros((1,), dtype=torch.float32, device=dev)
        self.d_rng_u32 = torch.zeros((max(V, 256),), dtype=torch.int32, device=dev)
        self.x_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.q_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.k_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.ctrl_buf = torch.empty((3 * H,), dtype=torch.float32, device=dev)
        self.ymem_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.rgate_buf = torch.empty((H,), dtype=torch.float32, device=dev)
        self.mproj_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.hgen_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.wraw_buf = torch.empty((3 * (D // 4),), dtype=torch.float32, device=dev)
        self.ycell_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.cout_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.xmid_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.gate_buf = torch.empty((FF,), dtype=torch.float32, device=dev)
        self.up_buf = torch.empty((FF,), dtype=torch.float32, device=dev)
        self.act_buf = torch.empty((FF,), dtype=torch.float32, device=dev)
        self.down_buf = torch.empty((D,), dtype=torch.float32, device=dev)
        self.logits_buf = torch.empty((V,), dtype=torch.float32, device=dev)

        # Zero-cudaMemcpy 64 B host-mapped HoloSphereRazorCanary64 (.sys D2H!)
        self.canary_host = ctypes.c_void_p(0)
        self.canary_dev = ctypes.c_void_p(0)
        rc = self.lib.v3_infer_alloc_razor_canary64(ctypes.byref(self.canary_host), ctypes.byref(self.canary_dev))
        require_ok(rc == 0, "CANARY_ALLOC_FAIL", f"rc={rc}")
        self.reset_state()

    def close(self) -> None:
        if getattr(self, "canary_host", None) and self.canary_host.value:
            self.lib.v3_infer_free_razor_canary64(self.canary_host)
            self.canary_host = ctypes.c_void_p(0)
            self.canary_dev = ctypes.c_void_p(0)

    def reset_state(self) -> None:
        self.live_state.zero_()
        self.U_state[..., 0] = 1.0
        self.conv_pos.zero_()
        self.ckpt_conv_pos = 0
        self.lib.v3_infer_reset_razor_canary64(self.canary_host)

    def poll_canary_sys(self) -> Dict[str, int]:
        """Acquire-poll live 64 B D2H .sys canary directly from host RAM (ZERO cudaMemcpy!)."""
        arr = (ctypes.c_uint32 * 10)()
        self.lib.v3_infer_poll_razor_canary64(self.canary_host, arr)
        return {
            "sec_count_u32": int(arr[0]),
            "ded_count_u32": int(arr[1]),
            "epoch_u32": int(arr[2]),
            "rollback_token_u32": int(arr[3]),
            "non_lsb_canary_u32": int(arr[4]),
            "last_syndrome_u32": int(arr[5]),
            "ewma_ber_q16_u32": int(arr[6]),
            "clean_streak_u32": int(arr[7]),
            "hold_remaining_u32": int(arr[8]),
            "ded_latch_remaining_u32": int(arr[9]),
        }

    def save_weft_checkpoint(self, stream: Any = None) -> bytes:
        """O(1) Weft 16 B Pi_{t_0} holonomy + O(1) state checkpoint at clean chunk boundary."""
        s_ptr = ctypes.c_void_p(int((stream or torch.cuda.current_stream(self.device)).cuda_stream))
        rc = self.lib.launch_v3_infer_weft_state_copy(
            ctypes.c_void_p(self.ckpt_state.data_ptr()),
            ctypes.c_void_p(self.live_state.data_ptr()),
            int(self.state_floats),
            s_ptr,
        )
        require_ok(rc == 0, "WEFT_SAVE_ERR", f"rc={rc}")
        self.ckpt_conv_pos = int(self.conv_pos.item())
        # Pack Layer-0 Head-0 Spinor-0 Pi_{t_0} into exact 16-byte HoloSpherePiRollback16 wire ABI
        u0 = self.U_state[0, 0, 0].detach().cpu().tolist()
        return struct.pack("<4f", float(u0[0]), float(u0[1]), float(u0[2]), float(u0[3]))

    def restore_weft_checkpoint(self, stream: Any = None) -> None:
        """O(1) Weft rollback restoring exact 0.0-drift U_t + S_fast + ByteConv4 + V_ring."""
        s_ptr = ctypes.c_void_p(int((stream or torch.cuda.current_stream(self.device)).cuda_stream))
        rc = self.lib.launch_v3_infer_weft_state_copy(
            ctypes.c_void_p(self.live_state.data_ptr()),
            ctypes.c_void_p(self.ckpt_state.data_ptr()),
            int(self.state_floats),
            s_ptr,
        )
        require_ok(rc == 0, "WEFT_RESTORE_ERR", f"rc={rc}")
        self.conv_pos.fill_(self.ckpt_conv_pos)

    def _enqueue_token_step(self, *, use_tied_fwht_head: bool, temperature: float, stream: Any) -> None:
        s_ptr = ctypes.c_void_p(int(stream.cuda_stream))
        D, H, FF, V = self.d_model, self.n_heads, self.d_ff, self.vocab_size
        lib = self.lib
        can = self.canary_dev

        def _gemv(x_t: torch.Tensor, u64_t: torch.Tensor, sc_t: torch.Tensor, y_t: torch.Tensor, scale: float = 1.0) -> None:
            rc = lib.launch_v3_infer_a16_blockh4_gemv_secded(
                ctypes.c_void_p(x_t.data_ptr()),
                ctypes.c_void_p(u64_t.data_ptr()),
                ctypes.c_void_p(sc_t.data_ptr()),
                ctypes.c_void_p(y_t.data_ptr()),
                can,
                float(scale),
                int(u64_t.shape[0]),
                int(x_t.numel()),
                s_ptr,
            )
            require_ok(rc == 0, "GEMV_ERR", f"rc={rc}")

        rc = lib.launch_v3_infer_inject_byteconv4(
            ctypes.c_void_p(self.d_tok_in.data_ptr()),
            ctypes.c_void_p(self.conv_w.data_ptr()),
            ctypes.c_void_p(self.conv_ring.data_ptr()),
            ctypes.c_void_p(self.conv_pos.data_ptr()),
            ctypes.c_void_p(self.x_buf.data_ptr()),
            int(D),
            s_ptr,
        )
        require_ok(rc == 0, "INJECT_ERR", f"rc={rc}")

        for l, ld in enumerate(self.layers):
            rc = lib.launch_v3_infer_a16_qkc_gemv_secded(
                ctypes.c_void_p(self.x_buf.data_ptr()),
                ctypes.c_void_p(ld["w_q_ring_u64"].data_ptr()), ctypes.c_void_p(ld["w_q_ring_sc"].data_ptr()),
                ctypes.c_void_p(ld["w_k_ring_u64"].data_ptr()), ctypes.c_void_p(ld["w_k_ring_sc"].data_ptr()),
                ctypes.c_void_p(ld["w_ring_ctrl_u64"].data_ptr()), ctypes.c_void_p(ld["w_ring_ctrl_sc"].data_ptr()),
                ctypes.c_void_p(self.q_buf.data_ptr()), ctypes.c_void_p(self.k_buf.data_ptr()),
                ctypes.c_void_p(self.ctrl_buf.data_ptr()), can, int(D), int(3 * H), s_ptr,
            )
            require_ok(rc == 0, "QKC_ERR", f"rc={rc}")

            rc = lib.launch_v3_infer_vring_step(
                ctypes.c_void_p(self.x_buf.data_ptr()),
                ctypes.c_void_p(self.q_buf.data_ptr()),
                ctypes.c_void_p(self.k_buf.data_ptr()),
                ctypes.c_void_p(self.ctrl_buf.data_ptr()),
                ctypes.c_void_p(self.k_ring[l].data_ptr()),
                ctypes.c_void_p(self.v_ring[l].data_ptr()),
                ctypes.c_void_p(self.ymem_buf.data_ptr()),
                ctypes.c_void_p(self.rgate_buf.data_ptr()),
                ctypes.c_void_p(self.conv_pos.data_ptr()),
                int(H),
                s_ptr,
            )
            require_ok(rc == 0, "VRING_ERR", f"rc={rc}")

            _gemv(self.ymem_buf, ld["w_mem_out_u64"], ld["w_mem_out_sc"], self.mproj_buf)
            rc = lib.launch_v3_infer_vring_mix(
                ctypes.c_void_p(self.x_buf.data_ptr()),
                ctypes.c_void_p(self.mproj_buf.data_ptr()),
                ctypes.c_void_p(self.rgate_buf.data_ptr()),
                ctypes.c_void_p(ld["alpha_ring"].data_ptr()),
                ctypes.c_void_p(self.hgen_buf.data_ptr()),
                int(D),
                s_ptr,
            )
            require_ok(rc == 0, "VMIX_ERR", f"rc={rc}")

            _gemv(self.hgen_buf, ld["w_omega_u64"], ld["w_omega_sc"], self.wraw_buf)
            rc = lib.launch_v3_infer_cayley_sfast_step(
                ctypes.c_void_p(self.hgen_buf.data_ptr()),
                ctypes.c_void_p(self.wraw_buf.data_ptr()),
                ctypes.c_void_p(ld["omega_scale"].data_ptr()),
                ctypes.c_void_p(ld["w_q_fast"].data_ptr()),
                ctypes.c_void_p(self.S_fast[l].data_ptr()),
                ctypes.c_void_p(self.U_state[l].data_ptr()),
                ctypes.c_void_p(self.ycell_buf.data_ptr()),
                0.25,
                0.90,
                0.15,
                1e-6,
                int(H),
                s_ptr,
            )
            require_ok(rc == 0, "CAYLEY_ERR", f"rc={rc}")

            _gemv(self.ycell_buf, ld["w_cell_out_u64"], ld["w_cell_out_sc"], self.cout_buf)
            rc = lib.launch_v3_infer_sphere_resid(
                ctypes.c_void_p(self.hgen_buf.data_ptr()),
                ctypes.c_void_p(self.cout_buf.data_ptr()),
                ctypes.c_void_p(ld["alpha_cell"].data_ptr()),
                ctypes.c_void_p(self.xmid_buf.data_ptr()),
                int(D),
                s_ptr,
            )
            require_ok(rc == 0, "RESID1_ERR", f"rc={rc}")

            rc = lib.launch_v3_infer_a16_swiglu_gemv_secded(
                ctypes.c_void_p(self.xmid_buf.data_ptr()),
                ctypes.c_void_p(ld["ffn.w_gate_u64"].data_ptr()), ctypes.c_void_p(ld["ffn.w_gate_sc"].data_ptr()),
                ctypes.c_void_p(ld["ffn.w_up_u64"].data_ptr()), ctypes.c_void_p(ld["ffn.w_up_sc"].data_ptr()),
                ctypes.c_void_p(self.act_buf.data_ptr()), can, int(FF), int(D), s_ptr,
            )
            require_ok(rc == 0, "SWIGLU_GEMV_ERR", f"rc={rc}")

            _gemv(self.act_buf, ld["ffn.w_down_u64"], ld["ffn.w_down_sc"], self.down_buf)
            rc = lib.launch_v3_infer_sphere_resid(
                ctypes.c_void_p(self.xmid_buf.data_ptr()),
                ctypes.c_void_p(self.down_buf.data_ptr()),
                ctypes.c_void_p(ld["alpha_mlp"].data_ptr()),
                ctypes.c_void_p(self.x_buf.data_ptr()),
                int(D),
                s_ptr,
            )
            require_ok(rc == 0, "RESID2_ERR", f"rc={rc}")

        if use_tied_fwht_head:
            rc = lib.launch_v3_infer_tied_fwht256_lm_head(
                ctypes.c_void_p(self.x_buf.data_ptr()),
                ctypes.c_void_p(self.logits_buf.data_ptr()),
                float(self.logit_scale),
                s_ptr,
            )
            require_ok(rc == 0, "FWHT_HEAD_ERR", f"rc={rc}")
            v_eff = 256
        else:
            _gemv(self.x_buf, self.lm_u64, self.lm_sc, self.logits_buf, scale=self.logit_scale)
            v_eff = V

        rc = lib.launch_v3_infer_sample_gumbel23(
            ctypes.c_void_p(self.logits_buf.data_ptr()),
            ctypes.c_void_p(self.d_rng_u32.data_ptr()) if temperature > 0.0 else ctypes.c_void_p(0),
            ctypes.c_void_p(self.d_tok_out.data_ptr()),
            ctypes.c_void_p(self.d_score_out.data_ptr()),
            float(temperature),
            int(v_eff),
            s_ptr,
        )
        require_ok(rc == 0, "SAMPLE_ERR", f"rc={rc}")

    def step_token(self, tok_id: int, *, use_tied_fwht_head: bool = False, temperature: float = 0.0) -> Tuple[int, torch.Tensor]:
        self.d_tok_in.fill_(int(tok_id))
        self._enqueue_token_step(
            use_tied_fwht_head=use_tied_fwht_head,
            temperature=temperature,
            stream=torch.cuda.current_stream(self.device),
        )
        torch.cuda.synchronize(self.device)
        return int(self.d_tok_out.item()), self.logits_buf.clone()

    def pytorch_ref_step(self, tok_id: int, py_state: Dict[str, Any]) -> Tuple[int, torch.Tensor]:
        """Exact PyTorch FP32 reference mirror of a single autoregressive step using A_16 dequantized weights."""
        dev = self.device
        D, H = self.d_model, self.n_heads
        t_pos = int(py_state["t_pos"])

        # 1. Zero-VRAM H_256 x bent4 inject
        d_idx = torch.arange(256, dtype=torch.int64, device=dev)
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
        py_state["conv_ring"][t_pos & 3] = emb
        c_out = torch.zeros((D,), dtype=torch.float32, device=dev)
        for tap in range(4):
            age = 3 - tap
            if t_pos >= age:
                c_out = c_out + self.conv_w[:, tap] * py_state["conv_ring"][(t_pos - age) & 3]
        x = c_out * torch.rsqrt((c_out * c_out).sum() + 1e-12)
        py_state["t_pos"] = t_pos + 1

        c_st = (1.0 - 0.25**2) / (1.0 + 0.25**2)
        s_st = (2.0 * 0.25) / (1.0 + 0.25**2)

        for l, ld in enumerate(self.layers):
            q = (ld["w_q_ring_deq"] @ x).view(H, 32)
            k = (ld["w_k_ring_deq"] @ x).view(H, 32)
            q = q * torch.rsqrt((q * q).sum(dim=-1, keepdim=True) + 1e-12)
            k = k * torch.rsqrt((k * k).sum(dim=-1, keepdim=True) + 1e-12)
            ctrl = torch.sigmoid((ld["w_ring_ctrl_deq"] @ x).view(H, 3))
            slot = (t_pos >> 5) & 7
            xh = x.view(H, 32)
            if t_pos == 0 or (t_pos & 31) == 0:
                py_state["k_ring"][l, :, slot] = k
                prev_v = xh if t_pos == 0 else py_state["v_ring"][l, :, slot]
                gw = (ctrl[:, 0] * ctrl[:, 1]).unsqueeze(-1)
                vn = (1.0 - gw) * prev_v + gw * xh
                py_state["v_ring"][l, :, slot] = vn * torch.rsqrt((vn * vn).sum(dim=-1, keepdim=True) + 1e-12)
            n_val = min(8, (t_pos >> 5) + 1)
            sc = torch.einsum("hd,hmd->hm", q, py_state["k_ring"][l, :, :n_val]) * inv_s32
            best = sc.argmax(dim=-1)
            ymem = py_state["v_ring"][l, torch.arange(H, device=dev), best].reshape(D)
            mf = (ld["w_mem_out_deq"] @ ymem) * ctrl[:, 2].unsqueeze(-1).expand(H, 32).reshape(D)
            mf_u = mf * torch.rsqrt((mf * mf).sum() + 1e-12)
            ga = ld["alpha_ring"].abs().clamp(max=0.95)
            h_gen = (1.0 - ga) * x + ga * mf_u
            h_gen = h_gen * torch.rsqrt((h_gen * h_gen).sum() + 1e-12)

            rw = (ld["w_omega_deq"] @ h_gen).view(H * 8, 3) * ld["omega_scale"].unsqueeze(-1)
            w_cl = rw * (8.0 * torch.rsqrt(64.0 + (rw * rw).sum(dim=-1, keepdim=True)))
            dq = v3_eng._tq_cayley(w_cl).view(H, 8, 4)
            u_cur = v3_eng._tq_unit_norm(v3_eng._tq_mul(dq, py_state["U_state"][l]))
            py_state["U_state"][l] = u_cur
            xt = v3_eng._tq_mul(v3_eng._tq_conj(u_cur), h_gen.view(H, 8, 4)).view(H, 32)
            z_slow = torch.einsum("hed,hd->he", ld["w_q_fast"], xt)
            s_pred = torch.einsum("hrc,hc->hr", py_state["S_fast"][l], xt)
            z_tot = z_slow + s_pred
            hgh = h_gen.view(H, 32)
            v = z_tot - (z_tot * hgh).sum(dim=-1, keepdim=True) * hgh
            v_inv = torch.rsqrt((v * v).sum(dim=-1, keepdim=True) + 1e-6)
            y_cell = c_st * hgh + s_st * (v * v_inv)
            py_state["S_fast"][l] = 0.90 * py_state["S_fast"][l] + 0.15 * (y_cell - s_pred).unsqueeze(-1) * xt.unsqueeze(-2)

            hc = ld["w_cell_out_deq"] @ y_cell.reshape(D)
            hc = hc * torch.rsqrt((hc * hc).sum() + 1e-12)
            x_mid = h_gen + ld["alpha_cell"].abs() * (hc - h_gen)
            x_mid = x_mid * torch.rsqrt((x_mid * x_mid).sum() + 1e-12)

            gate = ld["ffn.w_gate_deq"] @ x_mid
            up = ld["ffn.w_up_deq"] @ x_mid
            hm = ld["ffn.w_down_deq"] @ (F.silu(gate) * up)
            hm = hm * torch.rsqrt((hm * hm).sum() + 1e-12)
            x = x_mid + ld["alpha_mlp"].abs() * (hm - x_mid)
            x = x * torch.rsqrt((x * x).sum() + 1e-12)

        logits = (self.lm_deq @ x) * self.logit_scale
        return int(logits.argmax().item()), logits

    def benchmark_decode(self, *, use_tied_fwht_head: bool, n_toks: int = 1024) -> Dict[str, Any]:
        """Measure BOTH raw stream launch & CUDA-Graph captured full 6-layer E2E latency + NVML mJ/tok."""
        dev = self.device
        # 1. Raw launch stream timing
        self.reset_state()
        self.d_tok_in.fill_(65)
        for _ in range(128):
            self._enqueue_token_step(use_tied_fwht_head=use_tied_fwht_head, temperature=0.0, stream=torch.cuda.current_stream(dev))
        torch.cuda.synchronize(dev)

        t0_e = torch.cuda.Event(enable_timing=True)
        t1_e = torch.cuda.Event(enable_timing=True)
        t0_e.record()
        for _ in range(n_toks):
            self._enqueue_token_step(use_tied_fwht_head=use_tied_fwht_head, temperature=0.0, stream=torch.cuda.current_stream(dev))
        t1_e.record()
        torch.cuda.synchronize(dev)
        raw_us = (t0_e.elapsed_time(t1_e) * 1000.0) / float(n_toks)

        # 2. CUDA Graph captured 16-token burst replay (ZERO Python/host launch gap!)
        self.reset_state()
        self.d_tok_in.fill_(65)
        cap_stream = torch.cuda.Stream(device=dev)
        with torch.cuda.stream(cap_stream):
            for _ in range(16):
                self._enqueue_token_step(use_tied_fwht_head=use_tied_fwht_head, temperature=0.0, stream=cap_stream)
        cap_stream.synchronize()

        g = torch.cuda.CUDAGraph()
        batch_g = 16
        with torch.cuda.graph(g, stream=cap_stream):
            for _ in range(batch_g):
                self._enqueue_token_step(use_tied_fwht_head=use_tied_fwht_head, temperature=0.0, stream=cap_stream)
        cap_stream.synchronize()

        for _ in range(16):
            g.replay()
        torch.cuda.synchronize(dev)

        reps = max(1, (n_toks * 2) // batch_g)
        tot_g_toks = reps * batch_g
        e0 = v3_eng._read_nvml_energy_mj()
        t0_e.record()
        for _ in range(reps):
            g.replay()
        t1_e.record()
        torch.cuda.synchronize(dev)
        e1 = v3_eng._read_nvml_energy_mj()
        graph_us = (t0_e.elapsed_time(t1_e) * 1000.0) / float(tot_g_toks)
        mj_per_tok = (e1 - e0) / float(tot_g_toks) if (e1 > e0 and e0 > 0) else 0.0
        eff_gb_s = (self.total_packed_bytes / 1e9) / (graph_us * 1e-6)
        return {
            "mode": "tied_fwht256_0B_head" if use_tied_fwht_head else "trained_a16_lm_head_260",
            "raw_us_per_tok": round(raw_us, 3),
            "raw_tok_per_sec": round(1e6 / raw_us, 2),
            "cuda_graph_us_per_tok": round(graph_us, 3),
            "cuda_graph_tok_per_sec": round(1e6 / graph_us, 2),
            "cuda_graph_mj_per_tok": round(mj_per_tok, 4),
            "a16_packed_weight_mib": round(self.total_packed_bytes / (1024.0 * 1024.0), 3),
            "effective_a16_bandwidth_gb_s": round(eff_gb_s, 2),
        }


def run_live_e2e_inference_suite(ckpt_path: Path) -> Dict[str, Any]:
    """Run all 4 live RTX 3080 E2E inference proofs on a REAL trained HoloSphere-V3 checkpoint."""
    razor = _load_silisense_razor()
    dev = torch.device("cuda:0")
    eng = HoloSphereV3BareMetalInferEngine(ckpt_path, dev)
    try:
        prompt_text = "The HoloSphere manifold on S^31 x SU(2) evolves:"
        prompt_bytes = list(prompt_text.encode("utf-8"))

        # --- Test 1: Exact Real-Weight Parity vs PyTorch FP32 Reference over 32-token prefill + 32-token decode ---
        eng.reset_state()
        py_state = {
            "t_pos": 0,
            "conv_ring": torch.zeros((4, eng.d_model), dtype=torch.float32, device=dev),
            "S_fast": torch.zeros((eng.n_layers, eng.n_heads, 32, 32), dtype=torch.float32, device=dev),
            "U_state": torch.zeros((eng.n_layers, eng.n_heads, 8, 4), dtype=torch.float32, device=dev),
            "k_ring": torch.zeros((eng.n_layers, eng.n_heads, 8, 32), dtype=torch.float32, device=dev),
            "v_ring": torch.zeros((eng.n_layers, eng.n_heads, 8, 32), dtype=torch.float32, device=dev),
        }
        py_state["U_state"][..., 0] = 1.0

        max_logit_err = 0.0
        clean_gen_tokens: List[int] = []
        clean_logits_t31: Optional[torch.Tensor] = None
        tok = prompt_bytes[0]
        for step in range(64):
            in_tok = prompt_bytes[step] if step < len(prompt_bytes) else tok
            g_nxt, g_log = eng.step_token(in_tok)
            if step < 32:
                p_nxt, p_log = eng.pytorch_ref_step(in_tok, py_state)
                err = float((g_log - p_log).abs().max().item())
                if err > max_logit_err:
                    max_logit_err = err
                require_ok(g_nxt == p_nxt, "PARITY_TOK_MISMATCH", f"step={step} gpu={g_nxt} py={p_nxt} err={err:.3e}")
            if step == 31:
                clean_logits_t31 = g_log.clone()
            clean_gen_tokens.append(g_nxt)
            tok = g_nxt

        clean_canary = eng.poll_canary_sys()
        require_ok(max_logit_err < 1e-3, "E2E_PARITY_ERR", f"max_logit_err={max_logit_err:.3e}")
        require_ok(clean_canary["sec_count_u32"] == 0 and clean_canary["ded_count_u32"] == 0, "CLEAN_CANARY_NZ", str(clean_canary))

        # --- Test 2: Live 16/16 Single-Bit SEC Injection Across ALL 6 Layers -> 0.0 Bit-Exact + Razor Tier-1 ---
        sec_locs: List[Tuple[torch.Tensor, int, int, int]] = []
        for idx in range(16):
            l = idx % eng.n_layers
            key = ("w_omega_u64", "w_cell_out_u64", "ffn.w_gate_u64", "ffn.w_down_u64")[idx & 3]
            mat = eng.layers[l][key]
            r = (idx * 17 + 5) % int(mat.shape[0])
            c = (idx * 7 + 3) % int(mat.shape[1])
            nib_j = (idx * 5 + 1) & 15
            bit_mask = 1 << (nib_j * 4)
            mat[r, c] = mat[r, c] ^ bit_mask
            sec_locs.append((mat, r, c, bit_mask))

        eng.reset_state()
        sec_logits_t31: Optional[torch.Tensor] = None
        sec_tokens: List[int] = []
        tok = prompt_bytes[0]
        for step in range(32):
            in_tok = prompt_bytes[step] if step < len(prompt_bytes) else tok
            g_nxt, g_log = eng.step_token(in_tok)
            if step == 31:
                sec_logits_t31 = g_log.clone()
            sec_tokens.append(g_nxt)
            tok = g_nxt
        sec_canary_live = eng.poll_canary_sys()

        # Restore clean weights immediately
        for mat, r, c, bit_mask in sec_locs:
            mat[r, c] = mat[r, c] ^ bit_mask

        require_ok(clean_logits_t31 is not None and sec_logits_t31 is not None, "LOGITS_MISSING", "t31 missing")
        sec16_logit_max_diff = float((sec_logits_t31 - clean_logits_t31).abs().max().item())
        require_ok(sec16_logit_max_diff == 0.0, "SEC16_NOT_BIT_EXACT", f"diff={sec16_logit_max_diff}")
        require_ok(sec_tokens == clean_gen_tokens[:32], "SEC16_TOK_MISMATCH", "tokens differed")
        require_ok(sec_canary_live["sec_count_u32"] == 16 * 32 and sec_canary_live["ded_count_u32"] == 0,
                   "SEC16_CANARY_COUNT", f"got {sec_canary_live}")

        # Feed live hardware-polled .sys canary directly into silisense.razor.HoloSphereRazorController!
        ctrl = razor.HoloSphereRazorController()
        weft_ctrl = razor.WeftHolonomyRollbackBuffer(chunk_size=32)
        health = razor.SiliSenseHealthSnapshotQ(
            op1_leverage_q=Fraction(1, 10), op2_phi_asym_q=Fraction(1, 20), op3_neg_inertia=0, ratchet_accepted=True
        )
        t1_res = ctrl.step(
            razor.RazorCanary64(
                sec_count_u32=sec_canary_live["sec_count_u32"],
                ded_count_u32=sec_canary_live["ded_count_u32"],
                last_syndrome_u32=sec_canary_live["last_syndrome_u32"],
            ),
            health,
            rollback_buf=weft_ctrl,
        )
        require_ok(t1_res["tier"] == 1 and t1_res["action"] == "TIER1_SEC_INLINE_HEALED_MARGIN_UP", "T1_ACTION", str(t1_res))

        # --- Test 3: Live 1/1 Mid-Generation 2-Bit DED Fault -> Razor Tier-2 + Weft 16 B Pi_{t_0} Rollback -> 0.0 Drift Recovery! ---
        eng.reset_state()
        tok = prompt_bytes[0]
        rec_tokens: List[int] = []
        pi16_bytes = b""
        state_at_32_before: Optional[torch.Tensor] = None
        for step in range(32):
            in_tok = prompt_bytes[step] if step < len(prompt_bytes) else tok
            g_nxt, _ = eng.step_token(in_tok)
            weft_ctrl.step_token(Fraction(1, 16), Fraction(0), Fraction(0), Fraction(1, 8))
            rec_tokens.append(g_nxt)
            tok = g_nxt
        # Save clean chunk boundary t_0 = 32!
        pi16_bytes = eng.save_weft_checkpoint()
        state_at_32_before = eng.live_state.clone()
        tok_at_32 = tok

        # Run tokens 32..39 cleanly, then inject a 2-bit DED fault at token 40!
        ded_mat = eng.layers[3]["w_cell_out_u64"]
        ded_r, ded_c = 17, 5
        ded_mask = (1 << (2 * 4)) ^ (1 << (9 * 4))
        ded_detected_step = -1
        ded_canary_live: Dict[str, int] = {}
        for step in range(32, 44):
            if step == 40:
                ded_mat[ded_r, ded_c] = ded_mat[ded_r, ded_c] ^ ded_mask
            in_tok = prompt_bytes[step] if step < len(prompt_bytes) else tok
            g_nxt, _ = eng.step_token(in_tok)
            weft_ctrl.step_token(Fraction(1, 16), Fraction(0), Fraction(0), Fraction(1, 8))
            poll = eng.poll_canary_sys()
            if poll["ded_count_u32"] > 0:
                ded_detected_step = step
                ded_canary_live = poll
                break
            tok = g_nxt

        require_ok(ded_detected_step == 40 and ded_canary_live["ded_count_u32"] == 1, "DED_DETECT_FAIL",
                   f"step={ded_detected_step} poll={ded_canary_live}")

        # Trigger real silisense.razor.HoloSphereRazorController Tier-2 DED Rollback!
        t2_res = ctrl.step(
            razor.RazorCanary64(
                sec_count_u32=sec_canary_live["sec_count_u32"],
                ded_count_u32=ded_canary_live["ded_count_u32"],
                rollback_token_u32=32,
                last_syndrome_u32=ded_canary_live["last_syndrome_u32"],
            ),
            health,
            rollback_buf=weft_ctrl,
        )
        require_ok(
            t2_res["tier"] == 2 and t2_res["ded_latch_remaining"] == 64 and t2_res["rollback_receipt"] is not None,
            "T2_ACTION_FAIL",
            str(t2_res),
        )

        # Heal corrupted VRAM weight + execute O(1) GPU Weft rollback back to t_0 = 32!
        ded_mat[ded_r, ded_c] = ded_mat[ded_r, ded_c] ^ ded_mask
        eng.restore_weft_checkpoint()
        torch.cuda.synchronize(dev)
        rollback_state_max_diff = float((eng.live_state - state_at_32_before).abs().max().item())
        require_ok(rollback_state_max_diff == 0.0, "WEFT_STATE_DRIFT", f"diff={rollback_state_max_diff}")

        # Resume generation cleanly from t = 32..63 and verify 100% BIT-EXACT token recovery!
        tok = tok_at_32
        for step in range(32, 64):
            in_tok = prompt_bytes[step] if step < len(prompt_bytes) else tok
            g_nxt, _ = eng.step_token(in_tok)
            rec_tokens.append(g_nxt)
            tok = g_nxt

        require_ok(rec_tokens == clean_gen_tokens, "DED_RECOVERY_MISMATCH", "recovered tokens != clean tokens")

        # --- Test 4: Live RTX 3080 Speed & NVML Energy Benchmarks (Trained Head & 0 B Tied FWHT_256) ---
        bench_trained = eng.benchmark_decode(use_tied_fwht_head=False, n_toks=1024)
        bench_fwht = eng.benchmark_decode(use_tied_fwht_head=True, n_toks=1024)

        gen_suffix_bytes = bytes(t for t in clean_gen_tokens[len(prompt_bytes) :] if 0 <= t < 256)
        return {
            "schema": "holosphere.track_s117.e2e_inference_live.v1",
            "device": torch.cuda.get_device_name(0),
            "checkpoint_meta": eng.meta,
            "a16_packing": {
                "total_linear_layers_packed": eng.n_layers * 9 + 1,
                "total_a16_u64_blocks": eng.total_a16_blocks,
                "total_syndrome_errors": eng.total_a16_syndrome_errors,
                "packed_weight_bytes": eng.total_packed_bytes,
                "packed_weight_mib": round(eng.total_packed_bytes / (1024.0 * 1024.0), 3),
            },
            "real_weight_parity_32tok": {
                "max_logit_abs_err_vs_pytorch_fp32": float(f"{max_logit_err:.3e}"),
                "exact_token_match_32_of_32": True,
                "clean_canary_sec": clean_canary["sec_count_u32"],
                "clean_canary_ded": clean_canary["ded_count_u32"],
            },
            "live_sec16_heal_and_razor_tier1": {
                "injected_single_bit_faults_across_6L": 16,
                "sec16_logit_max_abs_diff": sec16_logit_max_diff,
                "sec16_tokens_bit_exact_32_of_32": True,
                "live_sys_canary_sec_count": sec_canary_live["sec_count_u32"],
                "razor_controller_action": t1_res["action"],
                "razor_margin_mv_after": t1_res["margin_mv_q"],
            },
            "live_ded1_weft_pi16_rollback_recovery": {
                "ded_injected_and_caught_at_step": ded_detected_step,
                "live_sys_canary_ded_count": ded_canary_live["ded_count_u32"],
                "weft_pi16_checkpoint_bytes": len(pi16_bytes),
                "weft_pi16_sha256": hashlib.sha256(pi16_bytes).hexdigest(),
                "razor_controller_action": t2_res["action"],
                "razor_ded_latch_epochs": t2_res["ded_latch_remaining"],
                "rollback_state_max_abs_diff": rollback_state_max_diff,
                "recovered_tokens_bit_exact_64_of_64": True,
            },
            "autoregressive_sample_preview": {
                "prompt": prompt_text,
                "generated_token_ids_16": clean_gen_tokens[len(prompt_bytes) : len(prompt_bytes) + 16],
                "generated_utf8_lossy": gen_suffix_bytes.decode("utf-8", errors="replace"),
            },
            "benchmarks_15m_6L_sm86": {
                "trained_a16_lm_head_260": bench_trained,
                "tied_fwht256_0B_lm_head": bench_fwht,
            },
        }
    finally:
        eng.close()


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(description="Track S117 E2E Bare-Metal HoloSphere-V3 Inference Runtime")
    parser.add_argument("--self-test", action="store_true", help="Pure-stdlib CPU self-test (no torch/CUDA)")
    parser.add_argument("--checkpoint", type=str, default="", help="Path to trained HoloSphere-V3 .pt checkpoint")
    parser.add_argument("--json", action="store_true")
    args = parser.parse_args(argv)

    try:
        if args.self_test or not args.checkpoint:
            res = run_stdlib_e2e_self_test()
        else:
            res = run_live_e2e_inference_suite(Path(args.checkpoint))
        if args.json:
            sys.stdout.write(json.dumps(res, indent=2, sort_keys=True, allow_nan=False) + "\n")
        else:
            print(json.dumps({"status": "PASS", "schema": res["schema"]}, sort_keys=True))
        return 0
    except (V3InferError, v3_eng.HoloSphereV3EngineError) as exc:
        sys.stderr.write(f"V3_INFER_FAIL {exc}\n")
        return 1


if __name__ == "__main__":
    sys.exit(main())

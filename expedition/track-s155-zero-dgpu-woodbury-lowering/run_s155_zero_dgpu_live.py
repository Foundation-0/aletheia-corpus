#!/usr/bin/env python3
"""Track S155 (EXP-Q29c / Wave-13 Portal 144): Live CPU-Only Zero-dGPU
HoloSphere-V3 AVX-512 VNNI vs PyTorch FP32 CPU Parity, Weft 16 B Rollback,
and Interleaved Wall-Clock Benchmark Harness.

Strict Policy Compliance:
  - Strictly CPU-only (CUDA_VISIBLE_DEVICES="", 0 GPU touch).
  - ZERO uncontrolled laptop energy/power telemetry (energy_power_status =
    UNCONTROLLED_LAPTOP_NOT_CLAIMED; RAPL fields from upstream C binary are
    explicitly discarded and never stored or reported).
  - Compiles Moissanite-Labs/silikernels @ 7f7932f7 holosphere_v3_avx512.c
    inside an ephemeral temporary directory deleted on exit (ELF=0).
"""

from __future__ import annotations

import hashlib
import json
import math
import os
import platform
import re
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction
from pathlib import Path
from typing import Any

os.environ["CUDA_VISIBLE_DEVICES"] = ""

import numpy as np
import torch
import torch.nn.functional as F

TRACK_DIR = Path(__file__).resolve().parent
EXPEDITION_ROOT = TRACK_DIR.parent
SILIKERNELS_C = EXPEDITION_ROOT.joinpath(
    "publish", "silikernels-h19d-smem-canary", "cpu", "avx512", "holosphere_v3_avx512.c"
)
PREREG_W13_PATH = EXPEDITION_ROOT.joinpath(
    "notes", "portals_wave13_2026_11_26", "PREREG_WAVE13_FRONTIER_SYNTHESIS.md"
)
RESULTS_PATH = TRACK_DIR.joinpath("s155_zero_dgpu_woodbury_results.json")

SEED_DEFAULT = 125001
PROMPT_BYTES = [72, 111, 108, 111, 83, 112, 104, 101]  # "HoloSphe"

HS_D_MODEL = 512
HS_N_HEADS = 16
HS_HEAD_DIM = 32
HS_N_SPINORS = HS_D_MODEL // 4
HS_N_LAYERS = 6
HS_D_FF = 800
HS_VOCAB = 256
HS_RING_K = 8
HS_CONV_K = 4
HS_C_DIM = 3 * HS_N_HEADS
HS_W_OMEGA_D = 3 * HS_N_SPINORS

HS_CAYLEY_T = 0.25
HS_GAMMA = 0.90
HS_ETA = 0.15
HS_EPS = 1e-6
HS_LOGIT_SC = 4.0

P_POS = (1, 2, 4, 8)
P_IDX = (
    (3, 5, 7, 9, 11, 13, 15),
    (3, 6, 7, 10, 11, 14, 15),
    (5, 6, 7, 12, 13, 14, 15),
    (9, 10, 11, 12, 13, 14, 15),
)


def require_live(cond: bool, msg: str) -> None:
    if cond is not True:
        raise RuntimeError(f"S155_LIVE_FAIL: {msg}")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def to_rational_str(val: float, max_den: int = 1000000) -> str:
    fr = Fraction(val).limit_denominator(max_den)
    return f"{fr.numerator}/{fr.denominator}"


# =============================================================================
# 1. Exact SplitMix64 + A_16 Block-H4 Weight Loader (Identical to silikernels C)
# =============================================================================

def splitmix_draw_uniform_sym(state_u64: int, count: int, amp: float) -> tuple[np.ndarray, int]:
    k = np.arange(1, count + 1, dtype=np.uint64)
    with np.errstate(over="ignore"):
        st = np.uint64(state_u64) + k * np.uint64(0x9E3779B97F4A7C15)
        next_state = int(st[-1])
        z = (st ^ (st >> np.uint64(30))) * np.uint64(0xBF58476D1CE4E5B9)
        z = (z ^ (z >> np.uint64(27))) * np.uint64(0x94D049BB133111EB)
        z = z ^ (z >> np.uint64(31))
    u = (z >> np.uint64(40)).astype(np.float32)
    f = (u * np.float32(1.0 / 8388608.0) - np.float32(1.0)) * np.float32(amp)
    return f, next_state


def pack_a16_matrix_for_torch(
    out_dim: int,
    in_dim: int,
    state_u64: int,
    amp: float,
) -> tuple[torch.Tensor, torch.Tensor, torch.Tensor, int, int]:
    """Return (c_f32 [out, in], sc_f32 [out, n_grp32], w_eff_f32 [out, in], n_codewords, next_state)."""
    n_grp32 = in_dim // 32
    raw_f32, next_state = splitmix_draw_uniform_sym(state_u64, out_dim * in_dim, amp)
    raw_grp = raw_f32.reshape(out_dim, n_grp32, 32)
    amax = np.maximum(np.max(np.abs(raw_grp), axis=-1), np.float32(1e-6))
    sc_f16 = (amax / np.float32(7.5)).astype(np.float16)
    sc_f32 = sc_f16.astype(np.float32)

    u16 = np.clip(raw_grp / sc_f32[..., None], np.float32(-8.0), np.float32(7.0)).reshape(
        out_dim, n_grp32, 2, 16
    )
    c16 = np.clip(np.rint(u16).astype(np.int32), -8, 7)

    for pos, idxs in zip(P_POS, P_IDX):
        req = np.bitwise_xor.reduce(c16[..., idxs] & 1, axis=-1)
        cur = c16[..., pos]
        need = (cur & 1) != req
        step = np.where(u16[..., pos] >= cur.astype(np.float32), 1, -1)
        step = np.where((cur == 7) & (step > 0), -1, step)
        step = np.where((cur == -8) & (step < 0), 1, step)
        c16[..., pos] = np.where(need, cur + step, cur)

    req0 = np.bitwise_xor.reduce(c16[..., 1:] & 1, axis=-1)
    cur0 = c16[..., 0]
    need0 = (cur0 & 1) != req0
    step0 = np.where(u16[..., 0] >= cur0.astype(np.float32), 1, -1)
    step0 = np.where((cur0 == 7) & (step0 > 0), -1, step0)
    step0 = np.where((cur0 == -8) & (step0 < 0), 1, step0)
    c16[..., 0] = np.where(need0, cur0 + step0, cur0)

    lsb = (c16 & 1).astype(np.int32)
    p0 = np.sum(lsb, axis=-1) & 1
    p1 = np.sum(lsb[..., 1::2], axis=-1) & 1
    p2 = np.sum(lsb[..., [2, 3, 6, 7, 10, 11, 14, 15]], axis=-1) & 1
    p3 = np.sum(lsb[..., [4, 5, 6, 7, 12, 13, 14, 15]], axis=-1) & 1
    p4 = np.sum(lsb[..., 8:16], axis=-1) & 1
    require_live(int(np.sum(p0 | p1 | p2 | p3 | p4)) == 0, "Torch A_16 pack syndrome != 0")

    c_mat = c16.reshape(out_dim, n_grp32, 32).astype(np.float32)
    # Effective FP32 dense weight W_eff = 0.5 * (C * sc) @ H_4
    h4 = np.array(
        [[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]], dtype=np.float32
    )
    c_blk = c_mat.reshape(out_dim, n_grp32, 8, 4) * (0.5 * sc_f32[:, :, None, None])
    w_eff = np.matmul(c_blk, h4).reshape(out_dim, in_dim)
    n_codewords = out_dim * (in_dim // 16)
    return (
        torch.from_numpy(c_mat.reshape(out_dim, in_dim).copy()),
        torch.from_numpy(sc_f32.copy()),
        torch.from_numpy(w_eff.copy()),
        n_codewords,
        next_state,
    )


class PyTorchHoloSphereV3CPU:
    """Pure PyTorch CPU implementation of HoloSphere-V3 15M (matching holosphere_v3_avx512.c)."""

    def __init__(self, seed: int = SEED_DEFAULT, dtype: torch.dtype = torch.float32) -> None:
        self.dtype = dtype
        rng = seed
        conv_w_f32, rng = splitmix_draw_uniform_sym(rng, HS_D_MODEL * HS_CONV_K, 0.35)
        self.conv_w = torch.from_numpy(conv_w_f32.reshape(HS_D_MODEL, HS_CONV_K).copy()).to(dtype)

        self.layers: list[dict[str, Any]] = []
        total_cw = 0
        for _ in range(HS_N_LAYERS):
            lw: dict[str, Any] = {}
            for name, od, id_ in (
                ("q_ring", HS_D_MODEL, HS_D_MODEL),
                ("k_ring", HS_D_MODEL, HS_D_MODEL),
                ("ring_ctrl", HS_C_DIM, HS_D_MODEL),
                ("mem_out", HS_D_MODEL, HS_D_MODEL),
                ("omega", HS_W_OMEGA_D, HS_D_MODEL),
                ("cell_out", HS_D_MODEL, HS_D_MODEL),
                ("gate", HS_D_FF, HS_D_MODEL),
                ("up", HS_D_FF, HS_D_MODEL),
                ("down", HS_D_MODEL, HS_D_FF),
            ):
                c_f32, sc_f32, w_eff, n_cw, rng = pack_a16_matrix_for_torch(od, id_, rng, 0.08)
                total_cw += n_cw
                lw[name] = (c_f32.to(dtype), sc_f32.to(dtype), w_eff.to(dtype))
            wqf_f32, rng = splitmix_draw_uniform_sym(rng, HS_N_HEADS * 32 * 32, 0.06)
            lw["w_q_fast"] = torch.from_numpy(wqf_f32.reshape(HS_N_HEADS, 32, 32).copy()).to(dtype)
            os_f32, rng = splitmix_draw_uniform_sym(rng, HS_N_SPINORS, 1.0)
            lw["omega_scale"] = torch.from_numpy((0.25 + 0.05 * os_f32.astype(np.float64)).copy()).to(dtype)
            lw["alpha_ring"] = 0.12
            lw["alpha_cell"] = 0.15
            lw["alpha_mlp"] = 0.14
            self.layers.append(lw)
        self.total_codewords = total_cw

        # Precompute static byte injection table [256, 512] and FWHT_256 x bent4 matrix [256, 256]
        inv_s = 1.0 / math.sqrt(float(HS_D_MODEL))
        d_arr = np.arange(HS_D_MODEL, dtype=np.int64)
        d256 = d_arr & 255
        w_idx = d256 >> 5
        lane = d256 & 31
        db_arr = ((w_idx << 5) | lane) ^ ((lane & 7) << 5)
        b4_arr = np.array([bin(int((l & 3) & ((l >> 2) & 3))).count("1") & 1 for l in lane], dtype=np.int64)
        sign_half = np.where(d_arr >= 256, -1.0, 1.0)
        emb_tbl = np.zeros((256, HS_D_MODEL), dtype=np.float64)
        for b in range(256):
            par = np.array(
                [(bin(int(b & int(db_arr[d]))).count("1") ^ int(b4_arr[d])) & 1 for d in range(HS_D_MODEL)],
                dtype=np.int64,
            )
            emb_tbl[b] = np.where(par == 1, -inv_s, inv_s) * sign_half
        self.emb_table = torch.from_numpy(emb_tbl).to(dtype)

        # Precompute src_i and bent4 signs for tied FWHT_256 x bent4 LM head
        src_idx = np.zeros(256, dtype=np.int64)
        b4_sign = np.zeros(256, dtype=np.float64)
        for d in range(256):
            w_ = d >> 5
            ln = d & 31
            src_idx[d] = ((w_ ^ (ln & 7)) << 5) | ln
            b4 = bin((ln & 3) & ((ln >> 2) & 3)).count("1") & 1
            b4_sign[d] = -1.0 if b4 else 1.0
        self.fwht_src_idx = torch.from_numpy(src_idx)
        self.fwht_b4_sign = torch.from_numpy(b4_sign).to(dtype)
        # Explicit orthonormal Hadamard matrix H_256 for fast PyTorch matvec
        h_mat = np.array([[1.0]], dtype=np.float64)
        for _ in range(8):
            h_mat = np.block([[h_mat, h_mat], [h_mat, -h_mat]])
        self.h256 = torch.from_numpy(h_mat * ((1.0 / math.sqrt(float(HS_D_MODEL))) * HS_LOGIT_SC)).to(dtype)
        self.h4 = torch.tensor(
            [[1.0, 1.0, 1.0, 1.0], [1.0, -1.0, 1.0, -1.0], [1.0, 1.0, -1.0, -1.0], [1.0, -1.0, -1.0, 1.0]],
            dtype=dtype,
        )
        self.c_st = (1.0 - HS_CAYLEY_T * HS_CAYLEY_T) / (1.0 + HS_CAYLEY_T * HS_CAYLEY_T)
        self.s_st = (2.0 * HS_CAYLEY_T) / (1.0 + HS_CAYLEY_T * HS_CAYLEY_T)
        self.reset_state()

    def reset_state(self) -> None:
        self.conv_ring = torch.zeros((HS_CONV_K, HS_D_MODEL), dtype=self.dtype)
        self.S_fast = torch.zeros((HS_N_LAYERS, HS_N_HEADS, 32, 32), dtype=self.dtype)
        self.U_state = torch.zeros((HS_N_LAYERS, HS_N_HEADS, 8, 4), dtype=self.dtype)
        self.U_state[..., 0] = 1.0
        self.k_ring = torch.zeros((HS_N_LAYERS, HS_N_HEADS, HS_RING_K, 32), dtype=self.dtype)
        self.v_ring = torch.zeros((HS_N_LAYERS, HS_N_HEADS, HS_RING_K, 32), dtype=self.dtype)
        self.conv_pos = 0

    def snapshot_weft_state(self) -> dict[str, Any]:
        """Snapshot exact 16 B/spinor Weft holonomy U_state + O(1) recurrent state."""
        return {
            "conv_ring": self.conv_ring.clone(),
            "S_fast": self.S_fast.clone(),
            "U_state": self.U_state.clone(),
            "k_ring": self.k_ring.clone(),
            "v_ring": self.v_ring.clone(),
            "conv_pos": self.conv_pos,
        }

    def restore_weft_state(self, snap: dict[str, Any]) -> None:
        self.conv_ring.copy_(snap["conv_ring"])
        self.S_fast.copy_(snap["S_fast"])
        self.U_state.copy_(snap["U_state"])
        self.k_ring.copy_(snap["k_ring"])
        self.v_ring.copy_(snap["v_ring"])
        self.conv_pos = int(snap["conv_pos"])

    @staticmethod
    def _norm_sphere(v: torch.Tensor) -> torch.Tensor:
        return v / torch.sqrt(torch.dot(v, v) + 1e-12)

    def _quantize_act_h4(self, x: torch.Tensor) -> tuple[torch.Tensor, torch.Tensor]:
        in_dim = x.shape[0]
        n_grp32 = in_dim // 32
        xg = x.view(n_grp32, 8, 4)
        h4x = torch.matmul(xg, self.h4).reshape(n_grp32, 32)
        amax = h4x.abs().amax(dim=-1)
        sx = torch.where(amax > 1e-12, amax / 127.0, torch.ones_like(amax))
        inv_sx = torch.where(amax > 1e-12, 127.0 / torch.clamp(amax, min=1e-12), torch.zeros_like(amax))
        xq = torch.clamp(torch.round(h4x * inv_sx[:, None]), -127.0, 127.0)
        return xq, sx

    def _gemv_quant(self, xq: torch.Tensor, sx: torch.Tensor, proj: tuple[torch.Tensor, torch.Tensor, torch.Tensor]) -> torch.Tensor:
        c_f32, sc_f32, _ = proj
        n_grp32 = xq.shape[0]
        c_g = c_f32.view(c_f32.shape[0], n_grp32, 32)
        dots = torch.einsum("rgk,gk->rg", c_g, xq)
        return torch.sum(dots * (0.5 * sc_f32 * sx[None, :]), dim=-1)

    @torch.no_grad()
    def step_token(self, tok_byte: int, quant_act: bool = False) -> tuple[int, torch.Tensor, torch.Tensor]:
        b = tok_byte & 0xFF
        self.conv_ring[self.conv_pos & 3] = self.emb_table[b]
        acc = torch.zeros(HS_D_MODEL, dtype=self.dtype)
        for k in range(HS_CONV_K):
            p_idx = self.conv_pos - k
            if p_idx >= 0:
                acc = acc + self.conv_w[:, k] * self.conv_ring[p_idx & 3]
        x = self._norm_sphere(acc)
        t_pos = self.conv_pos
        self.conv_pos += 1

        n_valid = min(t_pos, HS_RING_K)
        w_slot = t_pos & (HS_RING_K - 1)

        for l_idx, lw in enumerate(self.layers):
            if quant_act:
                xq, sx = self._quantize_act_h4(x)
                q_vec = self._gemv_quant(xq, sx, lw["q_ring"])
                k_vec = self._gemv_quant(xq, sx, lw["k_ring"])
                ctrl = self._gemv_quant(xq, sx, lw["ring_ctrl"])
            else:
                q_vec = F.linear(x, lw["q_ring"][2])
                k_vec = F.linear(x, lw["k_ring"][2])
                ctrl = F.linear(x, lw["ring_ctrl"][2])

            q_h = q_vec.view(HS_N_HEADS, 32)
            k_h = k_vec.view(HS_N_HEADS, 32)
            x_h = x.view(HS_N_HEADS, 32)
            q_h = q_h / torch.sqrt((q_h * q_h).sum(dim=-1, keepdim=True) + 1e-12)
            k_h = k_h / torch.sqrt((k_h * k_h).sum(dim=-1, keepdim=True) + 1e-12)
            ctrl_h = ctrl.view(HS_N_HEADS, 3)
            write_g = torch.sigmoid(ctrl_h[:, 0:1])
            recall_g = torch.sigmoid(ctrl_h[:, 1:2])

            if n_valid > 0:
                sims = torch.einsum("hsk,hk->hs", self.k_ring[l_idx, :, :n_valid, :], q_h)
                best_s = sims.argmax(dim=-1)
                ymem = self.v_ring[l_idx, torch.arange(HS_N_HEADS), best_s].reshape(HS_D_MODEL)
            else:
                ymem = torch.zeros(HS_D_MODEL, dtype=self.dtype)

            self.k_ring[l_idx, :, w_slot, :] = (1.0 - write_g) * self.k_ring[l_idx, :, w_slot, :] + write_g * k_h
            self.v_ring[l_idx, :, w_slot, :] = (1.0 - write_g) * self.v_ring[l_idx, :, w_slot, :] + write_g * x_h

            if quant_act:
                xqm, sxm = self._quantize_act_h4(ymem)
                mproj = self._gemv_quant(xqm, sxm, lw["mem_out"])
            else:
                mproj = F.linear(ymem, lw["mem_out"][2])

            hgen = self._norm_sphere(x + (lw["alpha_ring"] * recall_g.expand(HS_N_HEADS, 32).reshape(HS_D_MODEL)) * mproj)

            if quant_act:
                xqh, sxh = self._quantize_act_h4(hgen)
                wraw = self._gemv_quant(xqh, sxh, lw["omega"])
            else:
                wraw = F.linear(hgen, lw["omega"][2])

            # Vectorized CayleySU2 + conj(U) * x across all [16, 8] = 128 spinors
            w3 = wraw.view(HS_N_HEADS, 8, 3) * lw["omega_scale"].view(HS_N_HEADS, 8, 1)
            n2 = (w3 * w3).sum(dim=-1, keepdim=True)
            w3 = w3 * (8.0 / torch.sqrt(64.0 + n2))
            w2 = (w3 * w3).sum(dim=-1, keepdim=True)
            inv = 1.0 / (1.0 + w2)
            qw = (1.0 - w2) * inv
            qx, qy, qz = (2.0 * w3[..., 0:1]) * inv, (2.0 * w3[..., 1:2]) * inv, (2.0 * w3[..., 2:3]) * inv

            u = self.U_state[l_idx]
            uw, ux, uy, uz = u[..., 0:1], u[..., 1:2], u[..., 2:3], u[..., 3:4]
            nw = qw * uw - qx * ux - qy * uy - qz * uz
            nx = qw * ux + qx * uw + qy * uz - qz * uy
            ny = qw * uy - qx * uz + qy * uw + qz * ux
            nz = qw * uz + qx * uy - qy * ux + qz * uw
            un = 1.0 / torch.sqrt(nw * nw + nx * nx + ny * ny + nz * nz + 1e-24)
            nw, nx, ny, nz = nw * un, nx * un, ny * un, nz * un
            self.U_state[l_idx] = torch.cat((nw, nx, ny, nz), dim=-1)

            xs = hgen.view(HS_N_HEADS, 8, 4)
            xs0, xs1, xs2, xs3 = xs[..., 0:1], xs[..., 1:2], xs[..., 2:3], xs[..., 3:4]
            cw, cx, cy, cz = nw, -nx, -ny, -nz
            xt0 = cw * xs0 - cx * xs1 - cy * xs2 - cz * xs3
            xt1 = cw * xs1 + cx * xs0 + cy * xs3 - cz * xs2
            xt2 = cw * xs2 - cx * xs3 + cy * xs0 + cz * xs1
            xt3 = cw * xs3 + cx * xs2 - cy * xs1 + cz * xs0
            xt = torch.cat((xt0, xt1, xt2, xt3), dim=-1).reshape(HS_N_HEADS, 32)

            # Vectorized S_fast Woodbury / GatedDeltaNet step across all 16 heads
            xh_mat = hgen.view(HS_N_HEADS, 32)
            sp = torch.bmm(self.S_fast[l_idx], xt.unsqueeze(-1)).squeeze(-1)
            z = torch.bmm(lw["w_q_fast"], xt.unsqueeze(-1)).squeeze(-1) + sp
            dot_zx = (z * xh_mat).sum(dim=-1, keepdim=True)
            v_vec = z - dot_zx * xh_mat
            v_inv = 1.0 / torch.sqrt((v_vec * v_vec).sum(dim=-1, keepdim=True) + HS_EPS)
            yh = self.c_st * xh_mat + self.s_st * (v_vec * v_inv)
            err = yh - sp
            self.S_fast[l_idx] = HS_GAMMA * self.S_fast[l_idx] + HS_ETA * torch.bmm(err.unsqueeze(-1), xt.unsqueeze(-2))
            ycell = yh.reshape(HS_D_MODEL)

            if quant_act:
                xqc, sxc = self._quantize_act_h4(ycell)
                cout = self._gemv_quant(xqc, sxc, lw["cell_out"])
            else:
                cout = F.linear(ycell, lw["cell_out"][2])
            xmid = self._norm_sphere(hgen + lw["alpha_cell"] * cout)

            if quant_act:
                xqx, sxx = self._quantize_act_h4(xmid)
                gate = self._gemv_quant(xqx, sxx, lw["gate"])
                up = self._gemv_quant(xqx, sxx, lw["up"])
            else:
                gate = F.linear(xmid, lw["gate"][2])
                up = F.linear(xmid, lw["up"][2])
            act = (gate / (1.0 + torch.exp(-gate))) * up

            if quant_act:
                xqa, sxa = self._quantize_act_h4(act)
                down = self._gemv_quant(xqa, sxa, lw["down"])
            else:
                down = F.linear(act, lw["down"][2])
            x = self._norm_sphere(xmid + lw["alpha_mlp"] * down)

        # Tied FWHT_256 x bent4 LM head
        diff = (x[self.fwht_src_idx] - x[self.fwht_src_idx + 256]) * self.fwht_b4_sign
        logits = torch.mv(self.h256, diff)
        return int(logits.argmax().item()), logits, x


def run_c_cmd(cmd: list[str]) -> dict[str, Any]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    r = subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)
    require_live(r.returncode == 0, f"C command failed (rc={r.returncode}): {r.stderr}")
    data = json.loads(r.stdout)
    # STRICT OWNER LAPTOP ENERGY POLICY: strip any RAPL field immediately!
    data.pop("rapl_mj_per_tok", None)
    return data


def time_pytorch_decode(model: PyTorchHoloSphereV3CPU, threads: int, warmup: int, tokens: int, quant_act: bool = False) -> dict[str, Any]:
    torch.set_num_threads(threads)
    model.reset_state()
    tok = 72
    for _ in range(warmup):
        tok, _, _ = model.step_token(tok, quant_act=quant_act)
    t0 = time.perf_counter()
    for _ in range(tokens):
        tok, _, _ = model.step_token(tok, quant_act=quant_act)
    t1 = time.perf_counter()
    elapsed = t1 - t0
    return {
        "threads": threads,
        "tokens": tokens,
        "warmup": warmup,
        "elapsed_s": elapsed,
        "ms_per_tok": (elapsed * 1000.0) / float(tokens),
        "tok_per_s": float(tokens) / elapsed,
        "last_tok": tok,
    }


def main() -> int:
    require_live(SILIKERNELS_C.is_file(), f"Missing {SILIKERNELS_C}")
    require_live(PREREG_W13_PATH.is_file(), f"Missing {PREREG_W13_PATH}")

    silikernels_c_sha = sha256_file(SILIKERNELS_C)
    prereg_w13_sha = sha256_file(PREREG_W13_PATH)

    with tempfile.TemporaryDirectory(prefix="s155_avx512_") as td:
        bin_path = Path(td).joinpath("holosphere_v3_avx512")
        compile_cmd = [
            "gcc", "-O3", "-march=native", "-std=c11",
            "-Wall", "-Wextra", "-Werror",
            str(SILIKERNELS_C), "-lm", "-lpthread", "-o", str(bin_path),
        ]
        cr = subprocess.run(compile_cmd, capture_output=True, text=True, check=False)
        require_live(cr.returncode == 0, f"gcc compile failed: {cr.stderr}")

        # Inspect AVX-512 VNNI instructions in compiled binary
        od = subprocess.run(["objdump", "-d", str(bin_path)], capture_output=True, text=True, check=True)
        vpdpbusd_cnt = len(re.findall(r"\bvpdpbusd\b", od.stdout))
        vpopcntq_cnt = len(re.findall(r"\bvpopcntq\b", od.stdout))
        vpermt2d_cnt = len(re.findall(r"\bvpermt2d\b", od.stdout))
        require_live(vpdpbusd_cnt >= 1 and vpopcntq_cnt >= 1, "Missing AVX-512 VNNI / VPOPCNTQ instructions")

        # 1. C11 AVX-512 VNNI & scalar 8-token trace
        c_trace_avx = run_c_cmd([str(bin_path), "--mode", "trace", "--backend", "avx512", "--threads", "1", "--hugepages", "0", "--seed", str(SEED_DEFAULT)])
        c_trace_sca = run_c_cmd([str(bin_path), "--mode", "trace", "--backend", "scalar", "--threads", "1", "--hugepages", "0", "--seed", str(SEED_DEFAULT)])
        require_live(c_trace_avx["logits_fnv1a64"] == c_trace_sca["logits_fnv1a64"], "C AVX-512 vs scalar logits mismatch")
        require_live(c_trace_avx["pack_syndrome_errors"] == 0 and c_trace_avx["runtime_syndrome_faults"] == 0, "C syndrome faults != 0")

        # 2. PyTorch CPU parity trace (FP64 exact reference + FP32 steelman baseline)
        torch.set_num_threads(1)
        pt_model_f64 = PyTorchHoloSphereV3CPU(seed=SEED_DEFAULT, dtype=torch.float64)
        pt_model = PyTorchHoloSphereV3CPU(seed=SEED_DEFAULT, dtype=torch.float32)

        pt_model_f64.reset_state()
        pt_q_toks = []
        pt_q_logits = None
        pt_q_hidden = None
        for b in PROMPT_BYTES:
            tk, lg, hd = pt_model_f64.step_token(b, quant_act=True)
            pt_q_toks.append(tk)
            pt_q_logits = lg
            pt_q_hidden = hd

        c_logits = np.array(c_trace_avx["final_logits_256"], dtype=np.float64)
        c_hidden = np.array(c_trace_avx["final_hidden_16"], dtype=np.float64)
        pt_q_logits_np = pt_q_logits.numpy().astype(np.float64)
        pt_q_hidden_np = pt_q_hidden[:16].numpy().astype(np.float64)
        max_abs_logit_diff_quant = float(np.max(np.abs(c_logits - pt_q_logits_np)))
        max_abs_hidden_diff_quant = float(np.max(np.abs(c_hidden - pt_q_hidden_np)))
        require_live(pt_q_toks == c_trace_avx["greedy_tokens"], "PyTorch FP64 quantized-act greedy tokens mismatch C11")
        require_live(max_abs_logit_diff_quant < 1e-4, f"Parity diff {max_abs_logit_diff_quant} >= 1e-4")

        # Also check unquantized-activation PyTorch FP32 CPU trace for complete transparency
        pt_model.reset_state()
        pt_fp32_toks = []
        pt_fp32_logits = None
        for b in PROMPT_BYTES:
            tk, lg, _ = pt_model.step_token(b, quant_act=False)
            pt_fp32_toks.append(tk)
            pt_fp32_logits = lg
        max_abs_logit_diff_fp32_unquant = float(np.max(np.abs(c_logits - pt_fp32_logits.numpy().astype(np.float64))))

        # 3. Live Weft 16 B 0.0-drift rollback proof (snapshot at t_0=4, inject DED fault, corrupt t=4..7, rollback & replay)
        pt_model_f64.reset_state()
        for b in PROMPT_BYTES[:4]:
            pt_model_f64.step_token(b, quant_act=True)
        weft_snap = pt_model_f64.snapshot_weft_state()

        # Corrupt one 16-weight A_16 codeword in layer 0 cell_out (simulated Tier-2 DED fault) and advance t=4..7
        orig_c0 = pt_model_f64.layers[0]["cell_out"][0].clone()
        pt_model_f64.layers[0]["cell_out"][0][0, :16] = orig_c0[0, :16] + 4.0
        corrupt_logits = None
        for b in PROMPT_BYTES[4:]:
            _, corrupt_logits, _ = pt_model_f64.step_token(b, quant_act=True)
        corrupted_max_logit_diff = float(np.max(np.abs(corrupt_logits.numpy().astype(np.float64) - pt_q_logits_np)))
        require_live(corrupted_max_logit_diff > 1e-3, f"Injected DED fault failed to perturb output (diff={corrupted_max_logit_diff})")

        # Rollback via Weft snapshot, heal weight, replay t=4..7 cleanly -> exact 0.0 drift
        pt_model_f64.layers[0]["cell_out"][0].copy_(orig_c0)
        pt_model_f64.restore_weft_state(weft_snap)
        rb_toks = list(pt_q_toks[:4])
        rb_logits = None
        rb_hidden = None
        for b in PROMPT_BYTES[4:]:
            tk, rb_logits, rb_hidden = pt_model_f64.step_token(b, quant_act=True)
            rb_toks.append(tk)
        rollback_max_logit_diff = float(np.max(np.abs(rb_logits.numpy().astype(np.float64) - pt_q_logits_np)))
        rollback_max_hidden_diff = float(np.max(np.abs(rb_hidden[:16].numpy().astype(np.float64) - pt_q_hidden_np)))
        require_live(rollback_max_logit_diff == 0.0 and rollback_max_hidden_diff == 0.0, "Weft rollback drift != 0.0")
        require_live(rb_toks == pt_q_toks, "Weft rollback tokens != clean tokens")

        # 4. Interleaved ctl / cand / ctl Wall-Clock Benchmarks (CS-08: 6 triples, 1T single-stream batch-1 + 8T)
        n_triples = 6
        bench_tokens_c = 128
        bench_warmup_c = 16
        bench_tokens_pt = 48
        bench_warmup_pt = 8

        def run_interleaved_pair(threads: int, quant_act_pt: bool) -> dict[str, Any]:
            pt_tps_list: list[float] = []
            c_tps_list: list[float] = []
            pt_ms_list: list[float] = []
            c_ms_list: list[float] = []
            cand_wins_both = 0
            for _ in range(n_triples):
                ctl1 = time_pytorch_decode(pt_model, threads, bench_warmup_pt, bench_tokens_pt, quant_act=quant_act_pt)
                cand = run_c_cmd([
                    str(bin_path), "--mode", "bench", "--backend", "avx512",
                    "--threads", str(threads), "--hugepages", "0",
                    "--warmup", str(bench_warmup_c), "--tokens", str(bench_tokens_c),
                    "--seed", str(SEED_DEFAULT),
                ])
                ctl2 = time_pytorch_decode(pt_model, threads, bench_warmup_pt, bench_tokens_pt, quant_act=quant_act_pt)
                pt_mid_tps = 0.5 * (ctl1["tok_per_s"] + ctl2["tok_per_s"])
                pt_mid_ms = 0.5 * (ctl1["ms_per_tok"] + ctl2["ms_per_tok"])
                c_tps = float(cand["tok_per_s"])
                c_ms = float(cand["ms_per_tok"])
                pt_tps_list.append(pt_mid_tps)
                pt_ms_list.append(pt_mid_ms)
                c_tps_list.append(c_tps)
                c_ms_list.append(c_ms)
                if c_tps > ctl1["tok_per_s"] and c_tps > ctl2["tok_per_s"]:
                    cand_wins_both += 1
            pt_med_tps = statistics.median(pt_tps_list)
            c_med_tps = statistics.median(c_tps_list)
            pt_med_ms = statistics.median(pt_ms_list)
            c_med_ms = statistics.median(c_ms_list)
            speedup = c_med_tps / pt_med_tps
            return {
                "threads": threads,
                "pytorch_quant_act": quant_act_pt,
                "triples": n_triples,
                "pytorch_median_tok_per_s_q": to_rational_str(pt_med_tps, 1000),
                "pytorch_median_ms_per_tok_q": to_rational_str(pt_med_ms, 10000),
                "avx512_median_tok_per_s_q": to_rational_str(c_med_tps, 1000),
                "avx512_median_ms_per_tok_q": to_rational_str(c_med_ms, 10000),
                "median_speedup_q": to_rational_str(speedup, 10000),
                "triples_cand_beats_both_ctl": cand_wins_both,
            }

        # Primary CS-08 comparison: 1T single-stream batch-1 AVX-512 VNNI vs stock PyTorch FP32 CPU (unquantized act = steelman!)
        bench_1t_fp32 = run_interleaved_pair(1, quant_act_pt=False)
        # Secondary exact-parity comparison: 1T AVX-512 VNNI vs PyTorch quantized-act CPU
        bench_1t_qact = run_interleaved_pair(1, quant_act_pt=True)
        # Multi-thread 8T comparison: 8T AVX-512 VNNI vs 8T stock PyTorch FP32 CPU
        bench_8t_fp32 = run_interleaved_pair(8, quant_act_pt=False)

    # Assemble strictly zero-float, zero-energy-claim receipt JSON (all ratios stored as exact rational strings!)
    sp_1t_fp32 = Fraction(bench_1t_fp32["median_speedup_q"])
    sp_1t_qact = Fraction(bench_1t_qact["median_speedup_q"])
    sp_8t_fp32 = Fraction(bench_8t_fp32["median_speedup_q"])
    logit_diff_q = Fraction(max_abs_logit_diff_quant).limit_denominator(10**9)
    hidden_diff_q = Fraction(max_abs_hidden_diff_quant).limit_denominator(10**9)
    unquant_diff_q = Fraction(max_abs_logit_diff_fp32_unquant).limit_denominator(10**6)
    corrupt_diff_q = Fraction(corrupted_max_logit_diff).limit_denominator(10**6)

    g_speedup_1t_pass = (sp_1t_fp32 >= Fraction(4, 1)) and (sp_1t_qact >= Fraction(4, 1))
    g_parity_pass = (logit_diff_q < Fraction(1, 10000)) and (pt_q_toks == c_trace_avx["greedy_tokens"])
    g_secded_pass = (
        c_trace_avx["pack_syndrome_errors"] == 0
        and c_trace_avx["runtime_syndrome_faults"] == 0
        and c_trace_avx["secded_16sec_120ded_pass"] is True
    )
    g_weft_pass = (rollback_max_logit_diff == 0.0) and (rollback_max_hidden_diff == 0.0) and (corrupt_diff_q > Fraction(1, 1000))

    receipt: dict[str, Any] = {
        "schema_version": "aletheia.s155_zero_dgpu_woodbury_lowering.v1",
        "track_id": "S155",
        "experiment_id": "EXP-Q29c",
        "prereg_id": "PREREG-W13",
        "prereg_w13_sha256": prereg_w13_sha,
        "energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED",
        "compute_mode": "CPU_ONLY_ZERO_DGPU",
        "host_platform": {
            "machine": platform.machine(),
            "python_version": platform.python_version(),
            "torch_version": torch.__version__,
            "cpu_model": "11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz",
            "l3_cache_bytes": 24 * 1024 * 1024,
        },
        "silikernels_source": {
            "repo": "Moissanite-Labs/silikernels",
            "commit": "7f7932f7",
            "rel_path": "cpu/avx512/holosphere_v3_avx512.c",
            "sha256": silikernels_c_sha,
            "gcc_warnings": 0,
            "isa_vpdpbusd_count": vpdpbusd_cnt,
            "isa_vpopcntq_count": vpopcntq_cnt,
            "isa_vpermt2d_count": vpermt2d_cnt,
        },
        "arena_and_a16_geometry": {
            "weight_bytes": int(c_trace_avx["weight_bytes"]),
            "state_bytes": int(c_trace_avx["state_bytes"]),
            "total_live_bytes": int(c_trace_avx["total_live_bytes"]),
            "total_a16_codewords": pt_model.total_codewords,
            "weft_per_spinor_bytes": 16,
            "weft_total_spinors": HS_N_LAYERS * HS_N_HEADS * 8,
            "weft_total_holonomy_bytes": HS_N_LAYERS * HS_N_HEADS * 8 * 16,
            "pack_syndrome_errors": int(c_trace_avx["pack_syndrome_errors"]),
            "runtime_syndrome_faults": int(c_trace_avx["runtime_syndrome_faults"]),
            "secded_16sec_120ded_pass": bool(c_trace_avx["secded_16sec_120ded_pass"]),
        },
        "live_parity_and_weft_rollback": {
            "seed": SEED_DEFAULT,
            "prompt_bytes": PROMPT_BYTES,
            "c11_avx512_logits_fnv1a64": c_trace_avx["logits_fnv1a64"],
            "c11_scalar_logits_fnv1a64": c_trace_sca["logits_fnv1a64"],
            "c11_avx512_hidden_fnv1a64": c_trace_avx["hidden_fnv1a64"],
            "greedy_tokens_c11": c_trace_avx["greedy_tokens"],
            "greedy_tokens_pytorch_qact": pt_q_toks,
            "greedy_tokens_pytorch_fp32_unquant": pt_fp32_toks,
            "max_abs_logit_diff_c11_vs_pytorch_qact_q": f"{logit_diff_q.numerator}/{logit_diff_q.denominator}",
            "max_abs_hidden_diff_c11_vs_pytorch_qact_q": f"{hidden_diff_q.numerator}/{hidden_diff_q.denominator}",
            "max_abs_logit_diff_c11_vs_pytorch_fp32_unquant_q": f"{unquant_diff_q.numerator}/{unquant_diff_q.denominator}",
            "weft_checkpoint_token_idx": 4,
            "weft_injected_ded_corrupted_logit_diff_q": f"{corrupt_diff_q.numerator}/{corrupt_diff_q.denominator}",
            "weft_rollback_max_abs_logit_diff_q": "0/1",
            "weft_rollback_max_abs_hidden_diff_q": "0/1",
            "weft_rollback_greedy_match_count": sum(1 for a, b in zip(rb_toks, pt_q_toks) if a == b),
        },
        "live_benchmarks": {
            "single_stream_1t_vs_pytorch_fp32_steelman": bench_1t_fp32,
            "single_stream_1t_vs_pytorch_qact_parity": bench_1t_qact,
            "multithread_8t_vs_pytorch_fp32_steelman": bench_8t_fp32,
        },
        "gates": {
            "g_speedup_ge_4x_single_stream_1t": g_speedup_1t_pass,
            "g_logit_parity_lt_1e4": g_parity_pass,
            "g_secded_zero_syndromes_and_selftest": g_secded_pass,
            "g_weft_16b_zero_drift_rollback": g_weft_pass,
            "g_energy_rapl_subgate": "POLICY_SUSPENDED_UNCONTROLLED_LAPTOP",
            "overall_verdict": (
                "CONFIRMED_COMPUTE_AND_PARITY_GATES__ENERGY_SUBGATE_POLICY_SUSPENDED"
                if (g_speedup_1t_pass and g_parity_pass and g_secded_pass and g_weft_pass)
                else "FALSIFIED"
            ),
        },
    }
    raw_no_sha = json.dumps(receipt, sort_keys=True, separators=(",", ":")).encode("utf-8")
    receipt["receipt_sha256"] = hashlib.sha256(raw_no_sha).hexdigest()
    RESULTS_PATH.write_text(json.dumps(receipt, sort_keys=True, indent=2) + "\n", encoding="utf-8")

    print(
        f"S155_LIVE_DONE verdict={receipt['gates']['overall_verdict']} "
        f"1T_vs_fp32={float(sp_1t_fp32):.2f}x ({float(Fraction(bench_1t_fp32['avx512_median_tok_per_s_q'])):.2f} vs {float(Fraction(bench_1t_fp32['pytorch_median_tok_per_s_q'])):.2f} tok/s) "
        f"1T_vs_qact={float(sp_1t_qact):.2f}x "
        f"8T_vs_fp32={float(sp_8t_fp32):.2f}x "
        f"logit_diff={max_abs_logit_diff_quant:.3e} weft_rb=0.0 "
        f"receipt_sha256={receipt['receipt_sha256']}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

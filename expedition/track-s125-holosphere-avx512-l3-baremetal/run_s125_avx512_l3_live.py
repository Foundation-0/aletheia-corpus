#!/usr/bin/env python3
"""Track S125 (EXP-Q30b, PREREG-W14) live CPU-only compiler, UBSan/ASan, ISA,
independent FP64 oracle, and interleaved A/A + ctl/cand/ctl benchmark runner.

Runs strictly CPU-only (CUDA_VISIBLE_DEVICES=""), compiles holosphere_v3_avx512.c
inside an ephemeral temp directory that is always deleted on exit (ELF=0), and
emits s125_avx512_l3_benchmark_results.json.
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
from pathlib import Path
from typing import Any

import numpy as np


PREREG_W14_SHA256 = "871900e5d6c860ac159f43ca6b4767e7c128d0b4f7748edf788d56e9cb535d3e"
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


class LiveRunError(RuntimeError):
    """Raised when any live compilation, parity, or benchmark gate fails."""


def require_live(cond: bool, msg: str) -> None:
    if not cond:
        raise LiveRunError(msg)


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


# ============================================================================
# 1. Independent Zero-Shared-Code NumPy FP64 Reference Oracle (Exact 15M Model)
# ============================================================================

def splitmix_draw_uniform_sym(state_u64: int, count: int, amp: float) -> tuple[np.ndarray, int]:
    """Exact vectorized SplitMix64 matching C splitmix_uniform_sym bit-for-bit."""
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


def pack_a16_matrix_oracle(
    out_dim: int,
    in_dim: int,
    state_u64: int,
    amp: float,
) -> tuple[np.ndarray, np.ndarray, int]:
    """Independent NumPy A_16 [16,11,4] synthetic pack returning (c_int8, sc_f64, next_state)."""
    n_grp32 = in_dim // 32
    raw_f32, next_state = splitmix_draw_uniform_sym(state_u64, out_dim * in_dim, amp)
    raw_grp = raw_f32.reshape(out_dim, n_grp32, 32)
    amax = np.max(np.abs(raw_grp), axis=-1)
    amax = np.maximum(amax, np.float32(1e-6))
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

    # Verify 0 syndrome errors across every packed 16-weight block independently
    lsb = (c16 & 1).astype(np.int32)
    p0 = np.sum(lsb, axis=-1) & 1
    p1 = np.sum(lsb[..., 1::2], axis=-1) & 1
    p2 = np.sum(lsb[..., [2, 3, 6, 7, 10, 11, 14, 15]], axis=-1) & 1
    p3 = np.sum(lsb[..., [4, 5, 6, 7, 12, 13, 14, 15]], axis=-1) & 1
    p4 = np.sum(lsb[..., 8:16], axis=-1) & 1
    require_live(int(np.sum(p0 | p1 | p2 | p3 | p4)) == 0, "Oracle A_16 pack syndrome != 0")

    return c16.reshape(out_dim, n_grp32, 32).astype(np.int8), sc_f32.astype(np.float64), next_state


def normalize_sphere_f64(v: np.ndarray) -> np.ndarray:
    n2 = float(np.dot(v, v))
    return v / math.sqrt(n2 + 1e-12)


def quantize_act_h4_f64(x: np.ndarray) -> tuple[np.ndarray, np.ndarray]:
    """Pure FP64 H_4 pre-transform + per-group32 int8 quantization."""
    in_dim = x.shape[0]
    n_grp32 = in_dim // 32
    xg = x.reshape(n_grp32, 8, 4)
    a0, a1, a2, a3 = xg[..., 0], xg[..., 1], xg[..., 2], xg[..., 3]
    h4 = np.stack(
        [
            a0 + a1 + a2 + a3,
            a0 - a1 + a2 - a3,
            a0 + a1 - a2 - a3,
            a0 - a1 - a2 + a3,
        ],
        axis=-1,
    ).reshape(n_grp32, 32)
    amax = np.max(np.abs(h4), axis=-1)
    sx = np.where(amax > 1e-12, amax / 127.0, 1.0)
    inv_sx = np.where(amax > 1e-12, 127.0 / np.maximum(amax, 1e-12), 0.0)
    xq = np.clip(np.rint(h4 * inv_sx[:, None]), -127.0, 127.0).astype(np.float64)
    return xq, sx.astype(np.float64)


def gemv_a16_f64(
    xq: np.ndarray,
    sx: np.ndarray,
    c_int8: np.ndarray,
    sc_f64: np.ndarray,
) -> np.ndarray:
    """Direct signed-int4 FP64 inner product (no +8 bias trick -> independently proves VPDPBUSD)."""
    dots = np.einsum("rgk,gk->rg", c_int8.astype(np.float64), xq, optimize=True)
    return np.sum(dots * (0.5 * sc_f64 * sx[None, :]), axis=-1)


def run_fp64_reference_trace(seed: int, prompt: list[int]) -> dict[str, Any]:
    """Full 15M HoloSphere-V3 8-token trace computed in pure FP64."""
    rng = seed
    conv_w_f32, rng = splitmix_draw_uniform_sym(rng, HS_D_MODEL * HS_CONV_K, 0.35)
    conv_w = conv_w_f32.astype(np.float64).reshape(HS_D_MODEL, HS_CONV_K)

    layers: list[dict[str, Any]] = []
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
            c_i8, sc_64, rng = pack_a16_matrix_oracle(od, id_, rng, 0.08)
            lw[name] = (c_i8, sc_64)
        wqf_f32, rng = splitmix_draw_uniform_sym(rng, HS_N_HEADS * 32 * 32, 0.06)
        lw["w_q_fast"] = wqf_f32.astype(np.float64).reshape(HS_N_HEADS, 32, 32)
        os_f32, rng = splitmix_draw_uniform_sym(rng, HS_N_SPINORS, 1.0)
        lw["omega_scale"] = 0.25 + 0.05 * os_f32.astype(np.float64)
        lw["alpha_ring"] = 0.12
        lw["alpha_cell"] = 0.15
        lw["alpha_mlp"] = 0.14
        layers.append(lw)

    # Persistent O(1) state in FP64
    conv_ring = np.zeros((HS_CONV_K, HS_D_MODEL), dtype=np.float64)
    S_fast = np.zeros((HS_N_LAYERS, HS_N_HEADS, 32, 32), dtype=np.float64)
    U_state = np.zeros((HS_N_LAYERS, HS_N_HEADS, 8, 4), dtype=np.float64)
    U_state[..., 0] = 1.0
    k_ring = np.zeros((HS_N_LAYERS, HS_N_HEADS, HS_RING_K, 32), dtype=np.float64)
    v_ring = np.zeros((HS_N_LAYERS, HS_N_HEADS, HS_RING_K, 32), dtype=np.float64)
    conv_pos = 0

    inv_s = 1.0 / math.sqrt(float(HS_D_MODEL))
    c_st = (1.0 - HS_CAYLEY_T * HS_CAYLEY_T) / (1.0 + HS_CAYLEY_T * HS_CAYLEY_T)
    s_st = (2.0 * HS_CAYLEY_T) / (1.0 + HS_CAYLEY_T * HS_CAYLEY_T)
    logit_sc = (1.0 / math.sqrt(float(HS_D_MODEL))) * HS_LOGIT_SC

    # Precompute bent4 + db table for injection & LM head
    d_arr = np.arange(HS_D_MODEL, dtype=np.int64)
    d256 = d_arr & 255
    w_idx = d256 >> 5
    lane = d256 & 31
    db_arr = ((w_idx << 5) | lane) ^ ((lane & 7) << 5)
    b4_arr = np.array([bin(int((l & 3) & ((l >> 2) & 3))).count("1") & 1 for l in lane], dtype=np.int64)
    sign_half = np.where(d_arr >= 256, -1.0, 1.0)

    greedy_tokens: list[int] = []
    x = np.zeros(HS_D_MODEL, dtype=np.float64)
    logits = np.zeros(HS_VOCAB, dtype=np.float64)

    for tok_byte in prompt:
        b = tok_byte & 0xFF
        par = np.array(
            [(bin(int(b & int(db_arr[d]))).count("1") ^ int(b4_arr[d])) & 1 for d in range(HS_D_MODEL)],
            dtype=np.int64,
        )
        emb = np.where(par == 1, -inv_s, inv_s) * sign_half
        conv_ring[conv_pos & 3] = emb

        acc = np.zeros(HS_D_MODEL, dtype=np.float64)
        for k in range(HS_CONV_K):
            p_idx = conv_pos - k
            if p_idx >= 0:
                acc += conv_w[:, k] * conv_ring[p_idx & 3]
        x = normalize_sphere_f64(acc)
        conv_pos += 1
        t_pos = conv_pos - 1

        for l_idx, lw in enumerate(layers):
            xq, sx = quantize_act_h4_f64(x)
            q_vec = gemv_a16_f64(xq, sx, *lw["q_ring"])
            k_vec = gemv_a16_f64(xq, sx, *lw["k_ring"])
            ctrl = gemv_a16_f64(xq, sx, *lw["ring_ctrl"])

            n_valid = min(t_pos, HS_RING_K)
            w_slot = t_pos & (HS_RING_K - 1)
            ymem = np.zeros(HS_D_MODEL, dtype=np.float64)
            rgate = np.zeros(HS_N_HEADS, dtype=np.float64)
            for h in range(HS_N_HEADS):
                qh = normalize_sphere_f64(q_vec[h * 32 : (h + 1) * 32])
                kh = normalize_sphere_f64(k_vec[h * 32 : (h + 1) * 32])
                xh = x[h * 32 : (h + 1) * 32]
                write_g = 1.0 / (1.0 + math.exp(-float(ctrl[h * 3 + 0])))
                recall_g = 1.0 / (1.0 + math.exp(-float(ctrl[h * 3 + 1])))
                rgate[h] = recall_g
                if n_valid > 0:
                    sims = k_ring[l_idx, h, :n_valid] @ qh
                    best_s = int(np.argmax(sims))
                    ymem[h * 32 : (h + 1) * 32] = v_ring[l_idx, h, best_s]
                k_ring[l_idx, h, w_slot] = (1.0 - write_g) * k_ring[l_idx, h, w_slot] + write_g * kh
                v_ring[l_idx, h, w_slot] = (1.0 - write_g) * v_ring[l_idx, h, w_slot] + write_g * xh

            xq_m, sx_m = quantize_act_h4_f64(ymem)
            mproj = gemv_a16_f64(xq_m, sx_m, *lw["mem_out"])
            hgen = x + (lw["alpha_ring"] * np.repeat(rgate, 32)) * mproj
            hgen = normalize_sphere_f64(hgen)

            xq_h, sx_h = quantize_act_h4_f64(hgen)
            wraw = gemv_a16_f64(xq_h, sx_h, *lw["omega"])

            ycell = np.zeros(HS_D_MODEL, dtype=np.float64)
            for h in range(HS_N_HEADS):
                xh = hgen[h * 32 : (h + 1) * 32]
                xt = np.zeros(32, dtype=np.float64)
                for s in range(8):
                    sp_glob = h * 8 + s
                    sc_o = float(lw["omega_scale"][sp_glob])
                    wx = float(wraw[sp_glob * 3 + 0]) * sc_o
                    wy = float(wraw[sp_glob * 3 + 1]) * sc_o
                    wz = float(wraw[sp_glob * 3 + 2]) * sc_o
                    n2 = wx * wx + wy * wy + wz * wz
                    cl = 8.0 / math.sqrt(64.0 + n2)
                    wx *= cl
                    wy *= cl
                    wz *= cl
                    w2 = wx * wx + wy * wy + wz * wz
                    inv = 1.0 / (1.0 + w2)
                    qw, qx, qy, qz = (1.0 - w2) * inv, 2.0 * wx * inv, 2.0 * wy * inv, 2.0 * wz * inv

                    uw, ux, uy, uz = (float(v) for v in U_state[l_idx, h, s])
                    nw = qw * uw - qx * ux - qy * uy - qz * uz
                    nx = qw * ux + qx * uw + qy * uz - qz * uy
                    ny = qw * uy - qx * uz + qy * uw + qz * ux
                    nz = qw * uz + qx * uy - qy * ux + qz * uw
                    un = 1.0 / math.sqrt(nw * nw + nx * nx + ny * ny + nz * nz + 1e-24)
                    nw, nx, ny, nz = nw * un, nx * un, ny * un, nz * un
                    U_state[l_idx, h, s] = (nw, nx, ny, nz)

                    xs = xh[s * 4 : (s + 1) * 4]
                    cw, cx, cy, cz = nw, -nx, -ny, -nz
                    xt[s * 4 + 0] = cw * xs[0] - cx * xs[1] - cy * xs[2] - cz * xs[3]
                    xt[s * 4 + 1] = cw * xs[1] + cx * xs[0] + cy * xs[3] - cz * xs[2]
                    xt[s * 4 + 2] = cw * xs[2] - cx * xs[3] + cy * xs[0] + cz * xs[1]
                    xt[s * 4 + 3] = cw * xs[3] + cx * xs[2] - cy * xs[1] + cz * xs[0]

                sp = S_fast[l_idx, h] @ xt
                z = lw["w_q_fast"][h] @ xt + sp
                dot_zx = float(np.dot(z, xh))
                v_vec = z - dot_zx * xh
                v_inv = 1.0 / math.sqrt(float(np.dot(v_vec, v_vec)) + HS_EPS)
                yh = c_st * xh + s_st * (v_vec * v_inv)
                ycell[h * 32 : (h + 1) * 32] = yh
                err = yh - sp
                S_fast[l_idx, h] = HS_GAMMA * S_fast[l_idx, h] + HS_ETA * np.outer(err, xt)

            xq_c, sx_c = quantize_act_h4_f64(ycell)
            cout = gemv_a16_f64(xq_c, sx_c, *lw["cell_out"])
            xmid = normalize_sphere_f64(hgen + lw["alpha_cell"] * cout)

            xq_x, sx_x = quantize_act_h4_f64(xmid)
            gate = gemv_a16_f64(xq_x, sx_x, *lw["gate"])
            up = gemv_a16_f64(xq_x, sx_x, *lw["up"])
            act = (gate / (1.0 + np.exp(-gate))) * up

            xq_a, sx_a = quantize_act_h4_f64(act)
            down = gemv_a16_f64(xq_a, sx_a, *lw["down"])
            x = normalize_sphere_f64(xmid + lw["alpha_mlp"] * down)

        # Tied FWHT_256 x bent4 LM head in FP64
        buf = np.zeros(256, dtype=np.float64)
        for d in range(256):
            w_ = d >> 5
            ln = d & 31
            src_i = ((w_ ^ (ln & 7)) << 5) | ln
            diff = x[src_i] - x[src_i + 256]
            b4 = bin((ln & 3) & ((ln >> 2) & 3)).count("1") & 1
            buf[d] = -diff if b4 else diff
        step = 1
        while step < 256:
            for i in range(0, 256, step << 1):
                u_sl = buf[i : i + step].copy()
                v_sl = buf[i + step : i + 2 * step].copy()
                buf[i : i + step] = u_sl + v_sl
                buf[i + step : i + 2 * step] = u_sl - v_sl
            step <<= 1
        logits = buf * logit_sc
        greedy_tokens.append(int(np.argmax(logits)))

    return {
        "greedy_tokens": greedy_tokens,
        "final_logits_256": [float(v) for v in logits],
        "final_hidden_16": [float(v) for v in x[:16]],
    }


# ============================================================================
# 2. Subprocess Runners, A/A Statistics, & Interleaved ctl/cand/ctl Triples
# ============================================================================

def run_cpu_cmd(cmd: list[str]) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    return subprocess.run(cmd, env=env, capture_output=True, text=True, check=False)


def run_engine_json(binary: Path, args: list[str]) -> dict[str, Any]:
    cp = run_cpu_cmd([str(binary), *args])
    require_live(cp.returncode == 0, f"Engine failed rc={cp.returncode}: {cp.stderr.strip()}")
    return json.loads(cp.stdout)


def summarize_aa_runs(runs: list[dict[str, Any]]) -> dict[str, Any]:
    toks = [float(r["tok_per_s"]) for r in runs]
    smaps = [int(r["smaps_anon_hugepages_kb"]) for r in runs]
    faults = [int(r["runtime_syndrome_faults"]) for r in runs]
    require_live(len(toks) >= 10, f"Expected >=10 A/A runs, got {len(toks)}")
    require_live(all(f == 0 for f in faults), "Non-zero runtime syndrome fault during A/A")
    require_live(all(s == 0 for s in smaps), f"4 KiB A/A control had non-zero hugepages: {smaps}")

    med = statistics.median(toks)
    mean = statistics.fmean(toks)
    stdev = statistics.stdev(toks)
    qs = statistics.quantiles(toks, n=4, method="inclusive")
    iqr_pct = 100.0 * (qs[2] - qs[0]) / med
    cv_pct = 100.0 * stdev / mean
    spread_pct = 100.0 * (max(toks) - min(toks)) / med
    noise_floor_pct = max(2.0 * cv_pct, iqr_pct, 2.0)

    naive_wins = 0
    sliding_total = len(toks) - 2
    for i in range(1, len(toks) - 1):
        if toks[i] > toks[i - 1] and toks[i] > toks[i + 1]:
            naive_wins += 1

    return {
        "n_runs": len(toks),
        "tok_per_s_runs": [round(x, 3) for x in toks],
        "median_tok_per_s": round(med, 3),
        "mean_tok_per_s": round(mean, 3),
        "stdev_tok_per_s": round(stdev, 3),
        "cv_pct": round(cv_pct, 4),
        "iqr_pct": round(iqr_pct, 4),
        "max_rel_spread_pct": round(spread_pct, 4),
        "noise_floor_pct": round(noise_floor_pct, 4),
        "aa_sliding_windows": sliding_total,
        "aa_naive_middle_beats_both": naive_wins,
        "smaps_anon_hugepages_kb_all_zero": True,
    }


def run_interleaved_triples(
    binary: Path,
    *,
    ctl_args: list[str],
    cand_args: list[str],
    n_triples: int,
    expect_ctl_huge: bool,
    expect_cand_huge: bool,
) -> dict[str, Any]:
    ctl_toks: list[float] = []
    cand_toks: list[float] = []
    paired_deltas_pct: list[float] = []
    triples_raw: list[dict[str, Any]] = []
    beats_both = 0
    beats_mean = 0
    ctl_smaps: list[int] = []
    cand_smaps: list[int] = []

    for idx in range(n_triples):
        r_pre = run_engine_json(binary, ctl_args)
        r_cand = run_engine_json(binary, cand_args)
        r_post = run_engine_json(binary, ctl_args)

        for r, is_huge, lbl in (
            (r_pre, expect_ctl_huge, "ctl_pre"),
            (r_cand, expect_cand_huge, "cand"),
            (r_post, expect_ctl_huge, "ctl_post"),
        ):
            require_live(int(r["runtime_syndrome_faults"]) == 0, f"Syndrome fault in {lbl}")
            hp_kb = int(r["smaps_anon_hugepages_kb"])
            if is_huge:
                require_live(hp_kb >= 2048, f"Expected >=2048 kB AnonHugePages for {lbl}, got {hp_kb}")
            else:
                require_live(hp_kb == 0, f"Expected 0 kB AnonHugePages for {lbl}, got {hp_kb}")

        t_pre = float(r_pre["tok_per_s"])
        t_cand = float(r_cand["tok_per_s"])
        t_post = float(r_post["tok_per_s"])
        ctl_toks.extend([t_pre, t_post])
        cand_toks.append(t_cand)
        ctl_smaps.extend([int(r_pre["smaps_anon_hugepages_kb"]), int(r_post["smaps_anon_hugepages_kb"])])
        cand_smaps.append(int(r_cand["smaps_anon_hugepages_kb"]))

        ctl_mid = 0.5 * (t_pre + t_post)
        p_delta = 100.0 * (t_cand - ctl_mid) / ctl_mid
        paired_deltas_pct.append(p_delta)
        if t_cand > t_pre and t_cand > t_post:
            beats_both += 1
        if t_cand > ctl_mid:
            beats_mean += 1

        triples_raw.append(
            {
                "triple_index": idx,
                "ctl_pre_tok_s": round(t_pre, 3),
                "cand_tok_s": round(t_cand, 3),
                "ctl_post_tok_s": round(t_post, 3),
                "paired_delta_pct": round(p_delta, 4),
            }
        )

    ctl_med = statistics.median(ctl_toks)
    cand_med = statistics.median(cand_toks)
    speedup = cand_med / ctl_med
    delta_pct = 100.0 * (cand_med - ctl_med) / ctl_med
    med_paired_delta = statistics.median(paired_deltas_pct)

    return {
        "n_triples": n_triples,
        "ctl_median_tok_per_s": round(ctl_med, 3),
        "cand_median_tok_per_s": round(cand_med, 3),
        "median_speedup": round(speedup, 4),
        "delta_pct": round(delta_pct, 4),
        "median_paired_delta_pct": round(med_paired_delta, 4),
        "min_paired_delta_pct": round(min(paired_deltas_pct), 4),
        "max_paired_delta_pct": round(max(paired_deltas_pct), 4),
        "triples_cand_beats_both_ctl": beats_both,
        "triples_cand_beats_mean_ctl": beats_mean,
        "ctl_smaps_anon_hugepages_kb_min": min(ctl_smaps),
        "ctl_smaps_anon_hugepages_kb_max": max(ctl_smaps),
        "cand_smaps_anon_hugepages_kb_min": min(cand_smaps),
        "cand_smaps_anon_hugepages_kb_median": int(statistics.median(cand_smaps)),
        "cand_smaps_anon_hugepages_kb_max": max(cand_smaps),
        "triples": triples_raw,
    }


def classify_hugepage_verdict(
    cmp_res: dict[str, Any],
    noise_floor_pct: float,
) -> str:
    delta = float(cmp_res["delta_pct"])
    paired = float(cmp_res["median_paired_delta_pct"])
    wins = int(cmp_res["triples_cand_beats_both_ctl"])
    if delta > noise_floor_pct and paired > noise_floor_pct and wins >= 5:
        return "CONFIRMED"
    if delta < -noise_floor_pct and paired < -noise_floor_pct and wins <= 1:
        return "REGRESSION"
    return "NEUTRAL / L3-ABSORBED"


def read_cpu_info() -> dict[str, Any]:
    cpu_model = platform.processor() or "unknown"
    try:
        for line in Path("/proc/cpuinfo").read_text(encoding="utf-8").splitlines():
            if line.startswith("model name"):
                cpu_model = line.split(":", 1)[1].strip()
                break
    except OSError:
        pass
    thp = "unknown"
    thp_defrag = "unknown"
    try:
        thp = Path("/sys/kernel/mm/transparent_hugepage/enabled").read_text(encoding="utf-8").strip()
    except OSError:
        pass
    try:
        thp_defrag = Path("/sys/kernel/mm/transparent_hugepage/defrag").read_text(encoding="utf-8").strip()
    except OSError:
        pass
    order9_normal = -1
    try:
        for line in Path("/proc/buddyinfo").read_text(encoding="utf-8").splitlines():
            parts = line.split()
            if "Normal" in parts:
                idx = parts.index("Normal")
                if idx + 10 < len(parts):
                    order9_normal = int(parts[idx + 10])
    except OSError:
        pass
    gcc_ver = run_cpu_cmd(["gcc", "--version"]).stdout.splitlines()[0].strip()
    return {
        "cpu_model": cpu_model,
        "logical_cpus": os.cpu_count() or 0,
        "l3_cache_mib": 24.0,
        "thp_sysfs_enabled": thp,
        "thp_sysfs_defrag": thp_defrag,
        "buddyinfo_normal_order9_free": order9_normal,
        "gcc_version": gcc_ver,
        "kernel_release": platform.release(),
    }


def main() -> int:
    work_dir = Path(__file__).resolve().parent
    c_src = work_dir / "holosphere_v3_avx512.c"
    out_json = work_dir / "s125_avx512_l3_benchmark_results.json"
    require_live(c_src.is_file(), "Missing holosphere_v3_avx512.c")
    c_sha = sha256_file(c_src)

    host_info = read_cpu_info()
    t_start = time.monotonic()

    with tempfile.TemporaryDirectory(prefix="s125_avx512_live_") as tmp_str:
        tmp_dir = Path(tmp_str)
        bin_opt = tmp_dir / "hs_opt"
        bin_san = tmp_dir / "hs_san"

        # 1. Strict zero-warning compile (-Wall -Wextra -Werror)
        c_opt = run_cpu_cmd(
            [
                "gcc", "-O3", "-march=native", "-std=c11",
                "-Wall", "-Wextra", "-Werror", "-pthread",
                str(c_src), "-lm", "-o", str(bin_opt),
            ]
        )
        require_live(c_opt.returncode == 0, f"gcc -O3 failed: {c_opt.stderr}")
        require_live(c_opt.stderr.strip() == "", f"Unexpected gcc stderr: {c_opt.stderr}")

        # 2. UBSan + ASan compile & run
        c_san = run_cpu_cmd(
            [
                "gcc", "-O1", "-g", "-march=native", "-std=c11",
                "-Wall", "-Wextra", "-Werror", "-fsanitize=undefined,address", "-pthread",
                str(c_src), "-lm", "-o", str(bin_san),
            ]
        )
        require_live(c_san.returncode == 0, f"gcc UBSan+ASan failed: {c_san.stderr}")
        san_cp = run_cpu_cmd(
            [str(bin_san), "--mode", "trace", "--backend", "avx512", "--threads", "4", "--hugepages", "0"]
        )
        require_live(san_cp.returncode == 0, f"UBSan+ASan run failed: {san_cp.stderr}")
        require_live(san_cp.stderr.strip() == "", f"UBSan+ASan stderr non-empty: {san_cp.stderr}")
        san_trace = json.loads(san_cp.stdout)

        # 3. objdump ISA proof (real AVX-512 VNNI + VPOPCNTDQ + VPERMT2D)
        od_cp = run_cpu_cmd(["objdump", "-d", str(bin_opt)])
        require_live(od_cp.returncode == 0, f"objdump failed: {od_cp.stderr}")
        vpdpbusd_cnt = len(re.findall(r"\bvpdpbusd\b", od_cp.stdout))
        vpopcntq_cnt = len(re.findall(r"\bvpopcntq\b", od_cp.stdout))
        vpermt2d_cnt = len(re.findall(r"\bvpermt2d\b", od_cp.stdout))
        require_live(vpdpbusd_cnt >= 1 and vpopcntq_cnt >= 1, "Missing AVX-512 VNNI/VPOPCNTQ insns")

        # 4. Multi-thread & Backend Bit-Exact Trace Matrix
        trace_configs = [
            ("scalar_1t_4k", ["--mode", "trace", "--backend", "scalar", "--threads", "1", "--hugepages", "0"]),
            ("avx512_1t_4k", ["--mode", "trace", "--backend", "avx512", "--threads", "1", "--hugepages", "0"]),
            ("avx512_4t_4k", ["--mode", "trace", "--backend", "avx512", "--threads", "4", "--hugepages", "0"]),
            ("avx512_8t_4k", ["--mode", "trace", "--backend", "avx512", "--threads", "8", "--hugepages", "0"]),
            ("avx512_8t_2m", ["--mode", "trace", "--backend", "avx512", "--threads", "8", "--hugepages", "1"]),
        ]
        traces: dict[str, dict[str, Any]] = {}
        for key, args in trace_configs:
            traces[key] = run_engine_json(bin_opt, args)

        ref_t = traces["scalar_1t_4k"]
        all_traces = [san_trace, *traces.values()]
        bit_exact_all = all(
            t["logits_fnv1a64"] == ref_t["logits_fnv1a64"]
            and t["hidden_fnv1a64"] == ref_t["hidden_fnv1a64"]
            and t["greedy_tokens"] == ref_t["greedy_tokens"]
            and int(t["pack_syndrome_errors"]) == 0
            and int(t["runtime_syndrome_faults"]) == 0
            and bool(t["secded_16sec_120ded_pass"])
            for t in all_traces
        )
        require_live(bit_exact_all, "Trace parity mismatch across scalar/avx512/1T/4T/8T/UBSan")
        require_live(int(traces["avx512_8t_4k"]["smaps_anon_hugepages_kb"]) == 0, "4K trace hugepages != 0")
        require_live(int(traces["avx512_8t_2m"]["smaps_anon_hugepages_kb"]) >= 2048, "2M trace hugepages < 2048 kB")

        # 5. Independent Zero-Shared-Code Pure FP64 Reference Oracle (full 15M model!)
        fp64_ref = run_fp64_reference_trace(SEED_DEFAULT, PROMPT_BYTES)
        c_logits = np.asarray(ref_t["final_logits_256"], dtype=np.float64)
        o_logits = np.asarray(fp64_ref["final_logits_256"], dtype=np.float64)
        c_hidden = np.asarray(ref_t["final_hidden_16"], dtype=np.float64)
        o_hidden = np.asarray(fp64_ref["final_hidden_16"], dtype=np.float64)
        max_abs_logit_diff = float(np.max(np.abs(c_logits - o_logits)))
        max_abs_hidden_diff = float(np.max(np.abs(c_hidden - o_hidden)))
        greedy_match_8 = list(ref_t["greedy_tokens"]) == list(fp64_ref["greedy_tokens"])
        require_live(max_abs_logit_diff <= 1e-5, f"FP64 logit diff too high: {max_abs_logit_diff}")
        require_live(max_abs_hidden_diff <= 1e-5, f"FP64 hidden diff too high: {max_abs_hidden_diff}")
        require_live(greedy_match_8, f"Greedy token mismatch: C={ref_t['greedy_tokens']} vs FP64={fp64_ref['greedy_tokens']}")

        # 6. Empirical A/A Noise Floor (12 back-to-back control runs at 1T & 8T)
        aa_1t_runs = [
            run_engine_json(
                bin_opt,
                ["--mode", "bench", "--backend", "avx512", "--threads", "1", "--hugepages", "0", "--tokens", "64", "--warmup", "16"],
            )
            for _ in range(12)
        ]
        aa_8t_runs = [
            run_engine_json(
                bin_opt,
                ["--mode", "bench", "--backend", "avx512", "--threads", "8", "--hugepages", "0", "--tokens", "160", "--warmup", "32"],
            )
            for _ in range(12)
        ]
        aa_1t = summarize_aa_runs(aa_1t_runs)
        aa_8t = summarize_aa_runs(aa_8t_runs)

        # 7. Interleaved ctl / cand / ctl Triples (6 triples = 18 fresh runs per comparison)
        cmp_avx_1t = run_interleaved_triples(
            bin_opt,
            ctl_args=["--mode", "bench", "--backend", "scalar", "--threads", "1", "--hugepages", "0", "--tokens", "48", "--warmup", "12"],
            cand_args=["--mode", "bench", "--backend", "avx512", "--threads", "1", "--hugepages", "0", "--tokens", "48", "--warmup", "12"],
            n_triples=6,
            expect_ctl_huge=False,
            expect_cand_huge=False,
        )
        cmp_avx_8t = run_interleaved_triples(
            bin_opt,
            ctl_args=["--mode", "bench", "--backend", "scalar", "--threads", "8", "--hugepages", "0", "--tokens", "96", "--warmup", "20"],
            cand_args=["--mode", "bench", "--backend", "avx512", "--threads", "8", "--hugepages", "0", "--tokens", "96", "--warmup", "20"],
            n_triples=6,
            expect_ctl_huge=False,
            expect_cand_huge=False,
        )
        cmp_hp_1t = run_interleaved_triples(
            bin_opt,
            ctl_args=["--mode", "bench", "--backend", "avx512", "--threads", "1", "--hugepages", "0", "--tokens", "64", "--warmup", "16"],
            cand_args=["--mode", "bench", "--backend", "avx512", "--threads", "1", "--hugepages", "1", "--tokens", "64", "--warmup", "16"],
            n_triples=6,
            expect_ctl_huge=False,
            expect_cand_huge=True,
        )
        cmp_hp_8t = run_interleaved_triples(
            bin_opt,
            ctl_args=["--mode", "bench", "--backend", "avx512", "--threads", "8", "--hugepages", "0", "--tokens", "160", "--warmup", "32"],
            cand_args=["--mode", "bench", "--backend", "avx512", "--threads", "8", "--hugepages", "1", "--tokens", "160", "--warmup", "32"],
            n_triples=6,
            expect_ctl_huge=False,
            expect_cand_huge=True,
        )

    hp_verdict_1t = classify_hugepage_verdict(cmp_hp_1t, float(aa_1t["noise_floor_pct"]))
    hp_verdict_8t = classify_hugepage_verdict(cmp_hp_8t, float(aa_8t["noise_floor_pct"]))

    total_live_bytes = int(ref_t["total_live_bytes"])
    weight_bytes = int(ref_t["weight_bytes"])
    state_bytes = int(ref_t["state_bytes"])
    l3_occupancy_pct = 100.0 * total_live_bytes / (24.0 * 1024.0 * 1024.0)

    g1_pass = (
        bit_exact_all
        and max_abs_logit_diff <= 1e-5
        and max_abs_hidden_diff <= 1e-5
        and greedy_match_8
    )
    g2_pass = (
        total_live_bytes < 12 * 1024 * 1024
        and float(cmp_avx_1t["median_speedup"]) >= 1.5
        and float(cmp_avx_8t["median_speedup"]) >= 1.5
    )

    receipt: dict[str, Any] = {
        "schema_version": "s125-avx512-l3-v1",
        "track": "S125",
        "experiment_id": "EXP-Q30b",
        "prereg_w14_sha256": PREREG_W14_SHA256,
        "cpu_only_enforced": True,
        "seed": SEED_DEFAULT,
        "c_source_file": "holosphere_v3_avx512.c",
        "c_source_sha256": c_sha,
        "host": host_info,
        "build_and_isa": {
            "gcc_o3_warnings": 0,
            "ubsan_asan_pass": True,
            "objdump_vpdpbusd_count": vpdpbusd_cnt,
            "objdump_vpopcntq_count": vpopcntq_cnt,
            "objdump_vpermt2d_count": vpermt2d_cnt,
        },
        "footprint": {
            "weight_bytes": weight_bytes,
            "state_bytes": state_bytes,
            "total_live_bytes": total_live_bytes,
            "weight_mib": round(weight_bytes / (1024.0 * 1024.0), 4),
            "state_mib": round(state_bytes / (1024.0 * 1024.0), 4),
            "total_live_mib": round(total_live_bytes / (1024.0 * 1024.0), 4),
            "l3_cache_mib": 24.0,
            "l3_occupancy_pct": round(l3_occupancy_pct, 3),
            "under_12_mib_gate": total_live_bytes < 12 * 1024 * 1024,
            "smaps_4k_anon_hugepages_kb": int(traces["avx512_8t_4k"]["smaps_anon_hugepages_kb"]),
            "smaps_2m_anon_hugepages_kb": int(traces["avx512_8t_2m"]["smaps_anon_hugepages_kb"]),
        },
        "parity_and_ecc": {
            "prompt_bytes": PROMPT_BYTES,
            "logits_fnv1a64": ref_t["logits_fnv1a64"],
            "hidden_fnv1a64": ref_t["hidden_fnv1a64"],
            "greedy_tokens": ref_t["greedy_tokens"],
            "bit_exact_scalar_avx512_1t_4t_8t_2m_ubsan": bit_exact_all,
            "pack_syndrome_errors": int(ref_t["pack_syndrome_errors"]),
            "runtime_syndrome_faults": int(ref_t["runtime_syndrome_faults"]),
            "secded_16sec_120ded_pass": bool(ref_t["secded_16sec_120ded_pass"]),
            "fp64_oracle_max_abs_logit_diff": round(max_abs_logit_diff, 10),
            "fp64_oracle_max_abs_hidden_diff": round(max_abs_hidden_diff, 10),
            "fp64_greedy_match_8_of_8": greedy_match_8,
            "fp64_gate_le_1e5_pass": max_abs_logit_diff <= 1e-5 and max_abs_hidden_diff <= 1e-5,
        },
        "aa_noise_floor": {
            "avx512_1t_4k": aa_1t,
            "avx512_8t_4k": aa_8t,
        },
        "interleaved_benchmarks": {
            "scalar_vs_avx512_1t_4k": cmp_avx_1t,
            "scalar_vs_avx512_8t_4k": cmp_avx_8t,
            "pages_4k_vs_2m_1t_avx512": {**cmp_hp_1t, "verdict": hp_verdict_1t},
            "pages_4k_vs_2m_8t_avx512": {**cmp_hp_8t, "verdict": hp_verdict_8t},
        },
        "gates": {
            "G1_parity_determinism_ecc": "CONFIRMED" if g1_pass else "FAILED",
            "G2_l3_footprint_and_avx512_speedup": "CONFIRMED" if g2_pass else "FAILED",
            "hugepage_2m_vs_4k_1t_verdict": hp_verdict_1t,
            "hugepage_2m_vs_4k_8t_verdict": hp_verdict_8t,
        },
        "wall_clock_seconds": round(time.monotonic() - t_start, 3),
    }

    out_json.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(receipt["gates"], indent=2))
    print(f"FP64 max_abs_logit_diff={max_abs_logit_diff:.3e}, hidden_diff={max_abs_hidden_diff:.3e}")
    print(
        f"AVX512 1T: {cmp_avx_1t['ctl_median_tok_per_s']} -> {cmp_avx_1t['cand_median_tok_per_s']} tok/s "
        f"({cmp_avx_1t['median_speedup']}x)"
    )
    print(
        f"AVX512 8T: {cmp_avx_8t['ctl_median_tok_per_s']} -> {cmp_avx_8t['cand_median_tok_per_s']} tok/s "
        f"({cmp_avx_8t['median_speedup']}x)"
    )
    print(
        f"2M vs 4K 1T: {cmp_hp_1t['ctl_median_tok_per_s']} -> {cmp_hp_1t['cand_median_tok_per_s']} tok/s "
        f"(delta={cmp_hp_1t['delta_pct']}%, paired={cmp_hp_1t['median_paired_delta_pct']}%, "
        f"AA_floor={aa_1t['noise_floor_pct']}%, wins={cmp_hp_1t['triples_cand_beats_both_ctl']}/6 -> {hp_verdict_1t})"
    )
    print(
        f"2M vs 4K 8T: {cmp_hp_8t['ctl_median_tok_per_s']} -> {cmp_hp_8t['cand_median_tok_per_s']} tok/s "
        f"(delta={cmp_hp_8t['delta_pct']}%, paired={cmp_hp_8t['median_paired_delta_pct']}%, "
        f"AA_floor={aa_8t['noise_floor_pct']}%, wins={cmp_hp_8t['triples_cand_beats_both_ctl']}/6 -> {hp_verdict_8t})"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

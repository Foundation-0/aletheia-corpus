"""PhaseAttn v12.0 Neurophysics Utilities (Laws XIII, XIV, XV):
  - Law XIII: Sink-Factored Antipodal BOS Analysis & Commutative Mind Helpers
  - Law XIV:  Emergent Biological V_nope Time-Cell Extraction & Causal Chronology Surgery
  - Law XV:   Riemannian Fisher-Metric Q_nope Cone Projector Export (`PCON` binary format)
              and Pre-Speech Specific-Heat / Spatial Attention Tomography
"""

from __future__ import annotations

import math
import re
import struct
from pathlib import Path
from typing import Any

import numpy as np

from phase_attn.cartridge import (
    GGML_TYPE_F16,
    GGML_TYPE_PHASE_Q2,
    H64,
    ISWASlotState,
    KVCacheBlock,
    dequantize_phase_q2,
    quantize_phase_q2,
)

PCON_MAGIC = 0x50434F4E  # "PCON"


def unpack_keqv_vnope(slot: ISWASlotState, n_head_kv: int = 2) -> list[np.ndarray]:
    """Return list of [N, n_head_kv, 384] float32 primal V_nope tensors across all global K=V layers."""
    base = slot.kv_base
    N = base.cell_count
    is_h64 = (base.n_rot_k == 64)
    out: list[np.ndarray] = []
    for (kt, ks, kd) in base.k_layers:
        hb = ks // n_head_kv
        arr = np.frombuffer(kd, dtype=np.uint8).reshape(N, n_head_kv, hb)
        if kt == GGML_TYPE_F16:
            x = arr.copy().view(np.float16).astype(np.float32)
        elif kt == GGML_TYPE_PHASE_Q2:
            x = dequantize_phase_q2(arr)
        else:
            raise ValueError(f"Unsupported K=V type {kt} for V_nope extraction")
        vn = x[:, :, 128:512]
        if is_h64:
            # Unmix 6 x 64-dim Sylvester H64 blocks back to primal coordinates
            vn = (vn.reshape(N, n_head_kv, 6, 64) @ H64).reshape(N, n_head_kv, 384)
        out.append(vn)
    return out


def extract_time_cell_subspace(
    vnope_layers: list[np.ndarray],
    layer_ids: list[int] | None = None,
    lam: float = 50.0,
    max_samples: int = 4096,
    neuron_r_thresh: float = 0.50,
) -> dict[str, Any]:
    """Extract per-layer logarithmic time-cell ridge directions w_clock and single-neuron correlations."""
    N = vnope_layers[0].shape[0]
    if layer_ids is None:
        layer_ids = [5 + 6 * i for i in range(len(vnope_layers))]
    idx = np.linspace(32, max(33, N - 32), min(max_samples, max(2, N - 64)), dtype=np.int64)
    y = np.log(idx.astype(np.float64))
    yc = y - np.mean(y)
    y_norm = float(np.linalg.norm(yc)) + 1e-12

    layers_out: dict[str, Any] = {}
    for li, vn in enumerate(vnope_layers):
        ly = layer_ids[li]
        n_head_kv = vn.shape[1]
        X = vn[idx].reshape(len(idx), -1).astype(np.float64)  # [M, Hkv*384]
        mu_x = np.mean(X, axis=0, keepdims=True)
        Xc = X - mu_x
        corrs = (Xc.T @ yc) / ((np.linalg.norm(Xc, axis=0) * y_norm) + 1e-12)
        w_ridge = np.linalg.solve(Xc.T @ Xc + lam * np.eye(Xc.shape[1]), Xc.T @ yc)

        # Held-out 50/50 split R^2
        rng = np.random.default_rng(42)
        perm = rng.permutation(len(idx))
        tr, te = perm[: len(idx) // 2], perm[len(idx) // 2 :]
        Xtr, Xte = Xc[tr], Xc[te]
        w_tr = np.linalg.solve(Xtr.T @ Xtr + lam * np.eye(Xtr.shape[1]), Xtr.T @ yc[tr])
        pred = Xte @ w_tr
        r_ho = float(np.corrcoef(pred, yc[te])[0, 1])
        r2_ho = 1.0 - float(np.sum((yc[te] - pred) ** 2) / max(1e-12, float(np.sum((yc[te] - np.mean(yc[te])) ** 2))))

        top_neurons = [
            {"dim": int(d), "head": int(d // 384), "coord": int(d % 384), "r_logpos": round(float(corrs[d]), 4)}
            for d in np.argsort(-np.abs(corrs))
            if abs(float(corrs[d])) >= neuron_r_thresh
        ][:12]

        layers_out[str(ly)] = {
            "layer": ly,
            "n_head_kv": n_head_kv,
            "heldout_r_logpos": round(r_ho, 4),
            "heldout_r2_logpos": round(r2_ho, 4),
            "max_1dim_abs_r": round(float(np.max(np.abs(corrs))), 4),
            "n_time_cells_gt_thresh": len(top_neurons),
            "top_time_cells": top_neurons,
            "w_ridge": w_ridge,
            "mu_x": mu_x.reshape(-1),
            "corrs": corrs,
        }
    return {"n_tokens": N, "layers": layers_out}


def inject_time_cell_chronology(
    slot: ISWASlotState,
    clock_vectors: dict[int, np.ndarray],
    delta_log_pos: float,
    start_cell: int = 1,
    end_cell: int | None = None,
    layer_ids: list[int] | None = None,
    n_head_kv: int = 2,
) -> ISWASlotState:
    """Surgically shift ONLY the V_nope time-cell direction inside [start_cell:end_cell] of a frozen slot.

    Leaves K_rope(128), V_rope_src(128), positions, SWA layers, and tokens 100% untouched!
    Each `clock_vectors[layer_id]` should be the calibrated shift vector [n_head_kv, 384] per +1.0 unit of ln(pos).
    """
    base = slot.kv_base
    N = base.cell_count
    e_idx = N if end_cell is None else min(N, end_cell)
    s_idx = max(0, min(start_cell, e_idx))
    is_h64 = (base.n_rot_k == 64)
    if layer_ids is None:
        layer_ids = [5 + 6 * i for i in range(base.n_layer)]

    new_k_layers = []
    for li, (kt, ks, kd) in enumerate(base.k_layers):
        ly = layer_ids[li]
        if ly not in clock_vectors or abs(delta_log_pos) < 1e-8 or s_idx >= e_idx:
            new_k_layers.append((kt, ks, kd))
            continue

        hb = ks // n_head_kv
        arr = np.frombuffer(kd, dtype=np.uint8).copy().reshape(N, n_head_kv, hb)
        if kt == GGML_TYPE_F16:
            x = arr.view(np.float16).astype(np.float32)
        elif kt == GGML_TYPE_PHASE_Q2:
            x = dequantize_phase_q2(arr)
        else:
            raise ValueError(f"Unsupported type {kt} for time-cell chronology injection")

        vn = x[s_idx:e_idx, :, 128:512]
        if is_h64:
            vn = (vn.reshape(-1, n_head_kv, 6, 64) @ H64).reshape(-1, n_head_kv, 384)

        shift = clock_vectors[ly].reshape(1, n_head_kv, 384).astype(np.float32) * float(delta_log_pos)
        vn_new = vn + shift

        if is_h64:
            vn_new = (vn_new.reshape(-1, n_head_kv, 6, 64) @ H64).reshape(-1, n_head_kv, 384)
        x[s_idx:e_idx, :, 128:512] = vn_new

        if kt == GGML_TYPE_F16:
            out_b = np.ascontiguousarray(x.astype(np.float16)).tobytes()
        else:
            out_b = quantize_phase_q2(x).tobytes()
        new_k_layers.append((kt, ks, out_b))

    new_base = KVCacheBlock(
        n_stream=base.n_stream, cell_count=base.cell_count, pos=base.pos.copy(), seq_ids=base.seq_ids.copy(),
        v_trans=base.v_trans, n_layer=base.n_layer, n_rot_k=base.n_rot_k, n_rot_v=base.n_rot_v,
        k_layers=new_k_layers, v_layers=list(base.v_layers),
    )
    return ISWASlotState(slot.magic, slot.version, list(slot.tokens), new_base, slot.kv_swa)


def export_q_cone_projector(
    slot: ISWASlotState,
    out_path: str | Path,
    rank: int = 16,
    mode: str = "top_pc",
    layer_ids: list[int] | None = None,
    n_head_kv: int = 2,
    max_samples: int = 4096,
) -> dict[str, Any]:
    """Build unsupervised Riemannian Q_nope cone delta D[h, 384, 384] and write PCON binary for Engine v12.0.

    Engine applies M = I - gamma * D strictly to Q_nope(384) (so stored V_nope values remain 100% untouched!):
      - mode="top_pc":    D = U_r @ U_r^T (orthogonal projection onto top-r background anisotropy PCs)
      - mode="fisher":    D = I - c * (Sigma_bg + reg * I)^(-1), trace-normalized so mean eigenvalue of M(gamma=1) == 1
      - mode="time_only": D = u_clock @ u_clock^T (rank-1 projection removing ONLY the V_nope logarithmic time clock)
    """
    vn_layers = unpack_keqv_vnope(slot, n_head_kv=n_head_kv)
    N = vn_layers[0].shape[0]
    if layer_ids is None:
        layer_ids = [5 + 6 * i for i in range(len(vn_layers))]

    idx = np.linspace(32, max(33, N - 32), min(max_samples, max(2, N - 64)), dtype=np.int64)
    y_log = np.log(idx.astype(np.float64))
    y_log_c = y_log - np.mean(y_log)

    out_buf = bytearray()
    out_buf += struct.pack("<III", PCON_MAGIC, len(vn_layers), 384)
    stats: dict[str, Any] = {"mode": mode, "rank": rank, "n_layers": len(vn_layers), "layers": {}}

    for li, vn in enumerate(vn_layers):
        ly = layer_ids[li]
        out_buf += struct.pack("<iI", int(ly), int(n_head_kv))
        layer_info: list[dict[str, float]] = []
        for h in range(n_head_kv):
            X = vn[idx, h, :].astype(np.float64)  # [M, 384]
            mu = np.mean(X, axis=0, keepdims=True)
            Xc = X - mu
            _, S, Vt = np.linalg.svd(Xc / math.sqrt(len(idx)), full_matrices=False)
            evals = S ** 2
            eff_rank = float((np.sum(evals) ** 2) / max(1e-12, float(np.sum(evals ** 2))))
            if mode == "top_pc":
                r_use = min(rank, Vt.shape[0])
                U = Vt[:r_use]  # [r, 384]
                D = (U.T @ U).astype(np.float32)
            elif mode == "fisher":
                reg = float(np.median(evals)) * 1.0
                inv_e = 1.0 / (evals + reg)
                # Trace-normalize W_fisher so mean eigenvalue == 1.0 (preserves logit scale!)
                inv_e = inv_e * (384.0 / float(np.sum(inv_e)))
                W = (Vt.T * inv_e[None, :]) @ Vt
                D = (np.eye(384, dtype=np.float64) - W).astype(np.float32)
            elif mode == "time_only":
                # Rank-1 unit vector pointing along the linear time-clock regression slope in head h
                w = np.linalg.solve(Xc.T @ Xc + 25.0 * np.eye(384), Xc.T @ y_log_c)
                u = w / (float(np.linalg.norm(w)) + 1e-12)
                D = np.outer(u, u).astype(np.float32)
            else:
                raise ValueError(f"Unknown cone projector mode: {mode}")

            # Symmetrize explicitly
            D = 0.5 * (D + D.T)
            out_buf += np.ascontiguousarray(D, dtype="<f4").tobytes()
            layer_info.append({"head": h, "eff_rank_384": round(eff_rank, 2), "top1_var_frac": round(float(evals[0] / np.sum(evals)), 4)})
        stats["layers"][str(ly)] = layer_info

    p = Path(out_path)
    p.parent.mkdir(parents=True, exist_ok=True)
    p.write_bytes(bytes(out_buf))
    stats["out_path"] = str(p)
    stats["bytes"] = len(out_buf)
    return stats


def compute_specific_heat_and_spatial_tomography(
    records: list[dict[str, Any]],
    step_index: int = 0,
    delta_beta: float = 0.10,
) -> dict[str, Any]:
    """Compute pre-speech Attention Specific Heat C_V and multi-sector Spatial Tomography from NDJSON logs."""
    lse_steps = sorted({int(r.get("step", 0)) for r in records if r.get("kind") == "lse"})
    if not lse_steps or step_index >= len(lse_steps):
        return {}
    tstep = lse_steps[step_index]

    cv_lo: dict[int, np.ndarray] = {}
    cv_mid: dict[int, np.ndarray] = {}
    cv_hi: dict[int, np.ndarray] = {}
    sectors: dict[int, dict[int, np.ndarray]] = {}  # layer -> sector_idx -> vals[Hq]

    for rec in records:
        if rec.get("kind") != "lse" or int(rec.get("step", -1)) != tstep:
            continue
        name = str(rec.get("name", ""))
        vals = np.asarray(rec.get("vals", []), dtype=np.float64)
        if vals.size == 0:
            continue
        m_lo = re.match(r"^phase_lse_cv_lo_l(\d+)$", name)
        m_hi = re.match(r"^phase_lse_cv_hi_l(\d+)$", name)
        m_mid = re.match(r"^phase_lse_a_raw_l(\d+)$", name)
        m_sec = re.match(r"^phase_lse_cart(\d+)_raw_l(\d+)$", name)
        if m_lo:
            cv_lo[int(m_lo.group(1))] = vals
        elif m_hi:
            cv_hi[int(m_hi.group(1))] = vals
        elif m_mid:
            cv_mid[int(m_mid.group(1))] = vals
        elif m_sec:
            sectors.setdefault(int(m_sec.group(2)), {})[int(m_sec.group(1))] = vals

    out: dict[str, Any] = {"step": tstep, "cv_by_layer": {}, "spatial_by_layer": {}}
    all_cv: list[float] = []
    for ly in sorted(set(cv_lo.keys()) & set(cv_mid.keys()) & set(cv_hi.keys())):
        cv_heads = (cv_hi[ly] - 2.0 * cv_mid[ly] + cv_lo[ly]) / (delta_beta * delta_beta)
        mean_cv = float(np.mean(cv_heads))
        max_cv = float(np.max(cv_heads))
        all_cv.append(mean_cv)
        out["cv_by_layer"][str(ly)] = {"cv_mean": round(mean_cv, 5), "cv_max": round(max_cv, 5)}
    if all_cv:
        out["global_cv_mean"] = round(float(np.mean(all_cv)), 5)

    all_h: list[float] = []
    all_m12: list[float] = []
    all_dist: list[float] = []
    for ly in sorted(sectors.keys()):
        smap = sectors[ly]
        s_ids = sorted(smap.keys())
        if len(s_ids) < 2:
            continue
        # Exclude sector 0 if caller factored out BOS anchor? Caller decides; compute across all logged sectors
        mat = np.stack([smap[sid] for sid in s_ids], axis=0)  # [S, Hq]
        # Per-head softmax across sectors -> spatial attention entropy & top-1 minus top-2 margin!
        m_max = np.max(mat, axis=0, keepdims=True)
        ex = np.exp(mat - m_max)
        p = ex / np.sum(ex, axis=0, keepdims=True)
        ent = -np.sum(p * np.log(np.clip(p, 1e-12, 1.0)), axis=0)  # [Hq]
        order = np.argsort(-mat, axis=0)
        top1 = mat[order[0], np.arange(mat.shape[1])]
        top2 = mat[order[1], np.arange(mat.shape[1])]
        m12 = top1 - top2
        dist12 = np.abs(order[0] - order[1]).astype(np.float64)
        out["spatial_by_layer"][str(ly)] = {
            "n_sectors": len(s_ids),
            "spatial_H_mean": round(float(np.mean(ent)), 5),
            "spatial_H_min": round(float(np.min(ent)), 5),
            "margin_12_mean": round(float(np.mean(m12)), 5),
            "margin_12_max": round(float(np.max(m12)), 5),
            "top2_dist_mean": round(float(np.mean(dist12)), 4),
        }
        all_h.append(float(np.mean(ent)))
        all_m12.append(float(np.mean(m12)))
        all_dist.append(float(np.mean(dist12)))
    if all_h:
        out["global_spatial_H_mean"] = round(float(np.mean(all_h)), 5)
        out["global_margin_12_mean"] = round(float(np.mean(all_m12)), 5)
        out["global_top2_dist_mean"] = round(float(np.mean(all_dist)), 4)
    return out

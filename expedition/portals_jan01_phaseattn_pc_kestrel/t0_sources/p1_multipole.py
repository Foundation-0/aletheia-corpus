"""PhaseAttn v10.0 Law X: Thermodynamic Fast Multipole Attention & L4 Sleep Consolidation.

Implements 2-moment hierarchical multipole block summaries (centroid k_bar, residual radius r_B,
isotropic variance sigma_B^2, value mean v_bar) for:
  1. Sub-quadratic O(N log N) Fast Multipole Attention routing (comparing 2-moment thermodynamic
     upper-bound / free-energy routing against naive 1-moment mean-only pooling and exact O(N^2) oracle).
  2. Offline L4 "Sleep" Consolidation: compressing an episodic archive by 2x-4x in token count by
     merging low-free-energy routine blocks into 2-moment multipole crystals while protecting
     high-surprise / outlier needle tokens verbatim (curing Falsification X4 blind eviction!).
"""

from __future__ import annotations

import math
from dataclasses import dataclass
from typing import Any

import numpy as np


@dataclass
class MultipoleArchive:
    """2-moment hierarchical multipole index over archived keys/values."""
    block_size: int
    n_tokens: int
    k_mean: np.ndarray       # [Hkv, n_blk, D]
    v_mean: np.ndarray       # [Hkv, n_blk, Dv]
    k_radius: np.ndarray     # [Hkv, n_blk] max ||k_j - k_mean||_2
    k_var: np.ndarray        # [Hkv, n_blk] mean (||k_j - k_mean||_2^2) / D
    block_counts: np.ndarray # [n_blk]


def build_multipole_archive(k: np.ndarray, v: np.ndarray, block_size: int = 64) -> MultipoleArchive:
    """Build exact 2-moment multipole block summaries from archived K [Hkv, T, D] and V [Hkv, T, Dv]."""
    assert k.ndim == 3 and v.ndim == 3 and k.shape[:2] == v.shape[:2]
    hkv, T, D = k.shape
    Dv = v.shape[-1]
    n_blk = (T + block_size - 1) // block_size
    k_mean = np.zeros((hkv, n_blk, D), dtype=np.float32)
    v_mean = np.zeros((hkv, n_blk, Dv), dtype=np.float32)
    k_radius = np.zeros((hkv, n_blk), dtype=np.float32)
    k_var = np.zeros((hkv, n_blk), dtype=np.float32)
    counts = np.zeros((n_blk,), dtype=np.int32)

    for bi in range(n_blk):
        s = bi * block_size
        e = min(T, s + block_size)
        counts[bi] = e - s
        kb = k[:, s:e, :].astype(np.float32)
        vb = v[:, s:e, :].astype(np.float32)
        mu_k = np.mean(kb, axis=1)  # [Hkv, D]
        mu_v = np.mean(vb, axis=1)
        diff = kb - mu_k[:, None, :]
        dist2 = np.sum(diff * diff, axis=-1)  # [Hkv, cnt]
        k_mean[:, bi, :] = mu_k
        v_mean[:, bi, :] = mu_v
        k_radius[:, bi] = np.sqrt(np.max(dist2, axis=-1))
        k_var[:, bi] = np.mean(dist2, axis=-1) / float(D)

    return MultipoleArchive(
        block_size=block_size,
        n_tokens=T,
        k_mean=k_mean,
        v_mean=v_mean,
        k_radius=k_radius,
        k_var=k_var,
        block_counts=counts,
    )


def multipole_attention(
    q: np.ndarray,
    k: np.ndarray,
    v: np.ndarray,
    archive: MultipoleArchive,
    scale: float,
    top_blocks: int = 16,
    routing_mode: str = "thermodynamic_2m",
    recent_exact_blocks: int = 2,
) -> tuple[np.ndarray, dict[str, Any]]:
    """Compute exact-near + Fast Multipole far attention for query q [Hq, D].

    routing_mode:
      - "exact_oracle":     Full O(N) exact attention over all tokens
      - "naive_1m":         Route top_blocks using ONLY 1st-moment q^T k_mean (negative control!)
      - "thermodynamic_2m": Route top_blocks using Law X 2-moment upper-bound + free-energy score
                            U(q,B) = scale * (q^T k_mean + ||q|| * r_B) and approximate unexpanded
                            far-field blocks with their 2-moment free energy
                            F(q,B) = ln(|B|) + scale * q^T k_mean + 0.5 * scale^2 * sigma_B^2 * ||q||^2!
    """
    hq, D = q.shape
    hkv, T, _ = k.shape
    gqa = hq // hkv
    Dv = v.shape[-1]
    out = np.zeros((hq, Dv), dtype=np.float32)

    if routing_mode == "exact_oracle":
        for h in range(hq):
            kv_h = h // gqa
            logits = (k[kv_h] @ q[h]) * scale
            m = float(np.max(logits))
            w = np.exp(logits - m)
            out[h] = (w[:, None] * v[kv_h]).sum(axis=0) / float(np.sum(w))
        return out, {"expanded_frac": 1.0, "routing_mode": routing_mode}

    n_blk = archive.k_mean.shape[1]
    k_sel = min(n_blk, max(1, top_blocks))
    ln_cnt = np.log(archive.block_counts.astype(np.float32))
    total_exp = 0

    for h in range(hq):
        kv_h = h // gqa
        qh = q[h].astype(np.float32)
        q_norm = float(np.linalg.norm(qh))
        mean_dots = (archive.k_mean[kv_h] @ qh) * scale  # [n_blk]

        if routing_mode == "naive_1m":
            scores = mean_dots
        elif routing_mode == "free_energy_2m":
            # Exact Law IV/X 2-moment cumulant score: avoids sqrt(D) Cauchy-Schwarz blowup in D=512!
            scores = mean_dots + 0.5 * (scale * scale) * (q_norm * q_norm) * archive.k_var[kv_h]
        elif routing_mode == "thermodynamic_2m":
            # Cauchy-Schwarz upper bound on max token logit inside block B (exact in low D, loose by sqrt(D) in D=512)
            scores = mean_dots + (scale * q_norm) * archive.k_radius[kv_h]
        else:
            raise ValueError(f"Unknown routing_mode: {routing_mode}")

        # Always keep the most recent `recent_exact_blocks` (L1/L2 near-field) exact
        forced = set(range(max(0, n_blk - recent_exact_blocks), n_blk))
        order = np.argsort(-scores)
        chosen: list[int] = list(forced)
        for bi in order.tolist():
            if len(chosen) >= k_sel:
                break
            if bi not in forced:
                chosen.append(bi)
        chosen_set = set(chosen)
        total_exp += len(chosen_set)

        # 1. Exact attention over expanded high-free-energy blocks
        tok_idxs: list[int] = []
        for bi in sorted(chosen_set):
            s = bi * archive.block_size
            e = min(T, s + archive.block_size)
            tok_idxs.extend(range(s, e))
        idx_arr = np.asarray(tok_idxs, dtype=np.int64)
        logits_ex = (k[kv_h, idx_arr] @ qh) * scale
        m_ex = float(np.max(logits_ex))
        w_ex = np.exp(logits_ex - m_ex)
        z_ex = float(np.sum(w_ex))
        lse_ex = m_ex + math.log(max(1e-30, z_ex))
        o_ex = (w_ex[:, None] * v[kv_h, idx_arr]).sum(axis=0) / max(1e-30, z_ex)

        # 2. Far-field coarse multipole remainder via 2-moment Free Energy F(q, B)
        rem_blks = [bi for bi in range(n_blk) if bi not in chosen_set]
        if rem_blks:
            rb = np.asarray(rem_blks, dtype=np.int64)
            if routing_mode == "thermodynamic_2m":
                f_rem = ln_cnt[rb] + mean_dots[rb] + 0.5 * (scale * scale) * (q_norm * q_norm) * archive.k_var[kv_h, rb]
            else:
                f_rem = ln_cnt[rb] + mean_dots[rb]
            m_r = float(np.max(f_rem))
            w_r = np.exp(f_rem - m_r)
            z_r = float(np.sum(w_r))
            lse_r = m_r + math.log(max(1e-30, z_r))
            o_r = (w_r[:, None] * archive.v_mean[kv_h, rb]).sum(axis=0) / max(1e-30, z_r)

            # Exact online-softmax LSE merge of Exact Near+High-FE and Coarse Far-Field!
            m_tot = max(lse_ex, lse_r)
            ae = math.exp(lse_ex - m_tot)
            ar = math.exp(lse_r - m_tot)
            out[h] = (ae * o_ex + ar * o_r) / (ae + ar)
        else:
            out[h] = o_ex

    return out, {
        "expanded_frac": round(total_exp / float(max(1, hq * n_blk)), 4),
        "routing_mode": routing_mode,
    }


def consolidate_l4_sleep(
    k: np.ndarray,
    v: np.ndarray,
    keep_exact_frac: float = 0.15,
    block_size: int = 16,
    sink_tokens: int = 4,
) -> dict[str, Any]:
    """Offline L4 'Sleep' Consolidation (curing X4 blind token eviction).

    Separates tokens into:
      1. Protected sinks + high-surprise outlier tokens (largest local deviation ||k_j - k_block_mean||_2)
         kept 100% verbatim.
      2. Routine low-surprise tokens merged into weighted 2-moment multipole crystals
         (k_mean, v_mean, var_k, count), cutting total memory cells by 2x-4x WITHOUT losing needles!
    """
    hkv, T, D = k.shape
    Dv = v.shape[-1]
    n_blk = (T + block_size - 1) // block_size
    keep_mask = np.zeros(T, dtype=bool)
    keep_mask[: min(sink_tokens, T)] = True

    # Score every token by its max-over-heads local novelty ||k_j - k_block_mean||_2
    novelty = np.zeros(T, dtype=np.float32)
    for bi in range(n_blk):
        s = bi * block_size
        e = min(T, s + block_size)
        kb = k[:, s:e, :].astype(np.float32)
        mu = np.mean(kb, axis=1, keepdims=True)
        dev = np.linalg.norm(kb - mu, axis=-1)  # [Hkv, cnt]
        novelty[s:e] = np.max(dev, axis=0)

    n_keep = max(sink_tokens, int(round(keep_exact_frac * T)))
    top_idx = np.argsort(-novelty)[:n_keep]
    keep_mask[top_idx] = True

    # Build consolidated memory: exact tokens (count=1, var=0) + merged routine block crystals!
    k_out_list: list[np.ndarray] = []
    v_out_list: list[np.ndarray] = []
    var_out_list: list[np.ndarray] = []
    cnt_out_list: list[int] = []
    kept_positions: list[int] = []

    exact_idx = np.where(keep_mask)[0]
    for ti in exact_idx.tolist():
        k_out_list.append(k[:, ti, :].astype(np.float32))
        v_out_list.append(v[:, ti, :].astype(np.float32))
        var_out_list.append(np.zeros((hkv,), dtype=np.float32))
        cnt_out_list.append(1)
        kept_positions.append(ti)

    for bi in range(n_blk):
        s = bi * block_size
        e = min(T, s + block_size)
        routine_idx = [ti for ti in range(s, e) if not keep_mask[ti]]
        if not routine_idx:
            continue
        ri = np.asarray(routine_idx, dtype=np.int64)
        kb = k[:, ri, :].astype(np.float32)
        vb = v[:, ri, :].astype(np.float32)
        mu_k = np.mean(kb, axis=1)
        mu_v = np.mean(vb, axis=1)
        diff = kb - mu_k[:, None, :]
        var_k = np.mean(np.sum(diff * diff, axis=-1), axis=-1) / float(D)
        k_out_list.append(mu_k)
        v_out_list.append(mu_v)
        var_out_list.append(var_k)
        cnt_out_list.append(len(routine_idx))

    k_c = np.stack(k_out_list, axis=1)      # [Hkv, M, D]
    v_c = np.stack(v_out_list, axis=1)      # [Hkv, M, Dv]
    var_c = np.stack(var_out_list, axis=1)  # [Hkv, M]
    cnt_c = np.asarray(cnt_out_list, dtype=np.float32)  # [M]

    return {
        "k_consolidated": k_c,
        "v_consolidated": v_c,
        "var_consolidated": var_c,
        "counts": cnt_c,
        "kept_exact_positions": kept_positions,
        "original_tokens": T,
        "consolidated_cells": int(k_c.shape[1]),
        "token_compression_x": round(float(T) / max(1.0, float(k_c.shape[1])), 3),
    }


def attend_l4_consolidated(q: np.ndarray, l4: dict[str, Any], scale: float) -> np.ndarray:
    """Exact 2-moment thermodynamic attention over an L4 Sleep-consolidated memory."""
    k_c = l4["k_consolidated"]
    v_c = l4["v_consolidated"]
    var_c = l4["var_consolidated"]
    ln_cnt = np.log(l4["counts"])
    hq, _ = q.shape
    hkv = k_c.shape[0]
    gqa = hq // hkv
    out = np.zeros((hq, v_c.shape[-1]), dtype=np.float32)
    for h in range(hq):
        kv_h = h // gqa
        qh = q[h].astype(np.float32)
        q_norm2 = float(np.dot(qh, qh))
        logits = ln_cnt + (k_c[kv_h] @ qh) * scale + 0.5 * (scale * scale) * q_norm2 * var_c[kv_h]
        m = float(np.max(logits))
        w = np.exp(logits - m)
        out[h] = (w[:, None] * v_c[kv_h]).sum(axis=0) / float(np.sum(w))
    return out

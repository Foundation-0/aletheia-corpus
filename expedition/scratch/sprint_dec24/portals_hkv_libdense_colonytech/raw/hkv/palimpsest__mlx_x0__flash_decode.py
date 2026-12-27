"""Single-dispatch Fused Metal FlashDecoding kernel for PALIMPSEST-LM (int8 L2/L4 + bf16 L0/L1).

Eliminates:
  - Per-KV-group Python loops during C=1 autoregressive decode
  - Float32 dequantization buffer allocations for int8 L1_med / L2_ep / L2_hh / L4
  - Per-token mx.concatenate copies of L0 U L2 U L4 U L1_med U L1_hot U current

Architecture:
  - One threadgroup of 256 threads (8 SIMD warps of 32 lanes) per query head h in [0..H-1].
  - Each SIMD lane pins VEC = DK/32 elements of q[h] and online-softmax accumulator acc in
    registers. All 8 warps split the token dimension across L0 (bf16), L1_hot (bf16),
    current token (bf16), L1_med (int8 + fp16 scale), packed heterogeneous L2 (int8 + fp16
    scale), and optional demand-paged L4 cold blocks (int8 + fp16 scale) with ZERO barriers
    inside token loops.
  - Only ONE threadgroup barrier at the end to merge the 8 warps' (m, l, acc) states.
"""

from __future__ import annotations

from typing import Optional

import mlx.core as mx

_FLASH_DECODE_INT8_SRC = r"""
    constexpr uint N_WARPS = 8u;
    constexpr uint VEC = DK / 32u;

    uint tid = thread_position_in_threadgroup.x;
    uint h = threadgroup_position_in_grid.y;
    uint lane = tid & 31u;
    uint warp_id = tid >> 5u;
    uint g = h / N_REP;

    int n_sk = meta[0];
    int n_rg = meta[1];
    int n_med = meta[2];
    int dedupe_cut = meta[3];
    int sink_min_pos = meta[4];
    int sink_stride = meta[5];
    int ring_stride = meta[6];
    int med_stride = meta[7];

    float inv_sqrt_d = rsqrt(float(DK));
    uint d_off = lane * VEC;

    float qv[VEC];
    float acc[VEC];
    for (uint k = 0u; k < VEC; ++k) {
        qv[k] = q[h * DK + d_off + k] * inv_sqrt_d;
        acc[k] = 0.0f;
    }

    float m_i = -1e30f;
    float l_i = 0.0f;

    // 1. Current token (always valid; handled by warp 0)
    if (warp_id == 0u) {
        uint base = g * DK + d_off;
        float part = 0.0f;
        for (uint k = 0u; k < VEC; ++k) {
            part += qv[k] * float(k_curr[base + k]);
        }
        float score = simd_sum(part);
        m_i = score;
        l_i = 1.0f;
        for (uint k = 0u; k < VEC; ++k) {
            acc[k] = float(v_curr[base + k]);
        }
    }

    // 2. L0 Sinks (bfloat16, valid if p < n_sk && p < dedupe_cut)
    int sk_lim = (n_sk < dedupe_cut) ? n_sk : dedupe_cut;
    if (sk_lim > 0) {
        uint sk_g_base = g * uint(sink_stride) * DK + d_off;
        for (int p = int(warp_id); p < sk_lim; p += int(N_WARPS)) {
            uint off = sk_g_base + uint(p) * DK;
            float part = 0.0f;
            for (uint k = 0u; k < VEC; ++k) {
                part += qv[k] * float(sink_k[off + k]);
            }
            float score = simd_sum(part);
            if (score > m_i) {
                float alpha = (l_i > 0.0f) ? exp(m_i - score) : 0.0f;
                l_i = l_i * alpha + 1.0f;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] = acc[k] * alpha + float(sink_v[off + k]);
                }
                m_i = score;
            } else {
                float beta = exp(score - m_i);
                l_i += beta;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] += float(sink_v[off + k]) * beta;
                }
            }
        }
    }

    // 3. L1_hot Ring (bfloat16, all n_rg entries strictly in [dedupe_cut .. t0-1])
    if (n_rg > 0) {
        uint rg_g_base = g * uint(ring_stride) * DK + d_off;
        for (int p = int(warp_id); p < n_rg; p += int(N_WARPS)) {
            uint off = rg_g_base + uint(p) * DK;
            float part = 0.0f;
            for (uint k = 0u; k < VEC; ++k) {
                part += qv[k] * float(ring_k[off + k]);
            }
            float score = simd_sum(part);
            if (score > m_i) {
                float alpha = (l_i > 0.0f) ? exp(m_i - score) : 0.0f;
                l_i = l_i * alpha + 1.0f;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] = acc[k] * alpha + float(ring_v[off + k]);
                }
                m_i = score;
            } else {
                float beta = exp(score - m_i);
                l_i += beta;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] += float(ring_v[off + k]) * beta;
                }
            }
        }
    }

    // 4. L1_med FIFO Ring (per-token int8 + fp16 scale, all n_med entries strictly valid)
    if (n_med > 0) {
        uint med_g_tok = g * uint(med_stride);
        uint med_g_base = med_g_tok * DK + d_off;
        for (int p = int(warp_id); p < n_med; p += int(N_WARPS)) {
            uint off = med_g_base + uint(p) * DK;
            float ks = float(med_ks[med_g_tok + uint(p)]);
            float part = 0.0f;
            for (uint k = 0u; k < VEC; ++k) {
                part += qv[k] * float(med_k[off + k]);
            }
            float score = simd_sum(part) * ks;
            float vs = float(med_vs[med_g_tok + uint(p)]);
            if (score > m_i) {
                float alpha = (l_i > 0.0f) ? exp(m_i - score) : 0.0f;
                l_i = l_i * alpha + 1.0f;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] = acc[k] * alpha + float(med_v[off + k]) * vs;
                }
                m_i = score;
            } else {
                float beta = exp(score - m_i);
                l_i += beta;
                float wb = vs * beta;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] += float(med_v[off + k]) * wb;
                }
            }
        }
    }

    // 5. Packed Heterogeneous L2 (L2_ep U L2_hh, per-token int8 + fp16 scale)
    int l2_start = l2_off[g];
    int l2_end = l2_off[g + 1u];
    for (int p = l2_start + int(warp_id); p < l2_end; p += int(N_WARPS)) {
        int pos_p = l2_pos[p];
        if (pos_p >= sink_min_pos && pos_p < dedupe_cut) {
            uint off = uint(p) * DK + d_off;
            float ks = float(l2_ks[p]);
            float part = 0.0f;
            for (uint k = 0u; k < VEC; ++k) {
                part += qv[k] * float(l2_k[off + k]);
            }
            float score = simd_sum(part) * ks;
            float vs = float(l2_vs[p]);
            if (score > m_i) {
                float alpha = (l_i > 0.0f) ? exp(m_i - score) : 0.0f;
                l_i = l_i * alpha + 1.0f;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] = acc[k] * alpha + float(l2_v[off + k]) * vs;
                }
                m_i = score;
            } else {
                float beta = exp(score - m_i);
                l_i += beta;
                float wb = vs * beta;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] += float(l2_v[off + k]) * wb;
                }
            }
        }
    }

    // 6. Optional Demand-Paged L4 Cold Pages (0 iterations when L4 is disabled)
    int l4_start = l4_off[g];
    int l4_end = l4_off[g + 1u];
    for (int p = l4_start + int(warp_id); p < l4_end; p += int(N_WARPS)) {
        int pos_p = l4_pos[p];
        if (pos_p >= sink_min_pos && pos_p < dedupe_cut) {
            uint off = uint(p) * DK + d_off;
            float ks = float(l4_ks[p]);
            float part = 0.0f;
            for (uint k = 0u; k < VEC; ++k) {
                part += qv[k] * float(l4_k[off + k]);
            }
            float score = simd_sum(part) * ks;
            float vs = float(l4_vs[p]);
            if (score > m_i) {
                float alpha = (l_i > 0.0f) ? exp(m_i - score) : 0.0f;
                l_i = l_i * alpha + 1.0f;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] = acc[k] * alpha + float(l4_v[off + k]) * vs;
                }
                m_i = score;
            } else {
                float beta = exp(score - m_i);
                l_i += beta;
                float wb = vs * beta;
                for (uint k = 0u; k < VEC; ++k) {
                    acc[k] += float(l4_v[off + k]) * wb;
                }
            }
        }
    }

    // Final 8-warp reduction (single threadgroup barrier)
    threadgroup float smem_m[N_WARPS];
    threadgroup float smem_l[N_WARPS];
    threadgroup float smem_acc[N_WARPS * DK];

    if (lane == 0u) {
        smem_m[warp_id] = m_i;
        smem_l[warp_id] = l_i;
    }
    for (uint k = 0u; k < VEC; ++k) {
        smem_acc[warp_id * DK + d_off + k] = acc[k];
    }
    threadgroup_barrier(mem_flags::mem_threadgroup);

    if (warp_id == 0u) {
        float m_glob = -1e30f;
        for (uint w = 0u; w < N_WARPS; ++w) {
            if (smem_l[w] > 0.0f && smem_m[w] > m_glob) {
                m_glob = smem_m[w];
            }
        }
        float l_glob = 0.0f;
        float out_v[VEC];
        for (uint k = 0u; k < VEC; ++k) out_v[k] = 0.0f;

        for (uint w = 0u; w < N_WARPS; ++w) {
            float lw = smem_l[w];
            if (lw > 0.0f) {
                float ws = exp(smem_m[w] - m_glob);
                l_glob += lw * ws;
                uint w_off = w * DK + d_off;
                for (uint k = 0u; k < VEC; ++k) {
                    out_v[k] += smem_acc[w_off + k] * ws;
                }
            }
        }
        float inv_l = 1.0f / max(l_glob, 1e-12f);
        uint o_off = h * DK + d_off;
        for (uint k = 0u; k < VEC; ++k) {
            out[o_off + k] = out_v[k] * inv_l;
        }
    }
"""

_FLASH_DECODE_INT8_KERNEL = mx.fast.metal_kernel(
    name="palimpsest_flash_decode_int8_v2",
    input_names=(
        "q",
        "sink_k", "sink_v",
        "ring_k", "ring_v",
        "k_curr", "v_curr",
        "med_k", "med_v", "med_ks", "med_vs",
        "l2_k", "l2_v", "l2_ks", "l2_vs", "l2_pos", "l2_off",
        "l4_k", "l4_v", "l4_ks", "l4_vs", "l4_pos", "l4_off",
        "meta",
    ),
    output_names=("out",),
    source=_FLASH_DECODE_INT8_SRC,
    ensure_row_contiguous=True,
)

# Reusable tiny dummy arrays (zero extra allocations when a tier is empty)
_DUMMY_CACHE: dict[tuple[int, int], tuple] = {}


def _get_dummies(G: int, DK: int) -> tuple:
    key = (G, DK)
    if key not in _DUMMY_CACHE:
        _DUMMY_CACHE[key] = (
            mx.zeros((G, 1, DK), dtype=mx.bfloat16),  # ring/sink bf16
            mx.zeros((G, 1, DK), dtype=mx.int8),      # med int8
            mx.ones((G, 1), dtype=mx.float16),        # med scale
            mx.zeros((1, DK), dtype=mx.int8),         # l2/l4 int8
            mx.ones((1,), dtype=mx.float16),          # l2/l4 scale
            mx.full((1,), -1, dtype=mx.int32),        # l2/l4 pos
            mx.zeros((G + 1,), dtype=mx.int32),       # empty off
        )
    return _DUMMY_CACHE[key]


def flash_decode_int8_metal(
    q: mx.array,          # (H, D) float32
    sink_k: mx.array,     # (G, SINK_STRIDE, D) bfloat16
    sink_v: mx.array,     # (G, SINK_STRIDE, D) bfloat16
    ring_k: mx.array,     # (G, RG_STRIDE, D) bfloat16
    ring_v: mx.array,     # (G, RG_STRIDE, D) bfloat16
    k_curr: mx.array,     # (G, D) bfloat16
    v_curr: mx.array,     # (G, D) bfloat16
    med_k: mx.array,      # (G, MED_STRIDE, D) int8
    med_v: mx.array,      # (G, MED_STRIDE, D) int8
    med_ks: mx.array,     # (G, MED_STRIDE) float16
    med_vs: mx.array,     # (G, MED_STRIDE) float16
    l2_k: mx.array,       # (SUM_L2, D) int8
    l2_v: mx.array,       # (SUM_L2, D) int8
    l2_ks: mx.array,      # (SUM_L2,) float16
    l2_vs: mx.array,      # (SUM_L2,) float16
    l2_pos: mx.array,     # (SUM_L2,) int32
    l2_off: mx.array,     # (G + 1,) int32
    n_sk: int,
    n_rg: int,
    n_med: int,
    dedupe_cut: int,
    sink_min_pos: int,
    l4_k: Optional[mx.array] = None,
    l4_v: Optional[mx.array] = None,
    l4_ks: Optional[mx.array] = None,
    l4_vs: Optional[mx.array] = None,
    l4_pos: Optional[mx.array] = None,
    l4_off: Optional[mx.array] = None,
) -> mx.array:
    """Fused single-dispatch Metal FlashDecoding over bf16 L0/L1_hot + int8 L1_med/L2/L4.

    Returns:
        out: (H, 1, D) float32
    """
    H, DK = q.shape
    G = k_curr.shape[0]
    N_REP = H // G
    assert DK % 32 == 0 and DK <= 256, f"Unsupported head_dim={DK}"

    d_bf16, d_med_i8, d_med_s, d_l2_i8, d_l2_s, d_l2_pos, d_off = _get_dummies(G, DK)
    if sink_k.shape[1] == 0:
        sink_k = sink_v = d_bf16
    if ring_k.shape[1] == 0:
        ring_k = ring_v = d_bf16
    if med_k.shape[1] == 0:
        med_k = med_v = d_med_i8
        med_ks = med_vs = d_med_s
    if l2_k.shape[0] == 0:
        l2_k = l2_v = d_l2_i8
        l2_ks = l2_vs = d_l2_s
        l2_pos = d_l2_pos
        l2_off = d_off
    if l4_k is None or l4_k.shape[0] == 0:
        l4_k = l4_v = d_l2_i8
        l4_ks = l4_vs = d_l2_s
        l4_pos = d_l2_pos
        l4_off = d_off

    meta = mx.array(
        [
            int(n_sk),
            int(n_rg),
            int(n_med),
            int(dedupe_cut),
            int(sink_min_pos),
            int(sink_k.shape[1]),
            int(ring_k.shape[1]),
            int(med_k.shape[1]),
        ],
        dtype=mx.int32,
    )

    (out,) = _FLASH_DECODE_INT8_KERNEL(
        inputs=(
            q.astype(mx.float32),
            sink_k, sink_v,
            ring_k, ring_v,
            k_curr, v_curr,
            med_k, med_v, med_ks, med_vs,
            l2_k, l2_v, l2_ks, l2_vs, l2_pos, l2_off,
            l4_k, l4_v, l4_ks, l4_vs, l4_pos, l4_off,
            meta,
        ),
        template=(("DK", DK), ("N_REP", N_REP)),
        grid=(256, H, 1),
        threadgroup=(256, 1, 1),
        output_shapes=((H, DK),),
        output_dtypes=(mx.float32,),
    )
    return out[:, None, :]

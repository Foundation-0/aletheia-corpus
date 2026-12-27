"""Custom Apple Silicon Metal kernels for PALIMPSEST-LM gated-delta recurrences.

Key structural insight: in `GatedDeltaFitter.scan`, each value column j in [0..DV-1]
of the state matrix S[bg, :, j] evolves completely independently of every other column.
Assigning one 128-thread threadgroup per (bg, j) keeps the entire DKxDV state matrix S
pinned in GPU registers across all T tokens (zero global DRAM reads/writes for S during
the scan), using 32-wide Metal `simd_sum` reductions across DK=128 (4 SIMD groups).
"""

from __future__ import annotations

import mlx.core as mx

_GATED_DELTA_READ_SRC = r"""
    uint i = thread_position_in_threadgroup.x;
    uint j = threadgroup_position_in_grid.y;
    uint bg = threadgroup_position_in_grid.z;
    uint T = uint(dims[0]);
    uint simd_lane = i & 31u;
    uint simd_id = i >> 5u;
    constexpr uint N_SIMD = DK / 32u;
    threadgroup float smem_p[N_SIMD];
    threadgroup float smem_q[N_REP * N_SIMD];

    float s = S_in[(bg * DK + i) * DV + j];
    uint base_bg = bg * T;
    for (uint t = 0u; t < T; ++t) {
        uint bt = base_bg + t;
        float pk_i = pk[bt * DK + i];
        float p_part = simd_sum(pk_i * s);
        if (simd_lane == 0u) {
            smem_p[simd_id] = p_part;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float pred = 0.0f;
        for (uint k = 0u; k < N_SIMD; ++k) {
            pred += smem_p[k];
        }

        float err = v[bt * DV + j] - pred;
        float g_i = gamma[bt * DK + i];
        float b_t = beta[bt];
        s = g_i * s + (b_t * pk_i) * err;

        for (uint r = 0u; r < N_REP; ++r) {
            float pq_i = pq[((bg * N_REP + r) * T + t) * DK + i];
            float q_part = simd_sum(pq_i * s);
            if (simd_lane == 0u) {
                smem_q[r * N_SIMD + simd_id] = q_part;
            }
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (i < N_REP) {
            float o_val = 0.0f;
            for (uint k = 0u; k < N_SIMD; ++k) {
                o_val += smem_q[i * N_SIMD + k];
            }
            out[((bg * N_REP + i) * T + t) * DV + j] = o_val;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    S_out[(bg * DK + i) * DV + j] = s;
"""

_GATED_DELTA_ADM_SRC = r"""
    uint i = thread_position_in_threadgroup.x;
    uint j = threadgroup_position_in_grid.y;
    uint bg = threadgroup_position_in_grid.z;
    uint T = uint(dims[0]);
    uint simd_lane = i & 31u;
    uint simd_id = i >> 5u;
    constexpr uint N_SIMD = DK / 32u;
    threadgroup float smem[N_SIMD];

    float s = S_in[(bg * DK + i) * DV + j];
    for (uint t = 0u; t < T; ++t) {
        float pk_i = pk[(bg * T + t) * DK + i];
        float p_part = simd_sum(pk_i * s);
        if (simd_lane == 0u) {
            smem[simd_id] = p_part;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float pred = 0.0f;
        for (uint k = 0u; k < N_SIMD; ++k) {
            pred += smem[k];
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);

        float err = v[(bg * T + t) * DV + j] - pred;
        if (i == 0u) {
            err_out[(bg * T + t) * DV + j] = err;
        }
        float g_i = gamma[(bg * T + t) * DK + i];
        float b_t = beta[bg * T + t];
        s = g_i * s + (b_t * pk_i) * err;
    }
    S_out[(bg * DK + i) * DV + j] = s;
"""

_GATED_DELTA_READ_KERNEL = mx.fast.metal_kernel(
    name="palimpsest_gated_delta_read_v1",
    input_names=("S_in", "pk", "pq", "v", "gamma", "beta", "dims"),
    output_names=("out", "S_out"),
    source=_GATED_DELTA_READ_SRC,
    ensure_row_contiguous=True,
)

_GATED_DELTA_ADM_KERNEL = mx.fast.metal_kernel(
    name="palimpsest_gated_delta_adm_v1",
    input_names=("S_in", "pk", "v", "gamma", "beta", "dims"),
    output_names=("err_out", "S_out"),
    source=_GATED_DELTA_ADM_SRC,
    ensure_row_contiguous=True,
)


def gated_delta_scan_metal(
    S_in: mx.array,
    pk: mx.array,
    pq: mx.array,
    v: mx.array,
    gamma: mx.array,
    beta: mx.array,
) -> tuple[mx.array, mx.array]:
    """Fused Metal gated-delta read scan.

    Args:
        S_in:  (BG, DK, DV) float32
        pk:    (BG, T, DK) float32
        pq:    (BG, N_REP, T, DK) float32
        v:     (BG, T, DV) float32
        gamma: (BG, T, DK) float32
        beta:  (BG, T) float32

    Returns:
        out:   (BG, N_REP, T, DV) float32
        S_out: (BG, DK, DV) float32
    """
    BG, DK, DV = S_in.shape
    N_REP = pq.shape[1]
    T = pk.shape[1]
    assert DK % 32 == 0 and DK <= 256, f"Unsupported DK={DK}"
    dims = mx.array([T], dtype=mx.int32)
    out, S_out = _GATED_DELTA_READ_KERNEL(
        inputs=(
            S_in.astype(mx.float32),
            pk.astype(mx.float32),
            pq.astype(mx.float32),
            v.astype(mx.float32),
            gamma.astype(mx.float32),
            beta.astype(mx.float32),
            dims,
        ),
        template=(("DK", DK), ("DV", DV), ("N_REP", N_REP)),
        grid=(DK, DV, BG),
        threadgroup=(DK, 1, 1),
        output_shapes=((BG, N_REP, T, DV), (BG, DK, DV)),
        output_dtypes=(mx.float32, mx.float32),
    )
    return out, S_out


def gated_delta_adm_metal(
    S_in: mx.array,
    pk: mx.array,
    v: mx.array,
    gamma: mx.array,
    beta: mx.array,
) -> tuple[mx.array, mx.array]:
    """Fused Metal gated-delta admission scan returning per-step error & final state.

    Returns:
        err_out: (BG, T, DV) float32 (innovation = norm(err_out, axis=-1))
        S_out:   (BG, DK, DV) float32
    """
    BG, DK, DV = S_in.shape
    T = pk.shape[1]
    assert DK % 32 == 0 and DK <= 256, f"Unsupported DK={DK}"
    dims = mx.array([T], dtype=mx.int32)
    err_out, S_out = _GATED_DELTA_ADM_KERNEL(
        inputs=(
            S_in.astype(mx.float32),
            pk.astype(mx.float32),
            v.astype(mx.float32),
            gamma.astype(mx.float32),
            beta.astype(mx.float32),
            dims,
        ),
        template=(("DK", DK), ("DV", DV)),
        grid=(DK, DV, BG),
        threadgroup=(DK, 1, 1),
        output_shapes=((BG, T, DV), (BG, DK, DV)),
        output_dtypes=(mx.float32, mx.float32),
    )
    return err_out, S_out


_GATED_DELTA_FWD_HIST_SRC = r"""
    uint i = thread_position_in_threadgroup.x;
    uint j = threadgroup_position_in_grid.y;
    uint bg = threadgroup_position_in_grid.z;
    uint T = uint(dims[0]);
    uint simd_lane = i & 31u;
    uint simd_id = i >> 5u;
    constexpr uint N_SIMD = DK / 32u;
    threadgroup float smem_p[N_SIMD];
    threadgroup float smem_q[N_REP * N_SIMD];

    float s = S_in[(bg * DK + i) * DV + j];
    uint base_bg = bg * T;
    for (uint t = 0u; t < T; ++t) {
        uint bt = base_bg + t;
        uint s_off = ((bt * DK + i) * DV + j);
        S_prev[s_off] = s;

        float pk_i = pk[bt * DK + i];
        float p_part = simd_sum(pk_i * s);
        if (simd_lane == 0u) smem_p[simd_id] = p_part;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float pred = 0.0f;
        for (uint k = 0u; k < N_SIMD; ++k) pred += smem_p[k];

        float err = v[bt * DV + j] - pred;
        if (i == 0u) err_out[bt * DV + j] = err;
        float g_i = gamma[bt * DK + i];
        float b_t = beta[bt];
        s = g_i * s + (b_t * pk_i) * err;
        S_post[s_off] = s;

        for (uint r = 0u; r < N_REP; ++r) {
            float pq_i = pq[((bg * N_REP + r) * T + t) * DK + i];
            float q_part = simd_sum(pq_i * s);
            if (simd_lane == 0u) smem_q[r * N_SIMD + simd_id] = q_part;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
        if (i < N_REP) {
            float o_val = 0.0f;
            for (uint k = 0u; k < N_SIMD; ++k) o_val += smem_q[i * N_SIMD + k];
            out[((bg * N_REP + i) * T + t) * DV + j] = o_val;
        }
        threadgroup_barrier(mem_flags::mem_threadgroup);
    }
    S_out[(bg * DK + i) * DV + j] = s;
"""

_GATED_DELTA_BWD_SRC = r"""
    uint i = thread_position_in_threadgroup.x;
    uint j = threadgroup_position_in_grid.y;
    uint bg = threadgroup_position_in_grid.z;
    uint T = uint(dims[0]);
    uint simd_lane = i & 31u;
    uint simd_id = i >> 5u;
    constexpr uint N_SIMD = DK / 32u;
    threadgroup float smem[N_SIMD];

    float ds = dS_out[(bg * DK + i) * DV + j];
    uint base_bg = bg * T;
    for (int ti = int(T) - 1; ti >= 0; --ti) {
        uint t = uint(ti);
        uint bt = base_bg + t;
        for (uint r = 0u; r < N_REP; ++r) {
            float pq_i = pq[((bg * N_REP + r) * T + t) * DK + i];
            float do_j = d_out[((bg * N_REP + r) * T + t) * DV + j];
            ds += pq_i * do_j;
        }
        dS_post[(bt * DK + i) * DV + j] = ds;

        float pk_i = pk[bt * DK + i];
        float b_t = beta[bt];
        float part = simd_sum(pk_i * ds);
        if (simd_lane == 0u) smem[simd_id] = part;
        threadgroup_barrier(mem_flags::mem_threadgroup);
        float pk_ds = 0.0f;
        for (uint k = 0u; k < N_SIMD; ++k) pk_ds += smem[k];
        threadgroup_barrier(mem_flags::mem_threadgroup);

        float d_err_j = b_t * pk_ds;
        if (i == 0u) d_err_out[bt * DV + j] = d_err_j;
        float g_i = gamma[bt * DK + i];
        ds = g_i * ds - pk_i * d_err_j;
    }
    dS_in[(bg * DK + i) * DV + j] = ds;
"""

_GATED_DELTA_FWD_HIST_KERNEL = mx.fast.metal_kernel(
    name="palimpsest_gated_delta_fwd_hist_v1",
    input_names=("S_in", "pk", "pq", "v", "gamma", "beta", "dims"),
    output_names=("out", "S_out", "S_prev", "S_post", "err_out"),
    source=_GATED_DELTA_FWD_HIST_SRC,
    ensure_row_contiguous=True,
)

_GATED_DELTA_BWD_KERNEL = mx.fast.metal_kernel(
    name="palimpsest_gated_delta_bwd_v1",
    input_names=("d_out", "dS_out", "pk", "pq", "gamma", "beta", "dims"),
    output_names=("dS_in", "dS_post", "d_err_out"),
    source=_GATED_DELTA_BWD_SRC,
    ensure_row_contiguous=True,
)


@mx.custom_function
def gated_delta_scan_diff(S_in, pk, pq, v, gamma, beta):
    """Differentiable Metal gated-delta scan (for fast MLX training across long chunks)."""
    return gated_delta_scan_metal(S_in, pk, pq, v, gamma, beta)


@gated_delta_scan_diff.vjp
def _gated_delta_scan_vjp(primals, cotangents, outputs):
    S_in, pk, pq, v, gamma, beta = primals
    d_out, dS_out = cotangents
    BG, DK, DV = S_in.shape
    N_REP = pq.shape[1]
    T = pk.shape[1]
    dims = mx.array([T], dtype=mx.int32)

    if d_out is None:
        d_out = mx.zeros((BG, N_REP, T, DV), dtype=mx.float32)
    if dS_out is None:
        dS_out = mx.zeros((BG, DK, DV), dtype=mx.float32)

    # Re-run fast register-only forward saving S_prev, S_post, err for this chunk
    _, _, S_prev, S_post, err = _GATED_DELTA_FWD_HIST_KERNEL(
        inputs=(S_in.astype(mx.float32), pk.astype(mx.float32), pq.astype(mx.float32),
                v.astype(mx.float32), gamma.astype(mx.float32), beta.astype(mx.float32), dims),
        template=(("DK", DK), ("DV", DV), ("N_REP", N_REP)),
        grid=(DK, DV, BG),
        threadgroup=(DK, 1, 1),
        output_shapes=((BG, N_REP, T, DV), (BG, DK, DV), (BG, T, DK, DV), (BG, T, DK, DV), (BG, T, DV)),
        output_dtypes=(mx.float32, mx.float32, mx.float32, mx.float32, mx.float32),
    )

    dS_in, dS_post, d_err = _GATED_DELTA_BWD_KERNEL(
        inputs=(d_out.astype(mx.float32), dS_out.astype(mx.float32), pk.astype(mx.float32),
                pq.astype(mx.float32), gamma.astype(mx.float32), beta.astype(mx.float32), dims),
        template=(("DK", DK), ("DV", DV), ("N_REP", N_REP)),
        grid=(DK, DV, BG),
        threadgroup=(DK, 1, 1),
        output_shapes=((BG, DK, DV), (BG, T, DK, DV), (BG, T, DV)),
        output_dtypes=(mx.float32, mx.float32, mx.float32),
    )

    # Vectorized parameter gradients from dS_post, S_prev, S_post, err, d_err
    # d_out: (BG, N_REP, T, DV) -> (BG, T, N_REP, DV) @ S_post.T (BG, T, DV, DK) -> (BG, T, N_REP, DK)
    d_pq = mx.matmul(d_out.transpose(0, 2, 1, 3), S_post.transpose(0, 1, 3, 2)).transpose(0, 2, 1, 3)
    d_gamma = mx.sum(dS_post * S_prev, axis=-1)  # (BG, T, DK)
    d_v = d_err  # (BG, T, DV)
    ds_err = mx.sum(dS_post * err[:, :, None, :], axis=-1)  # (BG, T, DK)
    d_beta = mx.sum(ds_err * pk, axis=-1)  # (BG, T)
    d_pk = beta[:, :, None] * ds_err - mx.sum(S_prev * d_err[:, :, None, :], axis=-1)  # (BG, T, DK)
    return (dS_in, d_pk, d_pq, d_v, d_gamma, d_beta)


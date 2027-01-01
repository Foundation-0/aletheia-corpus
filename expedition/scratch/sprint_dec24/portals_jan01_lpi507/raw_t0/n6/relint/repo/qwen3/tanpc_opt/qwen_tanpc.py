"""TanPC on Qwen3-0.6B (Section 3, Appendix E): the gradient of one micro-batch.

Each block has three vertices (a, h, f; see qwen_model.py). The energy is linearised at the forward pass, so
everything the relaxation needs at the operating point (normalised activations, attention probabilities, SwiGLU
gates, the output-head gradient) is computed once per micro-batch (build_tan_cache) and every relaxation step only
applies the Jacobian and its transpose (tanpc_kernels.py). Entry point: ep_tanpc_qwen, called by
../tanpc/train_tanpc.py.
"""
import functools
import math
import jax
import jax.numpy as jnp
from jax import lax
from jax.experimental import pallas as pl

import qwen_model as QM
import qwen_kernels as QK
import tanpc_kernels as TK


# Numerics of the run. bf16 matmuls (fp32 accumulation) for the operating-point cache and the four block matrices;
# the attention reuses the softmax of the forward pass, stored in fp16, with q, k, v in bf16; forward pass and
# output head in fp32 (TF32 matmuls); readout matmuls in bf16.
PRESETS = {
    "perfect_cached_p": dict(
        cache_bf16=True, wqkv_bf16=True, wo_bf16=True, wgu_bf16=True, wdown_bf16=True,
        ro_bf16=True,
    ),
}


def _bmm(x, w, bf16, out_bf16=False):
    """Batched matmul (L, N, K) @ (L, K, M) -> (L, N, M)."""
    if bf16:
        xb = x if x.dtype == jnp.bfloat16 else x.astype(jnp.bfloat16)
        return lax.dot_general(xb, w, (((2,), (1,)), ((0,), (0,))),
                               preferred_element_type=jnp.bfloat16 if out_bf16 else jnp.float32)
    return lax.dot_general(x, w, (((2,), (1,)), ((0,), (0,))))


def _bmm_nt(x, w, bf16, out_bf16=False):
    """Batched matmul with the transposed weight: (L, N, M) @ (L, K, M)^T -> (L, N, K)."""
    if bf16:
        xb = x if x.dtype == jnp.bfloat16 else x.astype(jnp.bfloat16)
        return lax.dot_general(xb, w, (((2,), (2,)), ((0,), (0,))),
                               preferred_element_type=jnp.bfloat16 if out_bf16 else jnp.float32)
    return lax.dot_general(x, w, (((2,), (2,)), ((0,), (0,))))


def _gnorm_safe(g_ahf, B):
    """Per-sample L2 norm over the three vertex types, rescaled by the max to avoid fp32 overflow."""
    m0 = jnp.max(jnp.abs(g_ahf[0]).reshape(g_ahf[0].shape[0], B, -1), axis=(0, 2))
    m1 = jnp.max(jnp.abs(g_ahf[1]).reshape(g_ahf[1].shape[0], B, -1), axis=(0, 2))
    m2 = jnp.max(jnp.abs(g_ahf[2]).reshape(g_ahf[2].shape[0], B, -1), axis=(0, 2))
    mx = jnp.maximum(jnp.maximum(m0, m1), m2)
    inv_mx = jnp.where(mx > 0.0, 1.0 / mx, 0.0)
    s2 = sum(
        jnp.sum((a * inv_mx[None, :, None, None]).reshape(a.shape[0], B, -1) ** 2, axis=(0, 2))
        for a in g_ahf
    )
    return mx * jnp.sqrt(s2)


def _norm_safe_b(a, B):
    """Per-sample L2 norm of a (B, ...) tensor, rescaled by the max to avoid fp32 overflow."""
    a2 = a.reshape(B, -1)
    mx = jnp.max(jnp.abs(a2), axis=-1)
    inv = jnp.where(mx > 0.0, 1.0 / mx, 0.0)
    return mx * jnp.sqrt(jnp.sum((a2 * inv[:, None]) ** 2, axis=-1))


def _e_rel_change_lmax(e, e_prev):
    """Largest relative change of the errors over the layers (stopping rule), rescaled to avoid fp32 overflow."""
    L = e[0].shape[0]
    mxs = [
        jnp.maximum(jnp.max(jnp.abs(a).reshape(L, -1), axis=-1),
                    jnp.max(jnp.abs(b).reshape(L, -1), axis=-1))
        for a, b in zip(e, e_prev)
    ]
    mx = jnp.maximum(jnp.maximum(mxs[0], mxs[1]), mxs[2])
    inv = jnp.where(mx > 0.0, 1.0 / mx, 0.0)[:, None, None, None]
    d2 = sum(jnp.sum(((a - b) * inv) ** 2, axis=(1, 2, 3)) for a, b in zip(e, e_prev))
    n2 = sum(jnp.sum((a * inv) ** 2, axis=(1, 2, 3)) for a in e)
    return jnp.max(jnp.sqrt(d2) / (jnp.sqrt(n2) + 1e-30))


_ATTN_BP_KEYS = ("Wqkv_lin", "Wo_lin", "ln1_g", "q_norm", "k_norm")
_MLP_BP_KEYS = ("Wgu_lin", "Wdown_lin", "ln2_g")


def _slice_keys(d, keys, lo, hi):
    return {k: d[k][lo:hi] for k in keys}


# ==============================================================================
# 1. Operating-point cache (once per micro-batch)
# ==============================================================================

def free_phase_fast(theta, x, cfg: QM.QwenConfig, cos, sin):
    """Forward pass, with the Pallas attention kernel in fp32."""
    inv_sd = jnp.float32(1.0 / math.sqrt(cfg.head_dim))
    attn_fn = lambda q, k, v: QK.attn_fwd_fast_gqa(q * inv_sd, k, v, causal=True, use_bf16=False)[0]
    (za, _, zf), x_inj = QM.free_phase(theta, x, cfg, rope=(cos, sin), attn_fn=attn_fn)
    return za, zf, x_inj


def _head_chunk_all(hpack, h_ch, y_ch, block_v):
    """One chunk of tokens through the output head: dC/dh and the softmax part of the head-weight gradient."""
    C, D = h_ch.shape
    V_pad = hpack["W_mm"].shape[1]
    bv = min(block_v, V_pad)
    h_l2 = h_ch * jnp.float32(QK.LOG2E)
    lg = h_l2 @ hpack["W_mm"]

    p = pl.pallas_call(
        functools.partial(QK._softmax_row_k, V_pad=V_pad, block_v=bv, out_bf16=False),
        grid=(C,),
        in_specs=[pl.BlockSpec((None, V_pad), lambda i: (i, 0)),
                  pl.BlockSpec((V_pad,), lambda i: (0,))],
        out_specs=pl.BlockSpec((None, V_pad), lambda i: (i, 0)),
        out_shape=jax.ShapeDtypeStruct((C, V_pad), jnp.float32),
        compiler_params=dict(triton=dict(num_warps=4, num_stages=2)),
        name="pallas_row_softmax_qwen_sp",
    )(lg, hpack["v_mask"])

    pWT = p @ hpack["WT_mm"]
    dWT_pos = p.T @ h_ch
    return pWT - hpack["Wd_T"][y_ch], dWT_pos


def head_grad_and_params_qwen(params, z_last, y, cfg: QM.QwenConfig, block_v=2048):
    """Output head at the forward pass, in one pass over the vocabulary.
    Returns the per-sample cost gradient at the last vertex, the gradient of the final RMSNorm gain, and the
    head part of the (tied) embedding gradient.
    """
    B, T, D = z_last.shape
    N = B * T
    hpack = QK.pack_head_qwen(params, block_v=block_v)
    V = hpack["Wd_T"].shape[0]
    V_pad = hpack["W_mm"].shape[1]

    rstd = lax.rsqrt(jnp.mean(z_last * z_last, axis=-1, keepdims=True) + jnp.float32(cfg.rms_eps))
    xhat = z_last * rstd
    h_all = (xhat * hpack["ln_g"]).reshape(N, D)
    y_all = y.reshape(N)
    ch = cfg.head_chunk

    if N <= ch or (N % ch) != 0:
        dh_raw, dWT_pos = _head_chunk_all(hpack, h_all, y_all, block_v)
    else:
        n_ch = N // ch
        h_chs = h_all.reshape(n_ch, ch, D)
        y_chs = y_all.reshape(n_ch, ch)
        def scan_body(acc, inp):
            dh_c, dwt_c = _head_chunk_all(hpack, inp[0], inp[1], block_v)
            return acc + dwt_c, dh_c
        dWT_pos, dh_chs = lax.scan(scan_body, jnp.zeros((V_pad, D), jnp.float32), (h_chs, y_chs))
        dh_raw = dh_chs.reshape(N, D)

    # Per-sample dC_b / dz_{f, L-1}[b] (mean over T)
    dh = (dh_raw * jnp.float32(1.0 / T)).reshape(B, T, D)
    dxh = dh * hpack["ln_g"]
    gC_last = rstd * (dxh - xhat * jnp.mean(dxh * xhat, axis=-1, keepdims=True))

    # Batch-mean head gradients
    inv_N = jnp.float32(1.0 / N)
    g_ln_g = jnp.sum(dh * xhat, axis=(0, 1)) * jnp.float32(1.0 / B)
    g_WT = dWT_pos[:V].at[y_all].add(-h_all) * inv_N
    return gC_last, {"ln_g": g_ln_g}, g_WT


def build_tan_cache(params, bpack, x, y, cos, sin, cfg: QM.QwenConfig, *,
                    cache_bf16=True):
    """Forward pass and every quantity at the operating point that the relaxation, the equilibration and the
    readout reuse, for all layers at once."""
    theta = params["theta"]
    B, T = x.shape
    Hq, Hkv, Dh, F = cfg.n_head, cfg.n_kv_head, cfg.head_dim, cfg.d_ffn
    eps = cfg.rms_eps
    inv_sd = 1.0 / math.sqrt(Dh)

    za, zf, x_inj = free_phase_fast(theta, x, cfg, cos, sin)
    prevs = jnp.concatenate([x_inj[None], zf[:-1]], axis=0)

    # Attention: normalised inputs, q/k/v after QK-norm and RoPE, output and softmax probabilities P (fp16)
    u1_raw, u1_in, rstd1 = TK.triton_rmsnorm_fwd_cache(
        prevs, bpack["ln1_g"], eps=eps, cache_bf16=cache_bf16, u_in_bf16=cache_bf16
    )
    qkv = _bmm(u1_in, bpack["Wqkv_fwd"], cache_bf16, out_bf16=cache_bf16)
    q_att32, k_att32, v_att32, qkn, rq, rk = TK.qkv_qknorm_rope_cache_gqa2_zt(
        qkv, bpack["q_norm"], bpack["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
        eps=eps, q_scale=inv_sd, out_bf16=False, cache_bf16=cache_bf16,
    )
    o_att, P_mat = TK.attn_fwd_cache_p_gqa_zt(q_att32, k_att32, v_att32, p_dtype=jnp.float16)
    q_att = q_att32.astype(jnp.bfloat16)
    k_att = k_att32.astype(jnp.bfloat16)
    v_att = v_att32.astype(jnp.bfloat16)

    # MLP: normalised inputs and SwiGLU gates
    u2_raw, u2_in, rstd2 = TK.triton_rmsnorm_fwd_cache(
        za, bpack["ln2_g"], eps=eps, cache_bf16=cache_bf16, u_in_bf16=cache_bf16
    )
    gu = _bmm(u2_in, bpack["Wgu_fwd"], cache_bf16, out_bf16=cache_bf16)
    spv_s, z_h = TK.swiglu_cache_fwd(gu, B, T, F, cache_bf16=cache_bf16)

    # Output head
    gC_last, g_psi_free, g_tok_head_free = head_grad_and_params_qwen(
        params, zf[-1], y, cfg,
    )

    return dict(
        z_last=zf[-1],
        u1_raw=u1_raw, rstd1=rstd1,
        q_att=q_att, k_att=k_att, v_att=v_att, o_att=o_att, P_mat=P_mat,
        qkn=qkn, rq=rq, rk=rk,
        u2_raw=u2_raw, rstd2=rstd2,
        spv_s=spv_s, z_h=z_h,
        gC_last=gC_last,
        g_psi_free=g_psi_free,
        g_tok_head_free=g_tok_head_free,
    )


# ==============================================================================
# 2. Relaxation step
# ==============================================================================

def _attn_slice_tan_compact(u_prev, u_a, r_f2a, bpack_s, cache, cos, sin, cfg: QM.QwenConfig, *,
                            k_off=1, n_layers=None, ua_off=0, up_off=0, wqkv_bf16, wo_bf16):
    """Attention edge f_{l-1} -> a_l for layers [k_off, k_off + n_layers): error at a_l and the transposed
    Jacobian applied to it, before the RMSNorm backward (done by the caller's fused kernel).
    ua_off / up_off: layer offsets into u_a and u_prev, so that no slice is copied."""
    K_in, B, T, D = u_prev.shape
    K = K_in if n_layers is None else n_layers
    N = B * T
    kb_off = k_off * B
    Hq, Hkv, Dh = cfg.n_head, cfg.n_kv_head, cfg.head_dim
    Dq = cfg.q_dim
    inv_sd = 1.0 / math.sqrt(Dh)

    du1_in = TK.triton_rmsnorm_jvp_frozen(
        u_prev, cache["u1_raw"], cache["rstd1"], bpack_s["ln1_g"],
        du_bf16=wqkv_bf16, k_off=k_off, n_layers=K, u_off=up_off,
    )
    dqkv = _bmm(du1_in, bpack_s["Wqkv_lin"], wqkv_bf16, out_bf16=wqkv_bf16)
    dq, dk, dv = TK.qkv_tan_gqa2_zt(
        dqkv, cache["qkn"], cache["rq"], cache["rk"],
        bpack_s["q_norm"], bpack_s["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
        q_scale=inv_sd, out_bf16=True, kb_off=kb_off,
    )
    do = TK.attn_tan_cached_p_gqa_zt(
        cache["q_att"], cache["k_att"], cache["v_att"],
        dq, dk, dv, cache["o_att"], cache["P_mat"],
        do_bf16=wo_bf16, kb_off=kb_off,
    )
    du_branch = _bmm(do.reshape(K, N, Dq), bpack_s["Wo_lin"], wo_bf16, out_bf16=wo_bf16).reshape(K, B, T, D)

    e_a, ct_o_in = TK.attn_err_compact(
        u_a, u_prev, du_branch, r_f2a, branch_scale=cfg.branch_scale, ct_bf16=wo_bf16,
        ua_off=ua_off, up_off=up_off,
    )
    ct_o = _bmm_nt(ct_o_in, bpack_s["Wo_lin"], wo_bf16, out_bf16=True).reshape(K * B, T, Hq, Dh)

    gq, gk, gv = TK.attn_bwd_cached_p_gqa2_zt(
        cache["q_att"], cache["k_att"], cache["v_att"],
        cache["o_att"], cache["P_mat"], ct_o,
        out_bf16=wqkv_bf16, kb_off=kb_off,
    )
    g_qkv = TK.qkv_bwd_cat_frozen_gqa2_zt(
        cache["qkn"], cache["rq"], cache["rk"],
        bpack_s["q_norm"], bpack_s["k_norm"], cos, sin, gq, gk, gv,
        B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=wqkv_bf16, kb_off=kb_off,
    )
    du1_ct = _bmm_nt(g_qkv, bpack_s["Wqkv_lin"], wqkv_bf16, out_bf16=wqkv_bf16).reshape(K, B, T, D)
    return e_a, du1_ct


def tan_hb_tick_fused(bpack, cache, u_ahf, up_ahf, gC_scaled, ratios, al_ahf, mu, cos, sin, cfg: QM.QwenConfig, *,
                      uh16, l_start=0, wqkv_bf16=True, wo_bf16=True, wgu_bf16=True, wdown_bf16=True,
                      bp_a=None, bp_m=None, return_e=False):
    """One heavy-ball relaxation step on layers [l_start, L).
    u_ahf, up_ahf: current and previous vertex values (a, h, f); uh16: bf16 copy of u_h. bp_a / bp_m: weights
    already sliced to the active layers. Returns (new values, current values, bf16 u_h[, errors (e_a, e_h, e_f)]).
    """
    mu4 = jnp.asarray(mu, jnp.float32).reshape(1, -1, 1, 1)
    ua, uh, uf = u_ahf
    upa, uph, upf = up_ahf
    ala, alh, alf = al_ahf
    r_f2a, r_a2h, r_a2f, r_h2f = ratios
    L = cfg.n_layer
    K, B, T, D = ua.shape
    N = B * T
    F = cfg.d_ffn

    # 1. Attention edges of layers [l_start + 1, L)
    a_lo = l_start + 1
    if a_lo < L:
        bp_a_eff = _slice_keys(bpack, _ATTN_BP_KEYS, a_lo, L) if bp_a is None else bp_a
        e_a_rest, du1_ct = _attn_slice_tan_compact(
            uf, ua, r_f2a[a_lo - 1:], bp_a_eff, cache, cos, sin, cfg,
            k_off=a_lo, n_layers=K - 1, ua_off=1, up_off=0,
            wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16,
        )
    else:
        bp_a_eff, e_a_rest, du1_ct = None, None, None

    # 2. MLP output edge h -> f (and the skip edge a -> f)
    bp_m_eff = (_slice_keys(bpack, _MLP_BP_KEYS, l_start, L) if l_start > 0 else bpack) if bp_m is None else bp_m
    uh_in = uh16 if wdown_bf16 else uh
    df_branch = _bmm(uh_in.reshape(K, N, F), bp_m_eff["Wdown_lin"], wdown_bf16, out_bf16=wdown_bf16).reshape(K, B, T, D)
    e_f, re_fh_in = TK.mlp_out_err_compact(
        uf, ua, df_branch, r_a2f[l_start:], r_h2f[l_start:], branch_scale=cfg.branch_scale, ct_bf16=wdown_bf16
    )
    dh_f = _bmm_nt(re_fh_in, bp_m_eff["Wdown_lin"], wdown_bf16, out_bf16=wdown_bf16).reshape(K, B, T, F)

    # 3. SwiGLU edge a -> h, with the update of u_h
    du2_in = TK.triton_rmsnorm_jvp_frozen(
        ua, cache["u2_raw"], cache["rstd2"], bp_m_eff["ln2_g"], du_bf16=wgu_bf16, k_off=l_start
    )
    dgu = _bmm(du2_in, bp_m_eff["Wgu_lin"], wgu_bf16, out_bf16=wgu_bf16)
    sw_res = TK.swiglu_tan_hb_fused(
        cache["spv_s"], dgu, uh, uph, dh_f, r_a2h[l_start:], alh, mu,
        out_bf16=wgu_bf16, emit_eh=return_e, kb_off=l_start * B,
    )
    if return_e:
        dgu_ct, uh_new, uh_new16, e_h = sw_res
    else:
        dgu_ct, uh_new, uh_new16 = sw_res
        e_h = None
    du2_ct = _bmm_nt(dgu_ct, bp_m_eff["Wgu_lin"], wgu_bf16, out_bf16=wgu_bf16).reshape(K, B, T, D)

    # 4. RMSNorm backward, errors and heavy-ball update of u_a and u_f
    ua_new = TK.rmsnorm_bwd_hb_ua_fused(
        du2_ct, cache["u2_raw"], cache["rstd2"], bp_m_eff["ln2_g"],
        ua, upa, e_a_rest, e_f, r_a2f[l_start:], ala, mu, k_off=l_start,
    )
    if a_lo < L:
        uf_new = TK.rmsnorm_bwd_hb_uf_fused(
            du1_ct, cache["u1_raw"], cache["rstd1"], bp_a_eff["ln1_g"],
            uf, upf, e_f, e_a_rest, r_f2a[a_lo - 1:], gC_scaled, alf, mu, a_off=a_lo,
        )
    else:
        uf_new = uf + mu4 * (uf - upf) - alf[:, :, None, None] * (e_f + gC_scaled[None])

    if return_e:
        e_a = jnp.concatenate([ua[0:1], e_a_rest], axis=0) if e_a_rest is not None else ua
        return (ua_new, uh_new, uf_new), u_ahf, uh_new16, (e_a, e_h, e_f)
    return (ua_new, uh_new, uf_new), u_ahf, uh_new16


# ==============================================================================
# 3. Equilibration and the bound on lambda_max
# ==============================================================================

def lanczos_gain(op, u0, iters):
    """Square root of the largest eigenvalue of the symmetric operator op (J^T J of an edge), per layer and
    sample, from `iters` Lanczos steps started at u0 (L, B, ...)."""
    L, B = u0.shape[:2]
    nrm_lb = lambda a: jnp.sqrt(jnp.sum(a.reshape(L, B, -1) ** 2, axis=-1))
    q0 = u0 / (nrm_lb(u0)[:, :, None, None] + 1e-30)
    qp0 = jnp.zeros_like(q0)
    b0 = jnp.zeros((L, B), jnp.float32)
    def step(c, _):
        q, qp, bp = c
        w = op(q) - bp[:, :, None, None] * qp
        al = jnp.sum((q * w).reshape(L, B, -1), axis=-1)
        w = w - al[:, :, None, None] * q
        bn = nrm_lb(w)
        qn = jnp.where(bn[:, :, None, None] > 1e-12, w / (bn[:, :, None, None] + 1e-30), 0.0)
        bn_safe = jnp.where(bn > 1e-12, bn, 0.0)
        return (qn, q, bn_safe), (al, bn_safe)
    _, (als, bns) = lax.scan(step, (q0, qp0, b0), None, length=iters)
    # Tridiagonal Lanczos matrix (L, B, iters, iters)
    als_t = jnp.transpose(als, (1, 2, 0))
    bns_t = jnp.transpose(bns[:-1], (1, 2, 0))
    eye_idx = jnp.arange(iters)
    off_idx = jnp.arange(iters - 1)
    T_mat = jnp.zeros((L, B, iters, iters), jnp.float32)
    T_mat = T_mat.at[:, :, eye_idx, eye_idx].set(als_t)
    T_mat = T_mat.at[:, :, off_idx, off_idx + 1].set(bns_t)
    T_mat = T_mat.at[:, :, off_idx + 1, off_idx].set(bns_t)
    lmax_lb = jnp.linalg.eigvalsh(T_mat)[:, :, -1]
    return jnp.sqrt(jnp.maximum(lmax_lb, jnp.float32(0.0)))


def edge_floor_scales(g_atts, g_hids, g_hfs, *, equil_rho, max_ladder, local_cap):
    """Per-sample scales of the vertices from the edge gains (L, B) (edge_floor rule, Appendix E).
    Each edge adds the log of its gain to the log-scale (the attention edge floored at gain 1) plus an extra
    log(1/equil_rho), so that every scaled edge has gain at most equil_rho; the extra is capped so that the range
    of the scales stays below max_ladder decades. f is at least a + extra, so the skip edge a -> f (gain 1) is also
    contracted. Returns the edge ratios, the readout factors, the global constant C, the log-scales, the Jacobi
    preconditioner (inverse diagonal of the Hessian blocks; None without local_cap) and the gains.
    """
    L, B = g_hids.shape
    lg_nat = lambda g: jnp.log(jnp.maximum(g, jnp.float32(1.0)))
    lg_pos = lambda g: jnp.log(jnp.maximum(g, jnp.float32(1e-3)))

    def _build_ladder(extra):
        ls_a, ls_h, ls_f = [], [], []
        l_stream = jnp.zeros((B,), jnp.float32)
        for l in range(L):
            ga, gh, ghf = g_atts[l], g_hids[l], g_hfs[l]
            l_a = l_stream + lg_nat(ga) + extra
            l_h = l_a + lg_pos(gh) + extra
            l_f = jnp.maximum(l_h + lg_pos(ghf) + extra, l_a + extra)
            ls_a.append(l_a); ls_h.append(l_h); ls_f.append(l_f)
            l_stream = l_f
        return jnp.stack(ls_a, 0), jnp.stack(ls_h, 0), jnp.stack(ls_f, 0)

    if equil_rho < 1.0:
        la0, lh0, lf0 = _build_ladder(jnp.zeros((B,), jnp.float32))
        span0 = (jnp.maximum(jnp.maximum(jnp.max(la0, 0), jnp.max(lh0, 0)), jnp.max(lf0, 0))
                 - jnp.minimum(jnp.minimum(jnp.min(la0, 0), jnp.min(lh0, 0)), jnp.min(lf0, 0))) / jnp.float32(math.log(10.0))
        n_edges = float(3 * L)
        want_extra = jnp.float32(math.log(1.0 / equil_rho))
        if max_ladder > 0.0:
            max_extra = jnp.maximum(jnp.float32(max_ladder) - span0, jnp.float32(0.0)) * jnp.float32(math.log(10.0) / n_edges)
            extra_per_edge = jnp.minimum(want_extra, max_extra)
        else:
            extra_per_edge = jnp.full((B,), want_extra, jnp.float32)
    else:
        extra_per_edge = jnp.zeros((B,), jnp.float32)

    ls_a, ls_h, ls_f = _build_ladder(extra_per_edge)
    ref = ls_f[-1]
    log_sa = ls_a - ref[None, :]
    log_sh = ls_h - ref[None, :]
    log_sf = ls_f - ref[None, :]

    # Global constant C centres the log-scales around zero (fp32 range).
    log_min = jnp.minimum(jnp.minimum(jnp.min(log_sa, 0), jnp.min(log_sh, 0)), jnp.min(log_sf, 0))
    log_max = jnp.maximum(jnp.maximum(jnp.max(log_sa, 0), jnp.max(log_sh, 0)), jnp.max(log_sf, 0))
    log_C = jnp.clip(-0.5 * (log_min + log_max), 0.0, 76.0)

    r_f2a = jnp.exp(log_sf[:-1] - log_sa[1:])
    r_a2h = jnp.exp(log_sa - log_sh)
    r_a2f = jnp.exp(log_sa - log_sf)
    r_h2f = jnp.exp(log_sh - log_sf)
    ratios = (r_f2a, r_a2h, r_a2f, r_h2f)
    ro = (
        jnp.exp(-log_sa - log_C[None, :]),
        jnp.exp(-log_sh - log_C[None, :]),
        jnp.exp(-log_sf - log_C[None, :]),
    )
    if local_cap:
        # Jacobi preconditioner: bound on the diagonal block of the Hessian at each vertex.
        D_a = 1.0 + (r_a2h * g_hids) ** 2 + r_a2f ** 2
        D_h = 1.0 + (r_h2f * g_hfs) ** 2
        D_f = jnp.concatenate([1.0 + (r_f2a * g_atts[1:]) ** 2, jnp.ones((1, B), jnp.float32)], axis=0)
        inv_D = (1.0 / D_a, 1.0 / D_h, 1.0 / D_f)
    else:
        inv_D = None
    return dict(ratios=ratios, ro=ro, log_C=log_C, log_s=(log_sa, log_sh, log_sf), inv_D=inv_D,
                gains=(g_atts, g_hids, g_hfs))


def equilibrate_tan(theta, bpack_eq, cache, cos, sin, cfg: QM.QwenConfig, *,
                    iters=6, equil_rho=0.6, max_ladder=62.0, local_cap=True):
    """Gains of the edges at the operating point (bf16 Jacobian products) and the scales built from them."""
    L, B, T, D = cache["u2_raw"].shape
    N = B * T
    Hq, Hkv, Dh, F = cfg.n_head, cfg.n_kv_head, cfg.head_dim, cfg.d_ffn
    Dq = cfg.q_dim
    br = jnp.float32(cfg.branch_scale)
    inv_sd = 1.0 / math.sqrt(Dh)
    u0 = jax.random.normal(jax.random.PRNGKey(0), (L, B, T, D), jnp.float32)

    def hid_jtj(uv):
        """J^T J of the SwiGLU edge a -> h."""
        du = TK.triton_rmsnorm_jvp_frozen(uv, cache["u2_raw"], cache["rstd2"], bpack_eq["ln2_g"], du_bf16=True)
        dgu = _bmm(du, bpack_eq["Wgu_lin"], True, out_bf16=True)
        dgu_ct = TK.swiglu_jtj_fused(cache["spv_s"], dgu, B, T, F, out_bf16=True)
        du_ct = _bmm_nt(dgu_ct, bpack_eq["Wgu_lin"], True, out_bf16=True).reshape(L, B, T, D)
        return TK.triton_rmsnorm_bwd_frozen(du_ct, cache["u2_raw"], cache["rstd2"], bpack_eq["ln2_g"])

    def att_jtj(uv):
        """J^T J of the attention edge f_{l-1} -> a_l (identity plus the scaled branch)."""
        du1 = TK.triton_rmsnorm_jvp_frozen(uv, cache["u1_raw"], cache["rstd1"], bpack_eq["ln1_g"], du_bf16=True)
        dqkv = _bmm(du1, bpack_eq["Wqkv_lin"], True, out_bf16=True)
        dq, dk, dv = TK.qkv_tan_gqa2_zt(
            dqkv, cache["qkn"], cache["rq"], cache["rk"],
            bpack_eq["q_norm"], bpack_eq["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
            q_scale=inv_sd, out_bf16=True,
        )
        do = TK.attn_tan_cached_p_gqa_zt(
            cache["q_att"], cache["k_att"], cache["v_att"],
            dq, dk, dv, cache["o_att"], cache["P_mat"],
            do_bf16=True, kb_off=0,
        )
        y_br = _bmm(do.reshape(L, N, Dq), bpack_eq["Wo_lin"], True, out_bf16=True).reshape(L, B, T, D)
        y_vec = uv + (br * y_br.astype(jnp.float32) if cfg.branch_scale != 1.0 else y_br.astype(jnp.float32))
        ct_o_in = (br * y_vec if cfg.branch_scale != 1.0 else y_vec).reshape(L, N, D)
        ct_o = _bmm_nt(ct_o_in, bpack_eq["Wo_lin"], True, out_bf16=True).reshape(L * B, T, Hq, Dh)
        gq, gk, gv = TK.attn_bwd_cached_p_gqa2_zt(
            cache["q_att"], cache["k_att"], cache["v_att"],
            cache["o_att"], cache["P_mat"], ct_o,
            out_bf16=True, kb_off=0,
        )
        g_qkv = TK.qkv_bwd_cat_frozen_gqa2_zt(
            cache["qkn"], cache["rq"], cache["rk"],
            bpack_eq["q_norm"], bpack_eq["k_norm"], cos, sin, gq, gk, gv,
            B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=True,
        )
        du1_ct = _bmm_nt(g_qkv, bpack_eq["Wqkv_lin"], True, out_bf16=True).reshape(L, B, T, D)
        return TK.triton_rmsnorm_bwd_add_frozen(du1_ct, cache["u1_raw"], cache["rstd1"], bpack_eq["ln1_g"], y_vec)

    g_hids = lanczos_gain(hid_jtj, u0, iters)
    W_down_st = jnp.stack([theta[f"b{l}"]["W_down"] for l in range(L)], axis=0)
    g_hfs = abs(cfg.branch_scale) * jax.vmap(lambda W: QK.mat_op_norm(W, B))(W_down_st)
    g_atts = lanczos_gain(att_jtj, u0, iters)
    return edge_floor_scales(g_atts, g_hids, g_hfs, equil_rho=equil_rho, max_ladder=max_ladder, local_cap=local_cap)


def lmax_analytic_tan(eq, cfg: QM.QwenConfig):
    """Per-sample upper bound on lambda_max of the (preconditioned) Hessian from the edge gains: the largest
    eigenvalue of S^T S, where S is the (3L x 3L) matrix of the block norms of (I - J) D^{-1/2}."""
    r_f2a, r_a2h, r_a2f, r_h2f = eq["ratios"]
    g_atts, g_hids, g_hfs = eq["gains"]
    inv_D = eq["inv_D"]
    L, B = g_hids.shape
    M = 3 * L
    if inv_D is not None:
        sd_a = jnp.sqrt(inv_D[0]).T  # (B, L)
        sd_h = jnp.sqrt(inv_D[1]).T
        sd_f = jnp.sqrt(inv_D[2]).T
    else:
        sd_a = sd_h = sd_f = jnp.ones((B, L), jnp.float32)

    S = jnp.zeros((B, M, M), jnp.float32)
    idx = jnp.arange(L)
    S = S.at[:, 3 * idx, 3 * idx].set(sd_a)
    S = S.at[:, 3 * idx + 1, 3 * idx + 1].set(sd_h)
    S = S.at[:, 3 * idx + 2, 3 * idx + 2].set(sd_f)
    S = S.at[:, 3 * idx + 1, 3 * idx].set((r_a2h * g_hids).T * sd_a)
    S = S.at[:, 3 * idx + 2, 3 * idx].set(r_a2f.T * sd_a)
    S = S.at[:, 3 * idx + 2, 3 * idx + 1].set((r_h2f * g_hfs).T * sd_h)
    if L > 1:
        idx1 = jnp.arange(1, L)
        S = S.at[:, 3 * idx1, 3 * (idx1 - 1) + 2].set((r_f2a * g_atts[1:]).T * sd_f[:, :-1])
    G = jnp.einsum("bki,bkj->bij", S, S)
    return jnp.linalg.eigvalsh(G)[:, -1]


# ==============================================================================
# 4. Readout: weight gradients from the equilibrium errors
# ==============================================================================

def tan_readout_qwen(theta, bpack, cache, x, e_hat_ahf, beta, ro_ahf, cos, sin, cfg: QM.QwenConfig, *, ro_bf16=True):
    """Local weight gradients -(1 / (beta B)) e x^T at the operating point, from the scaled errors e_hat and
    the readout factors ro (which undo the scales)."""
    B, T = x.shape
    L, D, F = cfg.n_layer, cfg.d_model, cfg.d_ffn
    Hq, Hkv, Dh = cfg.n_head, cfg.n_kv_head, cfg.head_dim
    Dq, Dkv = cfg.q_dim, cfg.kv_dim
    N = B * T
    br = jnp.float32(cfg.branch_scale)
    inv_sd = 1.0 / math.sqrt(Dh)
    inv_sd32 = jnp.float32(inv_sd)

    def _wgrad(a, b):
        if ro_bf16:
            ab = a if a.dtype == jnp.bfloat16 else a.astype(jnp.bfloat16)
            bb = b if b.dtype == jnp.bfloat16 else b.astype(jnp.bfloat16)
            return lax.dot_general(ab, bb, (((1,), (1,)), ((0,), (0,))), preferred_element_type=jnp.float32)
        return lax.dot_general(a, b, (((1,), (1,)), ((0,), (0,))))

    ea, eh, ef = e_hat_ahf
    roa, roh, rof = ro_ahf
    inv_bB = jnp.float32(-1.0 / (beta * B))

    cot_a = (roa[:, :, None, None] * inv_bB) * ea
    cot_h = (roh[:, :, None, None] * inv_bB) * eh
    cot_f = (rof[:, :, None, None] * inv_bB) * ef

    th_st = QM.stack_blocks(theta, L)

    # MLP
    zh = cache["z_h"] if ro_bf16 else cache["z_h"].astype(jnp.float32)
    u2_raw = cache["u2_raw"].astype(jnp.float32)
    u2_in = (u2_raw * th_st["ln2_g"][:, None, None, :]).reshape(L, N, D)

    cot_f_br = (br * cot_f if cfg.branch_scale != 1.0 else cot_f).reshape(L, N, D)
    g_W_down = _wgrad(zh.reshape(L, N, F), cot_f_br)

    dgu_ct = TK.swiglu_vjp_only(cache["spv_s"], cot_h, B, T, F, out_bf16=ro_bf16)
    g_Wgu = _wgrad(u2_in, dgu_ct)
    g_W_gate, g_W_up = g_Wgu[:, :, :F], g_Wgu[:, :, F:]

    Wgu_w = bpack["Wgu_lin"] if (ro_bf16 and bpack["Wgu_lin"].dtype == jnp.bfloat16) else jnp.concatenate([th_st["W_gate"], th_st["W_up"]], axis=2)
    du2_in_ct = _bmm_nt(dgu_ct, Wgu_w, ro_bf16 and (Wgu_w.dtype == jnp.bfloat16)).reshape(L, B, T, D)
    g_ln2_g = jnp.sum(du2_in_ct * u2_raw, axis=(1, 2))

    # Attention
    o_att = cache["o_att"] if ro_bf16 else cache["o_att"].astype(jnp.float32)
    cot_a_br = (br * cot_a if cfg.branch_scale != 1.0 else cot_a).reshape(L, N, D)
    g_Wo = _wgrad(o_att.reshape(L, N, Dq), cot_a_br)

    Wo_w = bpack["Wo_lin"] if (ro_bf16 and bpack["Wo_lin"].dtype == jnp.bfloat16) else th_st["Wo"]
    ct_o = _bmm_nt(cot_a_br, Wo_w, ro_bf16 and (Wo_w.dtype == jnp.bfloat16), out_bf16=True).reshape(L * B, T, Hq, Dh)
    gq, gk, gv = TK.attn_bwd_cached_p_gqa2_zt(
        cache["q_att"], cache["k_att"], cache["v_att"],
        cache["o_att"], cache["P_mat"], ct_o,
        out_bf16=ro_bf16, kb_off=0,
    )

    # QK-norm gains, from the cached normalised q and k
    gq_bthd = gq.swapaxes(1, 2)  # (LB, T, Hq, Dh)
    gk_bthd = gk.swapaxes(1, 2)  # (LB, T, Hkv, Dh)
    gq1 = QM.apply_rope_adjoint(gq_bthd * inv_sd32, cos, sin)
    gk1 = QM.apply_rope_adjoint(gk_bthd, cos, sin)
    qkn = cache["qkn"].astype(jnp.float32)  # (LB, T, 3, Hkv, 2, half)
    qn = qkn[:, :, :2, :, :, :].reshape(L * B, T, Hq, Dh)
    kn = qkn[:, :, 2, :, :, :].reshape(L * B, T, Hkv, Dh)
    g_q_norm = jnp.sum((gq1 * qn).reshape(L, B, T, Hq, Dh), axis=(1, 2, 3))
    g_k_norm = jnp.sum((gk1 * kn).reshape(L, B, T, Hkv, Dh), axis=(1, 2, 3))

    g_qkv = TK.qkv_bwd_cat_frozen_gqa2_zt(
        cache["qkn"], cache["rq"], cache["rk"],
        th_st["q_norm"], th_st["k_norm"], cos, sin, gq, gk, gv,
        B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=ro_bf16,
    )
    u1_raw = cache["u1_raw"].astype(jnp.float32)
    u1_in = (u1_raw * th_st["ln1_g"][:, None, None, :]).reshape(L, N, D)
    g_Wqkv = _wgrad(u1_in, g_qkv)
    g_Wq = g_Wqkv[:, :, :Dq]
    g_Wk = g_Wqkv[:, :, Dq:Dq + Dkv]
    g_Wv = g_Wqkv[:, :, Dq + Dkv:]

    Wqkv_w = bpack["Wqkv_lin"] if (ro_bf16 and bpack["Wqkv_lin"].dtype == jnp.bfloat16) else jnp.concatenate([th_st["Wq"], th_st["Wk"], th_st["Wv"]], axis=2)
    du1_in_ct = _bmm_nt(g_qkv, Wqkv_w, ro_bf16 and (Wqkv_w.dtype == jnp.bfloat16)).reshape(L, B, T, D)
    g_ln1_g = jnp.sum(du1_in_ct * u1_raw, axis=(1, 2))

    # Embedding: the error at the input of block 0
    du0_ct = du1_in_ct[0] * th_st["ln1_g"][0]
    g_xi = cot_a[0] + QK.rms_norm_bwd(du0_ct, u1_raw[0], cache["rstd1"][0])

    _, vjp_emb = jax.vjp(lambda te: QM.embed({"tok_emb": te}, x, cfg), theta["tok_emb"])
    g_tok_emb = vjp_emb(g_xi)[0]

    g_blks = dict(
        ln1_g=g_ln1_g, Wq=g_Wq, Wk=g_Wk, Wv=g_Wv, Wo=g_Wo,
        q_norm=g_q_norm, k_norm=g_k_norm,
        ln2_g=g_ln2_g, W_gate=g_W_gate, W_up=g_W_up, W_down=g_W_down,
    )
    return QM.unstack_blocks(g_blks, g_tok_emb, L)


# ==============================================================================
# 5. TanPC gradient of one micro-batch
# ==============================================================================

def ep_tanpc_qwen(params, x, y, cfg: QM.QwenConfig, *, rope, preset="perfect_cached_p", ladder="edge_floor",
                  beta=0.05, ticks=500, lmin=0.38, lmax_mult=0.88, stop_tol=1e-2, stop_every=4, min_ticks=68,
                  gate_tol=1.0, equil_iters=6, equil_rho=0.60, max_ladder=62.0, local_cap=True):
    """TanPC weight gradient of the micro-batch (x, y) of shape (B, T), and a dict of diagnostics.

    Steps: operating-point cache; equilibration; heavy-ball relaxation on the band [lmin, lmax_mult * bound on
    lambda_max], at most `ticks` steps, stopped when the largest relative change of the errors between two checks
    `stop_every` steps apart is below stop_tol (after min_ticks); samples whose final over initial residual is not
    below gate_tol, or not finite, are dropped; readout.
    """
    assert ladder == "edge_floor" and stop_tol > 0 and gate_tol > 0
    # The wavefront below is written for 28 layers and covers the first 54 steps.
    assert cfg.n_layer == 28 and min_ticks >= 56 and ticks >= 56
    p_cfg = PRESETS[preset]
    cache_bf16 = p_cfg["cache_bf16"]
    wqkv_bf16 = p_cfg["wqkv_bf16"]
    wo_bf16 = p_cfg["wo_bf16"]
    wgu_bf16 = p_cfg["wgu_bf16"]
    wdown_bf16 = p_cfg["wdown_bf16"]
    lin_kw = dict(wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16, wgu_bf16=wgu_bf16, wdown_bf16=wdown_bf16)

    theta = params["theta"]
    B, T = x.shape
    L = cfg.n_layer
    cos, sin = rope

    bpack = QK.pack_blocks_qwen(
        theta, L, fwd_bf16=cache_bf16,
        wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16, wgu_bf16=wgu_bf16, wdown_bf16=wdown_bf16,
    )

    # 1. Operating point
    cache = build_tan_cache(
        params, bpack, x, y, cos, sin, cfg,
        cache_bf16=cache_bf16,
    )

    # 2. Equilibration (bf16 Jacobian products)
    eq = equilibrate_tan(
        theta, bpack, cache, cos, sin, cfg,
        iters=equil_iters, equil_rho=equil_rho, max_ladder=max_ladder, local_cap=local_cap,
    )

    ratios = eq["ratios"]
    ro = eq["ro"]
    log_C = eq["log_C"]
    inv_D = eq["inv_D"]
    c_beta = jnp.exp(log_C) * jnp.float32(beta)
    gC_scaled = c_beta[:, None, None] * cache["gC_last"]

    # 3. Band of the heavy ball: [lmin, lmax_mult * bound on lambda_max], per sample
    lmax_eff = jnp.float32(lmax_mult) * lmax_analytic_tan(eq, cfg)
    alpha, mu = QM.heavy_ball(jnp.float32(lmin), lmax_eff)
    alpha_b = jnp.broadcast_to(jnp.asarray(alpha, jnp.float32), (B,))
    mu_b = jnp.broadcast_to(jnp.asarray(mu, jnp.float32), (B,))
    mu4 = mu_b[None, :, None, None]
    if inv_D is not None:
        al_ahf = tuple(alpha_b[None, :] * d for d in inv_D)
    else:
        al_ahf = (jnp.broadcast_to(alpha_b[None, :], (L, B)),) * 3

    # Residual norm at step 1
    r0 = _norm_safe_b(gC_scaled, B)

    bp_a0 = _slice_keys(bpack, _ATTN_BP_KEYS, 1, L)

    def _run_stage(u, u_prev, l_start, n_ticks, uh16_init=None, return_uh16=False):
        """n_ticks relaxation steps on layers [l_start, L), two per scan iteration."""
        al_s = tuple(a[l_start:] for a in al_ahf)
        a_lo = l_start + 1
        bp_a_s = bp_a0 if l_start == 0 else (_slice_keys(bpack, _ATTN_BP_KEYS, a_lo, L) if a_lo < L else None)
        bp_m_s = bpack if l_start == 0 else _slice_keys(bpack, _MLP_BP_KEYS, l_start, L)

        def one_tick16(uu, uup, uh16_c):
            return tan_hb_tick_fused(
                bpack, cache, uu, uup, gC_scaled, ratios, al_s, mu_b, cos, sin, cfg,
                uh16=uh16_c, l_start=l_start, bp_a=bp_a_s, bp_m=bp_m_s, **lin_kw,
            )
        def pair16(c, _):
            c1 = one_tick16(*c)
            c2 = one_tick16(*c1)
            return c2, None
        pairs, rem = divmod(n_ticks, 2)
        c = (u, u_prev, u[1].astype(jnp.bfloat16) if uh16_init is None else uh16_init)
        if pairs > 0:
            c, _ = lax.scan(pair16, c, None, length=pairs)
        if rem == 1:
            c = one_tick16(*c)
        return c if return_uh16 else (c[0], c[1])

    def probe_tick_fused(u, u_prev, uh16_c):
        """Full-depth relaxation step that also returns the errors."""
        u_new, u_old, uh16_new, e_ahf = tan_hb_tick_fused(
            bpack, cache, u, u_prev, gC_scaled, ratios, al_ahf, mu_b, cos, sin, cfg,
            uh16=uh16_c, l_start=0, bp_a=bp_a0, bp_m=bpack, return_e=True, **lin_kw,
        )
        return u_new, u_old, u_prev, uh16_new, e_ahf

    # 4. Causal wavefront. The vertices start at zero and the cost enters at the last vertex, so at step t only
    # the top (t + 1) // 2 layers are non-zero; the first 54 steps run on those layers only (exact).
    # Step 1: u_f[L-1] = -alpha_f * gC.
    uf_1 = -al_ahf[2][L - 1:L, :, None, None] * gC_scaled[None]
    ua_1 = jnp.zeros((1, B, T, cfg.d_model), jnp.float32)
    uh_1 = jnp.zeros((1, B, T, cfg.d_ffn), jnp.float32)
    u_s = (ua_1, uh_1, uf_1)
    up_s = (jnp.zeros_like(ua_1), jnp.zeros_like(uh_1), jnp.zeros_like(uf_1))

    def _grow(u_cur, up_cur, cur_k, new_k):
        if new_k == cur_k:
            return u_cur, up_cur
        pad_k = new_k - cur_k
        p = lambda a: jnp.concatenate([jnp.zeros((pad_k,) + a.shape[1:], a.dtype), a], axis=0)
        return tuple(p(a) for a in u_cur), tuple(p(a) for a in up_cur)

    # (active layers, steps): step 2 on 1 layer, then 4 steps each on 3, 5, ..., 27 layers (steps 3..54)
    wf_sched = [(1, 1)] + [(k, 4) for k in range(3, L, 2)]
    t_done = 54

    cur_k = 1
    for new_k, n_st in wf_sched:
        u_s, up_s = _grow(u_s, up_s, cur_k, new_k)
        cur_k = new_k
        u_s, up_s = _run_stage(u_s, up_s, l_start=L - new_k, n_ticks=n_st)
    u_cur, up_cur = _grow(u_s, up_s, cur_k, L)

    # 5. Full-depth relaxation with the stopping rule, checked every stop_every steps
    first_check = max(stop_every, min_ticks - stop_every, ((t_done + stop_every) // stop_every) * stop_every)
    rem_to_first = first_check - t_done
    u_cur, up_cur, uh16_cur = _run_stage(u_cur, up_cur, l_start=0, n_ticks=rem_to_first - 1, return_uh16=True)
    u_cur, up_cur, upp_cur, uh16_cur, e_ro0 = probe_tick_fused(u_cur, up_cur, uh16_cur)

    def chunk_f(c):
        u, up, _upp, uh16_c, t, _ch, e_prev = c
        u, up, uh16_c = _run_stage(u, up, l_start=0, n_ticks=stop_every - 1, uh16_init=uh16_c, return_uh16=True)
        u, up, upp, uh16_c, e_ro = probe_tick_fused(u, up, uh16_c)
        change = _e_rel_change_lmax(e_ro, e_prev)
        return u, up, upp, uh16_c, t + stop_every, change, e_ro

    def cond_f(c):
        t, change = c[4], c[5]
        return (t < ticks) & ((t < min_ticks) | (change >= stop_tol))

    init_c = (u_cur, up_cur, upp_cur, uh16_cur, jnp.int32(first_check), jnp.float32(jnp.inf), e_ro0)
    u_fin, up_fin, upp_fin, _, used, change, e_ro_fin = lax.while_loop(cond_f, chunk_f, init_c)
    # Residual of the last step, recovered from the heavy-ball update
    g_fin = tuple(
        (up_ + mu4 * (up_ - upp_) - uf_) / (al[:, :, None, None] + 1e-30)
        for uf_, up_, upp_, al in zip(u_fin, up_fin, upp_fin, al_ahf)
    )
    r1 = _gnorm_safe(g_fin, B)
    resid = jnp.stack([r0, r1])

    # 6. Per-sample gate and readout
    ratio = resid[-1] / (resid[0] + 1e-30)
    keep = (
        jnp.isfinite(ratio)
        & jnp.all(jnp.stack([jnp.all(jnp.isfinite(a.reshape(a.shape[0], B, -1)), axis=(0, 2)) for a in u_fin]), 0)
        & jnp.all(jnp.stack([jnp.all(jnp.isfinite(a.reshape(a.shape[0], B, -1)), axis=(0, 2)) for a in e_ro_fin]), 0)
    )
    keep = keep & (ratio < gate_tol)

    keep4 = keep.reshape(1, B, 1, 1)
    e_masked = tuple(jnp.where(keep4, e_, 0.0) for e_ in e_ro_fin)
    g_theta = tan_readout_qwen(
        theta, bpack, cache, x, e_masked, beta, ro, cos, sin, cfg, ro_bf16=p_cfg["ro_bf16"],
    )

    # Head gradient: the one computed with the cache if no sample is dropped, else recomputed on the kept samples
    z_last_free = cache["z_last"]
    def head_masked():
        w_b = keep.astype(jnp.float32)[:, None]
        z_safe = jnp.where(keep[:, None, None], z_last_free, 0.0)
        def fn(psi, tok_emb):
            B_, T_, D_ = z_safe.shape
            h = (QM.rms_norm(z_safe, cfg.rms_eps) * psi["ln_g"]).reshape(B_ * T_, D_)
            y_all = y.reshape(B_ * T_)
            m_all = jnp.broadcast_to(w_b, (B_, T_)).reshape(B_ * T_)
            Wd = tok_emb.T
            ch = cfg.head_chunk
            if (B_ * T_) <= ch or ((B_ * T_) % ch) != 0:
                lg = (h @ Wd).astype(jnp.float32)
                lse = jax.scipy.special.logsumexp(lg, axis=-1)
                return jnp.sum((lse - lg[jnp.arange(B_ * T_), y_all]) * m_all) / jnp.float32(B_ * T_)
            n_ch = (B_ * T_) // ch
            def bd(acc, inp):
                hc, yc, mc = inp
                lg = (hc @ Wd).astype(jnp.float32)
                lse = jax.scipy.special.logsumexp(lg, axis=-1)
                return acc + jnp.sum((lse - lg[jnp.arange(ch), yc]) * mc), None
            tot, _ = lax.scan(bd, jnp.float32(0.0),
                              (h.reshape(n_ch, ch, D_), y_all.reshape(n_ch, ch), m_all.reshape(n_ch, ch)))
            return tot / jnp.float32(B_ * T_)
        return jax.grad(fn, argnums=(0, 1))(params["psi"], params["theta"]["tok_emb"])
    g_psi, g_tok_head = lax.cond(
        jnp.all(keep),
        lambda: (cache["g_psi_free"], cache["g_tok_head_free"]),
        head_masked,
    )

    g_theta = dict(g_theta)
    g_theta["tok_emb"] = g_theta["tok_emb"] + g_tok_head
    grads = {"theta": g_theta, "psi": g_psi}

    # Diagnostics: lmax = upper edge of the band; ladder = range of the mean log10-scales over the vertices
    log_sa, log_sh, log_sf = eq["log_s"]
    all_log10 = jnp.concatenate([log_sa, log_sh, log_sf], axis=0) / jnp.float32(math.log(10.0))
    mean_log10 = jnp.mean(all_log10, axis=1)
    info = dict(
        lmax=jnp.max(jnp.asarray(lmax_eff, jnp.float32)),
        ladder=jnp.max(mean_log10) - jnp.min(mean_log10),
        log10_C=jnp.mean(log_C) / jnp.float32(math.log(10.0)),
        gated=1.0 - jnp.mean(keep.astype(jnp.float32)),
        ratio_max=jnp.max(jnp.where(jnp.isfinite(ratio), ratio, jnp.inf)),
        ratio_med=jnp.median(ratio),
        ticks=jnp.asarray(used, jnp.float32),
    )
    return grads, info

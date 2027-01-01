"""ΔPC on Qwen3-0.6B (Section 3, Appendix E): the gradient of one micro-batch.

The relaxation carries the vertex values z = z_free + scaled u and, at every relaxation step, recomputes the
forward activations and the output-head gradient at the current z (nothing from the forward pass is stored). Each
block has three vertices (a, h, f; see qwen_model.py). Kernels: dpc_kernels.py, and the shared ones in
../tanpc_opt/tanpc_kernels.py. Entry point: ep_live_qwen, called by ../dpc/train_dpc.py.
"""
import functools
import math
import os
import sys
import jax
import jax.numpy as jnp
from jax import lax
from jax.experimental import pallas as pl

_HERE = os.path.dirname(os.path.abspath(__file__))
_QWEN_DIR = os.path.dirname(_HERE)
for _p in (_QWEN_DIR, os.path.join(_QWEN_DIR, "tanpc_opt"), _HERE):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import qwen_model as QM
import qwen_kernels as QK
import tanpc_kernels as TK
import dpc_kernels as LK
from qwen_tanpc import (_bmm, _bmm_nt, _slice_keys, _gnorm_safe, _norm_safe_b, _e_rel_change_lmax,
                        free_phase_fast, lanczos_gain, edge_floor_scales, lmax_analytic_tan)


# Numerics of the run. bf16 matmuls (fp32 accumulation) for the forward activations and the four block matrices;
# in the attention of the relaxation and readout, q k^T inside the exponential in TF32 and the other products in
# bf16 (all bf16 in the equilibration); initial forward pass and output head in fp32 (TF32 matmuls); readout
# matmuls in bf16.
PRESETS = {
    "perfect_hybrid": dict(
        fwd_bf16=True, wqkv_bf16=True, wo_bf16=True, wgu_bf16=True, wdown_bf16=True,
        ro_bf16=True,
    ),
}

_ATTN_BP_KEYS = ("Wqkv_fwd", "Wqkv_lin", "Wo_lin", "ln1_g", "q_norm", "k_norm")
_MLP_BP_KEYS = ("Wgu_fwd", "Wgu_lin", "Wdown_lin", "ln2_g")


def _attn_fwd_gqa_zt(q, k, v, causal=True, use_bf16=True):
    """Attention forward on (LB, H, T, Dh) inputs: o (LB, T, Hq, Dh) and log2-sum-exp (LB, Hq, T)."""
    LB, Hq, T, D = q.shape
    Hkv = k.shape[1]
    g = Hq // Hkv
    if use_bf16:
        q = q.astype(jnp.bfloat16) if q.dtype != jnp.bfloat16 else q
        k = k.astype(jnp.bfloat16) if k.dtype != jnp.bfloat16 else k
        v = v.astype(jnp.bfloat16) if v.dtype != jnp.bfloat16 else v
    bq = min(64, T)
    bk = min(64 if (use_bf16 or D <= 64) else 32, T)
    o_dt = jnp.bfloat16 if use_bf16 else jnp.float32
    qspec = pl.BlockSpec((None, None, bq, D), lambda i, j, h: (j, h, i, 0))
    kspec = pl.BlockSpec((None, None, T, D), lambda i, j, h: (j, h // g, 0, 0))
    ospec = pl.BlockSpec((None, bq, None, D), lambda i, j, h: (j, i, h, 0))
    lspec = pl.BlockSpec((None, None, bq), lambda i, j, h: (j, h, i))
    return pl.pallas_call(
        functools.partial(QK._fwd_fast_k, causal=causal, block_q=bq, block_k=bk, block_d=D, use_bf16=use_bf16),
        grid=(pl.cdiv(T, bq), LB, Hq),
        in_specs=[qspec, kspec, kspec],
        out_specs=[ospec, lspec],
        out_shape=[jax.ShapeDtypeStruct((LB, T, Hq, D), o_dt),
                   jax.ShapeDtypeStruct((LB, Hq, T), jnp.float32)],
        compiler_params=dict(triton=dict(num_warps=4, num_stages=2)),
        name=f"live_eq_attn_fwd_{int(use_bf16)}",
    )(q, k, v)


# ==============================================================================
# 1. Relaxation step
# ==============================================================================

def _attn_slice_live_compact(z_f, u_f, u_a, r_f2a, bp_a, cos, sin, cfg: QM.QwenConfig, *,
                             n_layers, fwd_bf16, wqkv_bf16, wo_bf16):
    """Attention edges f_{l-1} -> a_l of the last n_layers layers, at the current z: error at a_l and the
    transposed Jacobian applied to it, before the RMSNorm backward (done by the caller's fused kernel)."""
    K = n_layers
    B, T, D = z_f.shape[1], z_f.shape[2], z_f.shape[3]
    N = B * T
    Hq, Hkv, Dh = cfg.n_head, cfg.n_kv_head, cfg.head_dim
    Dq = cfg.q_dim
    inv_sd = 1.0 / math.sqrt(Dh)

    # RMSNorm forward and JVP on z_f[0:K], u_f[0:K]
    u1_in, du1_in, rstd1 = LK.triton_rmsnorm_fwd_jvp_off(
        z_f, u_f, bp_a["ln1_g"], eps=cfg.rms_eps, u_bf16=fwd_bf16, du_bf16=wqkv_bf16,
        n_layers=K, z_off=0, u_off=0,
    )
    qkv = _bmm(u1_in, bp_a["Wqkv_fwd"], fwd_bf16, out_bf16=fwd_bf16)
    dqkv = _bmm(du1_in, bp_a["Wqkv_lin"], wqkv_bf16, out_bf16=wqkv_bf16)

    q, dq, k, dk, v_bhtd, dv_bhtd, rq, rk = QK.qkv_qknorm_rope_fwd_jvp_gqa2_zt(
        qkv, dqkv, bp_a["q_norm"], bp_a["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
        eps=cfg.rms_eps, q_scale=inv_sd, out_bf16=False,
    )
    o, lse2, do = LK.attn_fwd_jvp_hybrid_gqa_zt(
        q, k, v_bhtd, dq, dk, dv_bhtd, causal=True, do_bf16=wo_bf16,
    )
    du_branch = _bmm(do.reshape(K, N, Dq), bp_a["Wo_lin"], wo_bf16, out_bf16=wo_bf16).reshape(K, B, T, D)

    # Error at a_l, l >= 1 (layer offsets 1 into u_a and 0 into u_f)
    e_a_rest, ct_o_in = TK.attn_err_compact(
        u_a, u_f, du_branch, r_f2a, branch_scale=cfg.branch_scale, ct_bf16=wo_bf16,
        ua_off=1, up_off=0,
    )
    ct_o = _bmm_nt(ct_o_in, bp_a["Wo_lin"], wo_bf16, out_bf16=True).reshape(K * B, T, Hq, Dh)

    gq, gk, gv = TK.attn_bwd_gqa2_zt(
        q, k, v_bhtd, o, lse2, ct_o,
        causal=True, hybrid=True, out_bf16=wqkv_bf16, kb_off=0,
    )
    g_qkv = QK.qkv_qknorm_rope_bwd_cat_gqa2_zt(
        qkv, rq, rk, bp_a["q_norm"], bp_a["k_norm"], cos, sin, gq, gk, gv,
        B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=wqkv_bf16,
    )
    du1_ct = _bmm_nt(g_qkv, bp_a["Wqkv_lin"], wqkv_bf16, out_bf16=wqkv_bf16).reshape(K, B, T, D)
    return e_a_rest, du1_ct, rstd1


def live_hb_tick_fused(bpack, hpack, z_af, u_ahf, up_ahf, y, c_beta, ratios, zstep_af, al_ahf, mu,
                       cos, sin, cfg: QM.QwenConfig, *,
                       uh16, l_start=0, fwd_bf16=True, wqkv_bf16=True, wo_bf16=True, wgu_bf16=True, wdown_bf16=True,
                       bp_a=None, bp_m=None, return_e=False):
    """One heavy-ball relaxation step on layers [l_start, L), with the forward pass and the output head
    recomputed at the current z.
    z_af: current values of the a and f vertices; u_ahf, up_ahf: current and previous scaled displacements
    (a, h, f); zstep_af: scales that map a step of u to a step of z; uh16: bf16 copy of u_h. bp_a / bp_m: weights
    already sliced to the active layers. Returns (new z, new u, current u, bf16 u_h[, errors (e_a, e_h, e_f)]).
    """
    mu4 = jnp.asarray(mu, jnp.float32).reshape(1, -1, 1, 1)
    za, zf = z_af
    ua, uh, uf = u_ahf
    upa, uph, upf = up_ahf
    ala, alh, alf = al_ahf
    zsa, zsf = zstep_af
    r_f2a, r_a2h, r_a2f, r_h2f = ratios
    L = cfg.n_layer
    K, B, T, D = ua.shape
    N, F = B * T, cfg.d_ffn

    # 1. Attention edges of layers [l_start + 1, L)
    a_lo = l_start + 1
    if a_lo < L:
        bp_a_eff = _slice_keys(bpack, _ATTN_BP_KEYS, a_lo, L) if bp_a is None else bp_a
        e_a_rest, du1_ct, rstd1 = _attn_slice_live_compact(
            zf, uf, ua, r_f2a[a_lo - 1:], bp_a_eff, cos, sin, cfg,
            n_layers=K - 1, fwd_bf16=fwd_bf16, wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16,
        )
    else:
        bp_a_eff, e_a_rest, du1_ct, rstd1 = None, None, None, None

    # 2. MLP output edge h -> f (and the skip edge a -> f)
    bp_m_eff = (_slice_keys(bpack, _MLP_BP_KEYS, l_start, L) if l_start > 0 else bpack) if bp_m is None else bp_m
    uh_in = uh16 if wdown_bf16 else uh
    df_branch = _bmm(uh_in.reshape(K, N, F), bp_m_eff["Wdown_lin"], wdown_bf16, out_bf16=wdown_bf16).reshape(K, B, T, D)
    e_f, re_fh_in = TK.mlp_out_err_compact(
        uf, ua, df_branch, r_a2f[l_start:], r_h2f[l_start:], branch_scale=cfg.branch_scale, ct_bf16=wdown_bf16,
    )
    dh_f = _bmm_nt(re_fh_in, bp_m_eff["Wdown_lin"], wdown_bf16, out_bf16=wdown_bf16).reshape(K, B, T, F)

    # 3. SwiGLU edge a -> h at the current z_a, with the update of u_h
    u2_in, du2_in, rstd2 = LK.triton_rmsnorm_fwd_jvp_off(
        za, ua, bp_m_eff["ln2_g"], eps=cfg.rms_eps, u_bf16=fwd_bf16, du_bf16=wgu_bf16,
    )
    gu = _bmm(u2_in, bp_m_eff["Wgu_fwd"], fwd_bf16, out_bf16=fwd_bf16)
    dgu = _bmm(du2_in, bp_m_eff["Wgu_lin"], wgu_bf16, out_bf16=wgu_bf16)
    sw_res = LK.swiglu_live_hb_fused(
        gu, dgu, uh, uph, dh_f, r_a2h[l_start:], alh, mu,
        out_bf16=wgu_bf16, emit_eh=return_e,
    )
    if return_e:
        dgu_ct, uh_new, uh_new16, e_h = sw_res
    else:
        dgu_ct, uh_new, uh_new16 = sw_res
        e_h = None
    du2_ct = _bmm_nt(dgu_ct, bp_m_eff["Wgu_lin"], wgu_bf16, out_bf16=wgu_bf16).reshape(K, B, T, D)

    # 4. Output-head gradient at the current last vertex
    gC_last = QK.live_head_grad_qwen(
        hpack, zf[-1], y, eps=cfg.rms_eps, chunk_tokens=cfg.head_chunk,
    )
    gC_scaled = c_beta[:, None, None] * gC_last

    # 5. RMSNorm backward, errors and heavy-ball update of u_a, u_f, z_a, z_f
    ua_new, za_new = LK.rmsnorm_bwd_hb_live_ua_fused(
        du2_ct, za, rstd2, bp_m_eff["ln2_g"], ua, upa, e_a_rest, e_f, r_a2f[l_start:], ala, mu, zsa,
    )
    if a_lo < L:
        uf_new, zf_new = LK.rmsnorm_bwd_hb_live_uf_fused(
            du1_ct, zf, rstd1, bp_a_eff["ln1_g"], uf, upf, e_f, e_a_rest, r_f2a[a_lo - 1:], gC_scaled, alf, mu, zsf,
        )
    else:
        du_f = mu4 * (uf - upf) - alf[:, :, None, None] * (e_f + gC_scaled[None])
        uf_new = uf + du_f
        zf_new = zf + zsf[:, :, None, None] * du_f

    z_new = (za_new, zf_new)
    u_new = (ua_new, uh_new, uf_new)
    if return_e:
        e_a = jnp.concatenate([ua[0:1], e_a_rest], axis=0) if e_a_rest is not None else ua
        return z_new, u_new, u_ahf, uh_new16, (e_a, e_h, e_f)
    return z_new, u_new, u_ahf, uh_new16


# ==============================================================================
# 2. Equilibration
# ==============================================================================

def equilibrate_live(theta, bpack_eq, z0_af, x_inj, cos, sin, cfg: QM.QwenConfig, *,
                     iters=6, equil_rho=0.60, max_ladder=62.0, local_cap=True):
    """Gains of the edges at the forward pass (bf16 Jacobian products) and the scales built from them
    (qwen_tanpc.edge_floor_scales). Also returns zstep, the factors that map a step of u to a step of z."""
    za, zf = z0_af
    L, B, T, D = za.shape
    N = B * T
    Hq, Hkv, Dh, F = cfg.n_head, cfg.n_kv_head, cfg.head_dim, cfg.d_ffn
    Dq = cfg.q_dim
    eps = cfg.rms_eps
    br = jnp.float32(cfg.branch_scale)
    inv_sd = 1.0 / math.sqrt(Dh)

    prevs = jnp.concatenate([x_inj[None], zf[:-1]], axis=0)
    u0 = jax.random.normal(jax.random.PRNGKey(0), (L, B, T, D), jnp.float32)

    # Quantities at the forward pass, used only here
    u1_raw, u1_in, rstd1 = TK.triton_rmsnorm_fwd_cache(prevs, bpack_eq["ln1_g"], eps=eps, cache_bf16=True, u_in_bf16=True)
    qkv = _bmm(u1_in, bpack_eq["Wqkv_fwd"], True, out_bf16=True)
    q_att, k_att, v_att, qkn, rq, rk = TK.qkv_qknorm_rope_cache_gqa2_zt(
        qkv, bpack_eq["q_norm"], bpack_eq["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
        eps=eps, q_scale=inv_sd, out_bf16=True, cache_bf16=True,
    )
    o_att, lse2 = _attn_fwd_gqa_zt(q_att, k_att, v_att, causal=True, use_bf16=True)

    u2_raw, u2_in, rstd2 = TK.triton_rmsnorm_fwd_cache(za, bpack_eq["ln2_g"], eps=eps, cache_bf16=True, u_in_bf16=True)
    gu = _bmm(u2_in, bpack_eq["Wgu_fwd"], True, out_bf16=True)
    spv_s, _ = TK.swiglu_cache_fwd(gu, B, T, F, cache_bf16=True)

    def hid_jtj(uv):
        """J^T J of the SwiGLU edge a -> h."""
        du = TK.triton_rmsnorm_jvp_frozen(uv, u2_raw, rstd2, bpack_eq["ln2_g"], du_bf16=True)
        dgu = _bmm(du, bpack_eq["Wgu_lin"], True, out_bf16=True)
        dgu_ct = TK.swiglu_jtj_fused(spv_s, dgu, B, T, F, out_bf16=True)
        du_ct = _bmm_nt(dgu_ct, bpack_eq["Wgu_lin"], True, out_bf16=True).reshape(L, B, T, D)
        return TK.triton_rmsnorm_bwd_frozen(du_ct, u2_raw, rstd2, bpack_eq["ln2_g"])

    def att_jtj(uv):
        """J^T J of the attention edge f_{l-1} -> a_l (identity plus the scaled branch)."""
        du1 = TK.triton_rmsnorm_jvp_frozen(uv, u1_raw, rstd1, bpack_eq["ln1_g"], du_bf16=True)
        dqkv = _bmm(du1, bpack_eq["Wqkv_lin"], True, out_bf16=True)
        dq, dk, dv = TK.qkv_tan_gqa2_zt(
            dqkv, qkn, rq, rk, bpack_eq["q_norm"], bpack_eq["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
            q_scale=inv_sd, out_bf16=True,
        )
        do = TK.attn_tan_gqa_zt(q_att, k_att, v_att, dq, dk, dv, o_att, lse2, causal=True, do_bf16=True)
        y_br = _bmm(do.reshape(L, N, Dq), bpack_eq["Wo_lin"], True, out_bf16=True).reshape(L, B, T, D)
        y_vec = uv + (br * y_br.astype(jnp.float32) if cfg.branch_scale != 1.0 else y_br.astype(jnp.float32))
        ct_o_in = (br * y_vec if cfg.branch_scale != 1.0 else y_vec).reshape(L, N, D)
        ct_o = _bmm_nt(ct_o_in, bpack_eq["Wo_lin"], True, out_bf16=True).reshape(L * B, T, Hq, Dh)
        gq, gk, gv = TK.attn_bwd_gqa2_zt(
            q_att, k_att, v_att, o_att, lse2, ct_o, causal=True, out_bf16=True,
        )
        g_qkv = TK.qkv_bwd_cat_frozen_gqa2_zt(
            qkn, rq, rk, bpack_eq["q_norm"], bpack_eq["k_norm"], cos, sin, gq, gk, gv,
            B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=True,
        )
        du1_ct = _bmm_nt(g_qkv, bpack_eq["Wqkv_lin"], True, out_bf16=True).reshape(L, B, T, D)
        return TK.triton_rmsnorm_bwd_add_frozen(du1_ct, u1_raw, rstd1, bpack_eq["ln1_g"], y_vec)

    g_hids = lanczos_gain(hid_jtj, u0, iters)
    W_down_st = jnp.stack([theta[f"b{l}"]["W_down"] for l in range(L)], axis=0)
    g_hfs = abs(cfg.branch_scale) * jax.vmap(lambda W: QK.mat_op_norm(W, B))(W_down_st)
    g_atts = lanczos_gain(att_jtj, u0, iters)

    eq = edge_floor_scales(g_atts, g_hids, g_hfs, equil_rho=equil_rho, max_ladder=max_ladder, local_cap=local_cap)
    log_sa, log_sh, log_sf = eq["log_s"]
    log_C = eq["log_C"]
    eq["zstep"] = (
        jnp.exp(log_sa - log_C[None, :]),
        jnp.exp(log_sh - log_C[None, :]),
        jnp.exp(log_sf - log_C[None, :]),
    )
    return eq


# ==============================================================================
# 3. Readout at the final state
# ==============================================================================

def live_readout(theta, bpack, x, z_af, e_hat_ahf, beta, ro_ahf, zstep_h, cos, sin, cfg: QM.QwenConfig, *,
                 ro_bf16=True):
    """Local weight gradients -(1 / (beta B)) e x^T at the final vertex values z_af, from the scaled errors e_hat
    and the readout factors ro (which undo the scales)."""
    B, T = x.shape
    L, D, F = cfg.n_layer, cfg.d_model, cfg.d_ffn
    Hq, Hkv, Dh = cfg.n_head, cfg.n_kv_head, cfg.head_dim
    Dq, Dkv = cfg.q_dim, cfg.kv_dim
    N = B * T
    eps = cfg.rms_eps
    br = jnp.float32(cfg.branch_scale)
    inv_sd = 1.0 / math.sqrt(Dh)
    inv_sd32 = jnp.float32(inv_sd)

    def _wgrad(a, b):
        if ro_bf16:
            ab = a if a.dtype == jnp.bfloat16 else a.astype(jnp.bfloat16)
            bb = b if b.dtype == jnp.bfloat16 else b.astype(jnp.bfloat16)
            return lax.dot_general(ab, bb, (((1,), (1,)), ((0,), (0,))), preferred_element_type=jnp.float32)
        return lax.dot_general(a, b, (((1,), (1,)), ((0,), (0,))))

    za, zf = z_af
    ea, eh, ef = e_hat_ahf
    roa, roh, rof = ro_ahf
    inv_bB = jnp.float32(-1.0 / (beta * B))

    cot_a = (roa[:, :, None, None] * inv_bB) * ea
    cot_h = (roh[:, :, None, None] * inv_bB) * eh
    cot_f = (rof[:, :, None, None] * inv_bB) * ef

    th_st = QM.stack_blocks(theta, L)
    x_inj = QM.embed(theta, x, cfg)
    prevs = jnp.concatenate([x_inj[None], zf[:-1]], axis=0)

    # MLP at z_a
    u2_raw, u2_in, _ = TK.triton_rmsnorm_fwd_cache(za, th_st["ln2_g"], eps=eps, cache_bf16=False, u_in_bf16=ro_bf16)
    Wgu_w = bpack["Wgu_lin"] if (ro_bf16 and bpack["Wgu_lin"].dtype == jnp.bfloat16) else jnp.concatenate([th_st["W_gate"], th_st["W_up"]], axis=2)
    use_wgu16 = bool(ro_bf16 and Wgu_w.dtype == jnp.bfloat16)
    gu = _bmm(u2_in, Wgu_w, use_wgu16, out_bf16=False).reshape(L, B, T, 2 * F)
    g_pre, v_pre = gu[..., :F], gu[..., F:]
    sig = jax.nn.sigmoid(g_pre)
    s_act = g_pre * sig
    sp_v = sig * (1.0 + g_pre * (1.0 - sig)) * v_pre

    zh = s_act * v_pre + zstep_h[:, :, None, None] * eh
    cot_f_br = (br * cot_f if cfg.branch_scale != 1.0 else cot_f).reshape(L, N, D)
    g_W_down = _wgrad(zh.reshape(L, N, F), cot_f_br)

    dgu_ct = jnp.concatenate([cot_h * sp_v, cot_h * s_act], axis=-1).reshape(L, N, 2 * F)
    g_Wgu = _wgrad(u2_in, dgu_ct)
    g_W_gate, g_W_up = g_Wgu[:, :, :F], g_Wgu[:, :, F:]
    du2_in_ct = _bmm_nt(dgu_ct, Wgu_w, use_wgu16).reshape(L, B, T, D)
    g_ln2_g = jnp.sum(du2_in_ct * u2_raw, axis=(1, 2))

    # Attention at the block inputs [x_inj, z_f[:-1]]
    u1_raw, u1_in, rstd1 = TK.triton_rmsnorm_fwd_cache(prevs, th_st["ln1_g"], eps=eps, cache_bf16=False, u_in_bf16=ro_bf16)
    Wqkv_w = bpack["Wqkv_lin"] if (ro_bf16 and bpack["Wqkv_lin"].dtype == jnp.bfloat16) else jnp.concatenate([th_st["Wq"], th_st["Wk"], th_st["Wv"]], axis=2)
    use_qkv16 = bool(ro_bf16 and Wqkv_w.dtype == jnp.bfloat16)
    qkv = _bmm(u1_in, Wqkv_w, use_qkv16, out_bf16=False)

    q_att, k_att, v_att, qkn, rq, rk = TK.qkv_qknorm_rope_cache_gqa2_zt(
        qkv, th_st["q_norm"], th_st["k_norm"], cos, sin, B, T, Hq, Hkv, Dh,
        eps=eps, q_scale=inv_sd, out_bf16=False, cache_bf16=False,
    )
    o_att, lse2 = _attn_fwd_gqa_zt(q_att, k_att, v_att, causal=True, use_bf16=False)

    cot_a_br = (br * cot_a if cfg.branch_scale != 1.0 else cot_a).reshape(L, N, D)
    g_Wo = _wgrad(o_att.reshape(L, N, Dq), cot_a_br)

    Wo_w = bpack["Wo_lin"] if (ro_bf16 and bpack["Wo_lin"].dtype == jnp.bfloat16) else th_st["Wo"]
    use_wo16 = bool(ro_bf16 and Wo_w.dtype == jnp.bfloat16)
    ct_o = _bmm_nt(cot_a_br, Wo_w, use_wo16, out_bf16=True).reshape(L * B, T, Hq, Dh)
    gq, gk, gv = TK.attn_bwd_gqa2_zt(
        q_att, k_att, v_att, o_att, lse2, ct_o,
        causal=True, hybrid=True, out_bf16=ro_bf16,
    )

    # QK-norm gains
    gq_bthd = gq.swapaxes(1, 2)
    gk_bthd = gk.swapaxes(1, 2)
    gq1 = QM.apply_rope_adjoint(gq_bthd * inv_sd32, cos, sin)
    gk1 = QM.apply_rope_adjoint(gk_bthd, cos, sin)
    qn = qkn[:, :, :2, :, :, :].reshape(L * B, T, Hq, Dh)
    kn = qkn[:, :, 2, :, :, :].reshape(L * B, T, Hkv, Dh)
    g_q_norm = jnp.sum((gq1 * qn).reshape(L, B, T, Hq, Dh), axis=(1, 2, 3))
    g_k_norm = jnp.sum((gk1 * kn).reshape(L, B, T, Hkv, Dh), axis=(1, 2, 3))

    g_qkv = TK.qkv_bwd_cat_frozen_gqa2_zt(
        qkn, rq, rk, th_st["q_norm"], th_st["k_norm"], cos, sin, gq, gk, gv,
        B, T, Hq, Hkv, Dh, q_scale=inv_sd, out_bf16=ro_bf16,
    )
    g_Wqkv = _wgrad(u1_in, g_qkv)
    g_Wq = g_Wqkv[:, :, :Dq]
    g_Wk = g_Wqkv[:, :, Dq:Dq + Dkv]
    g_Wv = g_Wqkv[:, :, Dq + Dkv:]

    du1_in_ct = _bmm_nt(g_qkv, Wqkv_w, use_qkv16).reshape(L, B, T, D)
    g_ln1_g = jnp.sum(du1_in_ct * u1_raw, axis=(1, 2))

    # Embedding: the error at the input of block 0
    du0_ct = du1_in_ct[0] * th_st["ln1_g"][0]
    g_xi = cot_a[0] + QK.rms_norm_bwd(du0_ct, u1_raw[0], rstd1[0])

    _, vjp_emb = jax.vjp(lambda te: QM.embed({"tok_emb": te}, x, cfg), theta["tok_emb"])
    g_tok_emb = vjp_emb(g_xi)[0]

    g_blks = dict(
        ln1_g=g_ln1_g, Wq=g_Wq, Wk=g_Wk, Wv=g_Wv, Wo=g_Wo,
        q_norm=g_q_norm, k_norm=g_k_norm,
        ln2_g=g_ln2_g, W_gate=g_W_gate, W_up=g_W_up, W_down=g_W_down,
    )
    return QM.unstack_blocks(g_blks, g_tok_emb, L)


# ==============================================================================
# 4. ΔPC gradient of one micro-batch
# ==============================================================================

def ep_live_qwen(params, x, y, cfg: QM.QwenConfig, *, rope, preset="perfect_hybrid", ladder="edge_floor",
                 beta=0.05, ticks=500, lmin=0.38, lmax_mult=0.88, stop_tol=1e-2, stop_every=4, min_ticks=68,
                 gate_tol=1.0, equil_iters=6, equil_rho=0.60, max_ladder=62.0, local_cap=True):
    """ΔPC weight gradient of the micro-batch (x, y) of shape (B, T), and a dict of diagnostics.

    Steps: forward pass; equilibration at the forward pass; heavy-ball relaxation on the band
    [lmin, lmax_mult * bound on lambda_max], at most `ticks` steps, stopped when the largest relative change of the
    errors between two checks `stop_every` steps apart is below stop_tol (after min_ticks); samples whose final over
    initial residual is not below gate_tol, or not finite, are dropped; readout at the final state.
    """
    assert ladder == "edge_floor" and stop_tol > 0 and gate_tol > 0
    # The wavefront below is written for 28 layers and covers the first 54 steps.
    assert cfg.n_layer == 28 and min_ticks >= 56 and ticks >= 56
    p_cfg = PRESETS[preset]
    fwd_bf16 = p_cfg["fwd_bf16"]
    wqkv_bf16 = p_cfg["wqkv_bf16"]
    wo_bf16 = p_cfg["wo_bf16"]
    wgu_bf16 = p_cfg["wgu_bf16"]
    wdown_bf16 = p_cfg["wdown_bf16"]
    tick_kw = dict(
        fwd_bf16=fwd_bf16, wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16,
        wgu_bf16=wgu_bf16, wdown_bf16=wdown_bf16,
    )

    theta = params["theta"]
    B, T = x.shape
    L = cfg.n_layer
    cos, sin = rope

    # 1. Forward pass: starting values z0 = (z0_a, z0_f)
    z0_a, z0_f, x_inj = free_phase_fast(theta, x, cfg, cos, sin)
    z0_af = (z0_a, z0_f)

    bpack = QK.pack_blocks_qwen(
        theta, L, fwd_bf16=fwd_bf16,
        wqkv_bf16=wqkv_bf16, wo_bf16=wo_bf16, wgu_bf16=wgu_bf16, wdown_bf16=wdown_bf16,
    )
    hpack = QK.pack_head_qwen(params)

    # 2. Equilibration
    eq = equilibrate_live(
        theta, bpack, z0_af, x_inj, cos, sin, cfg,
        iters=equil_iters, equil_rho=equil_rho, max_ladder=max_ladder, local_cap=local_cap,
    )

    ratios = eq["ratios"]
    zstep_a, zstep_h, zstep_f = eq["zstep"]
    zstep_af = (zstep_a, zstep_f)
    ro = eq["ro"]
    log_C = eq["log_C"]
    inv_D = eq["inv_D"]
    c_beta = jnp.exp(log_C) * jnp.float32(beta)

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

    bp_a0 = _slice_keys(bpack, _ATTN_BP_KEYS, 1, L)

    def _run_stage(z_cur, u, u_prev, l_start, n_ticks, uh16_init=None, return_uh16=False):
        """n_ticks relaxation steps on layers [l_start, L), two per scan iteration."""
        al_s = tuple(a[l_start:] for a in al_ahf)
        zs_s = (zstep_a[l_start:], zstep_f[l_start:])
        a_lo = l_start + 1
        bp_a_s = bp_a0 if l_start == 0 else (_slice_keys(bpack, _ATTN_BP_KEYS, a_lo, L) if a_lo < L else None)
        bp_m_s = bpack if l_start == 0 else _slice_keys(bpack, _MLP_BP_KEYS, l_start, L)

        def one_tick16(zc, uu, uup, uh16_c):
            return live_hb_tick_fused(
                bpack, hpack, zc, uu, uup, y, c_beta, ratios, zs_s, al_s, mu_b, cos, sin, cfg,
                uh16=uh16_c, l_start=l_start, bp_a=bp_a_s, bp_m=bp_m_s, **tick_kw,
            )
        def pair16(c, _):
            c1 = one_tick16(*c)
            c2 = one_tick16(*c1)
            return c2, None
        pairs, rem = divmod(n_ticks, 2)
        c = (z_cur, u, u_prev, u[1].astype(jnp.bfloat16) if uh16_init is None else uh16_init)
        if pairs > 0:
            c, _ = lax.scan(pair16, c, None, length=pairs)
        if rem == 1:
            c = one_tick16(*c)
        return c if return_uh16 else (c[0], c[1], c[2])

    def probe_tick_fused(z_cur, u, u_prev, uh16_c):
        """Full-depth relaxation step that also returns the errors, and the values z_cur they belong to."""
        z_new, u_new, u_old, uh16_new, e_ahf = live_hb_tick_fused(
            bpack, hpack, z_cur, u, u_prev, y, c_beta, ratios, zstep_af, al_ahf, mu_b, cos, sin, cfg,
            uh16=uh16_c, l_start=0, bp_a=bp_a0, bp_m=bpack, return_e=True, **tick_kw,
        )
        return z_new, u_new, u_old, u_prev, uh16_new, z_cur, e_ahf

    # Step 1 needs only the output head at the forward pass.
    gC_0 = QK.live_head_grad_qwen(hpack, z0_f[-1], y, eps=cfg.rms_eps, chunk_tokens=cfg.head_chunk)
    gC_0_scaled = c_beta[:, None, None] * gC_0
    r0 = _norm_safe_b(gC_0_scaled, B)

    # 4. Causal wavefront. The cost enters at the last vertex, so at step t only the top (t + 1) // 2 layers have
    # moved from the forward pass; the first 54 steps run on those layers only (exact).
    du_f1 = -al_ahf[2][L - 1:L, :, None, None] * gC_0_scaled[None]
    za_s = z0_a[L - 1:L]
    zf_s = z0_f[L - 1:L] + zstep_f[L - 1:L, :, None, None] * du_f1
    z_s = (za_s, zf_s)
    ua_1 = jnp.zeros((1, B, T, cfg.d_model), jnp.float32)
    uh_1 = jnp.zeros((1, B, T, cfg.d_ffn), jnp.float32)
    u_s = (ua_1, uh_1, du_f1)
    up_s = (jnp.zeros_like(ua_1), jnp.zeros_like(uh_1), jnp.zeros_like(du_f1))

    def _grow_live(z_c, u_c, up_c, cur_k, new_k):
        if new_k == cur_k:
            return z_c, u_c, up_c
        lo_new, lo_old = L - new_k, L - cur_k
        pad_k = new_k - cur_k
        z_g = (jnp.concatenate([z0_a[lo_new:lo_old], z_c[0]], axis=0),
               jnp.concatenate([z0_f[lo_new:lo_old], z_c[1]], axis=0))
        p0 = lambda a: jnp.concatenate([jnp.zeros((pad_k,) + a.shape[1:], a.dtype), a], axis=0)
        return z_g, tuple(p0(a) for a in u_c), tuple(p0(a) for a in up_c)

    # (active layers, steps): step 2 on 1 layer, then 4 steps each on 3, 5, ..., 27 layers (steps 3..54)
    wf_sched = [(1, 1)] + [(k, 4) for k in range(3, L, 2)]
    t_done = 54

    cur_k = 1
    for new_k, n_st in wf_sched:
        z_s, u_s, up_s = _grow_live(z_s, u_s, up_s, cur_k, new_k)
        cur_k = new_k
        z_s, u_s, up_s = _run_stage(z_s, u_s, up_s, l_start=L - new_k, n_ticks=n_st)
    z_cur, u_cur, up_cur = _grow_live(z_s, u_s, up_s, cur_k, L)

    # 5. Full-depth relaxation with the stopping rule, checked every stop_every steps
    first_check = max(stop_every, min_ticks - stop_every, ((t_done + stop_every) // stop_every) * stop_every)
    rem_to_first = first_check - t_done
    z_cur, u_cur, up_cur, uh16_cur = _run_stage(
        z_cur, u_cur, up_cur, l_start=0, n_ticks=rem_to_first - 1, return_uh16=True,
    )
    z_cur, u_cur, up_cur, upp_cur, uh16_cur, z_ro0, e_ro0 = probe_tick_fused(z_cur, u_cur, up_cur, uh16_cur)

    def chunk_f(c):
        zc, u, up, _upp, uh16_c, t, _ch, _zro, e_prev = c
        zc, u, up, uh16_c = _run_stage(
            zc, u, up, l_start=0, n_ticks=stop_every - 1, uh16_init=uh16_c, return_uh16=True,
        )
        zc, u, up, upp, uh16_c, z_ro, e_ro = probe_tick_fused(zc, u, up, uh16_c)
        change = _e_rel_change_lmax(e_ro, e_prev)
        return zc, u, up, upp, uh16_c, t + stop_every, change, z_ro, e_ro

    def cond_f(c):
        t, change = c[5], c[6]
        return (t < ticks) & ((t < min_ticks) | (change >= stop_tol))

    init_c = (z_cur, u_cur, up_cur, upp_cur, uh16_cur, jnp.int32(first_check), jnp.float32(jnp.inf), z_ro0, e_ro0)
    _, u_fin, up_fin, upp_fin, _, used, change, z_ro_fin, e_ro_fin = lax.while_loop(cond_f, chunk_f, init_c)
    # Residual of the last step, recovered from the heavy-ball update
    g_fin = tuple(
        (up_ + mu4 * (up_ - upp_) - uf_) / (al[:, :, None, None] + 1e-30)
        for uf_, up_, upp_, al in zip(u_fin, up_fin, upp_fin, al_ahf)
    )
    r1 = _gnorm_safe(g_fin, B)
    resid = jnp.stack([r0, r1])

    # 6. Per-sample gate and readout at the final state
    ratio = resid[-1] / (resid[0] + 1e-30)
    keep = (
        jnp.isfinite(ratio)
        & jnp.all(jnp.stack([jnp.all(jnp.isfinite(a.reshape(a.shape[0], B, -1)), axis=(0, 2)) for a in u_fin]), 0)
        & jnp.all(jnp.stack([jnp.all(jnp.isfinite(a.reshape(a.shape[0], B, -1)), axis=(0, 2)) for a in z_ro_fin]), 0)
        & jnp.all(jnp.stack([jnp.all(jnp.isfinite(a.reshape(a.shape[0], B, -1)), axis=(0, 2)) for a in e_ro_fin]), 0)
    )
    keep = keep & (ratio < gate_tol)

    keep4 = keep.reshape(1, B, 1, 1)
    z_safe = tuple(jnp.where(keep4, z_, 0.0) for z_ in z_ro_fin)
    e_masked = tuple(jnp.where(keep4, e_, 0.0) for e_ in e_ro_fin)
    g_theta = live_readout(
        theta, bpack, x, z_safe, e_masked, beta, ro, zstep_h, cos, sin, cfg, ro_bf16=p_cfg["ro_bf16"],
    )

    # Head gradient at the final last vertex, on the kept samples
    z_last_live = z_ro_fin[1][-1]
    def head_masked():
        w_b = keep.astype(jnp.float32)[:, None]
        z_last_safe = jnp.where(keep[:, None, None], z_last_live, 0.0)
        def fn(psi, tok_emb):
            B_, T_, D_ = z_last_safe.shape
            h = (QM.rms_norm(z_last_safe, cfg.rms_eps) * psi["ln_g"]).reshape(B_ * T_, D_)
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
        lambda: QM.head_grad_at_z(params, z_last_live, y, cfg),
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

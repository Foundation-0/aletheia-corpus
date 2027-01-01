#!/usr/bin/env python3
"""FLOPs per sequence of Qwen3-0.6B (T = 512) for backpropagation, TanPC and ΔPC (Appendix F, Table 4).

Counts the matrix products (and, roughly, the elementwise work) of each phase of the three gradient computations
(qwen_model.bp_grad, tanpc_opt/qwen_tanpc.py, dpc_opt/qwen_dpc.py), with the relaxation length K taken from the
timings of run_bench.sh (out/raw/*_0p5B.json; the measurements of the paper in results/qwen3_0p6b/cost/raw when
they have not been rerun). Prints a summary and writes out/flops_qwen06b_0p5B.json.
--verify_xla 1 also traces the gradient of backpropagation and one relaxation step of each engine and sums the
FLOPs of their dot_general operations (the Pallas attention kernels are not dot_generals and are not included).
"""
import argparse, json, math, os, sys

HERE = os.path.dirname(os.path.abspath(__file__))
QWEN_DIR = os.path.dirname(HERE)
OUT = os.path.join(HERE, "out")
BENCH_RAW = os.path.join(OUT, "raw")                       # written by run_bench.sh
if not os.path.isdir(BENCH_RAW):
    BENCH_RAW = os.path.join(QWEN_DIR, "..", "results", "qwen3_0p6b", "cost", "raw")   # the measurements of the paper


# ---------------------------------------------------------------------------
# Qwen3-0.6B
# ---------------------------------------------------------------------------
L = 28
D = 1024
Hq = 16
Hkv = 8
Dh = 128
Dq = Hq * Dh          # 2048
Dkv = Hkv * Dh        # 1024
Dqkv = Dq + 2 * Dkv   # 4096
F = 3072
V = 151936
T = 512
B_MICRO = 8           # micro-batch size, over which the per-batch operator norms of W_down are shared


def gemm(m, k, n):
    """2 * M * K * N FLOPs (multiply-add = 2 FLOPs)."""
    return 2.0 * m * k * n


def attn_causal_dot(exact_triangle=True, block=64):
    """FLOPs per sequence of one causal (T, T, Dh) attention product over the Hq heads: T (T + 1) / 2 pairs, or,
    with exact_triangle=False, the tiles of size `block` that a blocked kernel computes."""
    if exact_triangle:
        return 2.0 * Hq * Dh * (T * (T + 1) / 2.0)
    n_blk = math.ceil(T / block)
    frac = (n_blk * (n_blk + 1) / 2.0) / (n_blk * n_blk)
    return 2.0 * Hq * Dh * (T * T * frac)


def wavefront_layer_ticks(K, stages=14):
    """Layer-steps of the MLP edges, of the attention edges and steps of the output head over K relaxation steps
    with the causal wavefront of the engines: the first step only moves the last vertex (cost gradient of the forward
    pass); the 14 stages [(1, 1)] + [(k, 4) for k in 3, 5, ..., 27] (k active layers for n steps) end at step 54;
    the remaining K - 54 steps are full depth (L MLP edges, L - 1 attention edges). The head is evaluated at every
    step after the first."""
    assert stages == 14 and L == 28 and K >= 54
    wf_sched = [(1, 1)] + [(k, 4) for k in range(3, 28, 2)]
    mlp_lt = sum(k * n for k, n in wf_sched) + (K - 54.0) * L
    attn_lt = sum((k - 1) * n for k, n in wf_sched) + (K - 54.0) * (L - 1)
    head_t = K - 1.0
    return mlp_lt, attn_lt, head_t


def compute_all_flops(K_tan=85.6, K_live=85.6, exact_triangle=True):
    # One pass of each matrix of a layer, per sequence
    f_wqkv = gemm(T, D, Dqkv)       # 4.295 GF
    f_wo   = gemm(T, Dq, D)         # 2.147 GF
    f_wgu  = gemm(T, D, 2 * F)      # 6.442 GF
    f_wdn  = gemm(T, F, D)          # 3.221 GF
    f_head = gemm(T, D, V)          # 159.316 GF (logits)
    f_adot = attn_causal_dot(exact_triangle=exact_triangle)  # 0.538 GF exact / 0.604 GF tiled

    # Elementwise work per layer (estimates; about 0.5% of the total)
    f_norm_rope_fwd = 4 * T * D + 4 * T * (Dq + Dkv) + 6 * T * (Dq + Dkv)   # RMSNorm1 + QK-norm + RoPE
    f_norm_rope_jv  = 6 * T * D + 6 * T * (Dq + Dkv) + 6 * T * (Dq + Dkv)   # RMSNorm1 jvp + QK-norm/RoPE jvp
    f_norm_rope_vj  = 6 * T * D + 8 * T * (Dq + Dkv) + 6 * T * (Dq + Dkv)   # RMSNorm1 bwd + QK-norm/RoPE bwd
    f_soft_fwd      = 5 * Hq * (T * (T + 1) / 2.0)                          # exp2 + sum + div
    f_swiglu_fwd    = 4 * T * D + 5 * T * F                                 # RMSNorm2 + silu*up
    f_swiglu_jv_vj  = 12 * T * D + 14 * T * F                               # RMSNorm2 jvp+bwd + swiglu jvp+vjp
    f_hb_layer      = 8 * T * (2 * D + F)                                   # errors and heavy-ball updates
    f_head_soft     = 5 * T * V                                             # log_softmax + cross-entropy grad

    # =========================================================================
    # 1. Backpropagation (qwen_model.bp_grad with attn_core_gqa)
    # =========================================================================
    bp_fwd = {
        "attn_proj": L * (f_wqkv + f_wo),
        "attn_core": L * (2.0 * f_adot),
        "mlp_proj":  L * (f_wgu + f_wdn),
        "head":      f_head,
        "elem_norm": L * (f_norm_rope_fwd + f_soft_fwd + f_swiglu_fwd) + f_head_soft,
    }
    # Backward: activation gradients (projections once, 7 attention products) and weight gradients (projections once)
    bp_bwd_dx = {
        "attn_proj": L * (f_wqkv + f_wo),
        "attn_core": L * (7.0 * f_adot),  # attn_bwd_split_gqa: dq (3 dots) + dkdv (4 dots)
        "mlp_proj":  L * (f_wgu + f_wdn),
        "head":      f_head,              # d_h = (p - y) @ E
        "elem_norm": L * (f_norm_rope_vj + 2.0 * f_soft_fwd + 10 * T * F + 6 * T * D),
    }
    bp_bwd_dw = {
        "attn_proj": L * (f_wqkv + f_wo),
        "attn_core": 0.0,
        "mlp_proj":  L * (f_wgu + f_wdn),
        "head":      f_head,              # dE = h^T @ (p - y)
        "elem_norm": L * (2 * T * D + 2 * T * (Dq + Dkv)),  # ln1/ln2/q_norm/k_norm grad sums
    }
    bp_total = sum(bp_fwd.values()) + sum(bp_bwd_dx.values()) + sum(bp_bwd_dw.values())
    bp_phases = {
        "free_or_fwd": sum(bp_fwd.values()),
        "equil":       0.0,
        "lmax":        0.0,
        "relaxation":  sum(bp_bwd_dx.values()),  # activation gradients
        "readout_dw":  sum(bp_bwd_dw.values()),  # weight gradients
        "total":       bp_total,
        "fwd_detail":  bp_fwd,
        "bwd_dx_detail": bp_bwd_dx,
        "bwd_dw_detail": bp_bwd_dw,
    }

    # =========================================================================
    # 2. TanPC (ep_tanpc_qwen)
    # =========================================================================
    # Forward pass and operating point (build_tan_cache): the attention computes q k^T twice (softmax statistics,
    # then the stored P), and the head gives the logits, the cost gradient and the head-weight gradient.
    tan_free = {
        "attn_proj": L * (f_wqkv + f_wo),
        "attn_core": L * (3.0 * f_adot),  # 2 q k^T + P v
        "mlp_proj":  L * (f_wgu + f_wdn),
        "head":      3.0 * f_head,        # logits, cost gradient, head-weight gradient
        "elem_norm": L * (f_norm_rope_fwd + 2.0 * f_soft_fwd + f_swiglu_fwd) + f_head_soft,
    }
    # Equilibration (equilibrate_tan): 6 Lanczos iterations of J^T J for the SwiGLU edge (W_gu twice) and the
    # attention edge (W_qkv, W_o twice each, 4 + 5 attention products); power iterations on W_down for the edge
    # h -> f, shared by the micro-batch (counted as 8 iterations; the code runs 10, a negligible difference).
    eq_iters = 6
    f_wdown_opnorm_per_sample = (L * 8.0 * 2.0 * 2.0 * F * D) / B_MICRO
    tan_equil = {
        "attn_proj": eq_iters * L * 2.0 * (f_wqkv + f_wo),
        "attn_core": eq_iters * L * (4.0 + 5.0) * f_adot,
        "mlp_proj":  eq_iters * L * 2.0 * f_wgu + f_wdown_opnorm_per_sample,
        "head":      0.0,
        "elem_norm": eq_iters * L * (f_norm_rope_jv + f_norm_rope_vj + f_swiglu_jv_vj + 8 * T * D),
    }
    # Bound on the largest eigenvalue (lmax_analytic_tan): 84 x 84 Gram matrix and its eigenvalues
    M_vertices = 3 * L
    tan_lmax = 2.0 * (M_vertices ** 3) + 10.0 * (M_vertices ** 3)  # about 7 MFLOPs

    # Relaxation (tan_hb_tick_fused), per active layer and step: Jacobian and its transpose of the attention edge
    # (W_qkv, W_o twice each; 4 + 5 attention products with the stored P) and of the MLP edges (W_gu, W_down twice
    # each); the cost gradient is that of the forward pass.
    mlp_lt_tan, attn_lt_tan, _ = wavefront_layer_ticks(K_tan, stages=14)
    tan_relax_ops = {
        "attn_proj_fwd":        0.0,
        "attn_proj_jv_vj":      attn_lt_tan * 2.0 * (f_wqkv + f_wo),
        "attn_core_fwd":        0.0,
        "attn_core_jv_vj":      attn_lt_tan * 9.0 * f_adot,
        "attn_core_bwd_recomp": 0.0,
        "mlp_proj_fwd":         0.0,
        "mlp_proj_jv_vj":       mlp_lt_tan * 2.0 * (f_wgu + f_wdn),
        "head_live":            0.0,
        "elem_norm_hb":         attn_lt_tan * (f_norm_rope_jv + f_norm_rope_vj) + mlp_lt_tan * (f_swiglu_jv_vj + f_hb_layer),
    }
    # One full-depth step (L - 1 attention edges, L MLP edges)
    tan_one_full_tick = {
        "attn_proj_fwd":        0.0,
        "attn_proj_jv_vj":      (L - 1) * 2.0 * (f_wqkv + f_wo),
        "attn_core_fwd":        0.0,
        "attn_core_jv_vj":      (L - 1) * 9.0 * f_adot,
        "attn_core_bwd_recomp": 0.0,
        "mlp_proj_fwd":         0.0,
        "mlp_proj_jv_vj":       L * 2.0 * (f_wgu + f_wdn),
        "head_live":            0.0,
        "elem_norm_hb":         (L - 1) * (f_norm_rope_jv + f_norm_rope_vj) + L * (f_swiglu_jv_vj + f_hb_layer),
    }

    # Readout (tan_readout_qwen) at the stored operating point: weight gradients of W_down, W_gu, W_o, W_qkv, the
    # cotangents for the RMSNorm gains and of the attention output (W_gu, W_o, W_qkv once more), 5 attention
    # products; the head-weight gradient is that of the forward pass.
    tan_readout = {
        "attn_proj": L * 2.0 * (f_wqkv + f_wo),
        "attn_core": L * 5.0 * f_adot,
        "mlp_proj":  L * (2.0 * f_wgu + 1.0 * f_wdn),
        "head":      0.0,
        "elem_norm": L * (f_norm_rope_vj + 8 * T * F + 4 * T * D),
    }
    tan_total = (sum(tan_free.values()) + sum(tan_equil.values()) + tan_lmax
                 + sum(tan_relax_ops.values()) + sum(tan_readout.values()))

    # =========================================================================
    # 3. ΔPC (ep_live_qwen)
    # =========================================================================
    # Forward pass (free_phase_fast) and cost gradient (live_head_grad_qwen)
    live_free = {
        "attn_proj": L * (f_wqkv + f_wo),
        "attn_core": L * (2.0 * f_adot),
        "mlp_proj":  L * (f_wgu + f_wdn),
        "head":      2.0 * f_head,        # logits, cost gradient
        "elem_norm": L * (f_norm_rope_fwd + f_soft_fwd + f_swiglu_fwd) + f_head_soft,
    }
    # Equilibration (equilibrate_live): recomputes the forward activations once, then the same Lanczos iterations
    # as TanPC with attention products that recompute the softmax (5 + 7)
    live_equil = {
        "attn_proj": L * f_wqkv + eq_iters * L * 2.0 * (f_wqkv + f_wo),
        "attn_core": L * 2.0 * f_adot + eq_iters * L * (5.0 + 7.0) * f_adot,
        "mlp_proj":  L * f_wgu + eq_iters * L * 2.0 * f_wgu + f_wdown_opnorm_per_sample,
        "head":      0.0,
        "elem_norm": (L * (f_norm_rope_fwd + f_soft_fwd + f_swiglu_fwd)
                      + eq_iters * L * (f_norm_rope_jv + f_norm_rope_vj + 3.0 * f_soft_fwd + f_swiglu_jv_vj + 8 * T * D)),
    }
    live_lmax = tan_lmax

    # Relaxation (live_hb_tick_fused), per active layer and step: the forward pass at the current z (W_qkv, 2
    # attention products; W_gu), the Jacobian and its transpose as in TanPC (the attention backward recomputes
    # q k^T: 2 more products), and the output head (logits and cost gradient) at every step after the first.
    mlp_lt_live, attn_lt_live, head_t_live = wavefront_layer_ticks(K_live, stages=14)
    live_relax_ops = {
        "attn_proj_fwd":        attn_lt_live * f_wqkv,
        "attn_proj_jv_vj":      attn_lt_live * 2.0 * (f_wqkv + f_wo),
        "attn_core_fwd":        attn_lt_live * 2.0 * f_adot,
        "attn_core_jv_vj":      attn_lt_live * 9.0 * f_adot,
        "attn_core_bwd_recomp": attn_lt_live * 2.0 * f_adot,
        "mlp_proj_fwd":         mlp_lt_live * f_wgu,
        "mlp_proj_jv_vj":       mlp_lt_live * 2.0 * (f_wgu + f_wdn),
        "head_live":            head_t_live * 2.0 * f_head,
        "elem_norm_hb":         (attn_lt_live * (f_norm_rope_fwd + f_norm_rope_jv + f_norm_rope_vj + 3.0 * f_soft_fwd)
                                 + mlp_lt_live * (f_swiglu_fwd + f_swiglu_jv_vj + f_hb_layer)
                                 + head_t_live * f_head_soft),
    }
    live_one_full_tick = {
        "attn_proj_fwd":        (L - 1) * f_wqkv,
        "attn_proj_jv_vj":      (L - 1) * 2.0 * (f_wqkv + f_wo),
        "attn_core_fwd":        (L - 1) * 2.0 * f_adot,
        "attn_core_jv_vj":      (L - 1) * 9.0 * f_adot,
        "attn_core_bwd_recomp": (L - 1) * 2.0 * f_adot,
        "mlp_proj_fwd":         L * f_wgu,
        "mlp_proj_jv_vj":       L * 2.0 * (f_wgu + f_wdn),
        "head_live":            2.0 * f_head,
        "elem_norm_hb":         ((L - 1) * (f_norm_rope_fwd + f_norm_rope_jv + f_norm_rope_vj + 3.0 * f_soft_fwd)
                                 + L * (f_swiglu_fwd + f_swiglu_jv_vj + f_hb_layer)
                                 + f_head_soft),
    }

    # Readout (live_readout) at the final z: forward activations (W_gu, W_qkv, 2 attention products), weight gradients
    # and cotangents as in TanPC, 7 attention products, and the head-weight gradient (logits and gradient).
    live_readout = {
        "attn_proj": L * (3.0 * f_wqkv + 2.0 * f_wo),
        "attn_core": L * (2.0 + 7.0) * f_adot,
        "mlp_proj":  L * (3.0 * f_wgu + 1.0 * f_wdn),
        "head":      2.0 * f_head,
        "elem_norm": L * (f_norm_rope_fwd + f_norm_rope_vj + 3.0 * f_soft_fwd + f_swiglu_fwd + 8 * T * F + 4 * T * D) + f_head_soft,
    }
    live_total = (sum(live_free.values()) + sum(live_equil.values()) + live_lmax
                  + sum(live_relax_ops.values()) + sum(live_readout.values()))

    # Relaxation without the wavefront
    tan_dense_relax = (K_tan - 1.0) * sum(tan_one_full_tick.values())
    live_dense_relax = (K_live - 1.0) * sum(live_one_full_tick.values())

    return {
        "config": dict(L=L, D=D, Hq=Hq, Hkv=Hkv, Dh=Dh, F=F, V=V, T=T,
                       K_tan=K_tan, K_live=K_live, exact_triangle=exact_triangle,
                       mlp_eff_sweeps_tan=mlp_lt_tan / L, attn_eff_sweeps_tan=attn_lt_tan / L,
                       mlp_eff_sweeps_live=mlp_lt_live / L, attn_eff_sweeps_live=attn_lt_live / L),
        "bp": bp_phases,
        "tanpc": {
            "free_or_fwd": sum(tan_free.values()),
            "equil":       sum(tan_equil.values()),
            "lmax":        tan_lmax,
            "relaxation":  sum(tan_relax_ops.values()),
            "readout_dw":  sum(tan_readout.values()),
            "total":       tan_total,
            "free_detail": tan_free,
            "equil_detail": tan_equil,
            "relax_detail": tan_relax_ops,
            "one_full_tick": tan_one_full_tick,
            "readout_detail": tan_readout,
            "dense_relax_no_wf": tan_dense_relax,
        },
        "dpc": {
            "free_or_fwd": sum(live_free.values()),
            "equil":       sum(live_equil.values()),
            "lmax":        live_lmax,
            "relaxation":  sum(live_relax_ops.values()),
            "readout_dw":  sum(live_readout.values()),
            "total":       live_total,
            "free_detail": live_free,
            "equil_detail": live_equil,
            "relax_detail": live_relax_ops,
            "one_full_tick": live_one_full_tick,
            "readout_detail": live_readout,
            "dense_relax_no_wf": live_dense_relax,
        },
    }


def _jaxpr_dot_flops(jaxpr):
    """Sum of 2 * batch * M * K * N over the dot_general operations of a jaxpr (scan bodies times their length)."""
    tot = 0.0
    for eqn in jaxpr.eqns:
        name = eqn.primitive.name
        if name == "dot_general":
            a_sh = eqn.invars[0].aval.shape
            b_sh = eqn.invars[1].aval.shape
            (lhs_c, rhs_c), (lhs_b, rhs_b) = eqn.params["dimension_numbers"]
            batch = 1
            for d in lhs_b:
                batch *= a_sh[d]
            k = 1
            for d in lhs_c:
                k *= a_sh[d]
            m = 1
            for i, s in enumerate(a_sh):
                if i not in lhs_c and i not in lhs_b:
                    m *= s
            n = 1
            for i, s in enumerate(b_sh):
                if i not in rhs_c and i not in rhs_b:
                    n *= s
            tot += 2.0 * batch * m * k * n
        for k_p, v_p in eqn.params.items():
            if hasattr(v_p, "jaxpr"):
                mult = int(eqn.params.get("length", 1)) if name == "scan" else 1
                tot += mult * _jaxpr_dot_flops(v_p.jaxpr)
            elif isinstance(v_p, (tuple, list)):
                for item in v_p:
                    if hasattr(item, "jaxpr"):
                        tot += _jaxpr_dot_flops(item.jaxpr)
    return tot


def verify_with_xla():
    """FLOPs of the dot_general operations of bp_grad and of one full-depth relaxation step of each engine
    (B = 1, T = 512), to check the matrix-product counts above."""
    os.environ.setdefault("XLA_PYTHON_CLIENT_PREALLOCATE", "false")
    import jax
    import jax.numpy as jnp
    for _p in (QWEN_DIR, os.path.join(QWEN_DIR, "tanpc_opt"), os.path.join(QWEN_DIR, "dpc_opt")):
        if _p not in sys.path:
            sys.path.insert(0, _p)
    import qwen_model as QM
    import qwen_kernels as QK
    import qwen_tanpc as QT
    import qwen_dpc as QL

    cfg = QM.config()
    B = 1
    params = QM.init_params(jax.random.PRNGKey(0), cfg, dtype=jnp.float32)
    x = jnp.zeros((B, T), jnp.int32)
    y = jnp.zeros((B, T), jnp.int32)
    rope = QM.precompute_rope(T, Dh, cfg.rope_theta)
    cos, sin = rope
    inv_sd = jnp.float32(1.0 / math.sqrt(Dh))

    def jaxpr_flops(fn, *args):
        closed = jax.make_jaxpr(fn)(*args)
        return _jaxpr_dot_flops(closed.jaxpr)

    res = {}
    # Backpropagation: with dense attention (all products are dot_generals), and with the Pallas attention
    res["bp_xla_dense_total_GF"] = jaxpr_flops(
        lambda p, x_, y_: QM.bp_grad(p, x_, y_, cfg, rope=rope, attn_fn=None), params, x, y
    ) / 1e9
    bp_attn = lambda q, k, v: QK.attn_core_gqa(q * inv_sd, k, v, causal=True, use_bf16=True)
    res["bp_xla_triton_gemms_GF"] = jaxpr_flops(
        lambda p, x_, y_: QM.bp_grad(p, x_, y_, cfg, rope=rope, attn_fn=bp_attn), params, x, y
    ) / 1e9

    lin_kw = dict(wqkv_bf16=True, wo_bf16=True, wgu_bf16=True, wdown_bf16=True)
    bpack = QK.pack_blocks_qwen(params["theta"], L, fwd_bf16=True, **lin_kw)
    u0 = (jnp.zeros((L, B, T, D), jnp.float32), jnp.zeros((L, B, T, F), jnp.float32), jnp.zeros((L, B, T, D), jnp.float32))
    uh16 = u0[1].astype(jnp.bfloat16)
    ratios = (jnp.ones((L - 1, B), jnp.float32), jnp.ones((L, B), jnp.float32),
              jnp.ones((L, B), jnp.float32), jnp.ones((L, B), jnp.float32))
    al = (jnp.ones((L, B), jnp.float32), jnp.ones((L, B), jnp.float32), jnp.ones((L, B), jnp.float32))
    mu = jnp.ones((B,), jnp.float32) * 0.5

    # TanPC: one full-depth step (tan_hb_tick_fused)
    cache = QT.build_tan_cache(params, bpack, x, y, cos, sin, cfg, cache_bf16=True)
    res["tan_1tick_xla_gemms_GF"] = jaxpr_flops(
        lambda u_, up_: QT.tan_hb_tick_fused(
            bpack, cache, u_, up_, cache["gC_last"], ratios, al, mu, cos, sin, cfg, uh16=uh16, l_start=0, **lin_kw,
        ), u0, u0
    ) / 1e9

    # ΔPC: one full-depth step (live_hb_tick_fused)
    hpack = QK.pack_head_qwen(params)
    z0_af = (jnp.zeros((L, B, T, D), jnp.float32), jnp.zeros((L, B, T, D), jnp.float32))
    zstep_af = (jnp.ones((L, B), jnp.float32), jnp.ones((L, B), jnp.float32))
    c_beta = jnp.ones((B,), jnp.float32) * 0.05
    res["live_1tick_xla_gemms_GF"] = jaxpr_flops(
        lambda z_, u_, up_: QL.live_hb_tick_fused(
            bpack, hpack, z_, u_, up_, y, c_beta, ratios, zstep_af, al, mu, cos, sin, cfg,
            uh16=uh16, l_start=0, fwd_bf16=True, **lin_kw,
        ), z0_af, u0, u0
    ) / 1e9
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify_xla", type=int, default=0)
    args = ap.parse_args()

    # Measured step times and relaxation lengths at the 0.5B-token checkpoint
    bench = {}
    for m in ("bp", "tanpc", "dpc"):
        p = os.path.join(BENCH_RAW, f"{m}_0p5B.json")
        if os.path.exists(p):
            bench[m] = json.load(open(p))

    K_tan = bench["tanpc"]["ticks_mean"] if "tanpc" in bench else 85.6
    K_live = bench["dpc"]["ticks_mean"] if "dpc" in bench else 85.6

    data = compute_all_flops(K_tan=K_tan, K_live=K_live, exact_triangle=True)

    xla_check = None
    if args.verify_xla:
        xla_check = verify_with_xla()
        data["xla_verification"] = xla_check

    # Measured time per step and achieved TFLOP/s per GPU
    wall = {}
    for m in ("bp", "tanpc", "dpc"):
        if m in bench:
            ms_step = bench[m]["mean_ms"]
            s_per_sample_per_gpu = (ms_step * 1e-3) / (bench[m]["bs"] / bench[m]["dp"])
            tflops_sample = data[m]["total"] / 1e12
            wall[m] = dict(
                ms_step_6gpu=ms_step,
                ms_per_sample_1gpu=s_per_sample_per_gpu * 1e3,
                achieved_tflops_per_h100=tflops_sample / s_per_sample_per_gpu,
                peak_hbm_gb=bench[m].get("peak_hbm_gb_max"),
            )
    data["measured_6gpu_0p5B"] = wall

    names = {"bp": "BP", "tanpc": "TanPC", "dpc": "ΔPC"}
    bp_tot = data["bp"]["total"]
    print(f"Qwen3-0.6B, TFLOPs per sequence (T = {T}); relaxation steps K = {K_tan:.1f} (TanPC), {K_live:.1f} (ΔPC)")
    print(f"{'phase':28s}" + "".join(f"{names[m]:>10s}" for m in names))
    for label, key in [("forward pass", "free_or_fwd"), ("equilibration", "equil"), ("eigenvalue bound", "lmax"),
                       ("relaxation (BP: backward)", "relaxation"), ("readout (BP: weight grads)", "readout_dw"),
                       ("total", "total")]:
        print(f"{label:28s}" + "".join(f"{data[m][key] / 1e12:10.3f}" for m in names))
    print(f"{'total / BP':28s}" + "".join(f"{data[m]['total'] / bp_tot:10.2f}" for m in names))
    if wall:
        print(f"{'s / step (measured)':28s}" + "".join(f"{wall[m]['ms_step_6gpu'] / 1e3:10.2f}" for m in names))
        print(f"{'time / BP (measured)':28s}"
              + "".join(f"{wall[m]['ms_step_6gpu'] / wall['bp']['ms_step_6gpu']:10.2f}" for m in names))
        print(f"{'TFLOP/s per GPU':28s}" + "".join(f"{wall[m]['achieved_tflops_per_h100']:10.1f}" for m in names))
    for m in ("tanpc", "dpc"):
        saved = 1.0 - data[m]["relaxation"] / data[m]["dense_relax_no_wf"]
        print(f"{names[m]}: the causal wavefront saves {saved * 100:.1f}% of the relaxation FLOPs")
    if xla_check:
        print("dot_general FLOPs (GF):", ", ".join(f"{k} {v:.1f}" for k, v in xla_check.items()))

    os.makedirs(OUT, exist_ok=True)
    with open(os.path.join(OUT, "flops_qwen06b_0p5B.json"), "w") as f:
        json.dump(data, f, indent=2)


if __name__ == "__main__":
    main()

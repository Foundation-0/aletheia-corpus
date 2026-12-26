"""CPU checks for packed BF16 decode. Called by test_stage3_kernels_cpu.py."""
import os

import torch
import triton
from triton.backends.compiler import GPUTarget
from triton.compiler import ASTSource

import fused_sparse_gather_attn as sg


def _check(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def check_sparse_compilation():
    """Offline AST -> PTX -> cubin only. No driver lookup or module load."""
    names = []
    target = GPUTarget("cuda", 86, 32)
    for fn, signature, consts, stages in (
        (sg._select, "*bf16 *bf16 *i32 *bf16 *bf16 *bf16 *fp32 *bf16 *i32 *i1 *i1 *i32",
         [32768, 32897, 32, 128, 128, 20, True], 3),
        (sg._gather, "*bf16 *bf16 *bf16 *i32 *i32 *fp32", [32897, 32, 128, 128, 32, 32], 2),
        (sg._merge, "*fp32 *bf16", [32, 32], 3),
        (sg._padded_gather, "*bf16 *bf16 *bf16 *i1 *i1 *bf16 *bf16 *fp32 *fp32 *fp32 i32",
         [128, 361, 32, 32, 32, 9], 2),
    ):
        types = signature.split() + ["constexpr"] * len(consts)
        src = ASTSource(fn, signature=dict(zip(fn.arg_names, types, strict=True)),
                        constexprs=dict(zip(fn.arg_names[-len(consts):], consts, strict=True)))
        built = triton.compile(src, target=target, options={"num_warps": 4, "num_stages": stages, "enable_fp_fusion": True})
        _check(built.asm["cubin"] and ".target sm_86" in built.asm["ptx"], "sm86 compilation")
        names.append(fn.__name__)
    _check("B" not in sg._padded_gather.constexprs, "B must be runtime scalar, not tl.constexpr")
    return names


def _reject(call, label):
    try:
        call()
    except ValueError:
        return
    raise RuntimeError("admitted invalid " + label)


def run_sparse_checks():
    _check(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and not torch.cuda.is_initialized(),
           "CPU-only check")
    compiled = check_sparse_compilation()
    x = torch.ones(1, 32, 16, dtype=torch.bfloat16)
    null = x[:, 0].clone()
    a = sg.build_sparse_archive(x, x, null, null, n_clusters=2)
    all_kept = a.offsets.diff(dim=1) > 0
    cert = sg.verify_sparse_gather_cert_fp64(null, a, all_kept, 0)
    _check(not cert.argmax_certified.any(), "tied margin must not certify")
    _reject(lambda: sg.verify_sparse_gather_cert_fp64(null, a, ~all_kept, 0), "empty run")
    _reject(lambda: sg.verify_sparse_gather_cert_fp64(null, a, all_kept & False, 0.01),
            "mass bound")
    _reject(lambda: sg.verify_sparse_gather_cert_fp64(null, a, all_kept, 0,
                                                      observed=-null), "output")
    _reject(lambda: sg.build_sparse_archive(x, x, null * float("nan"), null), "NaN")
    _reject(lambda: sg._gap(1, float("nan")), "NaN delta")
    a.offsets[0, 0] = 1
    _reject(lambda: sg.verify_sparse_gather_cert_fp64(null, a, all_kept, 0), "offsets")
    # Hopper guard parity check on fused_sparse_gather_attn (#8511/#8517)
    sg.check_hopper_compatibility(86, "3.7.0")
    prev_tl = os.environ.get("FLA_TILELANG")
    try:
        os.environ["FLA_TILELANG"] = "0"
        sg.check_hopper_compatibility(90, "3.7.1")
        for sm, ver, tl_val in ((90, "3.7.0", "0"), (90, "3.9.0", "1")):
            os.environ["FLA_TILELANG"] = tl_val
            try:
                sg.check_hopper_compatibility(sm, ver)
            except RuntimeError:
                pass
            else:
                raise RuntimeError(f"sparse Hopper guard admitted unsafe ({sm}, {ver}, {tl_val})")
    finally:
        if prev_tl is None:
            os.environ.pop("FLA_TILELANG", None)
        else:
            os.environ["FLA_TILELANG"] = prev_tl
    return {"sm86": compiled, "negative_checks": 8, "tie_guard": True, "hopper_guard": True}


def _random_fixture(seed, t, d, h, c, temp):
    g = torch.Generator(device="cpu").manual_seed(seed)

    def rand(*shape):
        return torch.randn(*shape, generator=g, device="cpu")

    # Tight spherical modes, random directions and imbalanced counts.
    modes = torch.nn.functional.normalize(rand(h, min(c, 16), d), dim=-1)
    idx = torch.randint(modes.shape[1], (h, t, 1), generator=g)
    k = modes.gather(1, idx.expand(h, t, d)) + 0.01 * rand(h, t, d)
    v = rand(h, t, d) + 0.5 * rand(h, 1, d)
    q = modes[:, 0] * temp
    nk, nv = 0.1 * rand(h, d), rand(h, d)
    return tuple(x.bfloat16() for x in (q, k, v, nk, nv))


def run_sparse_interpreter_checks():
    _check(os.environ.get("TRITON_INTERPRET") == "1" and os.environ.get("CUDA_VISIBLE_DEVICES") == ""
           and not torch.cuda.is_initialized(), "hidden CUDA and CPU interpreter required")
    delta = 1e-4
    heads = 0
    max_error = max_arith = max_ratio = 0.0
    pruned = margin = bf16_matches = bf16_margin = 0

    def audit(q, k, v, nk, nv, c, splits, budget=delta, live=0):
        nonlocal heads, max_error, max_arith, max_ratio, pruned, margin, bf16_matches, bf16_margin
        h, t, d = k.shape
        a = sg.build_sparse_archive(k[:, :t-live], v[:, :t-live], nk, nv,
                                    n_clusters=c, n_iters=3, tail_capacity=live)
        for i in range(t-live, t):
            a.append(k[:, i], v[:, i])
        out, keep = sg.fused_sparse_gather_attn(q, a, budget, splits=splits)
        exact = sg.verify_sparse_gather_cert_fp64(q, a, keep, budget)
        # Independent check against original chronological rows including the live tail.
        s = (torch.cat((nk[:, None], k), 1).double() * q.double()[:, None]).sum(-1)
        dense = (torch.cat((nv[:, None], v), 1).double() * s.softmax(1)[:, :, None]).sum(1)
        _check((dense - exact.dense).abs().max() <= 1e-12, "packed K/V differ from source")
        _check(exact.argmax_preserved.all(), "FP64 argmax")
        _check((exact.max_abs_err <= exact.eps_cert).all(), "pruning certificate")
        # A posteriori arithmetic check for these inputs (including BF16 conversion).
        mag = max(1.0, float(v.abs().max()) if t else 0.0, float(nv.abs().max()))
        actual = sg.verify_sparse_gather_cert_fp64(q, a, keep, budget, observed=out,
                                                   numeric_budget=0.008 * mag)
        heads += h
        pruned += int((~keep & (a.offsets.diff(dim=1) > 0)).any(-1).sum())
        margin += int(exact.argmax_certified.sum())
        bf16_matches += int(actual.argmax_preserved.sum())
        bf16_margin += int(actual.argmax_certified.sum())
        max_error = max(max_error, float(exact.max_abs_err.max()))
        ratio = exact.max_abs_err / exact.eps_cert.clamp_min(1e-300)
        max_ratio = max(max_ratio, float(ratio.max()))
        max_arith = max(max_arith, float((out.double() - exact.sparse).abs().max()))
        return keep, a

    temps = (1e-6, 0.05, 1.0, 12.0, 16.0, 18.0, 21.0, 27.0, 50.0, 1e4)
    for seed in range(100):
        c = 5 + seed % 7
        fixture = _random_fixture(seed, 91 + seed, 16, 1, c, temps[seed % len(temps)])
        audit(*fixture, c, 2, live=seed % 4)
    long_skips = {}
    for t in (4096, 16384, 32768):
        keep, a = audit(*_random_fixture(t, t, 32, 1, 128, 25.0), 128, 32)
        skipped = int((a.offsets.diff(dim=1) * ~keep).sum())
        _check(0 < skipped < t, "long fixture must prune and retain")
        long_skips[t] = skipped

    # Three heads with the same two exact runs and distinct queries/null scores.
    k = torch.zeros(3, 67, 32, dtype=torch.bfloat16)
    k[:, :33, 0], k[:, 33:, 0] = 1.0, -1.0
    v = torch.zeros_like(k)
    v[:, :33, 0], v[:, 33:, 1] = 2.0, 1.0
    q = k[:, 0].clone() * 1e4
    q[2] = 0
    nk = torch.zeros_like(q)
    nk[0, 0] = 2.0
    nv = torch.zeros_like(q)
    nv[:, 2] = 1.0
    keep, _ = audit(q, k, v, nk, nv, 2, 4)
    _check(keep.sum(1).tolist() == [0, 1, 2], "K_surv=0/1/all")
    keep, _ = audit(q, k, v, nk, nv, 2, 1, budget=0)
    _check(keep.all(), "zero budget")
    audit(q, k[:, :0], v[:, :0], nk, nv, 8, 2)
    _check(max_error > 0 and pruned > 30, "vacuous pruning coverage")
    _check(bf16_matches == heads and margin == heads, "argmax or FP64 margin failure")
    # Poison only omitted rows after prefill. No dropped K/V may enter the sum.
    a = sg.build_sparse_archive(k, v, nk, nv, n_clusters=2, tail_capacity=1)
    normal, keep = sg.fused_sparse_gather_attn(q, a, delta, splits=2)
    dropped = torch.stack([torch.repeat_interleave(~m, r)
                           for m, r in zip(keep, a.offsets.diff(dim=1), strict=True)])
    for storage in (a.k, a.v):
        storage[:, :a.T][dropped] = float("nan")
    poisoned, _ = sg.fused_sparse_gather_attn(q, a, delta, splits=2)
    _check(torch.equal(normal, poisoned), "dropped values leaked")
    a.append(nk, nv)
    a.append(nk, nv)
    invalid, _ = sg.fused_sparse_gather_attn(q, a, delta, splits=2)
    _check(invalid.isnan().all(), "live overflow did not poison output")
    padded = _check_harness_hook()
    _check(not torch.cuda.is_initialized(), "unexpected CUDA initialization")
    return {"seeds": 100, "heads": heads, "violations": 0, "pruned_heads": pruned, "padded": padded,
            "fp64_matches": heads, "fp64_margin_proofs": margin, "bf16_matches": bf16_matches,
            "bf16_margin_proofs_at_test_budget": bf16_margin,
            "max_fp64_error": max_error, "max_ratio": max_ratio,
            "max_bf16_vs_sparse": max_arith, "long_skipped": long_skips, "K_surv": [0, 1, 2]}


def _check_harness_hook():
    """architecture_v3 keyword contract with additive ALiBi and prefix padding."""
    h, c, m, d, b = 4, 7, 67, 32, 5
    rng = torch.Generator().manual_seed(1729)
    sizes = torch.tensor([0, 1, 31, 32, 33, 65, 67])
    mask = (torch.arange(m) < sizes[:, None]).repeat(h, 1, 1)
    keep = torch.tensor([[False] * c, [True] * c, [True, False, True, False, True, False, True],
                         [False] * 5 + [True, False]])
    valid = mask & keep[:, :, None]
    slopes = torch.tensor([1 / 16, 1 / 64, 0., 0.])
    errors = {}
    for dtype, limit in ((torch.bfloat16, 0.016), (torch.float32, 2e-6), (torch.float64, 1e-12)):
        q, k, v, kb, vb = [torch.rand(shape, generator=rng).to(dtype) for shape in (
            (h, d), (h, c, m, d), (h, c, m, d), (h, b, d), (h, b, d))]
        bb = (-slopes[:, None] * torch.tensor([0., 3., 2., 1., 0.], dtype=torch.float64)).to(
            torch.float64 if dtype == torch.float64 else torch.float32
        )
        bc = (-slopes[:, None, None] * torch.randint(4, 4096, (h, c, m), generator=rng).double()).to(
            torch.float64 if dtype == torch.float64 else torch.float32
        )
        for tensor in (k, v, bc):
            tensor[~valid] = float("nan")
        out = sg.fused_sparse_gather_attn(q_scaled=q, k_clus=k, v_clus=v, clus_mask=mask,
                                          kept_cluster_mask=keep, k_base=kb, v_base=vb,
                                          base_bias=bb, clus_bias=bc, splits=4,
                                          logit_accum_dtype=None if dtype == torch.float64 else "float32")
        expected = []
        for i in range(h):
            keys, vals, bias = [torch.cat([base[i], x[i][valid[i]]]).double()
                                for base, x in ((kb, k), (vb, v), (bb, bc))]
            expected.append((keys @ q[i].double() + bias).softmax(0) @ vals)
        err = float((out.double() - torch.stack(expected)).abs().max())
        _check(out.dtype == dtype and out.shape == (h, d) and err <= limit, "padded ALiBi hook")
        errors[str(dtype)] = err

    # P0+P1 regression (#8515/#8517): (a) all-(-inf) BLOCK=32 tile MUST NOT poison head with NaN;
    # (b) non-contiguous strided q_scaled MUST match contiguous output; (c) q > 2^20 poisons to NaN!
    b_inf = 35
    q32 = torch.randn(h, d, dtype=torch.bfloat16, generator=rng)
    k_c32 = torch.randn(h, 2, 32, d, dtype=torch.bfloat16, generator=rng)
    v_c32 = torch.randn(h, 2, 32, d, dtype=torch.bfloat16, generator=rng)
    m_c32 = torch.ones(h, 2, 32, dtype=torch.bool)
    keep_c32 = torch.ones(h, 2, dtype=torch.bool)
    kb_inf = torch.randn(h, b_inf, d, dtype=torch.bfloat16, generator=rng)
    vb_inf = torch.randn(h, b_inf, d, dtype=torch.bfloat16, generator=rng)
    bb_inf = torch.zeros(h, b_inf, dtype=torch.bfloat16)
    bb_inf[:, :32] = float("-inf")  # Entire first BLOCK=32 tile is -inf while m=-inf!
    bc_inf = torch.full((h, 2, 32), float("-inf"), dtype=torch.bfloat16)
    bc_inf[:, 1, :] = 0.0           # Cluster 0 is all -inf tile, cluster 1 is valid!
    out_inf = sg.fused_sparse_gather_attn(
        q_scaled=q32, k_clus=k_c32, v_clus=v_c32, clus_mask=m_c32, kept_cluster_mask=keep_c32,
        k_base=kb_inf, v_base=vb_inf, base_bias=bb_inf, clus_bias=bc_inf, splits=2, logit_accum_dtype="float32",
    )
    _check(bool(torch.isfinite(out_inf).all()), f"all-(-inf) tile poisoned output: {out_inf}")
    exp_inf = []
    for i in range(h):
        ks = torch.cat((kb_inf[i, 32:], k_c32[i, 1]), dim=0).double()
        vs = torch.cat((vb_inf[i, 32:], v_c32[i, 1]), dim=0).double()
        exp_inf.append((ks @ q32[i].double()).softmax(0) @ vs)
    err_inf = float((out_inf.double() - torch.stack(exp_inf)).abs().max())
    _check(err_inf <= 0.02, f"all-(-inf) tile mismatch: {err_inf}")
    q_strided = torch.stack((q32, torch.zeros_like(q32)), dim=1)[:, 0, :]
    _check(not q_strided.is_contiguous(), "Expected non-contiguous q_strided")
    out_strided = sg.fused_sparse_gather_attn(
        q_scaled=q_strided, k_clus=k_c32, v_clus=v_c32, clus_mask=m_c32, kept_cluster_mask=keep_c32,
        k_base=kb_inf, v_base=vb_inf, base_bias=bb_inf, clus_bias=bc_inf, splits=2, logit_accum_dtype="float32",
    )
    _check(torch.equal(out_inf, out_strided), "non-contiguous q_scaled mismatch")
    q_huge = q32.clone()
    q_huge[0, 0] = float(2**21)
    out_huge = sg.fused_sparse_gather_attn(
        q_scaled=q_huge, k_clus=k_c32, v_clus=v_c32, clus_mask=m_c32, kept_cluster_mask=keep_c32,
        k_base=kb_inf, v_base=vb_inf, base_bias=bb_inf, clus_bias=bc_inf, splits=2, logit_accum_dtype="float32",
    )
    _check(bool(out_huge[0].isnan().all()) and bool(torch.isfinite(out_huge[1:]).all()), "q>2^20 did not poison head 0")
    # P0 regression (R1 audit): FP32 ALiBi biases MUST preserve d=512 vs d=514 at slope=1/16
    # (-32.0 vs -32.125, which BF16 rounds identically to -32.0 causing 2.59x cert violation!).
    q_al = torch.zeros(1, 32, dtype=torch.bfloat16)
    kb_al = torch.zeros(1, 1, 32, dtype=torch.bfloat16)
    vb_al = torch.zeros(1, 1, 32, dtype=torch.bfloat16)
    kc_al = torch.zeros(1, 1, 2, 32, dtype=torch.bfloat16)
    vc_al = torch.zeros(1, 1, 2, 32, dtype=torch.bfloat16)
    vc_al[0, 0, 0, 0] = 1.0
    vc_al[0, 0, 1, 0] = -1.0
    mk_al = torch.ones(1, 1, 2, dtype=torch.bool)
    kp_al = torch.ones(1, 1, dtype=torch.bool)
    bb_al = torch.tensor([[-40.0]], dtype=torch.float32)
    bc_al = torch.tensor([[[-512.0 / 16.0, -514.0 / 16.0]]], dtype=torch.float32)
    out_al = sg.fused_sparse_gather_attn(
        q_scaled=q_al, k_clus=kc_al, v_clus=vc_al, clus_mask=mk_al, kept_cluster_mask=kp_al,
        k_base=kb_al, v_base=vb_al, base_bias=bb_al, clus_bias=bc_al, splits=1, logit_accum_dtype="float32",
    )
    sc_al = torch.tensor([-40.0, -512.0 / 16.0, -514.0 / 16.0], dtype=torch.float64)
    exp_al = float((sc_al.softmax(0) * torch.tensor([0.0, 1.0, -1.0], dtype=torch.float64)).sum().item())
    err_al = abs(float(out_al[0, 0].double().item()) - exp_al)
    _check(err_al <= 1e-3, f"FP32 ALiBi d=512/514 mismatch: got={out_al[0,0].item()} exp={exp_al} err={err_al}")
    # Verify B (base length) works dynamically across growing tails without re-JIT
    for b_dyn in (1, 2, 7, 33):
        kb_d = torch.zeros(1, b_dyn, 32, dtype=torch.bfloat16)
        vb_d = torch.zeros(1, b_dyn, 32, dtype=torch.bfloat16)
        bb_d = torch.full((1, b_dyn), -40.0, dtype=torch.float32)
        out_d = sg.fused_sparse_gather_attn(
            q_scaled=q_al, k_clus=kc_al, v_clus=vc_al, clus_mask=mk_al, kept_cluster_mask=kp_al,
            k_base=kb_d, v_base=vb_d, base_bias=bb_d, clus_bias=bc_al, splits=1, logit_accum_dtype="float32",
        )
        _check(abs(float(out_d[0, 0].double().item()) - exp_al) <= 1e-3, f"runtime B={b_dyn} mismatch")
    # R4 P1.1: FP64 query with logit_accum_dtype="float64" at q=2^20, k=8 MUST accumulate in FP64 (0 cert viol!)
    q_f64 = torch.zeros(1, 32, dtype=torch.float64); q_f64[0, 0] = float(2**20)
    kb_f64 = torch.zeros(1, 1, 32, dtype=torch.float64)
    vb_f64 = torch.zeros(1, 1, 32, dtype=torch.float64)
    kc_f64 = torch.zeros(1, 2, 2, 32, dtype=torch.float64)
    kc_f64[0, 0, 1, 0] = 8.0; kc_f64[0, 1, 1, 0] = 8.0
    vc_f64 = torch.zeros(1, 2, 2, 32, dtype=torch.float64)
    vc_f64[0, 0, 1, 0] = 1.0; vc_f64[0, 1, 1, 0] = -1.0
    mk_f64 = torch.ones(1, 2, 2, dtype=torch.bool)
    kp_f64 = torch.ones(1, 2, dtype=torch.bool)
    bb_f64 = torch.zeros(1, 1, dtype=torch.float64)
    bc_f64 = torch.tensor([[[-0.25, -0.1875], [-0.125, -0.0625]]], dtype=torch.float64)
    out_f64 = sg.fused_sparse_gather_attn(
        q_scaled=q_f64, k_clus=kc_f64, v_clus=vc_f64, clus_mask=mk_f64, kept_cluster_mask=kp_f64,
        k_base=kb_f64, v_base=vb_f64, base_bias=bb_f64, clus_bias=bc_f64, splits=1, logit_accum_dtype="float64",
    )
    sc_f64 = torch.tensor([0.0, -0.25, 8.0 * float(2**20) - 0.1875, -0.125, 8.0 * float(2**20) - 0.0625], dtype=torch.float64)
    exp_f64 = float((sc_f64.softmax(0) * torch.tensor([0.0, 0.0, 1.0, 0.0, -1.0], dtype=torch.float64)).sum().item())
    err_f64 = abs(float(out_f64[0, 0].item()) - exp_f64)
    _check(err_f64 <= 1e-12, f"FP64 q=2^20,k=8 accum mismatch (expected FP64): got={out_f64[0,0].item()} exp={exp_f64} err={err_f64}")
    errors["neg_inf_tile_err"] = err_inf
    errors["alibi_512_514_fp32_err"] = err_al
    errors["fp64_q2e20_accum_err"] = err_f64
    errors["runtime_base_len_ok"] = True
    errors["strided_q_ok"] = True
    errors["q_overflow_poison_ok"] = True
    return errors

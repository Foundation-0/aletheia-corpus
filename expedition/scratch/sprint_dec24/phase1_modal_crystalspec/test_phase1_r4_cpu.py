#!/usr/bin/env python3
"""CrystalSpec Phase-1 R4 CPU-only verification suite (post-P0-patch).

Run (all three modes must give byte-identical stdout):
    CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B        test_phase1_r4_cpu.py
    CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -O -B     test_phase1_r4_cpu.py
    CUDA_VISIBLE_DEVICES="" $HOME/.venvs/aletheia-gpu/bin/python3 -I -B -W error test_phase1_r4_cpu.py

Zero bare asserts (AST-checked on every package file). Never imports modal or
modal_stage1_app; the app is verified via py_compile + source/AST structure only.
No GPU, no cloud, no chabi/ access. Deterministic seeds; -O/-W invariant.
"""
from __future__ import annotations

import ast
import importlib.util
import itertools
import math
import os
import py_compile
import random
import sys
import tempfile
from fractions import Fraction

import numpy as np
import torch

PKG_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, PKG_DIR)

import preflight_gate as pg                      # noqa: E402
import astra_rank4_head as astra                 # noqa: E402
import w4_manifold_drafter as w4m                 # noqa: E402
import triton_w4_h200 as tw4                      # noqa: E402
import stage1_runtime as rt                       # noqa: E402
import diophantine_wave_scheduler as dws_emb      # noqa: E402
import weighted_tree_stopping_exact as wts_emb    # noqa: E402
import qpbo_knapsack_exact as qpbo_emb            # noqa: E402

PACKAGE_FILES = ("preflight_gate.py", "astra_rank4_head.py", "w4_manifold_drafter.py",
                 "triton_w4_h200.py", "stage1_runtime.py", "modal_stage1_app.py",
                 "diophantine_wave_scheduler.py", "weighted_tree_stopping_exact.py",
                 "qpbo_knapsack_exact.py", "test_phase1_r4_cpu.py")
OPUS_DIR = os.path.join(os.path.dirname(PKG_DIR), "opus56_pure_comb_math")
SEED = 325241
PLANTED_FAULTS: list = []
RESULTS: list = []
CHECK_COUNT = 0


def check(ok, msg: str) -> None:
    global CHECK_COUNT
    CHECK_COUNT += 1
    if not ok:
        raise RuntimeError("R4 FAIL: " + msg)


def plant(name: str, fn) -> None:
    try:
        fn()
    except RuntimeError:
        PLANTED_FAULTS.append(name)
        return
    raise RuntimeError(f"R4 FAIL: planted fault {name!r} was NOT caught")


def detect(name: str, flagged: bool) -> None:
    if not flagged:
        raise RuntimeError(f"R4 FAIL: planted fault {name!r} was NOT detected")
    PLANTED_FAULTS.append(name)


def _load_orig(name: str, fname: str):
    spec = importlib.util.spec_from_file_location(name, os.path.join(OPUS_DIR, fname))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# ---------------------------------------------------------------------------

def test_no_bare_asserts_ast():
    for fname in PACKAGE_FILES:
        path = os.path.join(PKG_DIR, fname)
        with open(path, "r", encoding="utf-8") as fh:
            tree = ast.parse(fh.read(), filename=path)
        bad = [n.lineno for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        check(not bad, f"{fname}: bare assert at lines {bad}")


def test_static_placeholder_scan_clean():
    violations = pg.static_placeholder_scan(PKG_DIR, PACKAGE_FILES)
    check(violations == [], f"package placeholder violations: {violations}")
    with tempfile.TemporaryDirectory() as tmp:
        bad = (
            "assert x == 1\n"
            "tau_fq = tau_qq - 0.3\n"
            "Q2_ISLAND_LAYERS = (0, 34, 35)\n"
            "propose = lambda ctx, x: target_next(ctx + (x,))\n"
            "def bench_loop(x):\n    return quantize_w4_g128(x)\n"
        )
        with open(os.path.join(tmp, "bad.py"), "w", encoding="utf-8") as fh:
            fh.write(bad)
        found = pg.static_placeholder_scan(tmp, ["bad.py"])
        detect("static_scan_bare_assert", any("bare assert" in v for v in found))
        detect("static_scan_tau_fq", any("tau_fq" in v for v in found))
        detect("static_scan_islands", any("Q2_ISLAND_LAYERS" in v for v in found))
        detect("static_scan_oracle", any("target_next(ctx" in v for v in found))
        detect("static_scan_bench_ste", any("bench" in v for v in found))
    ready = pg.modal_cli_ready()
    check(isinstance(ready, dict) and "available" in ready, "modal_cli_ready shape")


def test_identity_fp32_exact():
    torch.manual_seed(SEED)
    v, h, rank = 97, 16, 4
    worst = 0.0
    for _ in range(64):
        e0 = torch.randn(v, h)
        b = torch.randn(rank, h) * 0.5
        c = torch.cat([torch.ones(1), torch.tanh(torch.randn(rank - 1))])
        worst = max(worst, astra.identity_error(e0, b, c))
    check(worst < 1e-5, f"FP32 identity inf-norm {worst} >= 1e-5")
    head = astra.AstraRank4Head(hidden=h, n_taps=3, z_dim=32)
    u, hh = torch.randn(2, 3 * h), torch.randn(2, h)
    b = head.basis(u, hh)
    e0 = torch.randn(v, h)
    c = head.coeffs(e0[7])
    ell, z = head.project_once(e0, hh, b)
    contract = head.contract_first_logits(e0, b, c)
    proj = head.projection_logits(z, c)
    err = float((contract - proj).detach().abs().max())
    check(err < 1e-5, f"batched contract-first vs projection-first {err} >= 1e-5")
    check(ell.shape == (2, v) and z.shape == (2, 4, v), "projection shapes wrong")
    dep = head.deployment_draft_logits(e0, hh, b, e0[7], store_fp16=False)
    check(float((dep - proj).detach().abs().max()) < 1e-5, "deployment fp32 path differs")
    check(float((ell - hh @ e0.T).detach().abs().max()) < 1e-5, "target logits row != E0 h")


def test_identity_fp16_bounded():
    torch.manual_seed(SEED + 1)
    v, h, rank = 97, 16, 4
    worst_rel = 0.0
    for _ in range(64):
        e0 = (torch.randn(v, h) * 0.1).half()
        b = (torch.randn(rank, h) * 0.5).half()
        c = torch.cat([torch.ones(1), torch.tanh(torch.randn(rank - 1))]).half()
        err = astra.identity_error(e0, b, c)
        scale = max(1.0, float((e0 @ (c @ b)).abs().max()))
        worst_rel = max(worst_rel, err / scale)
    check(worst_rel <= 5e-3, f"FP16 identity relative rounding {worst_rel} > 5e-3")


def _mod_target(prefix):
    return (3 + sum((i + 7) * v for i, v in enumerate(prefix))) % 17


def test_greedy_induction_forced():
    rng = random.Random(SEED)
    cases = []
    for n in range(1, 65):
        for seed in range(17):
            cases.append(((seed,), n, frozenset()))
    for n in range(1, 33):
        for seed in range(17):
            cases.append(((seed,), n, frozenset({5})))
    nat = lambda ctx, x: (_mod_target(ctx + (x,)) + rng.randrange(2)) % 17
    acc = lambda ctx, x: _mod_target(ctx + (x,))
    rej = lambda ctx, x: (_mod_target(ctx + (x,)) + 1) % 17
    for name, propose in (("natural", nat), ("forced_accept", acc), ("forced_reject", rej)):
        res = pg.verify_greedy_identity(_mod_target, propose, cases)
        check(res["greedy_mismatches"] == 0, f"{name}: {res['greedy_mismatches']} mismatches")
        check(res["cache_failures"] == 0, f"{name}: {res['cache_failures']} cache failures")
        check(res["decisions"] >= 8192, f"{name}: only {res['decisions']} decisions")
    gold = pg.greedy_ar_rollout(_mod_target, (3,), 20)

    def broken_accept_all(prefix, n_new):
        committed = list(prefix)
        x = _mod_target(tuple(committed))
        out = [x]
        while len(out) < n_new:
            d = rej(tuple(committed), x)
            committed.append(x)
            out.append(d)
            x = d
        return out[:n_new]

    detect("greedy_unverified_accept", broken_accept_all((3,), 20) != gold)


def test_rng_coupled_identity():
    rng = np.random.default_rng(SEED)
    table = rng.standard_normal((4096, 13))

    def logits(ctx):
        idx = (sum((i + 3) * v for i, v in enumerate(ctx)) * 2654435761) % 4096
        return table[idx]

    def propose(ctx, x):
        base = int(np.argmax(logits(ctx + (x,))))
        return base if (sum(ctx) + x) % 3 else (base + 1) % 13

    cases = [((s % 13,), n, frozenset({2})) for n in range(1, 41) for s in range(8)]
    res = pg.verify_coupled_identity(logits, propose, cases, SEED)
    check(res["coupled_mismatches"] == 0, f"coupled: {res['coupled_mismatches']} mismatches")
    check(res["decisions"] >= 2000, f"coupled: only {res['decisions']} decisions")


def _healthy_report():
    v = 512
    return pg.PreflightReport(step1_loss=3.0 * math.log(v), vocab_size=v, future_diff=0.0,
                              query_diff=1e-3, wall_ratio=2.0, greedy_mismatches=0,
                              coupled_mismatches=0, forced_case_failures=0,
                              draft_rank=4, coeff_rank=4, streams_checked=10)


def test_preflight_gate_faults():
    verdict = pg.run_preflight_gate(_healthy_report())
    check(verdict["gate"] == "PASS", "healthy report did not pass")
    import dataclasses

    def inject(**kw):
        return lambda: pg.run_preflight_gate(dataclasses.replace(_healthy_report(), **kw))

    v = 512
    plant("step1_loss_bomb", inject(step1_loss=3 * math.log(v) + 1e-3))
    plant("step1_loss_nan", inject(step1_loss=float("nan")))
    plant("future_diff_tiny", inject(future_diff=1e-12))
    plant("query_diff_zero", inject(query_diff=0.0))
    plant("query_diff_boundary", inject(query_diff=1e-4))
    plant("wall_ratio_over", inject(wall_ratio=2.0 + 1e-9))
    plant("wall_ratio_zero", inject(wall_ratio=0.0))
    plant("greedy_mismatch", inject(greedy_mismatches=1))
    plant("coupled_mismatch", inject(coupled_mismatches=1))
    plant("forced_case_failure", inject(forced_case_failures=1))
    plant("draft_rank_mismatch", inject(draft_rank=3))
    plant("coeff_rank_mismatch", inject(coeff_rank=5))
    plant("coverage_zero", inject(streams_checked=0))
    plant("vocab_invalid", inject(vocab_size=1))


def test_head_shape_faults():
    h = 16
    head = astra.AstraRank4Head(hidden=h, n_taps=3, z_dim=32)
    u, hh = torch.randn(1, 3 * h), torch.randn(1, h)
    b = head.basis(u, hh)
    e0 = torch.randn(97, h)
    c = head.coeffs(e0[0])
    plant("basis_u_dim", lambda: head.basis(torch.randn(1, 3 * h + 1), hh))
    plant("basis_h_dim", lambda: head.basis(u, torch.randn(1, h + 1)))
    plant("coeffs_dim", lambda: head.coeffs(torch.randn(h + 1)))
    plant("contract_rank_mismatch", lambda: head.contract_first_logits(e0, b, c[:3]))
    plant("projection_rank_mismatch",
          lambda: head.projection_logits(torch.randn(1, 3, 97), c))
    plant("project_e0_dim", lambda: head.project_once(torch.randn(97, h + 1), hh, b))
    plant("identity_rank_mismatch", lambda: astra.identity_error(e0, b[0], c[:3]))
    plant("draft_token_nonfinite", lambda: head.draft_token(torch.tensor([float("nan"), 0.0])))


def test_w4_pack_unpack_exact():
    torch.manual_seed(SEED)
    w = torch.randn(8, 128)
    codes, scales = w4m.quantize_w4_g128(w, group=128)
    check(codes.dtype == torch.int8 and scales.dtype == torch.float16, "w4 dtypes wrong")
    recon = w4m.dequantize_w4(codes, scales)
    exact = codes.float() * scales.float().repeat_interleave(128, dim=1)
    check(float((recon - exact).abs().max()) == 0.0, "w4 dequant != codes*scales")
    words = w4m.pack_w4_uint32(codes)
    rt_words = w4m.unpack_w4_words(words, 8)
    check(bool((rt_words == codes).all()), "w4 pack/unpack roundtrip mismatch")
    bit = w4m.unpack_w4_fp16_bitcast(words)
    ref = codes.float().transpose(0, 1).half()
    check(float((bit - ref).abs().max()) == 0.0, "w4 FP16 bitcast unpack not exact")
    plant("w4_bad_geometry", lambda: w4m.quantize_w4_g128(torch.randn(8, 100), group=128))
    plant("w4_pack_n_not_mult8", lambda: w4m.pack_w4_uint32(torch.zeros(7, 128, dtype=torch.int8)))
    plant("w4_code_out_of_range",
          lambda: w4m.pack_w4_uint32(torch.full((8, 128), 8, dtype=torch.int8)))


def test_striped_w4_exact_and_split_table():
    torch.manual_seed(SEED)
    w = torch.randn(128, 256)
    op = tw4.build_w4_op(w, group=128)
    ws, s = op
    check(ws.dtype == torch.uint32 and ws.shape == (256, 16), "striped op shape")
    codes, scales = w4m.quantize_w4_g128(w, 128)
    rt_codes = tw4.unpack_striped(ws, 128)
    check(bool((rt_codes == codes).all()), "striped unpack != codes")
    x = torch.randn(4, 256)
    y = tw4.reference_linear(x, ws, s)
    ref = x @ w4m.dequantize_w4(codes, scales).transpose(0, 1)
    check(float((y.float() - ref).abs().max()) < 1e-4, "reference_linear != dequant matmul")
    table = tw4.qwen3_4b_split_table()
    expect = {"qkv": 11, "o": 13, "gate_up": 13, "down": 13}
    for name, sk in expect.items():
        check(table[name]["split_k"] == sk, f"{name} split {table[name]['split_k']} != {sk}")
    check(table["qkv"]["efficiency"] == 1.0, "QKV not 100% wave-efficient")
    plant("striped_bad_geometry", lambda: tw4.build_w4_op(torch.randn(128, 100)))
    plant("striped_unpack_geom", lambda: tw4.unpack_striped(ws, 64))


def test_farey_split_agreement():
    orig = _load_orig("orig_dws", "diophantine_wave_scheduler.py")
    n = 0
    alphas = (Fraction(0), Fraction(1, 50))
    widths = list(range(1, 161)) + [48, 20, 152]
    for P in (48, 132, 142):
        for alpha in alphas:
            for w in widths:
                a = dws_emb.optimal_split(w, P, 32, alpha)
                b = orig.optimal_split(w, P, 32, alpha)
                c = dws_emb.optimal_split_exhaustive(w, P, 32, alpha)
                check(a == b == c, f"Farey split mismatch P={P} w={w} alpha={alpha}: {a}/{b}/{c}")
                n += 1
    for name, (k, nn) in tw4.QWEN3_4B_PROJECTIONS.items():
        tiles = nn // tw4.BN_GEMV
        check(tw4.g6_split_k(tiles) == dws_emb.optimal_split(tiles, 132, 32, Fraction(1, 50)),
              f"g6_split_k {name} disagrees with embedded solver")
    check(n >= 960, f"only {n} Farey agreement cases")


def test_tree_stopping_exact():
    orig = _load_orig("orig_wts", "weighted_tree_stopping_exact.py")
    rng = random.Random(SEED)
    for _ in range(200):
        prof = [rng.uniform(0.05, 0.99) for _ in range(8)]
        td, tv = rng.uniform(0.02, 0.5), rng.uniform(0.5, 2.0)
        delta = rng.choice([0.0, 0.02, 0.1])
        check(w4m.w6u_best_depth(prof, td, tv, delta) ==
              w4m.exhaustive_best_depth(prof, td, tv, delta),
              "corrected w6u != global argmax (delta>0 must also agree)")
    prof = [0.9, 0.8, 0.7, 0.6, 0.5, 0.4, 0.3, 0.2]
    cert = w4m.stopping_certificate(prof, 2, 0.1, 1.0, delta_t_ver=0.02)
    de = Fraction(9, 10) * Fraction(8, 10) * Fraction(7, 10)
    e2 = 1 + Fraction(9, 10) + Fraction(9, 10) * Fraction(8, 10)
    c = Fraction(1, 10) + Fraction(2, 100)
    thr = e2 * c / (1 + 2 * c)
    check(abs(cert["threshold"] - float(thr)) < 1e-12, "corrected denominator wrong")
    check(cert["stop"] == (de <= thr), "stop decision wrong")
    F = Fraction
    E = wts_emb.chain([F(9, 10)] * 3 + [F(1)])
    V = [F(2), F(5, 2), F(3), F(7, 2), F(4)]
    c_step = F(1, 2)
    T = [V[k] + k * c_step for k in range(5)]
    k_corr = wts_emb.myopic_stop(E, T)
    k_lit = wts_emb.literal_rule_stop(E, V, c_step)
    check(k_corr > k_lit, "corrected rule must stop later than literal V_0+k*c")
    check(E[k_corr] / T[k_corr] > E[k_lit] / T[k_lit], "corrected throughput must beat literal")
    types = [(F(1, 2), wts_emb.chain([F(19, 20)] * 12), [F(4 + k) for k in range(13)]),
             (F(1, 2), wts_emb.chain([F(1, 10)] + [F(9, 10)] * 11), [F(4 + k) for k in range(13)])]
    lam_e, ks_e = wts_emb.adaptive_optimum(types)
    lam_o, ks_o = orig.adaptive_optimum(types)
    check(lam_e == lam_o and ks_e == ks_o, "embedded lambda* != original solver")
    profiles = [[0.95] * 8, [0.2] * 8, [0.9, 0.8, 0.3, 0.2, 0.1, 0.1, 0.1, 0.1]]
    bake = w4m.stopping_bakeoff(profiles, [1 / 3] * 3, 0.12, 1.0, 0.02)
    check(bake["thr_global"] >= bake["thr_per_profile"] - 1e-12, "global < per-profile")
    check(bake["thr_global"] >= bake["thr_static"] - 1e-12, "global < static")
    check(bake["gain_global_vs_static"] >= 0.0, "negative global-vs-static gain")
    plant("w6u_negative_tver", lambda: w4m.w6u_best_depth([0.5], 0.1, -1.0))
    plant("w6u_empty_profile", lambda: w4m.w6u_best_depth([], 0.1, 1.0))
    plant("w6u_prob_gt_one", lambda: w4m.w6u_best_depth([1.2], 0.1, 1.0))


def test_qpbo_islands_exact():
    orig = _load_orig("orig_qpbo", "qpbo_knapsack_exact.py")
    I, hubs, b = qpbo_emb.band_hub_instance(18, 2, 2, 20, 3, 7)
    r_e = qpbo_emb.solve(I)
    r_o = orig.solve(I)
    check(r_e["value"] == r_o["value"], "embedded QPBO != original solver value")
    check(r_e["value"] == qpbo_emb.band_hub_dp(I, hubs, b), "QPBO != independent DP oracle")
    rng = random.Random(SEED)
    for trial in range(30):
        L = 10
        unary = [rng.uniform(0.0, 0.3) for _ in range(L)]
        pairwise = {(i, j): rng.uniform(-0.03, 0.03)
                    for i in range(L) for j in range(i + 1, L)}
        k = 3
        sel = w4m.select_q2_islands(unary, pairwise, k=k, pinned=(0,), screen_top=12)
        check(0 in sel["islands"], "pinned L0 missing")
        check(len(sel["islands"]) <= k, "island budget violated")
        cand = sorted(range(L))
        eff = {i: unary[i] + sum(pairwise.get((min(i, j), max(i, j)), 0.0)
                                 for j in cand if j != i) for i in cand}
        effs = sorted(eff.values(), reverse=True)
        lam = effs[k] if k < len(effs) else effs[-1] - 1.0

        def obj(S):
            return (sum(lam - eff[i] for i in S)
                    + sum(pairwise.get((min(i, j), max(i, j)), 0.0)
                          for i in S for j in S if i < j))

        got = obj(sel["islands"])
        best = min(obj(S) for r in range(1, k + 1)
                   for S in itertools.combinations(cand, r) if 0 in S)
        check(abs(got - best) < 1e-6, f"QPBO island objective {got} != exhaustive {best}")
    plant("islands_bad_k", lambda: w4m.select_q2_islands([0.1] * 5, {}, k=0))
    plant("islands_pinned_oob", lambda: w4m.select_q2_islands([0.1] * 5, {}, k=2, pinned=(9,)))


def test_t1_turing_q2_mse():
    torch.manual_seed(SEED)
    H = w4m.hadamard_128()
    check(float((H @ H - torch.eye(128)).abs().max()) < 1e-5, "H_128 not orthogonal")
    x = torch.randn(3, 256)
    check(float((w4m.rotate_blocks(w4m.rotate_blocks(x, H), H) - x).abs().max()) < 1e-4,
          "H_128 rotation not involutive")
    n, k = 64, 256
    W = torch.randn(n, k) * 0.1
    A = torch.randn(k, k) * 0.1
    G = A @ A.T + torch.eye(k) * 0.5
    X = torch.randn(512, k) @ torch.linalg.cholesky(G).T
    codes_rtn, scales_rtn = w4m.quantize_q2_4level(W, group=128)
    mse_rtn = w4m.q2_output_mse(W, codes_rtn, scales_rtn, X, rotated=False)
    codes_t1, scales_t1 = w4m.quantize_q2_turing(W, hessian=G, damp=0.01)
    mse_t1 = w4m.q2_output_mse(W, codes_t1, scales_t1, X, rotated=True)
    check(mse_t1 < mse_rtn * 0.97,
          f"T1 Turing Q2 MSE {mse_t1} not >=3% better than RTN {mse_rtn}")
    lin = w4m.Q2TuringLinear(codes_t1, scales_t1)
    y = lin(X[:8])
    check(y.shape == (8, n) and torch.isfinite(y).all(), "Q2TuringLinear forward broken")
    plant("t1_bad_geometry", lambda: w4m.quantize_q2_turing(torch.randn(8, 100)))
    plant("t1_bad_hessian", lambda: w4m.quantize_q2_turing(W, hessian=torch.eye(128)))


def test_good_turing_and_vocab():
    check(abs(w4m.good_turing_p0([1, 1, 2, 3, 1]) - 3 / 8) < 1e-12, "Good-Turing P_0 wrong")
    check(w4m.good_turing_p0([]) == 0.0, "empty counts P_0")
    counts = torch.tensor([5, 1, 9, 0, 3])
    vm = w4m.build_draft_vocab(counts, 3)
    check(vm.tolist() == [2, 0, 4], "draft vocab not frequency-ordered")
    plant("gt_negative", lambda: w4m.good_turing_p0([-1]))
    plant("vocab_bad_size", lambda: w4m.build_draft_vocab(counts, 9))


def test_real_mini_distill_2x2_astra():
    torch.manual_seed(SEED)
    target_f = rt.ToyCausalLM(seed=SEED, device="cpu")
    target_q = target_f.quantized_clone(group=32)
    adapter_f = rt.RecomputeAdapter(target_f)
    adapter_q = rt.RecomputeAdapter(target_q)
    rng = np.random.default_rng(SEED)
    train_ids = [int(x) for x in rng.integers(0, target_f.vocab, size=256)]
    prompts = [[int(x) for x in rng.integers(0, target_f.vocab, size=12)] for _ in range(6)]
    u_q, h_q = target_q.taps(train_ids)
    u_f, h_f = target_f.taps(train_ids)
    logits_q = target_q.logits(train_ids).half()
    logits_f = target_f.logits(train_ids).half()
    exit_ids = torch.tensor(train_ids[1:], dtype=torch.long)
    head = astra.AstraRank4Head(target_f.hidden, n_taps=3, z_dim=64)
    curve_a = rt.train_astra_head(head, target_q.E0, u_q[:-1], h_q[:-1], logits_q[1:],
                                  exit_ids, steps=60, batch=128, seed=SEED)
    check(curve_a["final"] < curve_a["initial"], "Astra distill loss did not decrease")
    counts = torch.bincount(torch.tensor(train_ids), minlength=target_f.vocab)
    vm = w4m.build_draft_vocab(counts, 256)
    emb_q = torch.nn.Embedding(target_f.vocab, target_f.hidden)
    emb_q.weight.data.copy_(target_q.E0)
    emb_f = torch.nn.Embedding(target_f.vocab, target_f.hidden)
    emb_f.weight.data.copy_(target_f.E0)
    torch.manual_seed(SEED + 1)
    draft_q = w4m.ManifoldTreeDrafter(target_f.hidden, emb_q, 256, vm, group=32, inter=128)
    torch.manual_seed(SEED + 1)
    draft_f = w4m.ManifoldTreeDrafter(target_f.hidden, emb_f, 256, vm, group=32, inter=128)
    cq = rt.train_manifold_drafter(draft_q, u_q, train_ids, logits_q, steps=60,
                                   window=16, seed=SEED + 2)
    cf = rt.train_manifold_drafter(draft_f, u_f, train_ids, logits_f, steps=60,
                                   window=16, seed=SEED + 2)
    check(cq["final"] < cq["initial"], "draft_q loss did not decrease")
    check(cf["final"] < cf["initial"], "draft_f loss did not decrease")
    draft_q.eval()
    draft_f.eval()
    draft_q.freeze_w4(use_triton=False)
    draft_f.freeze_w4(use_triton=False)
    chain_a = rt.astra_chain_fn(head, target_q.E0, adapter_q.taps_fn)
    arm = rt.eval_spec_arm(adapter_q, chain_a, prompts, n_new=16, k=5, seed=SEED,
                           coupled_prompts=3)
    check(arm["greedy_mismatches"] == 0, "Astra KV greedy identity mismatch")
    check(arm["coupled_mismatches"] == 0, "Astra RNG-coupled identity mismatch")
    check(arm["tau_mean"] >= 1.0 and arm["acceptance_lcb99"] >= 0.0, "bad Astra tau/LCB")
    chain_q = rt.manifold_chain_fn(draft_q, adapter_q.taps_fn)
    chain_f = rt.manifold_chain_fn(draft_f, adapter_f.taps_fn)
    two = rt.measure_2x2(adapter_q, adapter_f, chain_q, chain_f, prompts, n_new=16, k=5)
    for name, cell in two["cells"].items():
        check(cell["source"] == "measured" and cell["value"] >= 1.0,
              f"{name} not a real measured tau")
        check(cell["greedy_mismatches"] == 0, f"{name} identity mismatch")
    dl = two["delta_lock"]
    check(abs(dl["delta_lock"] - (two["cells"]["tau_qq"]["value"]
                                  - two["cells"]["tau_fq"]["value"])) < 1e-9,
          "Delta_lock arithmetic inconsistent with measured taus")


def test_delta_lock_evaluator():
    rep = w4m.delta_lock_2x2(3.6, 3.2, 3.5, 3.4)
    check(abs(rep["delta_lock"] - 0.4) < 1e-12, "Delta_lock arithmetic wrong")
    check(rep["pass"], "Delta_lock 0.4 >= 0.25 must pass")
    null = w4m.delta_lock_2x2(3.2, 3.2, 3.5, 3.4)
    check(not null["pass"] and null["delta_lock"] == 0.0, "null effect must fail the bar")
    plant("delta_lock_bad_tau", lambda: w4m.delta_lock_2x2(3.6, 0.5, 3.5, 3.4))
    plant("delta_lock_nan_tau", lambda: w4m.delta_lock_2x2(3.6, float("nan"), 3.5, 3.4))


def test_measure_tau():
    perfect = lambda ctx: _mod_target(ctx)
    tau = w4m.measure_tau(_mod_target, perfect, (3,), 16, 5)
    check(tau == 6.0, f"perfect draft tau {tau} != k+1=6")
    wrong = lambda ctx: (_mod_target(ctx) + 1) % 17
    tau = w4m.measure_tau(_mod_target, wrong, (3,), 16, 5)
    check(tau == 1.0, f"always-reject tau {tau} != 1 (bonus only)")


def _healthy_metrics():
    cells = {name: {"value": v, "n_prompts": 64, "source": "measured", "greedy_mismatches": 0}
             for name, v in (("tau_qq", 3.6), ("tau_fq", 3.2), ("tau_qf", 3.5), ("tau_ff", 3.4))}
    curve = {"steps": 200, "losses": [{"step": 0, "loss": 5.0}, {"step": 199, "loss": 1.0}],
             "initial": 5.0, "final": 1.0}
    return {"zero_target_mismatch": True, "greedy_mismatches": 0, "coupled_mismatches": 0,
            "bf16_ppl": {"wt2": 17.0, "c4": 17.5}, "w4_ppl": {"wt2": 18.0, "c4": 18.5},
            "e2e_tok_per_s": {"bf16": 357.0, "w4": 695.0,
                              "spec_rank4": 1600.0, "spec_manifold": 1500.0},
            "tok_per_j": {"bf16": 5.0, "spec_rank4": 24.0, "spec_manifold": 22.0},
            "tau_2x2": {"cells": cells},
            "rank4": {"acceptance_lcb99": 0.55, "n_prompts": 64},
            "loss_curves": {"astra_loss": curve, "draft_q_loss": curve, "draft_f_loss": curve},
            "spent_usd": 0.35}


def test_verdict_gates_fail_closed():
    import copy
    rep = rt.compute_verdict_gates(_healthy_metrics())
    check(rep["promotion"] == "PROMOTE_TO_PHASE2" and rep["status"] == "PASS",
          "healthy metrics must promote")

    def mutated(**kw):
        m = copy.deepcopy(_healthy_metrics())
        for key, val in kw.items():
            m[key] = val
        return m

    def hold(m):
        return rt.compute_verdict_gates(m)["promotion"] != "PROMOTE_TO_PHASE2"

    detect("gate_one_mismatch", hold(mutated(zero_target_mismatch=False, greedy_mismatches=1)))
    detect("gate_coupled_mismatch", hold(mutated(coupled_mismatches=1)))
    detect("gate_ppl_ratio", hold(mutated(w4_ppl={"wt2": 19.0, "c4": 18.5})))
    detect("gate_e2e_vs_w4", hold(mutated(e2e_tok_per_s={
        "bf16": 357.0, "w4": 695.0, "spec_rank4": 1200.0, "spec_manifold": 1100.0})))
    detect("gate_e2e_vs_bf16", hold(mutated(e2e_tok_per_s={
        "bf16": 400.0, "w4": 695.0, "spec_rank4": 1500.0, "spec_manifold": 1400.0})))
    detect("gate_tokj", hold(mutated(tok_per_j={
        "bf16": 5.0, "spec_rank4": 19.0, "spec_manifold": 18.0})))
    detect("gate_budget", hold(mutated(spent_usd=0.41)))
    detect("gate_rank4_lcb", hold(mutated(rank4={"acceptance_lcb99": 0.40, "n_prompts": 64})))
    fake = _healthy_metrics()
    fake["tau_2x2"]["cells"]["tau_qq"]["value"] = 3.3
    fake["tau_2x2"]["cells"]["tau_fq"]["value"] = 3.25
    detect("gate_delta_lock_null", hold(fake))
    no_prov = _healthy_metrics()
    no_prov["tau_2x2"]["cells"]["tau_fq"]["source"] = "placeholder"
    detect("gate_tau_provenance", hold(no_prov))
    no_curve = _healthy_metrics()
    no_curve["loss_curves"]["draft_q_loss"] = {"steps": 0, "losses": []}
    detect("gate_missing_training", hold(no_curve))
    detect("gate_missing_ppl", hold(mutated(w4_ppl={})))


def test_app_py_compile_and_structure():
    check("modal" not in sys.modules, "modal must never be imported by the CPU suite")
    check("modal_stage1_app" not in sys.modules, "app module must never be imported")
    with tempfile.TemporaryDirectory() as tmp:
        for fname in PACKAGE_FILES:
            src = os.path.join(PKG_DIR, fname)
            py_compile.compile(src, cfile=os.path.join(tmp, fname + "c"), doraise=True)
    with open(os.path.join(PKG_DIR, "modal_stage1_app.py"), encoding="utf-8") as fh:
        app_src = fh.read()
    for needle in ('APP_NAME = "crystalspec-stage1"', 'modal.App(APP_NAME)', 'gpu="H200"',
                   "TIMEOUT_S = 360", "timeout=TIMEOUT_S", "HARD_USD_CAP = 0.40",
                   "WORKER_DEADLINE_S = 300", "max_wall_s", "max_usd",
                   "retries=0", "max_containers=1",
                   "buffer_containers=0", "modal.Volume.from_name", "STAGE1_VERDICT.json",
                   "volume.commit()", "memory_allocated()", "empty_cache()",
                   'TARGET_MODES = ("w4", "q2_islands", "both")',
                   'DRAFT_MODES = ("rank4_shared_e0", "w4_1l_tree", "both")',
                   "smoke_test", "@app.local_entrypoint()", "import stage1_runtime as rt",
                   "rt.run_stage1(cfg, watchdog)", 'target_mode: str = "w4"'):
        check(needle in app_src, f"app structure missing: {needle}")
    with open(os.path.join(PKG_DIR, "stage1_runtime.py"), encoding="utf-8") as fh:
        rt_src = fh.read()
    for needle in ("nvmlDeviceGetTotalEnergyConsumption", "nvmlDeviceGetPowerUsage",
                   "nvmlDeviceGetTemperature", "torch.cuda.CUDAGraph", "StaticCache",
                   "graph.replay()", "def graph_decode_bench", "def spec_decode_bench",
                   "def rotated_bench_windows", "def compute_verdict_gates",
                   "PROMOTE_TO_PHASE2", "def train_astra_head", "def train_manifold_drafter",
                   "def measure_2x2", "def eval_spec_arm", "good_turing_p0"):
        check(needle in rt_src, f"runtime structure missing: {needle}")
    tree = ast.parse(app_src)
    main_fn = next(n for n in ast.walk(tree)
                   if isinstance(n, ast.FunctionDef) and n.name == "main")
    main_call_ids = {id(c) for c in ast.walk(main_fn) if isinstance(c, ast.Call)}
    remote_calls = [c for c in ast.walk(tree)
                    if isinstance(c, ast.Call) and isinstance(c.func, ast.Attribute)
                    and c.func.attr == "remote"]
    check(len(remote_calls) >= 1, "no .remote launch found in app")
    check(all(id(c) in main_call_ids for c in remote_calls),
          "a .remote call sits outside the local entrypoint (spend on import)")


def test_cached_taps_exact_parity():
    torch.manual_seed(SEED)
    target = rt.ToyCausalLM(seed=SEED, device="cpu")
    adapter = rt.ToyAdapter(target)
    prefix = [3, 17, 42, 9, 101, 5, 88, 12]
    # 1. Bit-for-bit parity of cached (u, h) across prefill -> extend -> crop -> extend
    _, state = adapter.prefill(prefix)
    u_ref, h_ref = adapter.taps_fn(prefix)
    u_c, h_c = adapter.cached_taps(state)
    check(float((u_c - u_ref).abs().max()) == 0.0, "ToyAdapter prefill u mismatch")
    check(float((h_c - h_ref).abs().max()) == 0.0, "ToyAdapter prefill h mismatch")
    _, state = adapter.extend([7, 13, 19, 23], state)
    state = adapter.crop(state, len(prefix) + 2)
    committed = prefix + [7, 13]
    u_ref2, h_ref2 = adapter.taps_fn(committed)
    u_c2, h_c2 = adapter.cached_taps(state)
    check(u_c2.shape[0] == len(committed) and h_c2.shape[0] == len(committed),
          "ToyAdapter crop length mismatch")
    check(float((u_c2 - u_ref2).abs().max()) == 0.0, "ToyAdapter crop u mismatch")
    check(float((h_c2 - h_ref2).abs().max()) == 0.0, "ToyAdapter crop h mismatch")
    # 2. Zero calls to taps_fn during kv_spec_rollout + exact parity vs uncached fallback
    head = astra.AstraRank4Head(target.hidden, n_taps=3, z_dim=64)
    emb = torch.nn.Embedding(target.vocab, target.hidden)
    emb.weight.data.copy_(target.E0)
    drafter = w4m.ManifoldTreeDrafter(target.hidden, emb, 256, group=32, inter=128)
    drafter.eval()

    def poison_taps(_ctx):
        raise RuntimeError("taps_fn must NOT be called when cached taps are active")

    # Frozen W4 + KV-cached chain_draft matches unfrozen full-recompute forward
    u_full, _ = target.taps(committed)
    ctx_test = tuple(committed) + (99,)
    d_unfrozen = drafter.chain_draft(u_full, ctx_test, 5)
    drafter.freeze_w4(use_triton=False)
    d_frozen = drafter.chain_draft(u_full, ctx_test, 5)
    check(d_frozen == d_unfrozen, f"frozen W4 drafts {d_frozen} != unfrozen {d_unfrozen}")
    # Also verify KV-cached step matches full forward at step 0
    with torch.no_grad():
        seq_taps = u_full.unsqueeze(0)
        seq_toks = torch.tensor([list(ctx_test[1:])], dtype=torch.long)
        lg_full, _ = drafter.forward(seq_taps, seq_toks, return_hidden=True)
        check(int(drafter.vocab_map[int(lg_full[0, -1].argmax())]) == d_frozen[0],
              "KV-cached chain_draft step 0 != full forward")

    for name, c_cached, c_uncached in (
        ("astra", rt.astra_chain_fn(head, target.E0, poison_taps),
         rt.astra_chain_fn(head, target.E0, adapter.taps_fn)),
        ("manifold", rt.manifold_chain_fn(drafter, poison_taps),
         rt.manifold_chain_fn(drafter, adapter.taps_fn)),
    ):
        c_uncached.accepts_cached_taps = False
        gold = rt.kv_greedy_rollout(adapter, prefix, 20)
        got_c, st_c = rt.kv_spec_rollout(adapter, c_cached, prefix, 20, 5)
        got_u, st_u = rt.kv_spec_rollout(adapter, c_uncached, prefix, 20, 5)
        check(got_c == gold and got_c == got_u, f"{name}: cached vs uncached tokens differ")
        check(st_c == st_u, f"{name}: cached stats {st_c} != uncached {st_u}")
        # KV-cached RNG-coupled identity matches pg.verify_coupled_identity bit-for-bit
        cases = [(tuple(prefix), 16, frozenset())]
        ar_kv = rt.kv_sampled_ar_rollout(adapter, prefix, 16, SEED)
        ar_pg = pg.sampled_ar_rollout(lambda c: adapter.logits_fn(c)[-1], prefix, 16, SEED)
        check(ar_kv == ar_pg, f"{name}: kv_sampled_ar != pg.sampled_ar")
        sp_kv = rt.kv_sampled_spec_rollout(adapter, c_cached, prefix, 16, SEED)
        check(sp_kv == ar_kv, f"{name}: kv_sampled_spec != kv_sampled_ar")
    # 3. HFAdapter hook-based cached taps parity on tiny Qwen3ForCausalLM (CPU)
    from transformers import Qwen3Config, Qwen3ForCausalLM
    torch.manual_seed(SEED)
    cfg = Qwen3Config(vocab_size=128, hidden_size=64, intermediate_size=128,
                      num_hidden_layers=4, num_attention_heads=4,
                      num_key_value_heads=2, head_dim=16)
    hf_model = Qwen3ForCausalLM(cfg).eval()
    hf_ad = rt.HFAdapter(hf_model, "cpu")
    try:
        p_hf = [1, 5, 9, 13, 17, 21]
        _, hst = hf_ad.prefill(p_hf)
        _, hst = hf_ad.extend([25, 29, 33, 37], hst)
        hst = hf_ad.crop(hst, len(p_hf) + 2)
        c_hf = p_hf + [25, 29]
        u_hf_ref, h_hf_ref = hf_ad.taps_fn(c_hf)
        u_hf_c, h_hf_c = hf_ad.cached_taps(hst)
        check(u_hf_c.shape == u_hf_ref.shape and h_hf_c.shape == h_hf_ref.shape,
              "HFAdapter crop tap shapes wrong")
        check(float((u_hf_c - u_hf_ref).abs().max()) < 1e-5,
              "HFAdapter hook-cached u diverges from taps_fn")
        check(float((h_hf_c - h_hf_ref).abs().max()) < 1e-5,
              "HFAdapter hook-cached h diverges from taps_fn")
        head_hf = astra.AstraRank4Head(64, n_taps=3, z_dim=32)
        e0_hf = hf_model.get_output_embeddings().weight.detach()
        chain_hf = rt.astra_chain_fn(head_hf, e0_hf, poison_taps)
        gold_hf = rt.kv_greedy_rollout(hf_ad, p_hf, 12)
        got_hf, _ = rt.kv_spec_rollout(hf_ad, chain_hf, p_hf, 12, 4)
        check(got_hf == gold_hf, "HFAdapter cached-tap kv_spec_rollout mismatch")
    finally:
        hf_ad.remove_hooks()


def test_w4_calibrated_and_gptq_beats_rtn():
    torch.manual_seed(SEED)
    n, k, group = 128, 256, 128
    W = torch.randn(n, k) * 0.1
    # Heavy-tailed correlated activations mimicking Qwen down_proj (loud channels >1000x)
    A = torch.randn(k, k) * 0.05 + torch.eye(k) * 0.5
    X = torch.randn(512, k) @ A
    X[:, 7] *= 50.0
    X[:, 133] *= 60.0
    Xb = X.view(-1, k // group, group)
    G_blk = torch.einsum("tbi,tbj->bij", Xb, Xb) / X.shape[0]
    h_diag = (X * X).mean(dim=0)
    y_true = X @ W.T

    def out_mse(codes, scales):
        wq = w4m.dequantize_w4(codes, scales)
        return float((y_true - X @ wq.T).pow(2).mean())

    c_rtn, s_rtn = w4m.quantize_w4_g128(W, group=group)
    c_hd, s_hd = w4m.quantize_w4_g128(W, group=group, hessian_diag=h_diag)
    c_gptq, s_gptq = w4m.quantize_w4_gptq(W, G_blk, group=group, damp=0.01)
    mse_rtn = out_mse(c_rtn, s_rtn)
    mse_hd = out_mse(c_hd, s_hd)
    mse_gptq = out_mse(c_gptq, s_gptq)
    check(mse_hd < mse_rtn * 0.85,
          f"H_diag W4 MSE {mse_hd} not >=15% better than unweighted RTN {mse_rtn}")
    check(mse_gptq < mse_hd,
          f"ActOrder Block-128 GPTQ MSE {mse_gptq} not better than H_diag {mse_hd}")
    # Exact striped pack/unpack parity through build_w4_op(..., hessian=h_diag / G_blk)
    ws_hd, sc_hd = tw4.build_w4_op(W, group=group, hessian=h_diag)
    check(bool((tw4.unpack_striped(ws_hd, n) == c_hd).all()),
          "striped unpack != H_diag codes")
    ws, sc = tw4.build_w4_op(W, group=group, hessian=G_blk)
    check(bool((tw4.unpack_striped(ws, n) == c_gptq).all()),
          "striped unpack != GPTQ codes")
    y_ref = tw4.reference_linear(X[:8], ws, sc)
    y_dq = X[:8] @ w4m.dequantize_w4(c_gptq, s_gptq).T
    check(float((y_ref - y_dq).abs().max()) < 1e-4, "GPTQ reference_linear mismatch")
    # Also test collect_diag_hessians + build_w4_banks end-to-end on tiny Qwen3
    from transformers import Qwen3Config, Qwen3ForCausalLM
    cfg_h = Qwen3Config(vocab_size=128, hidden_size=128, intermediate_size=256,
                        num_hidden_layers=2, num_attention_heads=4,
                        num_key_value_heads=4, head_dim=32)
    m_h = Qwen3ForCausalLM(cfg_h).eval()
    h_cal = rt.collect_diag_hessians(m_h, "cpu", [1, 2, 3, 4, 5, 6, 7, 8], block=4)
    check(len(h_cal) == 14, f"expected 14 eligible linears, got {len(h_cal)}")
    banks_h = tw4.build_w4_banks(m_h, group=128, hessians=h_cal)
    check(len(banks_h) == 14, "build_w4_banks with h_diag count mismatch")
    plant("w4_gptq_bad_hess_shape",
          lambda: w4m.quantize_w4_gptq(W, torch.eye(128).unsqueeze(0), group=group))
    plant("w4_gptq_bad_damp",
          lambda: w4m.quantize_w4_gptq(W, G_blk, group=group, damp=0.0))
    plant("w4_hdiag_bad_len",
          lambda: w4m.quantize_w4_g128(W, group=group, hessian_diag=torch.ones(16)))


def test_planted_fault_coverage():
    check(len(PLANTED_FAULTS) >= 40,
          f"only {len(PLANTED_FAULTS)} planted faults caught (< 40)")
    check(len(set(PLANTED_FAULTS)) == len(PLANTED_FAULTS), "duplicate fault labels")


TESTS = [
    test_no_bare_asserts_ast,
    test_static_placeholder_scan_clean,
    test_identity_fp32_exact,
    test_identity_fp16_bounded,
    test_greedy_induction_forced,
    test_rng_coupled_identity,
    test_preflight_gate_faults,
    test_head_shape_faults,
    test_w4_pack_unpack_exact,
    test_striped_w4_exact_and_split_table,
    test_w4_calibrated_and_gptq_beats_rtn,
    test_farey_split_agreement,
    test_tree_stopping_exact,
    test_qpbo_islands_exact,
    test_t1_turing_q2_mse,
    test_good_turing_and_vocab,
    test_cached_taps_exact_parity,
    test_real_mini_distill_2x2_astra,
    test_delta_lock_evaluator,
    test_measure_tau,
    test_verdict_gates_fail_closed,
    test_app_py_compile_and_structure,
    test_planted_fault_coverage,
]


def main() -> int:
    torch.set_num_threads(2)
    failures = 0
    for fn in TESTS:
        try:
            fn()
            RESULTS.append((fn.__name__, True, ""))
            print(f"PASS {fn.__name__}")
        except Exception as exc:
            failures += 1
            RESULTS.append((fn.__name__, False, str(exc)))
            print(f"FAIL {fn.__name__}: {exc}")
    n = len(TESTS)
    if failures == 0:
        print(f"R4 VERDICT: PASS — {n}/{n} checks, {CHECK_COUNT} assertions, "
              f"{len(PLANTED_FAULTS)} planted faults caught")
        return 0
    print(f"R4 VERDICT: FAIL — {n - failures}/{n} checks, {failures} failures")
    return 1


if __name__ == "__main__":
    sys.exit(main())

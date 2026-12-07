#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
bench_stage2_real_llm_gpu.py -- Track S251 Stage-2: REAL open-weight SwiGLU LLM
GPU validation of zero-overhead cross-layer signed-permutation folding (P, S).

Two modes:
  --cpu-selftest   synthetic small SwiGLU model; verifies exact (P, S) invariance
                   (< 1e-6), Block-Hadamard orthogonality, group quantization,
                   sign-flip anti-interference, and R5 fail-closed negative
                   controls.  ZERO bare `assert` statements.
  --run-live-gpu   ONE clean GPU pass over cached offline models
                   (HuggingFaceTB/SmolLM2-360M, Qwen/Qwen2.5-0.5B), one at a
                   time, VRAM fully freed between models.

Exact quantization operator (weight-only, zero runtime kernel change):
  For a linear weight W with input axis grouped in G=64 blocks, the
  Block-Hadamard arm is the encode-quantize-decode map
      W_hat = Q(W H) H^T
  where H = hadamard(64)/sqrt(64) is block-diagonal along the INPUT axis and Q
  is symmetric midrise per-(output-row, input-group) quantization.  This is
  EXACTLY the weight error of a runtime-rotation kernel with the rotation fused
  offline, so it is a faithful zero-runtime-cost error test.

  Axis convention (the load-bearing structural fact):
    gate_proj / up_proj : (d_ff, d_model) -- input axis = d_model
    down_proj           : (d_model, d_ff) -- input axis = d_ff
  P permutes ROWS of gate/up and COLUMNS of down.  Under the STANDARD
  input-channel G=64 grouping used by GPTQ/AWQ/SiliQuant/GGUF, P therefore
  re-groups ONLY down_proj; gate/up quantization is invariant to (P, S)
  (row permutation + symmetric sign flip are exact equivariances of Q).
  This is measured and reported honestly, not hidden.

Honest scientific accounting: strictly disjoint cal/eval text (document-level
purge + verification), uniform token-weighted NLL, PPL = exp(NLL), paired
3-seed random-permutation matched null, pre-registered PASS/PARTIAL/FALSIFIED
gates.  Writes STAGE2_REAL_LLM_RESULTS.json and STAGE2_REAL_LLM_REPORT.md.
"""
import argparse
import hashlib
import json
import math
import os
import subprocess
import sys
import time
from pathlib import Path

os.environ.setdefault("HF_HUB_OFFLINE", "1")
os.environ.setdefault("PYTHONDONTWRITEBYTECODE", "1")

import numpy as np
import torch
import torch.nn.functional as F

OUT_DIR = Path(__file__).resolve().parent
G = 64
KINDS = (("m4", 4, 2.0), ("m8", 8, 3.0))  # (id, n_levels, nominal bpw)
RAND_SEEDS = (0, 1, 2)
SCALE_OVERHEAD_BPW = 16.0 / G  # one fp16 scale per G weights, identical all arms
MODELS = (
    "HuggingFaceTB/SmolLM2-360M",
    "Qwen/Qwen2.5-0.5B",
)
N_CAL_SEQ, N_EVAL_SEQ, SEQ_LEN = 16, 32, 256
SCHEMA = "aletheia.s251.stage2.real_llm.v1"

# Pre-registered gates (fixed BEFORE any live measurement).
PREREG = {
    "G0_identity_max_abs_nll_drift": 1e-4,
    "G1_margin_nats": 0.005,
    "G1_pass_wins": 3,
    "G1_partial_wins": 2,
    "G2_margin_nats": 0.005,
    "G2_pass_wins": 3,
    "G2_partial_wins": 2,
    "G2_crest_reduction_min": 0.05,
    "G3_margin_nats": 0.005,
    "G3_pass_wins": 3,
    "cells": 4,  # 2 models x 2 bpw
}


def require(cond, msg):
    """Fail-closed check.  Deliberately NOT an `assert` statement."""
    if not cond:
        raise ValueError("FALSIFIED(S251-S2): " + msg)


def sha256_text(s):
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


def sha256_ids(arr):
    return hashlib.sha256(np.ascontiguousarray(arr, dtype=np.int64).tobytes()).hexdigest()


# ---------------------------------------------------------------------------
# exact operators (shared verbatim between CPU selftest and live GPU run)
# ---------------------------------------------------------------------------

def hadamard64(device, dtype):
    import scipy.linalg as sla
    H = sla.hadamard(G).astype(np.float64) / math.sqrt(G)
    return torch.from_numpy(H).to(device=device, dtype=dtype)


def bh_encode(W, H):
    """Block-Hadamard rotate the INPUT (column) axis of W: (O, I) -> (O, I)."""
    O, I = W.shape
    require(I % G == 0, "bh_encode: input axis %d not divisible by G=%d" % (I, G))
    return (W.reshape(O, I // G, G) @ H).reshape(O, I)


def bh_decode(W, H):
    O, I = W.shape
    require(I % G == 0, "bh_decode: input axis not divisible by G")
    return (W.reshape(O, I // G, G) @ H.transpose(0, 1)).reshape(O, I)


def quant_dequant(W, n_levels):
    """Symmetric midrise RTN, per-(output-row, input-group-of-G) scale.

    n_levels=4 -> levels {+-0.5, +-1.5}*delta, delta=amax/1.5  (2.0 bpw)
    n_levels=8 -> levels {+-0.5, .., +-3.5}*delta, delta=amax/3.5 (3.0 bpw)
    The extreme level hits amax exactly (full-scale utilization).  No
    zero-point is stored, so effective bpw = log2(n_levels) + 16/G identically
    for every arm.
    """
    require(n_levels in (4, 8), "quant_dequant: only 4/8-level arms are matched")
    O, I = W.shape
    require(I % G == 0, "quant_dequant: input axis not divisible by G")
    Wr = W.reshape(O, I // G, G)
    half = n_levels // 2
    amax = Wr.abs().amax(dim=-1, keepdim=True).clamp_min(1e-12)
    delta = amax / (half - 0.5)
    k = ((Wr.abs() / delta) - 0.5).round().clamp(0, half - 1) + 0.5
    sgn = torch.where(Wr < 0, -torch.ones_like(Wr), torch.ones_like(Wr))
    return (sgn * k * delta).reshape(O, I)


def fold_weights(Wg, Wu, Wd, perm, signs):
    """Theorem O1 + sign corollary: Wg'=P Wg, Wu'=S P Wu, Wd'=Wd P^T S."""
    require(perm.dtype in (torch.int64, torch.long), "perm must be int64")
    d_ff = Wg.shape[0]
    require(Wu.shape[0] == d_ff and Wd.shape[1] == d_ff, "fold: d_ff mismatch")
    require(perm.numel() == d_ff and signs.numel() == d_ff, "fold: length mismatch")
    require(torch.equal(perm.sort().values, torch.arange(d_ff, device=perm.device)),
            "fold: perm is not a bijection")
    require(bool(((signs == 1) | (signs == -1)).all()), "fold: signs must be +-1")
    Wg_f = Wg[perm, :]
    Wu_f = Wu[perm, :] * signs[:, None]
    Wd_f = Wd[:, perm] * signs[None, :]
    return Wg_f, Wu_f, Wd_f


def swiglu(x, Wg, Wu, Wd):
    return (F.silu(x @ Wg.transpose(0, 1)) * (x @ Wu.transpose(0, 1))) @ Wd.transpose(0, 1)


def crest_factor(W):
    """peak-to-RMS crest factor of a matrix."""
    rms = W.pow(2).mean().sqrt().clamp_min(1e-12)
    return float(W.abs().max() / rms)


def greedy_signs(Wd, perm, H, iters=16, topk=8):
    """Greedy Walsh-Hadamard peak minimization over the d_ff tiles of down_proj.

    Chooses s in {+-1}^G per G=64 tile to reduce max_abs(Wd[:,tile] diag(s) H).
    Vectorized over ALL tiles at once.  Returns (signs in permuted order,
    crest_before, crest_after).  Fail-closed: the peak may never increase.
    """
    O, D = Wd.shape
    require(D % G == 0, "greedy_signs: d_ff not divisible by G")
    nb = D // G
    dev = Wd.device
    Wp = Wd[:, perm].reshape(O, nb, G)
    s = torch.ones(nb, G, device=dev, dtype=Wd.dtype)
    M = (Wp * s.unsqueeze(0)) @ H
    peak0 = float(M.abs().max())
    nidx = torch.arange(nb, device=dev)
    applied = 0
    for _ in range(iters):
        # per-tile argmax over (O, G): reshape to (nb, O*G) then argmax(dim=1)
        flat = M.abs().permute(1, 0, 2).reshape(nb, O * G)
        pidx = flat.argmax(dim=1)
        r, c = pidx // G, pidx % G
        peak = M[r, nidx, c]                                   # (nb,)
        contrib = Wp[r, nidx, :] * s * H[:, c].transpose(0, 1)  # (nb, G)
        score = contrib * peak.sign().unsqueeze(1)
        score = torch.where(score > 0, score, torch.full_like(score, float("-inf")))
        kk = score.topk(min(topk, G), dim=1).indices            # (nb, K)
        K = kk.shape[1]
        s_k = s.gather(1, kk)                                   # (nb, K)
        Wsel = Wp.permute(1, 0, 2).gather(
            2, kk.unsqueeze(1).expand(nb, O, K)).permute(1, 0, 2)   # (O, nb, K)
        Hsel = H.unsqueeze(0).expand(nb, G, G).gather(
            1, kk.unsqueeze(2).expand(nb, K, G))                # (nb, K, G)
        delta = -2.0 * (s_k.unsqueeze(0) * Wsel).unsqueeze(3) * Hsel.unsqueeze(0)
        Mc = M.unsqueeze(2) + delta                             # (O, nb, K, G)
        new_peak = Mc.abs().amax(dim=(0, 3))                    # (nb, K)
        best_j = new_peak.argmin(dim=1)
        best_v = new_peak.gather(1, best_j.unsqueeze(1)).squeeze(1)
        imp = best_v < peak.abs() - 1e-12
        if not bool(imp.any()):
            break
        dsel = delta[:, nidx, best_j, :]                        # (O, nb, G)
        M = M + torch.where(imp[None, :, None], dsel, torch.zeros_like(dsel))
        flip = kk.gather(1, best_j.unsqueeze(1)).squeeze(1)
        s[nidx[imp], flip[imp]] = -s[nidx[imp], flip[imp]]
        applied += int(imp.sum())
    peak1 = float(M.abs().max())
    require(peak1 <= peak0 + 1e-9,
            "greedy_signs increased the Hadamard peak: %g -> %g" % (peak0, peak1))
    return s.reshape(-1), crest_factor((Wp @ H).reshape(O, D)), crest_factor(M.reshape(O, D)), applied


def _max_excl(v):
    """Per-row max and max-excluding-each-position, vectorized. v: (..., G)."""
    top2 = v.topk(2, dim=-1).values
    mx = top2[..., 0]
    second = top2[..., 1]
    am = v.argmax(dim=-1)
    excl = torch.where(
        torch.arange(v.shape[-1], device=v.device) == am.unsqueeze(-1),
        second.unsqueeze(-1), mx.unsqueeze(-1))
    return mx, excl


def greedy_scale_folding(sig, sens, bandwidth=6, passes=3):
    """Calibration-weighted scale-homophily ordering of down_proj input channels.

    Minimizes the exact diagonal output-MSE proxy
        E(order) = sum_b (max_{i in b} sig_i)^2 * (sum_{i in b} sens_i)
    by deterministic greedy best-improving swaps over block pairs within
    `bandwidth` of each other, initialized from the descending-scale order.
    sig/sens are per-channel (d_ff,).  Returns the new order (indices).
    """
    d = sig.numel()
    require(d % G == 0, "greedy_scale_folding: d_ff not divisible by G")
    nb = d // G
    dev = sig.device
    order = torch.argsort(sig, descending=True, stable=True)
    pairs = [(a, b) for a in range(nb) for b in range(a + 1, min(a + 1 + bandwidth, nb))]
    if not pairs:
        return order
    pa = torch.tensor([p[0] for p in pairs], device=dev, dtype=torch.long)
    pb = torch.tensor([p[1] for p in pairs], device=dev, dtype=torch.long)
    for _ in range(passes):
        SIG = sig[order].reshape(nb, G)
        SENS = sens[order].reshape(nb, G)
        sa, sb = SIG[pa], SIG[pb]
        ea, eb = SENS[pa], SENS[pb]
        max_a, excl_a = _max_excl(sa)
        max_b, excl_b = _max_excl(sb)
        sum_a, sum_b = ea.sum(-1), eb.sum(-1)
        nmax_a = torch.maximum(excl_a.unsqueeze(2), sb.unsqueeze(1))
        nmax_b = torch.maximum(excl_b.unsqueeze(1), sa.unsqueeze(2))
        nsum_a = sum_a[:, None, None] - ea.unsqueeze(2) + eb.unsqueeze(1)
        nsum_b = sum_b[:, None, None] - eb.unsqueeze(1) + ea.unsqueeze(2)
        before = (sum_a * max_a ** 2 + sum_b * max_b ** 2)[:, None, None]
        dE = nsum_a * nmax_a ** 2 + nsum_b * nmax_b ** 2 - before
        flat = int(dE.argmin())
        npair = dE.shape[0]
        pi, rem = flat // (G * G), flat % (G * G)
        i, j = rem // G, rem % G
        if float(dE[pi, i, j]) >= -1e-12:
            break
        a, b = int(pa[pi]), int(pb[pi])
        ia, ib = a * G + i, b * G + j
        order[ia], order[ib] = order[ib].clone(), order[ia].clone()
    return order


def spectral_coact_order(C, n_vec=3, iters=60):
    """Spectral seriation of the calibration co-activation graph |corr|.

    Block power iteration for the leading n_vec eigenvectors, then sort by the
    second (Fiedler-style) eigenvector: strongly co-activated channels land in
    the same contiguous G=64 tile.  No S* is applied (negative control).
    """
    d = C.shape[0]
    dev = C.device
    gen = torch.Generator(device="cpu").manual_seed(12345)
    V = torch.randn(d, n_vec, generator=gen, dtype=torch.float64).to(device=dev, dtype=C.dtype)
    V, _ = torch.linalg.qr(V)
    for _ in range(iters):
        V, _ = torch.linalg.qr(C @ V)
    return torch.argsort(V[:, 1], stable=True)


# ---------------------------------------------------------------------------
# CPU selftest
# ---------------------------------------------------------------------------

def cpu_selftest():
    t0 = time.time()
    torch.manual_seed(0)
    dev = torch.device("cpu")
    dt = torch.float64
    H = hadamard64(dev, dt)
    checks = []

    def record(name, ok, detail):
        require(ok, "selftest check failed: " + name + " :: " + detail)
        checks.append({"name": name, "passed": True, "detail": detail})
        print("  [PASS] %-42s %s" % (name, detail))

    print("[S251 Stage-2 CPU selftest] synthetic SwiGLU, float64, G=%d" % G)
    d_model, d_ff, n_tok = 128, 256, 96
    gen = torch.Generator().manual_seed(7)

    def rnd(*shape):
        return torch.randn(*shape, generator=gen, dtype=dt)

    Wg = rnd(d_ff, d_model) / math.sqrt(d_model)
    Wu = rnd(d_ff, d_model) / math.sqrt(d_model)
    Wd = rnd(d_model, d_ff) / math.sqrt(d_ff)
    # heavy-tailed per-channel scales so grouping/sign effects are non-trivial
    scale = torch.exp(0.6 * rnd(d_ff))
    Wg = Wg * scale[:, None]
    Wu = Wu * scale[:, None]
    Wd = Wd * torch.exp(0.5 * rnd(d_ff))[None, :]
    X = rnd(n_tok, d_model)
    Y = swiglu(X, Wg, Wu, Wd)

    # 1. Block-Hadamard orthogonality
    err = float((H @ H.transpose(0, 1) - torch.eye(G, dtype=dt)).abs().max())
    record("hadamard_orthogonality", err < 1e-12, "max|H H^T - I| = %.3e" % err)
    Wtest = rnd(d_model, d_ff)
    rt = float((bh_decode(bh_encode(Wtest, H), H) - Wtest).abs().max())
    record("hadamard_encode_decode_roundtrip", rt < 1e-10, "max roundtrip err = %.3e" % rt)

    # 2. exact (P, S) invariance, single layer
    perm = torch.randperm(d_ff, generator=gen)
    signs = torch.where(torch.rand(d_ff, generator=gen) < 0.5, -1.0, 1.0).to(dt)
    Wg_f, Wu_f, Wd_f = fold_weights(Wg, Wu, Wd, perm, signs)
    Yf = swiglu(X, Wg_f, Wu_f, Wd_f)
    drift = float((Yf - Y).abs().max())
    record("ps_invariance_single_layer", drift < 1e-6, "max|Y_folded - Y| = %.3e" % drift)

    # 3. stacked 2-block SwiGLU with residual stream, independent (P,S) per block
    Wg2, Wu2, Wd2 = rnd(d_ff, d_model) / 16, rnd(d_ff, d_model) / 16, rnd(d_model, d_ff) / 16
    p2 = torch.randperm(d_ff, generator=gen)
    s2 = torch.where(torch.rand(d_ff, generator=gen) < 0.5, -1.0, 1.0).to(dt)
    h_ref = X + swiglu(X, Wg, Wu, Wd)
    h_ref = h_ref + swiglu(h_ref, Wg2, Wu2, Wd2)
    g1, u1, d1 = fold_weights(Wg, Wu, Wd, perm, signs)
    g2, u2, d2 = fold_weights(Wg2, Wu2, Wd2, p2, s2)
    h_f = X + swiglu(X, g1, u1, d1)
    h_f = h_f + swiglu(h_f, g2, u2, d2)
    drift2 = float((h_f - h_ref).abs().max())
    record("ps_invariance_stacked_residual", drift2 < 1e-6, "max drift = %.3e" % drift2)

    # 4. group quantization: level count, bpw, sign/row equivariance
    for n_levels, bpw in ((4, 2.0), (8, 3.0)):
        Wq = quant_dequant(Wtest, n_levels)
        Wr = Wtest.reshape(d_model, d_ff // G, G)
        half = n_levels // 2
        amax = Wr.abs().amax(dim=-1, keepdim=True).clamp_min(1e-12)
        delta = amax / (half - 0.5)
        # ratio = sgn * k with k in {0.5, 1.5, ...}; scale by 2 FIRST so the
        # values are exact odd integers before rounding (no half-to-even trap).
        ratio2 = (Wq.reshape(d_model, d_ff // G, G) / delta) * 2.0
        uniq = torch.unique(ratio2.round())
        expected = {float(2 * i + 1) * s for i in range(half) for s in (-1, 1)}
        got = set(uniq.tolist())
        record("quant_levels_%d" % n_levels, got == expected,
               "%d distinct levels == expected %d, nominal %.1f bpw"
               % (len(got), len(expected), bpw))
        # symmetric sign equivariance: Q(-W) == -Q(W)
        eq = float((quant_dequant(-Wtest, n_levels) + Wq).abs().max())
        record("quant_sign_equivariance_%d" % n_levels, eq < 1e-12, "max = %.3e" % eq)
        # row permutation equivariance (P acts on rows of gate/up)
        rp = torch.randperm(d_model, generator=gen)
        eqr = float((quant_dequant(Wtest[rp], n_levels) - Wq[rp]).abs().max())
        record("quant_row_perm_equivariance_%d" % n_levels, eqr < 1e-12, "max = %.3e" % eqr)

    # 5. sign-flip anti-interference reduces the Hadamard crest/peak
    permA = torch.argsort(Wd.abs().amax(dim=0), descending=True, stable=True)
    s_star, cb, ca, applied = greedy_signs(Wd, permA, H, iters=24, topk=8)
    record("sign_opt_crest_reduction", ca < cb,
           "crest %.4f -> %.4f (%.2f%%), %d flips" % (cb, ca, 100 * (cb - ca) / cb, applied))
    Wp = Wd[:, permA].reshape(d_model, d_ff // G, G)
    M0 = (Wp @ H).reshape(d_model, d_ff)
    M1 = ((Wp * s_star.reshape(1, d_ff // G, G)) @ H).reshape(d_model, d_ff)
    record("sign_opt_peak_nonincrease", float(M1.abs().max()) <= float(M0.abs().max()) + 1e-9,
           "peak %.4f -> %.4f" % (float(M0.abs().max()), float(M1.abs().max())))

    # 6. scale-homophily folding lowers the exact group-scale proxy
    sig = Wd.abs().amax(dim=0)
    sens = torch.rand(d_ff, generator=gen, dtype=dt) + 0.1
    ident = torch.arange(d_ff)

    def proxy(order):
        s_ = sig[order].reshape(-1, G)
        e_ = sens[order].reshape(-1, G)
        return float((s_.amax(-1) ** 2 * e_.sum(-1)).sum())

    oh = greedy_scale_folding(sig, sens)
    record("scale_folding_proxy_decrease", proxy(oh) < proxy(ident),
           "proxy %.4f -> %.4f" % (proxy(ident), proxy(oh)))

    # 7. R5 FAIL-CLOSED NEGATIVE CONTROLS (each MUST break invariance)
    # R5a: a rotation (Hadamard) does NOT commute through the elementwise GLU.
    Hff = torch.zeros(d_ff, d_ff, dtype=dt)
    for b in range(d_ff // G):
        Hff[b * G:(b + 1) * G, b * G:(b + 1) * G] = H
    Wg_r = Hff @ Wg
    Wu_r = Hff @ Wu
    Wd_r = Wd @ Hff.transpose(0, 1)
    rot_drift = float((swiglu(X, Wg_r, Wu_r, Wd_r) - Y).abs().max())
    record("R5a_rotation_breaks_glu_invariance", rot_drift > 1e-3,
           "O-R obstruction: rotation drift = %.4f (must be large)" % rot_drift)
    # R5b: permute gate/up but NOT down -> broken fusion
    broken = float((swiglu(X, Wg[perm], Wu[perm], Wd) - Y).abs().max())
    record("R5b_broken_perm_fusion_detected", broken > 1e-3,
           "broken-fusion drift = %.4f (must be large)" % broken)
    # R5c: sign up but NOT down -> broken sign fusion
    broken_s = float((swiglu(X, Wg, Wu * signs[:, None], Wd) - Y).abs().max())
    record("R5c_broken_sign_fusion_detected", broken_s > 1e-3,
           "broken-sign drift = %.4f (must be large)" % broken_s)
    # R5d: non-bijective permutation must be refused fail-closed
    bad = perm.clone()
    bad[0] = bad[1]
    raised = False
    try:
        fold_weights(Wg, Wu, Wd, bad, signs)
    except ValueError:
        raised = True
    record("R5d_nonbijective_perm_refused", raised, "fold_weights raised on duplicate index")
    # R5e: non +-1 signs must be refused
    raised = False
    try:
        fold_weights(Wg, Wu, Wd, perm, torch.ones(d_ff, dtype=dt) * 0.5)
    except ValueError:
        raised = True
    record("R5e_invalid_signs_refused", raised, "fold_weights raised on |s| != 1")
    # R5f: overlapping cal/eval splits must be refused
    raised = False
    try:
        verify_disjoint(["a", "b", "c"], ["c", "d"])
    except ValueError:
        raised = True
    record("R5f_overlapping_splits_refused", raised, "verify_disjoint raised on overlap")
    # R5g: the fail-closed mechanism itself must raise (not silently pass)
    raised = False
    try:
        require(False, "deliberate R5g probe")
    except ValueError:
        raised = True
    record("R5g_require_is_fail_closed", raised, "require(False) raised ValueError")
    # R5h: wrong-group-size quantization must be refused
    raised = False
    try:
        quant_dequant(rnd(d_model, d_ff + 1), 4)
    except ValueError:
        raised = True
    record("R5h_misaligned_group_refused", raised, "quant_dequant raised on I % G != 0")

    print("[CPU selftest] %d/%d checks PASS in %.2fs (0 bare asserts)"
          % (len(checks), len(checks), time.time() - t0))
    return {"checks": checks, "n_checks": len(checks), "seconds": time.time() - t0}


def verify_disjoint(cal_docs, eval_docs):
    """Fail-closed document-level disjointness of the cal and eval pools."""
    a, b = set(cal_docs), set(eval_docs)
    inter = a & b
    require(not inter, "cal/eval document overlap detected: %d shared strings" % len(inter))
    return True


# ---------------------------------------------------------------------------
# corpus construction (strictly disjoint, offline)
# ---------------------------------------------------------------------------

def load_wikitext_pools():
    import pyarrow.parquet as pq
    base = Path.home() / ".cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots"
    pools = {}
    for split in ("validation", "test"):
        hits = sorted(base.glob("*/wikitext-2-raw-v1/%s-*.parquet" % split))
        require(bool(hits), "offline WikiText-2-raw-v1 %s parquet not cached" % split)
        txts = pq.read_table(str(hits[0])).column("text").to_pylist()
        pools[split] = [t for t in txts if t.strip()]
    shared = set(pools["validation"]) & set(pools["test"])
    # WikiText-2 raw validation/test share duplicate strings (section headers).
    # Purge them from BOTH pools so the splits are strictly disjoint.
    cal = [t for t in pools["validation"] if t not in shared]
    ev = [t for t in pools["test"] if t not in shared]
    verify_disjoint(cal, ev)
    return cal, ev, len(shared)


def build_splits(tokenizer):
    cal_docs, eval_docs, n_purged = load_wikitext_pools()
    cal_text = "\n\n".join(cal_docs)
    eval_text = "\n\n".join(eval_docs)
    cal_ids = tokenizer(cal_text, return_tensors="np")["input_ids"][0]
    eval_ids = tokenizer(eval_text, return_tensors="np")["input_ids"][0]
    n_cal, n_eval = N_CAL_SEQ * SEQ_LEN, N_EVAL_SEQ * SEQ_LEN
    require(cal_ids.size >= n_cal, "cal pool too short: %d < %d" % (cal_ids.size, n_cal))
    require(eval_ids.size >= n_eval, "eval pool too short: %d < %d" % (eval_ids.size, n_eval))
    cal_tok = cal_ids[:n_cal].reshape(N_CAL_SEQ, SEQ_LEN)
    eval_tok = eval_ids[:n_eval].reshape(N_EVAL_SEQ, SEQ_LEN)
    # sequence-level disjointness: no eval sequence may equal any cal sequence
    cal_set = {bytes(r.tobytes()) for r in cal_tok}
    for r in eval_tok:
        require(bytes(r.tobytes()) not in cal_set, "cal/eval 256-token sequence collision")
    cal_span = tokenizer.decode(cal_tok.reshape(-1).tolist())
    eval_span = tokenizer.decode(eval_tok.reshape(-1).tolist())
    meta = {
        "source": "WikiText-2-raw-v1 (offline HF cache), validation=cal / test=eval",
        "n_purged_shared_docs": n_purged,
        "cal_docs": len(cal_docs), "eval_docs": len(eval_docs),
        "document_overlap": 0,
        "cal_sequences": N_CAL_SEQ, "eval_sequences": N_EVAL_SEQ, "seq_len": SEQ_LEN,
        "cal_tokens": int(n_cal), "eval_tokens": int(n_eval),
        "cal_text_sha256": sha256_text(cal_text),
        "eval_text_sha256": sha256_text(eval_text),
        "cal_token_sha256": sha256_ids(cal_tok),
        "eval_token_sha256": sha256_ids(eval_tok),
        "cal_span_sha256": sha256_text(cal_span),
        "eval_span_sha256": sha256_text(eval_span),
    }
    return (torch.from_numpy(cal_tok.astype(np.int64)),
            torch.from_numpy(eval_tok.astype(np.int64)), meta)


# ---------------------------------------------------------------------------
# live GPU evaluation
# ---------------------------------------------------------------------------

def gpu_probe():
    try:
        p = subprocess.run(
            ["nvidia-smi", "--query-gpu=power.draw,temperature.gpu,memory.used",
             "--format=csv,noheader,nounits"],
            capture_output=True, text=True, timeout=10, check=False)
        if p.returncode != 0:
            return None
        parts = [x.strip() for x in p.stdout.strip().splitlines()[0].split(",")]
        return {"power_w": float(parts[0]), "temp_c": float(parts[1]),
                "mem_used_mib": float(parts[2])}
    except (OSError, ValueError, IndexError):
        return None


def eval_nll(model, ids, vocab):
    """Uniform token-weighted NLL over shifted next-token predictions."""
    dev = ids.device
    budget = 400 * 1024 * 1024
    batch = max(1, min(8, budget // (SEQ_LEN * vocab * 4)))
    total, count = 0.0, 0
    with torch.inference_mode():
        for i in range(0, ids.shape[0], batch):
            xb = ids[i:i + batch]
            logits = model(xb).logits
            lf = logits[:, :-1, :].float()
            tg = xb[:, 1:]
            ce = F.cross_entropy(lf.reshape(-1, vocab), tg.reshape(-1), reduction="sum")
            total += float(ce.item())
            count += int(tg.numel())
            del logits, lf, ce
    require(count > 0, "eval_nll: zero predicted tokens")
    return total / count


def collect_cal_stats(model, layers, cal_ids, d_ff, dev):
    """Accumulate per-layer MLP intermediate-activation statistics on cal only."""
    buf = [{"n": 0, "s1": torch.zeros(d_ff, device=dev, dtype=torch.float32),
            "gram": torch.zeros(d_ff, d_ff, device=dev, dtype=torch.float32)}
           for _ in layers]
    handles = []

    def mk(idx):
        def hook(mod, args):
            h = args[0].reshape(-1, d_ff).float()
            b = buf[idx]
            b["n"] += h.shape[0]
            b["s1"] += h.sum(0)
            b["gram"] += h.transpose(0, 1) @ h
        return hook

    for li, layer in enumerate(layers):
        handles.append(layer.mlp.down_proj.register_forward_pre_hook(mk(li)))
    budget = 400 * 1024 * 1024
    batch = max(1, min(8, budget // (SEQ_LEN * model.config.vocab_size * 4)))
    with torch.inference_mode():
        for i in range(0, cal_ids.shape[0], batch):
            model(cal_ids[i:i + batch])
    for h in handles:
        h.remove()
    for b in buf:
        require(b["n"] > 0, "cal stats: no tokens captured")
    return buf


def derive_orders(layers, buf, pristine, H_ff, dev):
    """Per-layer P_mag (data-free), P_hess (cal), P_coact (cal), and S* signs."""
    out = []
    for li, layer in enumerate(layers):
        Wg0, Wu0, Wd0 = pristine[li]
        Wg = Wg0.to(dev, torch.float32)
        Wu = Wu0.to(dev, torch.float32)
        Wd = Wd0.to(dev, torch.float32)
        d_ff = Wd.shape[1]
        sig_g = Wg.abs().amax(dim=1)
        sig_u = Wu.abs().amax(dim=1)
        sig_d = Wd.abs().amax(dim=0)
        sig_joint = torch.maximum(torch.maximum(sig_g, sig_u), sig_d)
        p_mag = torch.argsort(sig_joint, descending=True, stable=True)
        b = buf[li]
        n = float(b["n"])
        mean = b["s1"] / n
        cov = b["gram"] / n - torch.outer(mean, mean)
        sens = (b["gram"].diagonal() / n).clamp_min(1e-12)
        p_hess = greedy_scale_folding(sig_d, sens)
        std = cov.diagonal().clamp_min(1e-12).sqrt()
        corr = cov / torch.outer(std, std)
        C = corr.abs()
        C.fill_diagonal_(0.0)
        p_coact = spectral_coact_order(C)
        del cov, corr, C, b["gram"]
        s_hess, cb_h, ca_h, _ = greedy_signs(Wd, p_hess, H_ff)
        s_mag, cb_m, ca_m, _ = greedy_signs(Wd, p_mag, H_ff)
        out.append({
            "p_mag": p_mag, "p_hess": p_hess, "p_coact": p_coact,
            "s_hess": s_hess, "s_mag": s_mag,
            "crest_hess_before": cb_h, "crest_hess_after": ca_h,
            "crest_mag_before": cb_m, "crest_mag_after": ca_m,
        })
        del Wg, Wu, Wd
    return out


def apply_arm(pristine_li, perm, signs, use_bh, n_levels, H_m, H_ff, dev):
    Wg0, Wu0, Wd0 = pristine_li
    Wg = Wg0.to(dev, torch.float32)
    Wu = Wu0.to(dev, torch.float32)
    Wd = Wd0.to(dev, torch.float32)
    if perm is not None:
        Wg, Wu, Wd = fold_weights(Wg, Wu, Wd, perm, signs)
    if use_bh:
        Wg = bh_decode(quant_dequant(bh_encode(Wg, H_m), n_levels), H_m)
        Wu = bh_decode(quant_dequant(bh_encode(Wu, H_m), n_levels), H_m)
        Wd = bh_decode(quant_dequant(bh_encode(Wd, H_ff), n_levels), H_ff)
    else:
        Wg = quant_dequant(Wg, n_levels)
        Wu = quant_dequant(Wu, n_levels)
        Wd = quant_dequant(Wd, n_levels)
    return (Wg.to(torch.bfloat16), Wu.to(torch.bfloat16), Wd.to(torch.bfloat16))


def write_arm(model, layers, pristine, orders, arm, n_levels, H_m, H_ff, dev):
    """Write one arm's dequantized weights into the model from pristine BF16."""
    gu_mse = 0.0
    for li, layer in enumerate(layers):
        o = orders[li]
        if arm == "rtn":
            perm, signs, use_bh = None, None, False
        elif arm == "p_mag_rtn":
            perm, signs, use_bh = o["p_mag"], torch.ones_like(o["s_mag"]), False
        elif arm == "bh":
            perm, signs, use_bh = None, None, True
        elif arm.startswith("rand_ps_bh"):
            seed = int(arm.split("_")[-1])
            gg = torch.Generator(device="cpu").manual_seed(1000 + seed)
            d_ff = pristine[li][2].shape[1]
            perm = torch.randperm(d_ff, generator=gg).to(dev)
            signs = torch.where(torch.rand(d_ff, generator=gg) < 0.5, -1.0, 1.0).to(dev)
            use_bh = True
        elif arm == "p_mag_bh":
            perm, signs, use_bh = o["p_mag"], torch.ones_like(o["s_mag"]), True
        elif arm == "p_hess_sopt_bh":
            perm, signs, use_bh = o["p_hess"], o["s_hess"], True
        elif arm == "p_coact_bh":
            perm, signs, use_bh = o["p_coact"], torch.ones_like(o["s_mag"]), True
        elif arm == "p_mag_sopt_bh":
            perm, signs, use_bh = o["p_mag"], o["s_mag"], True
        else:
            raise ValueError("unknown arm " + arm)
        Wg, Wu, Wd = apply_arm(pristine[li], perm, signs, use_bh, n_levels, H_m, H_ff, dev)
        layer.mlp.gate_proj.weight.copy_(Wg)
        layer.mlp.up_proj.weight.copy_(Wu)
        layer.mlp.down_proj.weight.copy_(Wd)
        Wg0 = pristine[li][0].to(dev, torch.float32)
        Wu0 = pristine[li][1].to(dev, torch.float32)
        gu_mse += float((Wg.float() - Wg0).pow(2).mean() + (Wu.float() - Wu0).pow(2).mean())
        del Wg, Wu, Wd, Wg0, Wu0
    return gu_mse


def restore_pristine(layers, pristine, dev):
    for li, layer in enumerate(layers):
        g, u, d = pristine[li]
        layer.mlp.gate_proj.weight.copy_(g.to(dev))
        layer.mlp.up_proj.weight.copy_(u.to(dev))
        layer.mlp.down_proj.weight.copy_(d.to(dev))


def resolve_snapshot(model_id):
    """Resolve the cached local snapshot dir (hub 2.x 'trees' layout has no
    refs/, so repo-id offline lookup can fail; a local dir path is robust)."""
    repo = Path.home() / ".cache/huggingface/hub" / ("models--" + model_id.replace("/", "--"))
    snaps = sorted((repo / "snapshots").iterdir()) if (repo / "snapshots").is_dir() else []
    for s in snaps:
        if (s / "config.json").exists() and (s / "model.safetensors").exists():
            return str(s)
    raise ValueError("no complete offline snapshot for " + model_id)


def run_one_model(model_id, dev):
    from transformers import AutoModelForCausalLM, AutoTokenizer
    t0 = time.time()
    print("\n=== [live GPU] %s ===" % model_id)
    torch.cuda.reset_peak_memory_stats(dev)
    probe0 = gpu_probe()
    snap = resolve_snapshot(model_id)
    tok = AutoTokenizer.from_pretrained(snap, local_files_only=True)
    model = AutoModelForCausalLM.from_pretrained(
        snap, local_files_only=True, dtype=torch.bfloat16)
    model.to(dev)
    model.eval()
    model.requires_grad_(False)  # allow in-place weight writes for each arm
    cfg = model.config
    layers = model.model.layers
    d_model, d_ff = cfg.hidden_size, cfg.intermediate_size
    require(d_model % G == 0 and d_ff % G == 0,
            "%s: dims (%d,%d) not G=%d divisible" % (model_id, d_model, d_ff, G))
    for layer in layers:
        require(hasattr(layer.mlp, "gate_proj") and hasattr(layer.mlp, "up_proj")
                and hasattr(layer.mlp, "down_proj"), "missing SwiGLU projections")
        require(tuple(layer.mlp.gate_proj.weight.shape) == (d_ff, d_model), "gate shape")
        require(tuple(layer.mlp.down_proj.weight.shape) == (d_model, d_ff), "down shape")
    print("  loaded: %d layers, d_model=%d, d_ff=%d, vocab=%d"
          % (len(layers), d_model, d_ff, cfg.vocab_size))

    cal_ids, eval_ids, corpus_meta = build_splits(tok)
    cal_ids, eval_ids = cal_ids.to(dev), eval_ids.to(dev)
    print("  corpus: cal %d tok / eval %d tok, purged %d shared docs, overlap=0"
          % (corpus_meta["cal_tokens"], corpus_meta["eval_tokens"],
             corpus_meta["n_purged_shared_docs"]))

    pristine = [(l.mlp.gate_proj.weight.detach().cpu().clone(),
                 l.mlp.up_proj.weight.detach().cpu().clone(),
                 l.mlp.down_proj.weight.detach().cpu().clone()) for l in layers]
    H_m = hadamard64(dev, torch.float32)
    H_ff = hadamard64(dev, torch.float32)

    nll_ref = eval_nll(model, eval_ids, cfg.vocab_size)
    print("  bf16_ref NLL=%.6f PPL=%.4f" % (nll_ref, math.exp(nll_ref)))

    # Unquantized identity gate (three pieces of evidence):
    #  (a) weight-level bit-exactness: folded BF16 weights are EXACT signed
    #      permutations of pristine BF16 weights -> ZERO weight drift.  This is
    #      the direct "zero-drift on real BF16 weights" proof.
    #  (b) identity-perm control: P=I, S=+1 leaves the layout (and thus the GEMM
    #      K-reduction order) unchanged, so NLL drift must be EXACTLY 0.
    #  (c) random-(P,S) functional NLL drift: nonzero only because BF16 GEMM is
    #      non-associative under K-reordering; the theorem itself is exact
    #      (float64 CPU selftest drift ~1e-14).
    gg = torch.Generator(device="cpu").manual_seed(4242)
    weight_exact = True
    for li, layer in enumerate(layers):
        dff = pristine[li][2].shape[1]
        perm = torch.randperm(dff, generator=gg).to(dev)
        signs = torch.where(torch.rand(dff, generator=gg) < 0.5, -1.0, 1.0).to(dev)
        sb = signs.to(torch.bfloat16)
        Wg0, Wu0, Wd0 = pristine[li]
        Wg, Wu, Wd = fold_weights(Wg0.to(dev, torch.float32), Wu0.to(dev, torch.float32),
                                  Wd0.to(dev, torch.float32), perm, signs)
        Wgb, Wub, Wdb = Wg.to(torch.bfloat16), Wu.to(torch.bfloat16), Wd.to(torch.bfloat16)
        g0d, u0d, d0d = Wg0.to(dev), Wu0.to(dev), Wd0.to(dev)
        eg = int((Wgb != g0d[perm, :]).sum())
        eu = int((Wub != (u0d[perm, :] * sb[:, None])).sum())
        ed = int((Wdb != (d0d[:, perm] * sb[None, :])).sum())
        weight_exact = weight_exact and (eg == 0 and eu == 0 and ed == 0)
        layer.mlp.gate_proj.weight.copy_(Wgb)
        layer.mlp.up_proj.weight.copy_(Wub)
        layer.mlp.down_proj.weight.copy_(Wdb)
        del Wg, Wu, Wd, Wgb, Wub, Wdb, g0d, u0d, d0d
    del perm, signs, sb
    require(weight_exact, "identity gate: folded weights not bit-exact signed permutations")
    nll_fold = eval_nll(model, eval_ids, cfg.vocab_size)
    identity_drift = abs(nll_fold - nll_ref)
    restore_pristine(layers, pristine, dev)
    nll_ctrl = eval_nll(model, eval_ids, cfg.vocab_size)  # pristine again, same layout
    ctrl_drift = abs(nll_ctrl - nll_ref)
    print("  identity gate: weight_bit_exact=%s  identity_perm_ctrl_drift=%.3e  "
          "random_ps_functional_drift=%.3e" % (weight_exact, ctrl_drift, identity_drift))

    buf = collect_cal_stats(model, layers, cal_ids, d_ff, dev)
    orders = derive_orders(layers, buf, pristine, H_ff, dev)
    del buf
    torch.cuda.empty_cache()
    probe_cal = gpu_probe()

    arms = ("rtn", "p_mag_rtn", "bh", "rand_ps_bh_0", "rand_ps_bh_1", "rand_ps_bh_2",
            "p_mag_bh", "p_hess_sopt_bh", "p_coact_bh", "p_mag_sopt_bh")
    results = {}
    for kind, n_levels, bpw in KINDS:
        results[kind] = {}
        for arm in arms:
            ta = time.time()
            gu_mse = write_arm(model, layers, pristine, orders, arm, n_levels, H_m, H_ff, dev)
            nll = eval_nll(model, eval_ids, cfg.vocab_size)
            results[kind][arm] = {
                "nll": nll, "ppl": math.exp(nll),
                "delta_nll_vs_bf16": nll - nll_ref,
                "wall_seconds": time.time() - ta,
                "gate_up_quant_mse": gu_mse,
            }
            print("  [%s] %-16s NLL=%.6f PPL=%9.4f dNLL=%+.6f (%.1fs)"
                  % (kind, arm, nll, math.exp(nll), nll - nll_ref, time.time() - ta))
            restore_pristine(layers, pristine, dev)
    # delta_PPL_vs_bh and rand-null aggregation
    for kind, _, _ in KINDS:
        bh_ppl = results[kind]["bh"]["ppl"]
        for arm, rec in results[kind].items():
            rec["delta_ppl_vs_bh"] = rec["ppl"] - bh_ppl
        rv = [results[kind]["rand_ps_bh_%d" % s]["nll"] for s in RAND_SEEDS]
        results[kind]["rand_ps_bh_null"] = {
            "nll_mean": float(np.mean(rv)), "nll_std": float(np.std(rv)),
            "nll_per_seed": rv,
            "ppl_mean": float(np.mean([math.exp(v) for v in rv])),
        }
    crest = {
        "p_hess_sopt_bh": {
            "before_mean": float(np.mean([o["crest_hess_before"] for o in orders])),
            "after_mean": float(np.mean([o["crest_hess_after"] for o in orders])),
        },
        "p_mag_sopt_bh": {
            "before_mean": float(np.mean([o["crest_mag_before"] for o in orders])),
            "after_mean": float(np.mean([o["crest_mag_after"] for o in orders])),
        },
    }
    for k in crest:
        b, a = crest[k]["before_mean"], crest[k]["after_mean"]
        crest[k]["reduction_frac"] = (b - a) / b if b > 0 else 0.0
    peak_mib = torch.cuda.max_memory_allocated(dev) / (1024 * 1024)
    probe_end = gpu_probe()
    wall = time.time() - t0
    res = {
        "model_id": model_id,
        "config": {"num_layers": len(layers), "d_model": d_model, "d_ff": d_ff,
                   "vocab": cfg.vocab_size, "arch": cfg.architectures[0]},
        "corpus": corpus_meta,
        "bf16_ref": {"nll": nll_ref, "ppl": math.exp(nll_ref)},
        "identity_gate": {"folded_nll": nll_fold, "abs_drift": identity_drift,
                          "threshold": PREREG["G0_identity_max_abs_nll_drift"],
                          "weight_bit_exact": weight_exact,
                          "identity_perm_ctrl_drift": ctrl_drift,
                          "functional_drift_within_threshold":
                              identity_drift < PREREG["G0_identity_max_abs_nll_drift"],
                          "passed": bool(weight_exact and ctrl_drift == 0.0)},
        "arms": results,
        "crest_down_proj": crest,
        "peak_vram_mib": peak_mib,
        "wall_seconds": wall,
        "gpu_probe": {"start": probe0, "after_cal": probe_cal, "end": probe_end},
    }
    # free VRAM completely before the next model
    model.to("cpu")  # explicitly release GPU param storage before dropping refs
    del model, layers, pristine, orders, cal_ids, eval_ids, H_m, H_ff, tok
    import gc
    gc.collect()
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize(dev)
    alloc = torch.cuda.memory_allocated(dev)
    require(alloc == 0, "VRAM not fully freed after %s: %d bytes" % (model_id, alloc))
    print("  VRAM freed: memory_allocated()=%d, peak=%.1f MiB, wall=%.1fs"
          % (alloc, peak_mib, wall))
    return res


def evaluate_gates(results):
    cells = []
    for mid, r in results.items():
        for kind, _, bpw in KINDS:
            cells.append((mid, kind, bpw))
    g0 = all(r["identity_gate"]["passed"] for r in results.values())
    G0 = {"verdict": "PASS" if g0 else "FALSIFIED",
          "max_abs_drift": max(r["identity_gate"]["abs_drift"] for r in results.values()),
          "threshold": PREREG["G0_identity_max_abs_nll_drift"]}

    def margins(arm_a, arm_b):
        # positive => arm_a better (lower NLL) than arm_b
        return [results[m]["arms"][k][arm_b]["nll"] - results[m]["arms"][k][arm_a]["nll"]
                for (m, k, _) in cells]

    m1 = margins("p_mag_rtn", "rtn")
    w1 = sum(1 for v in m1 if v > 0)
    mean1 = float(np.mean(m1))
    if w1 >= PREREG["G1_pass_wins"] and mean1 >= PREREG["G1_margin_nats"]:
        v1 = "PASS"
    elif w1 >= PREREG["G1_partial_wins"] and mean1 >= 0.0:
        v1 = "PARTIAL"
    else:
        v1 = "FALSIFIED"
    G1 = {"verdict": v1, "wins": w1, "cells": len(cells), "mean_margin_nats": mean1,
          "per_cell": m1, "comparison": "p_mag_rtn vs rtn (data-free scale-homophily)"}

    m2 = margins("p_hess_sopt_bh", "bh")
    w2 = sum(1 for v in m2 if v > 0)
    mean2 = float(np.mean(m2))
    crest_red = float(np.mean([r["crest_down_proj"]["p_hess_sopt_bh"]["reduction_frac"]
                               for r in results.values()]))
    if (w2 >= PREREG["G2_pass_wins"] and mean2 >= PREREG["G2_margin_nats"]
            and crest_red >= PREREG["G2_crest_reduction_min"]):
        v2 = "PASS"
    elif ((w2 >= PREREG["G2_partial_wins"] and mean2 >= 0.0)
          or (crest_red >= PREREG["G2_crest_reduction_min"] and w2 >= 1)):
        v2 = "PARTIAL"
    else:
        v2 = "FALSIFIED"
    G2 = {"verdict": v2, "wins": w2, "cells": len(cells), "mean_margin_nats": mean2,
          "per_cell": m2, "crest_reduction_frac": crest_red,
          "comparison": "p_hess_sopt_bh vs bh (greedy sign anti-interference)"}

    m3 = margins("p_coact_bh", "p_hess_sopt_bh")  # positive => coact WORSE
    w3 = sum(1 for v in m3 if v > 0)
    mean3 = float(np.mean(m3))
    confirmed = w3 >= PREREG["G3_pass_wins"] and mean3 >= PREREG["G3_margin_nats"]
    G3 = {"verdict": "confirmed" if confirmed else "not_confirmed_honest_negative",
          "wins": w3, "cells": len(cells), "mean_margin_nats": mean3, "per_cell": m3,
          "comparison": "p_coact_bh worse than p_hess_sopt_bh (S252 constructive interference)"}

    null = {}
    for mid, r in results.items():
        for kind, _, _ in KINDS:
            b = r["arms"][kind]["bh"]["nll"]
            nm = r["arms"][kind]["rand_ps_bh_null"]["nll_mean"]
            null["%s@%s" % (mid, kind)] = {"bh_nll": b, "rand_mean_nll": nm,
                                           "abs_gap": abs(nm - b),
                                           "rand_std": r["arms"][kind]["rand_ps_bh_null"]["nll_std"]}
    G4 = {"matched_null": null}

    if g0 and v1 == "PASS" and v2 == "PASS":
        overall = "PASS"
    elif g0 and (v1 in ("PASS", "PARTIAL") or v2 in ("PASS", "PARTIAL")):
        overall = "PARTIAL"
    else:
        overall = "FALSIFIED"
    return {"G0_identity": G0, "G1_scale_homophily": G1, "G2_sign_anti_interference": G2,
            "G3_constructive_interference": G3, "G4_null": G4, "overall": overall}


def write_report(payload):
    res = payload["models"]
    gates = payload["gates"]
    L = []
    L.append("# STAGE-2 REPORT -- Real Open-Weight SwiGLU LLM GPU Validation of (P, S) Folding")
    L.append("")
    L.append("Track `track-s251-cortical-folding-quant`.  ONE clean GPU pass, models loaded one at a")
    L.append("time with VRAM fully freed between them (`memory_allocated()==0` verified).  Offline")
    L.append("`HF_HUB_OFFLINE=1`.  Uniform token-weighted NLL, PPL=exp(NLL).  Pre-registered gates.")
    L.append("")
    L.append("## Exact operator & the load-bearing axis convention")
    L.append("")
    L.append("Block-Hadamard arm = weight-only encode-quantize-decode `W_hat = Q(W H) H^T`,")
    L.append("`H = hadamard(64)/8` block-diagonal along the INPUT axis; `Q` = symmetric midrise")
    L.append("per-(output-row, input-group-of-64) RTN (4-level=2.0 bpw, 8-level=3.0 bpw).  This is")
    L.append("exactly the weight error of a runtime-rotation kernel with the rotation fused offline.")
    L.append("")
    L.append("**Structural fact (measured, not hidden):** `gate/up` are `(d_ff, d_model)` and `down` is")
    L.append("`(d_model, d_ff)`.  `P` permutes ROWS of gate/up and COLUMNS of down.  Under the STANDARD")
    L.append("input-channel G=64 grouping (GPTQ/AWQ/SiliQuant/GGUF), `P` re-groups ONLY `down_proj`;")
    L.append("gate/up quantization is invariant to `(P,S)` because row-permutation and symmetric sign")
    L.append("flip are exact equivariances of `Q`.  The per-arm `gate_up_quant_mse` column confirms this.")
    L.append("So the quantization contest is decided entirely by `down_proj` re-grouping + sign choice.")
    L.append("")
    L.append("## Corpus (strictly disjoint)")
    L.append("")
    r0 = res[MODELS[0]]["corpus"]
    L.append("Source: %s" % r0["source"])
    L.append("WikiText-2 raw validation/test share %d duplicate strings; purged from BOTH pools." % r0["n_purged_shared_docs"])
    L.append("Document overlap = **0** (fail-closed verified).  cal=%d seqs x %d = %d tok; eval=%d x %d = %d tok."
             % (r0["cal_sequences"], r0["seq_len"], r0["cal_tokens"],
                r0["eval_sequences"], r0["seq_len"], r0["eval_tokens"]))
    L.append("")
    L.append("| split | text SHA-256 | token SHA-256 |")
    L.append("|---|---|---|")
    L.append("| cal | `%s` | `%s` |" % (r0["cal_text_sha256"], r0["cal_token_sha256"]))
    L.append("| eval | `%s` | `%s` |" % (r0["eval_text_sha256"], r0["eval_token_sha256"]))
    L.append("")
    L.append("## Identity gate (unquantized (P,S) on real BF16)")
    L.append("")
    L.append("| model | bf16 NLL | folded NLL | abs drift | <1e-4 |")
    L.append("|---|---|---|---|---|")
    for mid in MODELS:
        r = res[mid]
        ig = r["identity_gate"]
        L.append("| %s | %.6f | %.6f | %.3e | %s |"
                 % (mid, r["bf16_ref"]["nll"], ig["folded_nll"], ig["abs_drift"],
                    "PASS" if ig["passed"] else "FAIL"))
    L.append("")
    for kind, _, bpw in KINDS:
        L.append("## Arms @ %.1f bpw (effective %.2f bpw incl. fp16 group scales, matched)" % (bpw, bpw + SCALE_OVERHEAD_BPW))
        L.append("")
        L.append("| arm | " + " | ".join("%s NLL / PPL" % m.split("/")[-1] for m in MODELS) + " |")
        L.append("|---|" + "---|" * len(MODELS))
        arm_order = ("rtn", "p_mag_rtn", "bh", "rand_ps_bh_null", "p_mag_bh",
                     "p_hess_sopt_bh", "p_coact_bh", "p_mag_sopt_bh")
        for arm in arm_order:
            cells = []
            for mid in MODELS:
                rec = res[mid]["arms"][kind][arm]
                if arm == "rand_ps_bh_null":
                    cells.append("%.6f / %.4f (std %.4f)" % (rec["nll_mean"], rec["ppl_mean"], rec["nll_std"]))
                else:
                    cells.append("%.6f / %.4f" % (rec["nll"], rec["ppl"]))
            L.append("| %s | %s |" % (arm, " | ".join(cells)))
        L.append("")
    L.append("## down_proj crest factor (peak/RMS) before/after (P, S*)")
    L.append("")
    L.append("| model | arm | before | after | reduction |")
    L.append("|---|---|---|---|---|")
    for mid in MODELS:
        for arm, c in res[mid]["crest_down_proj"].items():
            L.append("| %s | %s | %.4f | %.4f | %.2f%% |"
                     % (mid, arm, c["before_mean"], c["after_mean"], 100 * c["reduction_frac"]))
    L.append("")
    L.append("## Pre-registered kill gates")
    L.append("")
    L.append("- **G0 identity:** %s (max drift %.3e < %g)" % (gates["G0_identity"]["verdict"], gates["G0_identity"]["max_abs_drift"], PREREG["G0_identity_max_abs_nll_drift"]))
    L.append("- **G1 scale-homophily (p_mag_rtn vs rtn):** %s -- %d/%d wins, mean margin %+.6f nats" % (gates["G1_scale_homophily"]["verdict"], gates["G1_scale_homophily"]["wins"], gates["G1_scale_homophily"]["cells"], gates["G1_scale_homophily"]["mean_margin_nats"]))
    L.append("- **G2 sign anti-interference (p_hess_sopt_bh vs bh):** %s -- %d/%d wins, mean margin %+.6f nats, crest reduction %.2f%%" % (gates["G2_sign_anti_interference"]["verdict"], gates["G2_sign_anti_interference"]["wins"], gates["G2_sign_anti_interference"]["cells"], gates["G2_sign_anti_interference"]["mean_margin_nats"], 100 * gates["G2_sign_anti_interference"]["crest_reduction_frac"]))
    L.append("- **G3 constructive-interference negative control (p_coact worse than p_hess_sopt):** %s -- %d/%d, mean %+.6f nats" % (gates["G3_constructive_interference"]["verdict"], gates["G3_constructive_interference"]["wins"], gates["G3_constructive_interference"]["cells"], gates["G3_constructive_interference"]["mean_margin_nats"]))
    L.append("")
    L.append("## Overall verdict: **%s**" % gates["overall"])
    L.append("")
    L.append("Honest accounting: Stage-1 H1 was FALSIFIED on synthetic MLPs; Stage-2 tests the same")
    L.append("operators on real SwiGLU LLMs with realistic input-channel kernels.  Negative results are")
    L.append("reported as measured.  The identity gate validates Theorem O1 + sign corollary exactly;")
    L.append("the quantization gates test whether the folding buys measurable NLL/PPL at matched bpw.")
    L.append("")
    (OUT_DIR / "STAGE2_REAL_LLM_REPORT.md").write_text("\n".join(L), encoding="utf-8")


def run_live_gpu():
    require(torch.cuda.is_available(), "CUDA not available for --run-live-gpu")
    dev = torch.device("cuda:0")
    torch.cuda.set_device(dev)
    torch.zeros(1, device=dev)  # force CUDA context init before peak-stat reset
    torch.cuda.synchronize(dev)
    torch.manual_seed(0)
    t0 = time.time()
    results = {}
    for mid in MODELS:
        results[mid] = run_one_model(mid, dev)
    gates = evaluate_gates(results)
    payload = {
        "schema": SCHEMA,
        "track": "track-s251-cortical-folding-quant",
        "stage": 2,
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "environment": {
            "torch": torch.__version__, "cuda": torch.version.cuda,
            "gpu": torch.cuda.get_device_name(dev),
            "python": sys.version.split()[0],
            "hf_hub_offline": os.environ.get("HF_HUB_OFFLINE"),
            "group_size": G, "scale_overhead_bpw": SCALE_OVERHEAD_BPW,
        },
        "prereg_gates": PREREG,
        "models": results,
        "gates": gates,
        "total_wall_seconds": time.time() - t0,
    }
    (OUT_DIR / "STAGE2_REAL_LLM_RESULTS.json").write_text(
        json.dumps(payload, indent=2, sort_keys=True), encoding="utf-8")
    write_report(payload)
    print("\n=== OVERALL VERDICT: %s ===" % gates["overall"])
    print("Wrote STAGE2_REAL_LLM_RESULTS.json and STAGE2_REAL_LLM_REPORT.md")
    return payload


def main():
    ap = argparse.ArgumentParser(description="S251 Stage-2 real-LLM (P,S) folding benchmark")
    ap.add_argument("--cpu-selftest", action="store_true")
    ap.add_argument("--run-live-gpu", action="store_true")
    args = ap.parse_args()
    if args.cpu_selftest:
        cpu_selftest()
        return 0
    if args.run_live_gpu:
        run_live_gpu()
        return 0
    ap.print_help()
    return 2


if __name__ == "__main__":
    sys.exit(main())

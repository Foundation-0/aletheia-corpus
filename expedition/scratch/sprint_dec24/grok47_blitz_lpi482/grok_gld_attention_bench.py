#!/usr/bin/env python3
"""LPI-482 CPU bench: 0-FLOP attention gauge groups, safe gate, roofline, needle.

CPU only. Deterministic NumPy + PyTorch (bfloat16 / float16 casts).
Does not allocate a CUDA context. Target runtime < 30 s.

Score convention (row-major): Q, K are (N, d). The gauge acts on the right,
    Q' = Q @ G,  K' = K @ inv(G).T,
so Q' @ K'.T = Q @ K.T in exact arithmetic whenever G is the gauge that was
actually applied. RoPE is the standard block-diagonal rotation on pairs
(0,1), (2,3), ... with frequencies base^{-2m/d}.
"""

from __future__ import annotations

import json
import math
import os
import time

# Refuse a visible GPU even if the importer later touches torch.cuda.
os.environ.setdefault("CUDA_VISIBLE_DEVICES", "")

import numpy as np
import torch

torch.set_default_device("cpu")

SEED = 482
BASE = 10_000.0
TAU_KAPPA = 0.5  # accept a gauge only if it cuts kappa_F by at least 2x
REG = 1e-12


# ---------------------------------------------------------------------------
# Quantizers. Products of quantized values are accumulated in float64.
# BF16/FP16 products are exact in FP32, so float64 accumulation does not
# hide the format error that matters.
# ---------------------------------------------------------------------------

def _torch_quant(x: np.ndarray, dtype: torch.dtype) -> np.ndarray:
    t = torch.from_numpy(np.ascontiguousarray(x, dtype=np.float32))
    return t.to(dtype).to(torch.float32).numpy().astype(np.float64)


def quantize_bf16(x: np.ndarray) -> np.ndarray:
    return _torch_quant(x, torch.bfloat16)


def quantize_fp16(x: np.ndarray) -> np.ndarray:
    return _torch_quant(x, torch.float16)


def quantize_fp8(x: np.ndarray, mantissa_bits: int, max_val: float, min_pos: float) -> np.ndarray:
    """Round-to-nearest, ties-to-even, saturate, flush-to-zero below min_pos.

    Normal-range unit roundoff is 2^{-(mantissa_bits+1)}. Subnormals are not
    modeled; values below the smallest subnormal flush to zero. This is the
    E4M3 / E5M2 finite-grid behavior that attention actually hits on outliers
    (saturation), not a faithful IEEE soft-underflow simulation.
    """
    sign = np.where(np.signbit(x), -1.0, 1.0)
    ax = np.minimum(np.abs(np.asarray(x, dtype=np.float64)), max_val)
    out = np.zeros_like(ax)
    mask = ax >= min_pos
    if not np.any(mask):
        return out
    mant, exp = np.frexp(ax[mask])
    # ax = mant * 2^exp, mant in [0.5, 1). ulp on that binade is 2^{exp-1-M}.
    shift = (exp - 1 - mantissa_bits).astype(np.int32)
    ulp = np.ldexp(np.ones_like(mant), shift)
    mag = np.round(ax[mask] / ulp) * ulp
    mag = np.clip(mag, 0.0, max_val)
    mag = np.where(mag < min_pos, 0.0, mag)
    out[mask] = mag
    return sign * out


def quantize_e4m3(x: np.ndarray) -> np.ndarray:
    return quantize_fp8(x, 3, 448.0, 2.0 ** -9)


def quantize_e5m2(x: np.ndarray) -> np.ndarray:
    return quantize_fp8(x, 2, 57344.0, 2.0 ** -16)


DTYPES = {
    "bf16": (quantize_bf16, 2.0 ** -8, 2),
    "fp16": (quantize_fp16, 2.0 ** -11, 2),
    "e4m3": (quantize_e4m3, 2.0 ** -4, 1),
    "e5m2": (quantize_e5m2, 2.0 ** -3, 1),
}


def quant_matmul(Q: np.ndarray, K: np.ndarray, qfun) -> np.ndarray:
    return qfun(Q) @ qfun(K).T


def limbs(X: np.ndarray, qfun):
    hi = qfun(X)
    lo = qfun(X - hi)
    return hi, lo


def three_gemm_rows(Q, K, rows: np.ndarray, qfun, base: np.ndarray) -> np.ndarray:
    """Patch `rows` with the 3-product limb expansion. Dropped term is O(u^2)."""
    out = base
    if rows.size == 0:
        return out
    qh, ql = limbs(Q, qfun)
    kh, kl = limbs(K, qfun)
    out = out.copy()
    out[rows] = qh[rows] @ kh.T + qh[rows] @ kl.T + ql[rows] @ kh.T
    return out


# ---------------------------------------------------------------------------
# Scores, kappa, softmax
# ---------------------------------------------------------------------------

def frob(A: np.ndarray) -> float:
    return float(np.linalg.norm(A, ord="fro"))


def nuclear_of_product(Q: np.ndarray, K: np.ndarray) -> float:
    """||Q K^T||_* = ||Q^T K||_* (nonzero singular values agree)."""
    sig = np.linalg.svd(Q.T @ K, compute_uv=False)
    return float(sig.sum())


def kappa_f(Q, K, s_frob: float | None = None) -> float:
    if s_frob is None:
        s_frob = frob(Q @ K.T)
    return frob(Q) * frob(K) / max(s_frob, 1e-30)


def softmax_rows(S: np.ndarray) -> np.ndarray:
    m = S.max(axis=1, keepdims=True)
    z = np.exp(S - m)
    return z / z.sum(axis=1, keepdims=True)


def top1_flip(S_ref: np.ndarray, S_hat: np.ndarray) -> float:
    return float(np.mean(S_ref.argmax(1) != S_hat.argmax(1)))


def softmax_l1(S_ref: np.ndarray, S_hat: np.ndarray) -> float:
    P = softmax_rows(S_ref)
    Ph = softmax_rows(S_hat)
    return float(np.mean(np.abs(P - Ph).sum(axis=1)))


def topk_pair_flip(S_ref: np.ndarray, S_hat: np.ndarray, k: int = 8) -> float:
    """Fraction of unordered top-k pairs whose order flips. k << N."""
    kk = min(k, S_ref.shape[1])
    idx = np.argpartition(-S_ref, kk - 1, axis=1)[:, :kk]
    rows = np.arange(S_ref.shape[0])[:, None]
    sr = S_ref[rows, idx]
    sh = S_hat[rows, idx]
    # Broadcast upper triangle of pairs.
    diff_r = sr[:, :, None] - sr[:, None, :]
    diff_h = sh[:, :, None] - sh[:, None, :]
    iu = np.triu_indices(kk, 1)
    flips = (diff_r[:, iu[0], iu[1]] * diff_h[:, iu[0], iu[1]]) <= 0.0
    return float(flips.mean())


def scale_scores(S: np.ndarray, d: int) -> np.ndarray:
    return S / math.sqrt(d)


# ---------------------------------------------------------------------------
# Gauges
# ---------------------------------------------------------------------------

def nuclear_gauge(Q: np.ndarray, K: np.ndarray, reg: float = REG):
    """G attaining ||Q G||_F ||K G^{-T}||_F = ||Q K^T||_* when rank allows.

    Built from the thin SVDs so the triangular factor of Q is never inverted
    explicitly. Score identity is enforced by W = inv(G).T, then checked.
    Returns G, singular values of Q^T K.
    """
    _Uq, sq, Vtq = np.linalg.svd(Q, full_matrices=False)
    _Uk, sk, Vtk = np.linalg.svd(K, full_matrices=False)
    Z = Vtq @ Vtk.T
    M = (sq[:, None] * Z) * sk[None, :]
    Um, s, _Vh = np.linalg.svd(M, full_matrices=True)
    s0 = float(s[0]) if s.size and s[0] > 0 else 1.0
    root = np.sqrt(np.maximum(s, reg * s0))
    sq_safe = np.maximum(sq, reg * max(float(sq[0]) if sq.size else 1.0, 1e-30))
    # G = Vq diag(1/sq) Um diag(root). Vtq is Vq^T.
    G = Vtq.T @ ((Um * root[None, :]) / sq_safe[:, None])
    return G, s


def similitude_scales(Q: np.ndarray, K: np.ndarray) -> np.ndarray:
    """Per-plane α_m = (||K^{(m)}||_F / ||Q^{(m)}||_F)^{1/2} = (b/a)^{1/4}."""
    a = (Q[:, 0::2] ** 2 + Q[:, 1::2] ** 2).sum(axis=0)
    b = (K[:, 0::2] ** 2 + K[:, 1::2] ** 2).sum(axis=0)
    return (b / np.maximum(a, 1e-30)) ** 0.25


def gauge_from_group(Q: np.ndarray, K: np.ndarray, group: str, d_nope: int = 0):
    """Return G in the named subgroup of GL(d).

    group:
      gl       — full GL(d)
      sim      — (R>0 × {I})^{d/2}  (SO(2) factor fixed; it does not change J)
      gl2      — block-diagonal GL(2)^{d/2}  (diagnostic; not a RoPE commutant)
      diag     — positive diagonal
      hybrid   — GL(d_nope) on the leading NoPE block, similitude on the tail
    """
    d = Q.shape[1]
    if group == "gl":
        G, _s = nuclear_gauge(Q, K)
        return G
    if group == "sim":
        alpha = similitude_scales(Q, K)
        G = np.eye(d)
        for m, a in enumerate(alpha):
            G[2 * m, 2 * m] = a
            G[2 * m + 1, 2 * m + 1] = a
        return G
    if group == "diag":
        a = (Q ** 2).sum(axis=0)
        b = (K ** 2).sum(axis=0)
        alpha = (b / np.maximum(a, 1e-30)) ** 0.25
        return np.diag(alpha)
    if group == "gl2":
        G = np.eye(d)
        for m in range(d // 2):
            cols = [2 * m, 2 * m + 1]
            Gb, _ = nuclear_gauge(Q[:, cols], K[:, cols])
            G[np.ix_(cols, cols)] = Gb
        return G
    if group == "hybrid":
        if d_nope < 0 or d_nope > d or (d - d_nope) % 2:
            raise ValueError("hybrid dims")
        G = np.eye(d)
        if d_nope:
            Gb, _ = nuclear_gauge(Q[:, :d_nope], K[:, :d_nope])
            G[:d_nope, :d_nope] = Gb
        if d_nope < d:
            alpha = similitude_scales(Q[:, d_nope:], K[:, d_nope:])
            for m, a in enumerate(alpha):
                i = d_nope + 2 * m
                G[i, i] = a
                G[i + 1, i + 1] = a
        return G
    raise ValueError(group)


def apply_gauge(Q, K, G):
    W = np.linalg.inv(G).T
    return Q @ G, K @ W


def kappa_chain(Q: np.ndarray, K: np.ndarray) -> dict:
    """Closed forms. No G is formed.

    κ_raw  = ||Q||_F ||K||_F / ||S||_F
    κ_sim  = (Σ_m ||Q^{(m)}||_F ||K^{(m)}||_F) / ||S||_F
    κ_gl2  = (Σ_m ||Q^{(m)} K^{(m)T}||_*) / ||S||_F
    κ_diag = (Σ_c ||Q_{:c}||_2 ||K_{:c}||_2) / ||S||_F
    κ_gl   = ||S||_* / ||S||_F
    Chain: κ_gl ≤ κ_gl2 ≤ κ_sim ≤ κ_raw, and κ_gl ≤ κ_diag ≤ κ_raw.
    """
    S_f = frob(Q @ K.T)
    raw = kappa_f(Q, K, S_f)
    a = (Q[:, 0::2] ** 2 + Q[:, 1::2] ** 2).sum(0)
    b = (K[:, 0::2] ** 2 + K[:, 1::2] ** 2).sum(0)
    sim = float(np.sqrt(a * b).sum()) / max(S_f, 1e-30)
    gl2 = 0.0
    for m in range(Q.shape[1] // 2):
        sig = np.linalg.svd(Q[:, 2 * m : 2 * m + 2].T @ K[:, 2 * m : 2 * m + 2], compute_uv=False)
        gl2 += float(sig.sum())
    gl2 /= max(S_f, 1e-30)
    ac = (Q ** 2).sum(0)
    bc = (K ** 2).sum(0)
    diag = float(np.sqrt(ac * bc).sum()) / max(S_f, 1e-30)
    gl = nuclear_of_product(Q, K) / max(S_f, 1e-30)
    excess = raw - gl
    def frac(num):
        return float(num / excess) if excess > 1e-8 * max(raw, 1.0) else 0.0
    return {
        "kappa_raw": raw,
        "kappa_sim": sim,
        "kappa_gl2": gl2,
        "kappa_diag": diag,
        "kappa_gl": gl,
        "gamma": raw / max(gl, 1e-30),  # ||Q||F||K||F / ||S||_*
        "frac_interplane_scale": frac(raw - sim),
        "frac_intraplane_gl2": frac(sim - gl2),
        "frac_crossplane": frac(gl2 - gl),
        "s_frob": S_f,
    }


def hadamard(d: int) -> np.ndarray:
    H = np.array([[1.0]])
    while H.shape[0] < d:
        H = np.block([[H, H], [H, -H]]) / math.sqrt(2.0)
    return H


def rope_apply(X: np.ndarray, pos: np.ndarray, sign: float = 1.0, base: float = BASE) -> np.ndarray:
    _N, d = X.shape
    half = d // 2
    omega = base ** (-2.0 * np.arange(half) / d)
    theta = pos[:, None] * omega[None, :]
    cs = np.cos(theta)
    sn = sign * np.sin(theta)
    x1 = X[:, 0::2]
    x2 = X[:, 1::2]
    out = np.empty_like(X)
    out[:, 0::2] = x1 * cs - x2 * sn
    out[:, 1::2] = x1 * sn + x2 * cs
    return out


def rope_matrix(pos: float, d: int, base: float = BASE) -> np.ndarray:
    R = np.eye(d)
    for m in range(d // 2):
        th = pos * base ** (-2.0 * m / d)
        c, s = math.cos(th), math.sin(th)
        R[2 * m : 2 * m + 2, 2 * m : 2 * m + 2] = [[c, -s], [s, c]]
    return R


def key_center(K: np.ndarray, k_bar: np.ndarray | None = None):
    if k_bar is None:
        k_bar = K.mean(axis=0)
    return K - k_bar, k_bar


def row_norms(X: np.ndarray) -> np.ndarray:
    return np.sqrt((X * X).sum(axis=1))


def certified_eps(Q, K, u: float, d: int) -> np.ndarray:
    """Per-row ∞-bound on the scaled score error: max_j 2 u ||q_i|| ||k_j|| / sqrt(d)."""
    qn = row_norms(Q)
    kn = row_norms(K)
    return (2.0 * u) * qn * (kn.max() / math.sqrt(d))


def certified_softmax_l1(eps: np.ndarray) -> float:
    # ||softmax(s) - softmax(s+δ)||_1 ≤ exp(2ε) - 1 if ||δ||_∞ ≤ ε, capped at 2.
    return float(np.minimum(2.0, np.expm1(2.0 * eps)).mean())


def argmax_overlap_mask(S_hat: np.ndarray, Q, K, u: float, d: int) -> np.ndarray:
    """Rows whose top-1 lower bound is met by some other key's upper bound."""
    qn = row_norms(Q)
    kn = row_norms(K)
    e = (2.0 * u / math.sqrt(d)) * qn[:, None] * kn[None, :]
    jstar = S_hat.argmax(axis=1)
    rows = np.arange(S_hat.shape[0])
    lo = S_hat[rows, jstar] - e[rows, jstar]
    upper = S_hat + e
    upper[rows, jstar] = -np.inf
    return upper.max(axis=1) >= lo


def safe_gate(Q, K, group: str, u: float, d_nope: int = 0):
    """Fit G on (Q, K). Accept only if kappa falls by ≥2× and the certified
    softmax-L1 bound does not increase. Otherwise return I.

    The certificate is monotone by construction: a rejected head is bitwise
    the identity gauge, so Regime-C / uniform heads cannot regress.
    """
    d = Q.shape[1]
    S = Q @ K.T
    s_f = frob(S)
    k_id = kappa_f(Q, K, s_f)
    nuc = nuclear_of_product(Q, K)
    gamma = (frob(Q) * frob(K)) / max(nuc, 1e-30)
    G = gauge_from_group(Q, K, group, d_nope=d_nope)
    Qg, Kg = apply_gauge(Q, K, G)
    # Score identity (NoPE / legal block). RoPE callers check commutator separately.
    rel = frob(Qg @ Kg.T - S) / max(s_f, 1e-30)
    k_g = kappa_f(Qg, Kg, s_f)
    eps_id = certified_eps(Q, K, u, d)
    eps_g = certified_eps(Qg, Kg, u, d)
    L_id = certified_softmax_l1(eps_id)
    L_g = certified_softmax_l1(eps_g)
    accept = (k_g < k_id * TAU_KAPPA) and (L_g <= L_id * (1.0 + 1e-9)) and (rel < 1e-6)
    reason = "accept" if accept else (
        "score_identity" if rel >= 1e-6 else
        "certificate" if not (L_g <= L_id * (1.0 + 1e-9)) else
        "regime_c_floor"
    )
    if not accept:
        G = np.eye(d)
        Qg, Kg = Q, K
        k_g = k_id
        L_g = L_id
    return {
        "G": G,
        "Qg": Qg,
        "Kg": Kg,
        "accept": accept,
        "reason": reason,
        "kappa_id": k_id,
        "kappa_g": k_g,
        "gamma": gamma,
        "L_id": L_id,
        "L_g": L_g,
        "score_rel": rel,
    }


# ---------------------------------------------------------------------------
# Ensembles
# ---------------------------------------------------------------------------

def orthogonal(rng: np.random.Generator, d: int) -> np.ndarray:
    A = rng.normal(size=(d, d))
    Q, _R = np.linalg.qr(A)
    if np.linalg.det(Q) < 0:
        Q[:, 0] *= -1
    return Q


def rms_normalize(X: np.ndarray) -> np.ndarray:
    rms = np.sqrt((X * X).mean(axis=1, keepdims=True))
    return X / np.maximum(rms, 1e-30)


def make_skew_axes(rng, N, d, q_scale, k_scale):
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    Q *= q_scale
    K *= k_scale
    return Q, K


def ensemble_interplane(rng, N, d, sigma=2.5):
    """Plane scales differ; within each plane the two axes match. Similitude-fixable."""
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    z = rng.normal(size=(d // 2,))
    alpha = np.exp(sigma * z)
    for m, a in enumerate(alpha):
        Q[:, 2 * m : 2 * m + 2] *= a
        K[:, 2 * m : 2 * m + 2] /= a
    return Q, K


def ensemble_intraplane(rng, N, d, ratio=1.0e3):
    """Within every plane, Q is large on axis 0 and K is large on axis 1."""
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    Q[:, 0::2] *= math.sqrt(ratio)
    K[:, 1::2] *= math.sqrt(ratio)
    Q[:, 1::2] /= math.sqrt(ratio)
    K[:, 0::2] /= math.sqrt(ratio)
    return Q, K


def ensemble_channel_outlier(rng, N, d, n_out=4, ratio=1.0e3, mix=None):
    """Dettmers-style axis-aligned channel outliers, optional orthogonal mix."""
    q_scale = np.ones(d)
    k_scale = np.ones(d)
    q_scale[:n_out] = math.sqrt(ratio)
    k_scale[:n_out] = 1.0 / math.sqrt(ratio)
    Q, K = make_skew_axes(rng, N, d, q_scale, k_scale)
    if mix is not None:
        Q = Q @ mix
        K = K @ mix
    return Q, K


def ensemble_uniform(rng, N, d):
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    return Q, K


def ensemble_regime_A(rng, N, d, U):
    """Off-axis non-normal skew. Two coordinates huge on Q / tiny on K and conversely."""
    q_scale = np.ones(d)
    k_scale = np.ones(d)
    q_scale[:2] = 2.0e3
    k_scale[:2] = 5.0e-4
    q_scale[2:4] = 5.0e-4
    k_scale[2:4] = 2.0e3
    Q, K = make_skew_axes(rng, N, d, q_scale, k_scale)
    return Q @ U, K @ U


def ensemble_regime_B(rng, N, d, U, sink=2.0e3):
    """Common-mode key shift along one off-axis direction. Softmax-invariant, precision-fatal."""
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    u = U[:, 0]
    Q += rng.normal(scale=30.0, size=(N, 1)) * u
    K += sink * u
    return Q, K


def ensemble_regime_C_indef(rng, N, d, U, amp=180.0):
    """Dense indefinite cancellation along two off-axis directions (telescope C2)."""
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    u1 = U[:, 0]
    u2 = U[:, 1]
    sq = rng.choice(np.array([-1.0, 1.0]), size=N)
    sk = rng.choice(np.array([-1.0, 1.0]), size=N)
    Q += amp * u1 + amp * sq[:, None] * u2
    K += amp * u1 - amp * sk[:, None] * u2
    return Q, K


def plant_semantic(Q, K, rng, gain=4.0):
    """Add a unique key match so the exact argmax is not a tie."""
    N, d = Q.shape
    Q = Q.copy()
    K = K.copy()
    targets = rng.integers(0, N, size=N)
    # One planted match per query, in the ambient basis. Strength `gain`
    # sits above the O(1) semantic dots and below the skew product.
    for i in range(N):
        K[targets[i]] += gain * Q[i] / max(float(np.dot(Q[i], Q[i])), 1e-12)
    return Q, K, targets


def ensemble_regime_D(rng, N, d, alpha=2.0e3, sink=400.0, needle_gain=6.0):
    """Long-context RoPE head: cross-plane skew + common-mode sink + one needle.

    The needle is planted in post-RoPE coordinates so the exact post-RoPE
    argmax of the last query is `needle_k`. The skew direction crosses planes,
    so a pre-RoPE GL(d) fold is not a legal gauge.
    """
    Q = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    K = rng.normal(scale=1.0 / math.sqrt(d), size=(N, d))
    u = np.array([1.0 if (c % 3) else -1.0 for c in range(d)], dtype=np.float64)
    u /= np.linalg.norm(u)
    sq = 0.8 + 0.2 * np.cos(0.01 * np.arange(N))
    Q += (alpha * sq)[:, None] * u
    K += ((0.5 / alpha) * sq)[:, None] * u
    # Common mode on the slowest plane. Row-constant after the dot, so the
    # exact softmax is invariant; BF16 of the inflated keys is not.
    K = K + sink * _slow_axis(d)
    pos = np.arange(N, dtype=np.float64)
    Qr = rope_apply(Q, pos, +1.0)
    Kr = rope_apply(K, pos, +1.0)
    needle_q = N - 1
    needle_k = N // 7
    direction = Qr[needle_q]
    direction = direction / max(float(np.dot(direction, direction)), 1e-18)
    Kr[needle_k] = Kr[needle_k] + needle_gain * direction
    K_pre = rope_apply(Kr, pos, -1.0)
    return Q, K_pre, needle_q, needle_k


def _slow_axis(d: int) -> np.ndarray:
    v = np.zeros(d)
    v[-2] = 1.0  # last plane, lowest RoPE frequency
    return v


# ---------------------------------------------------------------------------
# Metrics on one head
# ---------------------------------------------------------------------------

def eval_methods(Q, K, methods: dict, dtypes=("bf16", "fp16", "e4m3", "e5m2")) -> dict:
    """methods: name -> (Qhat, Khat) already gauged, in exact arithmetic."""
    d = Q.shape[1]
    S_ref = scale_scores(Q @ K.T, d)
    out = {}
    for name, (Qa, Ka) in methods.items():
        # Exact score drift (should be ~0 for legal gauges; centering included).
        S_exact = scale_scores(Qa @ Ka.T, d)
        drift = frob(S_exact - S_ref) / max(frob(S_ref), 1e-30)
        # Centering changes S by a row constant. Softmax drift, not Frobenius drift,
        # is the invariance that matters. Report both.
        P_ref = softmax_rows(S_ref)
        sm_drift = float(np.mean(np.abs(P_ref - softmax_rows(S_exact)).sum(1)))
        rec = {"score_frob_rel": drift, "softmax_l1_exact": sm_drift, "dtypes": {}}
        for dt in dtypes:
            qfun, u, _bytes = DTYPES[dt]
            S_hat = scale_scores(quant_matmul(Qa, Ka, qfun), d)
            mask = argmax_overlap_mask(S_hat, Qa, Ka, u, d)
            S_fix = three_gemm_rows(Qa, Ka, np.flatnonzero(mask), qfun, quant_matmul(Qa, Ka, qfun))
            S_fix = scale_scores(S_fix, d)
            rec["dtypes"][dt] = {
                "top1_flip": top1_flip(S_ref, S_hat),
                "top8_pair_flip": topk_pair_flip(S_ref, S_hat, 8),
                "softmax_l1": softmax_l1(S_ref, S_hat),
                "router_row_frac": float(mask.mean()),
                "router_top1_flip": top1_flip(S_ref, S_fix),
                "router_softmax_l1": softmax_l1(S_ref, S_fix),
                "u": u,
            }
        out[name] = rec
    return out


def pack_gate(g, u_label="bf16"):
    return {
        "accept": bool(g["accept"]),
        "reason": g["reason"],
        "kappa_id": g["kappa_id"],
        "kappa_g": g["kappa_g"],
        "gamma": g["gamma"],
        "L_id": g["L_id"],
        "L_g": g["L_g"],
        "score_rel_pre_round": g["score_rel"],
        "certificate_u": u_label,
    }


# ---------------------------------------------------------------------------
# Roofline
# ---------------------------------------------------------------------------

def roofline_table(p_values, N, d, B_r, peaks) -> dict:
    """Analytic FA2 / Ozaki-k6 / 3-tier costs. FMA counted as 2 FLOPs.

    FA2 HBM: Q and O streamed once, K and V streamed once per query tile.
    Ozaki k=6 arithmetic is T=k(k+1)/2 = 21 slice-pair GEMMs on QK and on PV.
    Online fusion loads each of the k=6 slices once (SOP-27 T3 accounting).
    3-tier extra pass: failing fraction p of rows, 3-limb QK + 1-limb AV,
    one extra full read of K and V.
    """
    flops_fa = 4.0 * N * N * d
    bytes_mat = 2.0 * N * d  # BF16
    n_blocks = math.ceil(N / B_r)
    bytes_fa = 2.0 * bytes_mat + n_blocks * 2.0 * bytes_mat  # Q+O + (K+V)*blocks
    # Ozaki on both products: 21x arithmetic. Slice traffic: 6 copies of Q,K,V + O.
    flops_oz = 21.0 * flops_fa
    bytes_oz = (6.0 * 3.0 + 1.0) * bytes_mat
    rows = []
    for p in p_values:
        flops_3 = flops_fa * (1.0 + 2.0 * p)  # (4 + 8p) / 4 = 1+2p
        bytes_3 = bytes_fa + 3.0 * p * bytes_mat + 2.0 * bytes_mat  # extra Q limbs + K + V
        rec = {"p": p, "N": N, "d": d, "B_r": B_r,
               "flops_fa": flops_fa, "bytes_fa": bytes_fa,
               "flops_ozaki21": flops_oz, "bytes_ozaki_online": bytes_oz,
               "flops_3tier": flops_3, "bytes_3tier": bytes_3,
               "flop_ratio_ozaki_over_3tier": flops_oz / flops_3}
        for name, (peak, bw) in peaks.items():
            def t(flops, nbytes, peak=peak, bw=bw):
                return max(flops / peak, nbytes / bw)
            rec[name] = {
                "t_fa_s": t(flops_fa, bytes_fa),
                "t_ozaki_s": t(flops_oz, bytes_oz),
                "t_3tier_s": t(flops_3, bytes_3),
                "speedup_vs_ozaki": t(flops_oz, bytes_oz) / t(flops_3, bytes_3),
                "slowdown_vs_fa": t(flops_3, bytes_3) / t(flops_fa, bytes_fa),
                "ai_fa": flops_fa / bytes_fa,
                "ridge_flop_per_byte": peak / bw,
            }
        rows.append(rec)
    return {"rows": rows}


# ---------------------------------------------------------------------------
# Experiments
# ---------------------------------------------------------------------------

def self_check_quantizers():
    x = np.array([0.0, 1.0, -1.0, 1.125, 448.0, 500.0, 1e-12, 64.0], dtype=np.float64)
    e4 = quantize_e4m3(x)
    e5 = quantize_e5m2(x)
    # 1 and 1.125 are exact E4M3. 500 saturates at 448. 0 stays 0.
    ok = (
        e4[0] == 0.0
        and e4[1] == 1.0
        and e4[2] == -1.0
        and abs(e4[3] - 1.125) < 1e-12
        and e4[4] == 448.0
        and e4[5] == 448.0
        and e5[1] == 1.0
        and abs(e5[6]) == 0.0
    )
    bf = quantize_bf16(np.array([1.0, 1.0 + 2.0 ** -8, 1024.0 + 3.0]))
    # BF16 ulp at 1024 is 8. 1027 rounds to 1024 or 1032; 1024+4=1028 -> 1032 or 1024.
    # 1 + 2^{-8} is exactly the BF16 ulp/2 at 1 and rounds to 1 or to 1+2^{-7}.
    return {
        "fp8_grid_ok": bool(ok),
        "e4m3_sample": e4.tolist(),
        "e5m2_sample": e5.tolist(),
        "bf16_sample": bf.tolist(),
        "cuda_available_after_mask": bool(torch.cuda.is_available()),
    }


def experiment_commutant(rng):
    d = 64
    N = 128
    Q, K = ensemble_channel_outlier(rng, N, d, n_out=6, ratio=1.0e4, mix=orthogonal(rng, d))
    pos = np.arange(N, dtype=np.float64)
    G_gl, _ = nuclear_gauge(Q, K)
    G_sim = gauge_from_group(Q, K, "sim")
    # Commutator residual against RoPE at several positions, relative to ||G||_F.
    comm = {}
    for label, G in (("gl", G_gl), ("sim", G_sim)):
        rels = []
        for p in (1.0, 17.0, 1024.0, 4096.0):
            R = rope_matrix(p, d)
            rels.append(frob(G @ R - R @ G) / max(frob(G), 1e-30))
        comm[label] = rels
    # Score identity after pre-RoPE fold.
    def fold_score_rel(G):
        Qp, Kp = apply_gauge(Q, K, G)
        Qr = rope_apply(Qp, pos, +1.0)
        Kr = rope_apply(Kp, pos, +1.0)
        Q0 = rope_apply(Q, pos, +1.0)
        K0 = rope_apply(K, pos, +1.0)
        S0 = Q0 @ K0.T
        S1 = Qr @ Kr.T
        return frob(S1 - S0) / max(frob(S0), 1e-30)

    freqs = BASE ** (-2.0 * np.arange(d // 2) / d)
    return {
        "n_distinct_frequencies": int(np.unique(np.round(freqs, decimals=12)).size),
        "n_planes": int(d // 2),
        "commutator_rel_gl": comm["gl"],
        "commutator_rel_sim": comm["sim"],
        "prerope_score_rel_gl": fold_score_rel(G_gl),
        "prerope_score_rel_sim": fold_score_rel(G_sim),
        "nope_score_rel_gl": frob(apply_gauge(Q, K, G_gl)[0] @ apply_gauge(Q, K, G_gl)[1].T - Q @ K.T)
        / max(frob(Q @ K.T), 1e-30),
    }


def experiment_where_skew_lives(rng):
    N, d = 256, 64
    U = orthogonal(rng, d)
    ensembles = {
        "uniform": ensemble_uniform(rng, N, d),
        "interplane_scale": ensemble_interplane(rng, N, d),
        "intraplane_axis": ensemble_intraplane(rng, N, d),
        "channel_aligned": ensemble_channel_outlier(rng, N, d, mix=None),
        "channel_mixed": ensemble_channel_outlier(rng, N, d, mix=U),
    }
    out = {}
    for name, (Q, K) in ensembles.items():
        ch = kappa_chain(Q, K)
        # Achieved kappa after actually applying the gauges (numerical check).
        s_f = ch["s_frob"]
        achieved = {}
        for gname in ("sim", "gl2", "gl", "diag"):
            G = gauge_from_group(Q, K, gname)
            Qg, Kg = apply_gauge(Q, K, G)
            achieved[gname] = kappa_f(Qg, Kg, s_f)
            achieved[gname + "_score_rel"] = frob(Qg @ Kg.T - Q @ K.T) / max(s_f, 1e-30)
        ch["achieved"] = achieved
        out[name] = ch
    return out


def experiment_regimes(rng):
    """Calibration on one draw, evaluation on an independent draw with the same axes."""
    N, d = 128, 32
    U = orthogonal(rng, d)
    results = {}

    def run_pair(name, maker, group, center=True):
        Qe, Ke = maker(rng)
        Qc, Kc = maker(rng)
        # Legal gauge is fit on the calibration draw, in the pre-quant basis
        # (NoPE here). Key-centering bar is a single calibrated vector.
        u = DTYPES["bf16"][1]
        g = safe_gate(Qc, Kc, group, u)
        methods = {"baseline": (Qe, Ke)}
        # Blind (ungated) gauge, to show Regime C damage when it exists.
        G_blind = gauge_from_group(Qc, Kc, group)
        methods["blind"] = apply_gauge(Qe, Ke, G_blind)
        if center:
            _Kc, k_bar = key_center(Kc)
            Ke_c, _ = key_center(Ke, k_bar)
            methods["center"] = (Qe, Ke_c)
            g_c = safe_gate(Qc, Kc - k_bar, group, u)
            methods["gated"] = apply_gauge(Qe, Ke_c, g_c["G"])
            methods["center_blind"] = apply_gauge(Qe, Ke_c, gauge_from_group(Qc, Kc - k_bar, group))
        else:
            g_c = None
            methods["gated"] = apply_gauge(Qe, Ke, g["G"])
        H = hadamard(d)
        methods["hadamard"] = (Qe @ H, Ke @ H)
        ev = eval_methods(Qe, Ke, methods)
        results[name] = {
            "gate_raw": pack_gate(g),
            "gate_after_center": None if g_c is None else pack_gate(g_c),
            "eval": ev,
        }

    run_pair("A_offaxis", lambda r: ensemble_regime_A(r, N, d, U), "gl")
    run_pair("B_sink", lambda r: ensemble_regime_B(r, N, d, U), "gl")
    run_pair("C_indef", lambda r: ensemble_regime_C_indef(r, N, d, U), "gl")
    run_pair("C_uniform", lambda r: ensemble_uniform(r, N, d), "gl")
    return results


def experiment_rope_heads(rng):
    """Pre-RoPE fold of similitude vs illegal GL, plus post-RoPE router."""
    N, d = 128, 32
    alpha = 2.0e3
    pos = np.arange(N, dtype=np.float64)

    def make(r, kind):
        Q = r.normal(scale=1.0 / math.sqrt(d), size=(N, d))
        K = r.normal(scale=1.0 / math.sqrt(d), size=(N, d))
        if kind == "inter":
            # Low-frequency planes only: legal similitude should fix this.
            for m in range(d // 4, d // 2):
                Q[:, 2 * m : 2 * m + 2] *= alpha
                K[:, 2 * m : 2 * m + 2] /= alpha
        elif kind == "intra":
            Q[:, 0::2] *= math.sqrt(alpha)
            K[:, 1::2] *= math.sqrt(alpha)
            Q[:, 1::2] /= math.sqrt(alpha)
            K[:, 0::2] /= math.sqrt(alpha)
        elif kind == "cross":
            u = np.array([1.0 if (c % 3) else -1.0 for c in range(d)])
            u /= np.linalg.norm(u)
            Q = Q + alpha * u
            K = K + (0.5 / alpha) * u
        else:
            raise ValueError(kind)
        return Q, K

    out = {}
    u = DTYPES["bf16"][1]
    for kind in ("inter", "intra", "cross"):
        Qc, Kc = make(rng, kind)
        Qe, Ke = make(rng, kind)
        # True post-RoPE scores of the eval draw (no gauge).
        Qe_r = rope_apply(Qe, pos, +1.0)
        Ke_r = rope_apply(Ke, pos, +1.0)
        G_sim = gauge_from_group(Qc, Kc, "sim")
        G_gl = gauge_from_group(Qc, Kc, "gl")
        methods_pre = {}
        for name, G in (("baseline", np.eye(d)), ("sim_fold", G_sim), ("illegal_gl_fold", G_gl)):
            Qp, Kp = apply_gauge(Qe, Ke, G)
            methods_pre[name] = (rope_apply(Qp, pos, +1.0), rope_apply(Kp, pos, +1.0))
        # Reference for flips is the exact post-RoPE baseline, so pass Qe_r, Ke_r
        # as the "Q, K" of eval_methods. Gauged tensors are already post-RoPE.
        ev = eval_methods(Qe_r, Ke_r, methods_pre, dtypes=("bf16", "fp16", "e4m3"))
        # Post-RoPE full GL is an O(N d^2) oracle, not a fold. Fit on cal post-RoPE.
        Qc_r = rope_apply(Qc, pos, +1.0)
        Kc_r = rope_apply(Kc, pos, +1.0)
        g_post = safe_gate(Qc_r, Kc_r, "gl", u)
        Qp, Kp = apply_gauge(Qe_r, Ke_r, g_post["G"])
        ev_post = eval_methods(Qe_r, Ke_r, {"postrope_gated_gl": (Qp, Kp)}, dtypes=("bf16",))
        out[kind] = {
            "pre_rope": ev,
            "postrope_gate": pack_gate(g_post),
            "postrope_eval_bf16": ev_post["postrope_gated_gl"]["dtypes"]["bf16"],
        }
    return out


def experiment_mla_cache(rng):
    """Absorbed MLA: score is q_a · c, cache stores c.

    A latent gauge folded into W_DKV changes the cached values and can cut
    quantization MSE. A head-space gauge folded only into W_UK does not.
    """
    N, d_c, d_h, n_heads = 192, 32, 16, 4
    # Channel-skewed latent, plus a mild semantic match so argmax is defined.
    scale = np.exp(rng.normal(scale=1.5, size=d_c))
    C = rng.normal(scale=1.0 / math.sqrt(d_c), size=(N, d_c)) * scale
    # Per-head absorbed queries, shared latent.
    Qs = []
    for _h in range(n_heads):
        W = orthogonal(rng, d_c)[:d_h].T  # d_c × d_h, then we use q in R^{d_c}
        # Represent each head query directly in latent space (absorbed): q_a = W_UK^T q.
        q = rng.normal(scale=1.0 / math.sqrt(d_c), size=(N, d_c))
        # Plant matches.
        q = q + 0.15 * C
        Qs.append(q)
    Q_stack = np.concatenate(Qs, axis=0)  # (n_heads*N, d_c), shared-K nuclear fit
    # But K is C, repeated conceptually once. Fit G on stacked queries vs C
    # by stacking C as well.
    C_stack = np.vstack([C] * n_heads)
    u = DTYPES["bf16"][1]
    g = safe_gate(Q_stack, C_stack, "gl", u)
    G = g["G"]
    # Cache error: quantize C vs quantize(C @ inv(G).T), then reconstruct the
    # dot product against exact absorbed queries (queries stay high precision
    # except for the gauge). This isolates KV-cache quantization.
    def cache_mse(Cq, qfun):
        return float(np.mean((qfun(Cq) - Cq) ** 2))

    def head_flip(Q, Cq, qfun):
        flips = []
        l1s = []
        S_ref_all = []
        for q in Qs if Q is None else Q:
            S_ref = scale_scores(q @ C.T, d_c)
            S_hat = scale_scores(q @ qfun(Cq).T, d_c)
            # q was gauged consistently: if Cq = C @ W, q_used = q @ inv(W).T = q @ G
            flips.append(top1_flip(S_ref, S_hat))
            l1s.append(softmax_l1(S_ref, S_hat))
        return float(np.mean(flips)), float(np.mean(l1s))

    W = np.linalg.inv(G).T
    C_bal = C @ W
    Q_bal = [q @ G for q in Qs]
    report = {"gate": pack_gate(g), "dtypes": {}}
    for dt, (qfun, _u, _b) in DTYPES.items():
        # Ungauged cache.
        flips_u, l1_u = head_flip(Qs, C, qfun)
        # Latent gauge: queries gauged, cache stores balanced C. Compare to
        # the ORIGINAL scores (gauge preserves them in exact arithmetic).
        flips = []
        l1s = []
        for q, qb in zip(Qs, Q_bal):
            S_ref = scale_scores(q @ C.T, d_c)
            S_hat = scale_scores(qb @ qfun(C_bal).T, d_c)
            flips.append(top1_flip(S_ref, S_hat))
            l1s.append(softmax_l1(S_ref, S_hat))
        # Head-space-only control: gauge a single head's d_h slice of an
        # up-projected key. Cache C is untouched, so cache MSE is identical.
        report["dtypes"][dt] = {
            "cache_mse_raw": cache_mse(C, qfun),
            "cache_mse_latent_gauge": cache_mse(C_bal, qfun),
            "top1_flip_raw": flips_u,
            "softmax_l1_raw": l1_u,
            "top1_flip_latent_gauge": float(np.mean(flips)),
            "softmax_l1_latent_gauge": float(np.mean(l1s)),
            "cache_mse_ratio": cache_mse(C_bal, qfun) / max(cache_mse(C, qfun), 1e-30),
        }
    # Decoupled RoPE tail: similitude on d_rope, GL on d_nope, score identity.
    d_nope, d_rope = 24, 8
    Qh = rng.normal(scale=1.0 / math.sqrt(d_nope + d_rope), size=(N, d_nope + d_rope))
    Kh = rng.normal(scale=1.0 / math.sqrt(d_nope + d_rope), size=(N, d_nope + d_rope))
    Qh[:, :4] *= 300.0
    Kh[:, :4] /= 300.0
    Qh[:, d_nope:] *= 50.0
    Kh[:, d_nope:] /= 50.0
    Gh = gauge_from_group(Qh, Kh, "hybrid", d_nope=d_nope)
    Qg, Kg = apply_gauge(Qh, Kh, Gh)
    pos = np.arange(N, dtype=np.float64)
    # RoPE only the tail.
    def rope_tail(X):
        Y = X.copy()
        Y[:, d_nope:] = rope_apply(X[:, d_nope:], pos, +1.0)
        return Y
    S0 = rope_tail(Qh) @ rope_tail(Kh).T
    S1 = rope_tail(Qg) @ rope_tail(Kg).T
    report["hybrid_prerope_score_rel"] = frob(S1 - S0) / max(frob(S0), 1e-30)
    report["hybrid_kappa_raw"] = kappa_f(Qh, Kh)
    report["hybrid_kappa_g"] = kappa_f(Qg, Kg, frob(Qh @ Kh.T))
    return report


def experiment_gqa_qknorm(rng):
    N, d, H = 96, 32, 4
    U = orthogonal(rng, d)
    # Shared skew, four query heads, one K.
    K = None
    Qs = []
    for h in range(H):
        Q, K = ensemble_regime_A(rng, N, d, U)
        Qs.append(Q)
    u = DTYPES["bf16"][1]
    # Illegal: private G from head 0 applied to the shared K.
    G0 = gauge_from_group(Qs[0], K, "gl")
    # Legal: one G from stacked queries.
    G_sh = gauge_from_group(np.vstack(Qs), np.vstack([K] * H), "gl")
    per_head = []
    for h, Q in enumerate(Qs):
        S_ref = Q @ K.T
        Q_priv, K_priv = apply_gauge(Q, K, G0)
        Q_sh, K_sh = apply_gauge(Q, K, G_sh)
        def flips(Qa, Ka):
            S_hat = scale_scores(quant_matmul(Qa, Ka, quantize_bf16), d)
            S_r = scale_scores(S_ref, d)
            return top1_flip(S_r, S_hat), frob(Qa @ Ka.T - S_ref) / max(frob(S_ref), 1e-30)
        b = flips(Q, K)
        p = flips(Q_priv, K_priv)
        s = flips(Q_sh, K_sh)
        per_head.append({
            "baseline_flip": b[0],
            "private_g0_flip": p[0],
            "private_g0_score_rel": p[1],
            "shared_flip": s[0],
            "shared_score_rel": s[1],
        })

    # QK-Norm. Reference is the post-norm dot product of the trained model.
    Q, K = ensemble_channel_outlier(rng, N, d, n_out=4, ratio=1.0e3, mix=U)
    Qn = rms_normalize(Q)
    Kn = rms_normalize(K)
    S_ref = scale_scores(Qn @ Kn.T, d)
    # Orthogonal (Hadamard) before RMS commutes.
    Hm = hadamard(d)
    Q_orth = rms_normalize(Q @ Hm)
    K_orth = rms_normalize(K @ Hm)
    # Diagonal before RMS does NOT preserve scores.
    Gd = gauge_from_group(Q, K, "diag")
    Q_pre = rms_normalize((Q @ Gd))
    K_pre = rms_normalize((K @ np.linalg.inv(Gd).T))
    # Full GL before RMS.
    Gg = gauge_from_group(Q, K, "gl")
    Q_gl = rms_normalize(Q @ Gg)
    K_gl = rms_normalize(K @ np.linalg.inv(Gg).T)
    # Post-norm diagonal absorbed into γ. Fit on post-norm vectors.
    alpha = similitude_diag_vector(Qn, Kn)
    Q_post = Qn * alpha
    K_post = Kn / alpha
    def pack(Qa, Ka):
        S_exact = scale_scores(Qa @ Ka.T, d)
        S_hat = scale_scores(quant_matmul(Qa, Ka, quantize_bf16), d)
        return {
            "exact_softmax_l1_vs_postnorm": float(np.mean(np.abs(softmax_rows(S_ref) - softmax_rows(S_exact)).sum(1))),
            "bf16_top1_flip": top1_flip(S_ref, S_hat),
            "bf16_softmax_l1": softmax_l1(S_ref, S_hat),
        }
    qk = {
        "baseline_postnorm": pack(Qn, Kn),
        "hadamard_before_rms": pack(Q_orth, K_orth),
        "diag_before_rms": pack(Q_pre, K_pre),
        "gl_before_rms": pack(Q_gl, K_gl),
        "diag_after_rms_into_gamma": pack(Q_post, K_post),
    }
    return {"gqa_bf16": per_head, "qknorm": qk, "gate_u": u}


def similitude_diag_vector(Q, K):
    a = (Q ** 2).sum(0)
    b = (K ** 2).sum(0)
    return (b / np.maximum(a, 1e-30)) ** 0.25


def experiment_needle(rng):
    """Retrieval under cross-plane RoPE skew + sink, at several lengths.

    Legal 0-FLOP piece is pre-RoPE similitude (fit on a short calibration
    sequence that shares the skew axis, not the needle). Key-centering uses
    one calibrated mean. The router is the online argmax-overlap mask.
    """
    d = 64
    alpha = 2.5e3
    # Calibration sequence, no needle reliance: same skew law.
    Nc = 256
    Qc, Kc, _nq, _nk = ensemble_regime_D(rng, Nc, d, alpha=alpha, sink=400.0, needle_gain=0.0)
    G_sim = gauge_from_group(Qc, Kc, "sim")
    # Illegal GL, for the commutant crash.
    G_gl = gauge_from_group(Qc, Kc, "gl")
    pos_c = np.arange(Nc, dtype=np.float64)
    Kc_r = rope_apply(Kc, pos_c, +1.0)
    k_bar = Kc_r.mean(axis=0)
    u = DTYPES["bf16"][1]
    lengths = [256, 1024, 4096]
    rows = []
    for N in lengths:
        Q, K, nq, nk = ensemble_regime_D(rng, N, d, alpha=alpha, sink=400.0, needle_gain=6.0)
        pos = np.arange(N, dtype=np.float64)
        variants = {
            "baseline": (Q, K),
            "sim_fold": apply_gauge(Q, K, G_sim),
            "illegal_gl_fold": apply_gauge(Q, K, G_gl),
        }
        # Center after RoPE. Sim fold happens before RoPE.
        rec = {"N": N, "needle_q": int(nq), "needle_k": int(nk)}
        for name, (Qa, Ka) in variants.items():
            Qr = rope_apply(Qa, pos, +1.0)
            Kr = rope_apply(Ka, pos, +1.0)
            Kr_c = Kr - k_bar
            S_ref = scale_scores(rope_apply(Q, pos, +1.0) @ rope_apply(K, pos, +1.0).T, d)
            S_plain = scale_scores(quant_matmul(Qr, Kr, quantize_bf16), d)
            S_cent = scale_scores(quant_matmul(Qr, Kr_c, quantize_bf16), d)
            mask = argmax_overlap_mask(S_cent, Qr, Kr_c, u, d)
            S_fix = three_gemm_rows(Qr, Kr_c, np.flatnonzero(mask), quantize_bf16, quant_matmul(Qr, Kr_c, quantize_bf16))
            S_fix = scale_scores(S_fix, d)
            def hit(S):
                return bool(int(S[nq].argmax()) == nk)
            # Column overlap signal: how often each key meets the top-1 lower bound.
            qn = row_norms(Qr)
            kn = row_norms(Kr_c)
            e = (2.0 * u / math.sqrt(d)) * qn[:, None] * kn[None, :]
            jstar = S_cent.argmax(1)
            rr = np.arange(N)
            lo = S_cent[rr, jstar] - e[rr, jstar]
            upper = S_cent + e
            # A key is "on the certificate boundary" for a row when its upper
            # bound reaches that row's top-1 lower bound.
            on_boundary = upper >= lo[:, None]
            col_count = on_boundary.sum(axis=0)
            order = np.argsort(-col_count)
            rec[name] = {
                "top1_flip_plain": top1_flip(S_ref, S_plain),
                "top1_flip_center": top1_flip(S_ref, S_cent),
                "top1_flip_center_router": top1_flip(S_ref, S_fix),
                "softmax_l1_plain": softmax_l1(S_ref, S_plain),
                "softmax_l1_center": softmax_l1(S_ref, S_cent),
                "softmax_l1_router": softmax_l1(S_ref, S_fix),
                "needle_plain": hit(S_plain),
                "needle_center": hit(S_cent),
                "needle_router": hit(S_fix),
                "needle_exact": hit(S_ref),
                "router_row_frac": float(mask.mean()),
                "router_recall_on_flips": _recall(S_ref.argmax(1) != S_cent.argmax(1), mask),
                "boundary_mass_top4": col_count[order[:4]].tolist(),
                "boundary_rank_of_needle": int(np.flatnonzero(order == nk)[0]),
                "boundary_rank_of_slowest_sink_proxy": int(col_count.max()),
            }
        rows.append(rec)
    return {"rows": rows, "alpha": alpha, "d": d}


def _recall(truth: np.ndarray, pred: np.ndarray) -> float:
    if truth.sum() == 0:
        return 1.0 if pred.sum() == 0 else 0.0
    return float((truth & pred).sum() / truth.sum())


def experiment_rank_cliff():
    """Seed-3 dynamic-range cliff: one pre-addition, two scales, FP16."""
    a = np.float64(np.float16(64.0))
    b = np.float64(np.float16(2.0 ** -6))
    c = np.float64(np.float16(64.0))
    d_im = np.float64(np.float16(0.0))
    exact = a * d_im + b * c  # 1.0
    naive = np.float64(np.float16(np.float16(a * d_im) + np.float16(b * c)))
    m1 = np.float16(a * c)
    m2 = np.float16(b * d_im)
    m3 = np.float16(np.float16(a + b) * np.float16(c + d_im))
    gauss = np.float64(np.float16(np.float16(m3 - m1) - m2))
    return {
        "exact_imag": exact,
        "naive_fp16": naive,
        "karatsuba_fp16": gauss,
        "naive_abs_err": abs(naive - exact),
        "karatsuba_abs_err": abs(gauss - exact),
        "cliff_note": "pre-addition (a+b) quantizes 2^{-6} into the ulp of 64, which is 2^{-5} in FP16? ulp(64)=2^{6-10}=2^{-4}=0.0625, and 2^{-6}=0.015625 < 0.5 ulp, so a+b rounds to 64.",
    }


def experiment_ssmax_invariance():
    """A positive row scale multiplies margin and additive error together."""
    rng = np.random.default_rng(0)
    S = rng.normal(size=(32, 64))
    delta = rng.normal(scale=0.05, size=S.shape)
    flips_1 = top1_flip(S, S + delta)
    s = 1.7
    flips_s = top1_flip(s * S, s * (S + delta))
    return {"flips_unscaled": flips_1, "flips_scaled": flips_s, "equal": bool(flips_1 == flips_s)}


def _jsonable(obj):
    if isinstance(obj, dict):
        return {str(k): _jsonable(v) for k, v in obj.items()}
    if isinstance(obj, (list, tuple)):
        return [_jsonable(v) for v in obj]
    if isinstance(obj, np.ndarray):
        return obj.tolist()
    if isinstance(obj, (np.floating,)):
        return float(obj)
    if isinstance(obj, (np.integer,)):
        return int(obj)
    if isinstance(obj, (np.bool_,)):
        return bool(obj)
    return obj


def main():
    t0 = time.perf_counter()
    rng = np.random.default_rng(SEED)
    torch.manual_seed(SEED)
    results = {
        "seed": SEED,
        "quantizer_self_check": self_check_quantizers(),
        "commutant": experiment_commutant(rng),
        "skew_decomposition": experiment_where_skew_lives(rng),
        "regimes": experiment_regimes(rng),
        "rope": experiment_rope_heads(rng),
        "mla": experiment_mla_cache(rng),
        "gqa_qknorm": experiment_gqa_qknorm(rng),
        "needle": experiment_needle(np.random.default_rng(SEED + 7)),
        "rank_cliff": experiment_rank_cliff(),
        "ssmax": experiment_ssmax_invariance(),
    }
    # Roofline uses measured router fractions where we have them, plus the
    # analytic endpoints p in {0, 0.02, 0.05, 0.2, 1}.
    peaks = {
        # Dense tensor peaks. RTX 3080 10GB (GA102-200, 1.710 GHz) matrix
        # rates as listed by TechPowerUp from the SM count and boost clock.
        # H100 SXM dense rates from the NVIDIA H100 architecture whitepaper
        # (FP16 tensor with FP32 accumulate 989.4 TFLOPS; HBM3 3.35 TB/s).
        "sm86_fp16": (119.1e12, 760.3e9),
        "sm86_bf16": (59.54e12, 760.3e9),
        "sm90_bf16": (989.4e12, 3.35e12),
        "sm90_fp8": (1978.9e12, 3.35e12),
    }
    measured_p = []
    for name, blob in results["regimes"].items():
        ev = blob["eval"]["gated"]["dtypes"]["bf16"]
        measured_p.append(ev["router_row_frac"])
    for kind, blob in results["rope"].items():
        measured_p.append(blob["pre_rope"]["sim_fold"]["dtypes"]["bf16"]["router_row_frac"])
    for row in results["needle"]["rows"]:
        measured_p.append(row["sim_fold"]["router_row_frac"])
    p_star = float(np.median(measured_p)) if measured_p else 0.05
    roof = roofline_table(
        [0.0, 0.02, 0.05, p_star, 0.2, 1.0],
        N=4096,
        d=128,
        B_r=64,
        peaks=peaks,
    )
    roof["measured_router_row_fracs"] = measured_p
    roof["p_star_median"] = p_star
    results["roofline"] = roof
    elapsed = time.perf_counter() - t0
    results["elapsed_s"] = elapsed
    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "bench_results.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(_jsonable(results), f, indent=2)
    print(f"elapsed_s {elapsed:.2f}")
    print(f"wrote {out_path}")
    # Compact stdout so a log is readable without the JSON.
    qc = results["quantizer_self_check"]
    print(f"fp8_grid_ok {qc['fp8_grid_ok']} cuda_visible {qc['cuda_available_after_mask']}")
    c = results["commutant"]
    print(
        f"commutator sim {c['commutator_rel_sim'][0]:.2e} gl {c['commutator_rel_gl'][0]:.2e} "
        f"prerope score sim {c['prerope_score_rel_sim']:.2e} gl {c['prerope_score_rel_gl']:.2e}"
    )
    for name, ch in results["skew_decomposition"].items():
        print(
            f"skew {name:18s} raw {ch['kappa_raw']:.3e} sim {ch['kappa_sim']:.3e} "
            f"gl2 {ch['kappa_gl2']:.3e} gl {ch['kappa_gl']:.3e} "
            f"fracs inter {ch['frac_interplane_scale']:.2f} intra {ch['frac_intraplane_gl2']:.2f} "
            f"cross {ch['frac_crossplane']:.2f}"
        )
    for name, blob in results["regimes"].items():
        g = blob["gate_after_center"] or blob["gate_raw"]
        bf = {m: blob["eval"][m]["dtypes"]["bf16"]["top1_flip"] for m in blob["eval"]}
        l1 = {m: blob["eval"][m]["dtypes"]["bf16"]["softmax_l1"] for m in blob["eval"]}
        rf = blob["eval"]["gated"]["dtypes"]["bf16"]["router_row_frac"]
        rfix = blob["eval"]["gated"]["dtypes"]["bf16"]["router_top1_flip"]
        print(
            f"regime {name:12s} gate {g['reason']:16s} Γ {g['gamma']:.3e} "
            f"κ {g['kappa_id']:.3e}->{g['kappa_g']:.3e} "
            f"bf16 flips base {bf['baseline']:.3f} blind {bf['blind']:.3f} "
            f"had {bf['hadamard']:.3f} cen {bf.get('center', float('nan')):.3f} "
            f"gated {bf['gated']:.3f} routed {rfix:.3f} p {rf:.3f} "
            f"L1 base {l1['baseline']:.3f} gated {l1['gated']:.3f}"
        )
    for kind, blob in results["rope"].items():
        pre = blob["pre_rope"]
        def f(method):
            return pre[method]["dtypes"]["bf16"]["top1_flip"]
        print(
            f"rope {kind:6s} bf16 base {f('baseline'):.3f} sim {f('sim_fold'):.3f} "
            f"illegalGL {f('illegal_gl_fold'):.3f} "
            f"post {blob['postrope_eval_bf16']['top1_flip']:.3f} "
            f"p_sim {pre['sim_fold']['dtypes']['bf16']['router_row_frac']:.3f}"
        )
    mla = results["mla"]
    for dt, rec in mla["dtypes"].items():
        print(
            f"mla {dt:5s} mse {rec['cache_mse_raw']:.3e}->{rec['cache_mse_latent_gauge']:.3e} "
            f"flip {rec['top1_flip_raw']:.3f}->{rec['top1_flip_latent_gauge']:.3f}"
        )
    print(f"hybrid score rel {mla['hybrid_prerope_score_rel']:.2e} κ {mla['hybrid_kappa_raw']:.3e}->{mla['hybrid_kappa_g']:.3e}")
    for h in results["gqa_qknorm"]["gqa_bf16"]:
        print(
            f"gqa base {h['baseline_flip']:.3f} private {h['private_g0_flip']:.3f} "
            f"(score rel {h['private_g0_score_rel']:.2e}) shared {h['shared_flip']:.3f}"
        )
    for name, rec in results["gqa_qknorm"]["qknorm"].items():
        print(
            f"qknorm {name:28s} exactL1 {rec['exact_softmax_l1_vs_postnorm']:.3e} "
            f"bf16 flip {rec['bf16_top1_flip']:.3f} L1 {rec['bf16_softmax_l1']:.3f}"
        )
    for row in results["needle"]["rows"]:
        s = row["sim_fold"]
        b = row["baseline"]
        g = row["illegal_gl_fold"]
        print(
            f"needle N {row['N']:5d} exact {s['needle_exact']} "
            f"base {b['needle_plain']} sim {s['needle_plain']} sim+cen {s['needle_center']} "
            f"sim+cen+router {s['needle_router']} illegal {g['needle_plain']} "
            f"flip base {b['top1_flip_plain']:.3f} stack {s['top1_flip_center_router']:.3f} "
            f"p {s['router_row_frac']:.3f} recall {s['router_recall_on_flips']:.3f} "
            f"needle_boundary_rank {s['boundary_rank_of_needle']}"
        )
    rc = results["rank_cliff"]
    print(f"cliff naive {rc['naive_fp16']:.4f} karatsuba {rc['karatsuba_fp16']:.4f} exact {rc['exact_imag']:.4f}")
    print(f"roofline p* {p_star:.4f} elapsed {elapsed:.2f}")
    if elapsed > 30.0:
        print("WARNING elapsed exceeds 30s")
    if results["quantizer_self_check"]["cuda_available_after_mask"]:
        raise SystemExit("CUDA is visible; refusing to continue")


if __name__ == "__main__":
    main()

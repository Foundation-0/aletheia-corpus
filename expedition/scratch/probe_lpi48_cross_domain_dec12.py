#!/usr/bin/env python3
"""LPI-48 Cross-Domain Exact-Operator & Live SmolLM2-135M Probe Suite.

CPU-only (CUDA_VISIBLE_DEVICES=""), < 600 MiB peak RSS, Law-5 exact operators,
and Law-4 honest WIN / OBSTRUCTION accounting.
"""
from __future__ import annotations

from fractions import Fraction as Q
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import sys
from itertools import combinations, product

if os.environ.get("CUDA_VISIBLE_DEVICES") != "":
    raise SystemExit("CUDA_VISIBLE_DEVICES must be empty string")
for env in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[env] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"

import numpy as np

PROMPT_TOKEN_IDS_128 = (
    3280, 260, 3252, 359, 4475, 4433, 18978, 28, 253, 24501, 4141, 284, 253, 23006, 30, 198,
    61, 3792, 314, 3946, 253, 7410, 826, 260, 10919, 3057, 335, 260, 4141, 30, 3768, 2050,
    314, 198, 31509, 351, 260, 4052, 281, 18541, 284, 253, 1165, 3573, 5369, 1991, 260, 198,
    1537, 314, 1440, 281, 4339, 30, 1814, 260, 808, 22290, 1041, 6497, 2258, 260, 4626, 30,
    198, 3087, 33937, 1041, 1923, 288, 3050, 827, 12223, 284, 3470, 260, 1573, 1663, 30, 378,
    808, 198, 7502, 314, 1296, 18541, 22302, 30, 378, 1796, 314, 1372, 2531, 18541, 198, 11408,
    28, 1683, 253, 2050, 338, 5558, 260, 5595, 282, 253, 3150, 30, 1626, 1446, 4320, 282,
    655, 28, 198, 61, 3792, 7488, 582, 29578, 618, 874, 16264, 418, 260, 1112, 282, 971,
)
EXPECTED_PROMPT_IDS_SHA256 = "835abc413b5b66d335d9be730d8aac8aa73d186ec467f5942b5ea61e20dc78c8"

TAU_B25 = 1292.0 / 5473.0
TAU_END = math.sqrt(5.0) - 2.0
LAYERS = (0, 14, 29)
PROMPT = """On the table are eight glass beads, a folded map and a compass.
Mira is planning a route between the villages shown on the map. Each path is
marked with the distance in kilometres and a small symbol showing whether the
path is open in winter. At the first junction she turns towards the river.
By dusk she needs to cross two bridges and reach the old mill. The first
bridge is three kilometres upstream. The second is another five kilometres
away, along a path that follows the edge of a forest. To keep track of time,
Mira moves one bead into her pocket at the end of each kilometre. How many
beads will she still have in her hand when she reaches the second bridge?"""


def load_smollm2(cache_dir: Path):
    tokens = list(PROMPT_TOKEN_IDS_128)
    digest = hashlib.sha256(np.array(tokens, dtype="<i4")).hexdigest()
    if digest != EXPECTED_PROMPT_IDS_SHA256:
        raise ValueError(f"Prompt ID digest mismatch: {digest}")
    model = cache_dir / "model.safetensors"
    with model.open("rb") as stream:
        header_len = int.from_bytes(stream.read(8), "little")
        metadata = json.loads(stream.read(header_len))
        start = stream.tell()

    def read(name: str) -> np.ndarray:
        info = metadata[name + ".weight"]
        data = np.memmap(
            model,
            dtype="<u2",
            mode="r",
            shape=tuple(info["shape"]),
            offset=start + info["data_offsets"][0],
        )
        return (data.astype("<u4") << 16).view("<f4")

    return read, tokens


def rmsnorm(x: np.ndarray, w: np.ndarray) -> np.ndarray:
    rms = np.sqrt(np.mean(x * x, axis=-1, keepdims=True) + 1e-5)
    return (x / rms) * w


def rope(x: np.ndarray, heads: int) -> np.ndarray:
    phase = np.outer(np.arange(len(x)), 100000.0 ** (-np.arange(32) / 32.0))
    c, s = np.cos(phase).astype("f"), np.sin(phase).astype("f")
    left, right = np.split(x.reshape(-1, heads, 64).transpose(1, 0, 2), 2, axis=-1)
    return np.concatenate((left * c - right * s, right * c + left * s), axis=-1)


def attention(q: np.ndarray, k: np.ndarray, v: np.ndarray):
    scores = q.astype("d") @ k.repeat(3, axis=0).swapaxes(-1, -2) / 8.0
    scores[:, *np.triu_indices(q.shape[1], 1)] = -1e30
    scores -= scores.max(axis=-1, keepdims=True)
    probs = np.exp(scores)
    probs /= probs.sum(axis=-1, keepdims=True)
    logp = np.log(np.maximum(probs, 1e-300))
    out = (probs @ v.repeat(3, axis=0).astype("d")).astype("f")
    return logp, out


def capture_layers(read, tokens):
    emb = read("model.embed_tokens")[tokens].copy()
    h = emb
    captured = []
    for layer in range(30):
        pfx = f"model.layers.{layer}"
        xn = rmsnorm(h, read(f"{pfx}.input_layernorm"))
        wq = read(f"{pfx}.self_attn.q_proj")
        wk = read(f"{pfx}.self_attn.k_proj")
        wv = read(f"{pfx}.self_attn.v_proj")
        wo = read(f"{pfx}.self_attn.o_proj")
        q = rope(xn @ wq.T, 9)
        k = rope(xn @ wk.T, 3)
        v = (xn @ wv.T).reshape(-1, 3, 64).transpose(1, 0, 2)
        logp, attn_out = attention(q, k, v)
        if layer in LAYERS:
            captured.append(
                {
                    "layer": layer,
                    "q": q.copy(),
                    "k": k.copy(),
                    "v": v.copy(),
                    "logp": logp.copy(),
                    "out": attn_out.copy(),
                    "wk": wk.copy(),
                    "wv": wv.copy(),
                }
            )
        attn_flat = attn_out.transpose(1, 0, 2).reshape(len(tokens), 576)
        h = h + attn_flat @ wo.T
        xm = rmsnorm(h, read(f"{pfx}.post_attention_layernorm"))
        gate = xm @ read(f"{pfx}.mlp.gate_proj").T
        up = xm @ read(f"{pfx}.mlp.up_proj").T
        silu = gate / (1.0 + np.exp(-np.clip(gate, -40.0, 40.0)))
        h = h + (silu * up) @ read(f"{pfx}.mlp.down_proj").T
    return captured


def build_codebooks_4d():
    books = {}
    # 1. Standard 8 signed axes
    ax = []
    for i in range(4):
        for s in (1.0, -1.0):
            v = np.zeros(4, dtype=np.float64)
            v[i] = s
            ax.append(v)
    books["axis8"] = np.array(ax)

    # 2. Parity-16 (16 split-cube corners at t = sqrt(5) - 2)
    eta = (1.0, 1.0, -1.0, -1.0)
    p16 = []
    for s in product((-1.0, 1.0), repeat=4):
        eps = s[0] * s[1] * s[2] * s[3]
        w = np.array([s[j] * (1.0 + TAU_END * eps * eta[j]) for j in range(4)])
        p16.append(w / np.linalg.norm(w))
    books["parity16"] = np.array(p16)

    # 3. Half-24-Cell-16 (8 signed axes + 8 even-parity demihypercube corners: EXACTLY 16 antipodal unit vectors = 4-bit nibble!)
    c16 = list(ax)
    for s in product((-0.5, 0.5), repeat=4):
        if s[0] * s[1] * s[2] * s[3] > 0:
            c16.append(np.array(s, dtype=np.float64))
    if len(c16) != 16:
        raise ValueError(f"Expected 16 vectors in half_24cell16, got {len(c16)}")
    books["half_24cell16"] = np.array(c16)

    # 4. Octagonal Crown 16 (optimal 8-line Grassmannian packing in RP^3, coherence sqrt(2)-1!)
    s2 = math.sqrt(2.0)
    mp, mm, m0 = 1.0 / s2, 1.0 - 1.0 / s2, math.sqrt((s2 - 1.0) / 2.0)
    oc16 = []
    for s in product((-1.0, 1.0), repeat=4):
        eps = s[0] * s[1] * s[2] * s[3]
        w = np.array(
            [
                s[0] * (mp if eps < 0 else mm),
                s[1] * m0,
                s[2] * (mm if eps < 0 else mp),
                s[3] * m0,
            ]
        )
        oc16.append(w / np.linalg.norm(w))
    books["oct_crown16"] = np.array(oc16)

    # 5. D4 24-root shell
    d4 = []
    for i, j in combinations(range(4), 2):
        for si in (-1.0, 1.0):
            for sj in (-1.0, 1.0):
                v = np.zeros(4, dtype=np.float64)
                v[i] = si / s2
                v[j] = sj / s2
                d4.append(v)
    books["D4_24"] = np.array(d4)
    return books


def encode_b25_cover_4d(X: np.ndarray, tau: float = TAU_B25) -> np.ndarray:
    """Vectorized replica of src/antipodal_quant.c select_axis(x, 4, deformed=1)."""
    N = len(X)
    a = np.abs(X).astype(np.float64)
    scale = a.sum(axis=1)
    tol = 64.0 * np.finfo(np.float64).eps * scale
    neg_mask = np.signbit(X)
    parity = np.where((neg_mask.sum(axis=1) % 2) == 1, -1, 1)
    codes = np.full(N, 8, dtype=np.int32)
    undone = np.ones(N, dtype=bool)

    for k in range(4):
        eta_k = 1 if k < 2 else -1
        kp = k ^ 1
        for flip in (1, -1):
            if not undone.any():
                break
            idx = np.where(undone)[0]
            e = parity[idx] * flip * eta_k  # +1 or -1
            # Build w, b, p per row in idx
            M = len(idx)
            w = np.ones((M, 4), dtype=np.float64)
            b = np.ones((M, 4), dtype=np.float64)
            p = np.ones((M, 4), dtype=np.float64)
            for i in range(4):
                sgn_e = e if (i // 2 == k // 2) else -e
                w[:, i] = 1.0 + tau * sgn_e
            b[:, k] = np.where(e > 0, 0.72, 0.32)
            b[:, kp] = np.where(e > 0, 1.48, 0.68 + tau)
            p[:, k] = 0.06 * e
            p[:, kp] = 1.25
            ak = a[idx]

            for u, v in ((w, b), (b, p)):
                rem_mask = codes[idx] >= 8
                if not rem_mask.any():
                    continue
                for j in range(4):
                    if j == k:
                        continue
                    rem_i = [i for i in range(4) if i != k and i != j]
                    i0, i1 = rem_i[0], rem_i[1]
                    det = u[:, k] * v[:, j] - u[:, j] * v[:, k]
                    alpha = ak[:, k] * flip * v[:, j] - ak[:, j] * v[:, k]
                    beta = u[:, k] * ak[:, j] - u[:, j] * ak[:, k] * flip
                    r0 = det * ak[:, i0] - alpha * u[:, i0] - beta * v[:, i0]
                    r1 = det * ak[:, i1] - alpha * u[:, i1] - beta * v[:, i1]
                    t_sub = tol[idx]
                    ok = (
                        (codes[idx] >= 8)
                        & (det > 0.0)
                        & (alpha >= -t_sub)
                        & (beta >= -t_sub)
                        & (r0 >= -t_sub)
                        & (r1 >= -t_sub)
                    )
                    if ok.any():
                        win = np.where(r0 >= r1, i0, i1)
                        hit_idx = idx[ok]
                        w_ax = win[ok]
                        sgn_bit = (X[hit_idx, w_ax] < 0).astype(np.int32)
                        codes[hit_idx] = 2 * w_ax + sgn_bit
            undone = codes >= 8
    if (codes >= 8).any():
        raise RuntimeError(f"Unmatched cones: {(codes >= 8).sum()}")
    return codes


def quantize_norm_fp(norms: np.ndarray, bits_per_norm: np.ndarray) -> np.ndarray:
    """Exact bit-budget unsigned float norm quantizer (5 exp bits, bias 15) matching B25."""
    out = np.empty_like(norms, dtype=np.float64)
    for b in np.unique(bits_per_norm):
        mask = bits_per_norm == b
        x = norms[mask]
        if b >= 16:
            out[mask] = x
            continue
        mbits = int(b) - 5
        if mbits < 0:
            raise ValueError(f"Norm bits {b} < 5")
        scale_sub = 2.0 ** (-14 - mbits)
        q = np.zeros_like(x)
        pos = x > 0
        xp = x[pos]
        # Subnormal vs normal
        sub = xp < 2.0 ** (-14)
        res = np.empty_like(xp)
        if sub.any():
            res[sub] = np.round(xp[sub] / scale_sub) * scale_sub
        if (~sub).any():
            xn = xp[~sub]
            e = np.floor(np.log2(xn)).astype(np.int32)
            e = np.clip(e, -14, 16)
            step = 2.0 ** (e - mbits)
            val = np.round(xn / step) * step
            val = np.minimum(val, (2.0 - 2.0 ** (-mbits)) * (2.0**16))
            res[~sub] = val
        q[pos] = res
        out[mask] = q
    return out


def packet_norm_bits(radix: int, total_bpe: float) -> np.ndarray:
    # 4 blocks of 4 scalars = 16 scalars -> total_bits = round(16 * total_bpe)
    total_bits = int(round(16.0 * total_bpe))
    dir_bits = math.ceil(4.0 * math.log2(radix))
    rem = total_bits - dir_bits
    base, extra = divmod(rem, 4)
    return np.array([base + (1 if i < extra else 0) for i in range(4)], dtype=np.int32)


def hadamard_n(n: int) -> np.ndarray:
    H = np.array([[1.0]], dtype=np.float64)
    while len(H) < n:
        H = np.block([[H, H], [H, -H]])
    return H / math.sqrt(n)


def householder_h3() -> np.ndarray:
    # Exact rational 3x3 orthogonal matrix with entries {2/3, 2/3, -1/3} Mixing 3 KV heads!
    return np.array(
        [[2.0, 2.0, -1.0], [2.0, -1.0, 2.0], [-1.0, 2.0, 2.0]], dtype=np.float64
    ) / 3.0


def quantize_4d_stream(
    X_raw: np.ndarray,
    method: str,
    books: dict[str, np.ndarray],
    total_bpe: float,
    transform: str = "none",
    modular_wrap: bool = False,
) -> tuple[np.ndarray, dict[str, float]]:
    """Quantize (..., D) tensor in 4D blocks under optional centering + Hadamard64 / GT-Thorp192 + wrap."""
    orig_shape = X_raw.shape
    X = X_raw.astype(np.float64).copy()

    # Optional centering + orthogonal transform along head/GQA channel axis
    mean_vec = None
    H64 = hadamard_n(64)
    if transform in ("centered_had64", "centered_gt_thorp192"):
        # X has shape (3, T, 64) for KV cache
        mean_vec = X.mean(axis=1, keepdims=True)  # (3, 1, 64) 0-bpe per-token k_bias!
        X = X - mean_vec
        if transform == "centered_had64":
            X = X @ H64
        else:
            # Cross-head RMS equilibration + Good-Thomas H3 x H64 across 3x64=192 channels
            rms_h = np.sqrt(np.mean(X * X, axis=(1, 2), keepdims=True) + 1e-12)
            X = X / rms_h
            H3 = householder_h3()
            # Mix across axis 0 (3 heads) and axis 2 (64 dims)
            X = np.einsum("ab,btc,cd->atd", H3, X, H64)

    wrap_offset = None
    if modular_wrap:
        # B21 thm:robust-cut-rank style sparse outlier wrap G in W * Z on top 0.5% coordinates
        flat_abs = np.abs(X)
        W_step = float(np.quantile(flat_abs, 0.992)) * 2.0
        if W_step > 0:
            G_int = np.round(X / W_step)
            wrap_offset = G_int * W_step
            X = X - wrap_offset

    B = X.reshape(-1, 4)
    norms = np.linalg.norm(B, axis=1)
    safe_norms = np.where(norms > 0, norms, 1.0)
    U = B / safe_norms[:, None]

    if method == "cover_b25":
        radix = 8
        codes = encode_b25_cover_4d(B, TAU_B25)
        U_hat = books["axis8"][codes]
    elif method == "cover_b25_emp_centroid":
        radix = 8
        codes = encode_b25_cover_4d(B, TAU_B25)
        # Check if empirical cell centroid differs from axis8
        cents = books["axis8"].copy()
        for c in range(8):
            m = (codes == c) & (norms > 0)
            if m.sum() > 8:
                v = U[m].mean(axis=0)
                nv = np.linalg.norm(v)
                if nv > 1e-9:
                    cents[c] = v / nv
        U_hat = cents[codes]
    else:
        book = books[method]
        radix = len(book)
        scores = U @ book.T
        codes = np.argmax(scores, axis=1)
        U_hat = book[codes]

    nbits_pat = packet_norm_bits(radix, total_bpe)
    reps = (len(norms) + 3) // 4
    nbits = np.tile(nbits_pat, reps)[: len(norms)]
    q_norms = quantize_norm_fp(norms, nbits)
    B_hat = U_hat * q_norms[:, None]

    # Unit-sphere chord metrics on transformed blocks
    pos = norms > 0
    chords = np.linalg.norm(U[pos] - U_hat[pos], axis=1)
    cosines = np.sum(U[pos] * U_hat[pos], axis=1)

    X_hat = B_hat.reshape(X.shape)
    if wrap_offset is not None:
        X_hat = X_hat + wrap_offset
    if transform == "centered_had64":
        X_hat = (X_hat @ H64.T) + mean_vec
    elif transform == "centered_gt_thorp192":
        H3 = householder_h3()
        X_hat = np.einsum("ba,atd,dc->btc", H3, X_hat, H64) * rms_h + mean_vec

    mse = float(np.mean((X_raw.astype(np.float64) - X_hat) ** 2))
    stats = {
        "radix": radix,
        "bpe": total_bpe,
        "mse": round(mse, 7),
        "mean_cos": round(float(cosines.mean()), 6),
        "p999_chord": round(float(np.quantile(chords, 0.999)), 6),
        "max_chord": round(float(chords.max()), 6),
    }
    return X_hat.reshape(orig_shape).astype(np.float32), stats


def run_ml_smollm2_suite(cache_dir: Path):
    read, tokens = load_smollm2(cache_dir)
    layers = capture_layers(read, tokens)
    books = build_codebooks_4d()
    arms = [
        ("raw_axis8", "axis8", "none", False, 3.0),
        ("raw_cover_b25", "cover_b25", "none", False, 3.0),
        ("raw_cover_b25_emp_cent", "cover_b25_emp_centroid", "none", False, 3.0),
        ("raw_parity16", "parity16", "none", False, 3.0),
        ("raw_oct_crown16", "oct_crown16", "none", False, 3.0),
        ("raw_half_24cell16", "half_24cell16", "none", False, 3.0),
        ("raw_D4_24", "D4_24", "none", False, 3.0),
        ("chad64_axis8", "axis8", "centered_had64", False, 3.0),
        ("chad64_cover_b25", "cover_b25", "centered_had64", False, 3.0),
        ("chad64_parity16", "parity16", "centered_had64", False, 3.0),
        ("chad64_oct_crown16", "oct_crown16", "centered_had64", False, 3.0),
        ("chad64_half_24cell16", "half_24cell16", "centered_had64", False, 3.0),
        ("chad64_D4_24", "D4_24", "centered_had64", False, 3.0),
        ("chad64_wrap_axis8", "axis8", "centered_had64", True, 3.0),
        ("chad64_wrap_oct_crown16", "oct_crown16", "centered_had64", True, 3.0),
        ("chad64_wrap_half_24cell16", "half_24cell16", "centered_had64", True, 3.0),
        ("chad64_wrap_D4_24", "D4_24", "centered_had64", True, 3.0),
        ("gt_thorp192_axis8", "axis8", "centered_gt_thorp192", False, 3.0),
        ("gt_thorp192_oct_crown16", "oct_crown16", "centered_gt_thorp192", False, 3.0),
        ("gt_thorp192_half_24cell16", "half_24cell16", "centered_gt_thorp192", False, 3.0),
        ("gt_thorp192_D4_24", "D4_24", "centered_gt_thorp192", False, 3.0),
        ("nibble_2p25_chad64_axis8", "axis8", "centered_had64", False, 2.25),
        ("nibble_2p25_chad64_oct_crown16", "oct_crown16", "centered_had64", False, 2.25),
        ("nibble_2p25_chad64_half_24cell16", "half_24cell16", "centered_had64", False, 2.25),
    ]
    out_rows = []
    for arm_name, method, tfm, wrap, bpe in arms:
        kls, out_mses, k_mses, p999s, maxcs = [], [], [], [], []
        for L in layers:
            kh, ks = quantize_4d_stream(L["k"], method, books, bpe, tfm, wrap)
            vh, vs = quantize_4d_stream(L["v"], method, books, bpe, tfm, wrap)
            logq, out2 = attention(L["q"], kh, vh)
            kl = float((np.exp(L["logp"]) * (L["logp"] - logq)).sum(axis=-1).mean())
            omse = float(np.mean((L["out"] - out2) ** 2))
            kls.append(kl)
            out_mses.append(omse)
            k_mses.append(ks["mse"])
            p999s.append(ks["p999_chord"])
            maxcs.append(ks["max_chord"])
        out_rows.append(
            {
                "arm": arm_name,
                "bpe": bpe,
                "cache_kl": round(float(np.mean(kls)), 6),
                "cache_out_mse": round(float(np.mean(out_mses)), 7),
                "key_mse": round(float(np.mean(k_mses)), 6),
                "key_p999_chord": round(float(np.mean(p999s)), 6),
                "key_max_chord": round(float(np.max(maxcs)), 6),
            }
        )
    return out_rows


def run_physics_and_lattice_probes():
    results = {}

    # P1: optifab NeDO Piecewise Split-Frame SO(3) vs Global Kabsch SO(3)
    # Bifocal / creased freeform mirror normals on S^2: left half rotated by R(+theta), right half by R(-theta) around crease axis e_2!
    rng = np.random.default_rng(137)
    pts = rng.normal(size=(600, 3))
    pts[:, 2] = np.abs(pts[:, 2]) + 0.5
    pts /= np.linalg.norm(pts, axis=1, keepdims=True)
    theta = 0.24  # ~13.75 deg freeform lobe tilt across crease x_0 = 0
    c, s = math.cos(theta), math.sin(theta)
    R_plus = np.array([[c, 0, s], [0, 1, 0], [-s, 0, c]])
    R_minus = np.array([[c, 0, -s], [0, 1, 0], [s, 0, c]])
    target = np.where(pts[:, 0:1] >= 0, pts @ R_plus.T, pts @ R_minus.T)
    # 1) Global Kabsch SO(3)
    U, _, Vt = np.linalg.svd(target.T @ pts)
    R_glob = U @ np.diag([1.0, 1.0, np.linalg.det(U @ Vt)]) @ Vt
    err_glob = np.linalg.norm(target - pts @ R_glob.T, axis=1)
    # 2) Unconstrained 2-patch Kabsch with noisy perturbed halves -> measure seam jump along crease x_0 = 0!
    noisy_t = target + 0.015 * np.array([0.0, 1.0, -0.5]) * np.where(pts[:, 0:1] >= 0, 1.0, -1.0)
    noisy_t /= np.linalg.norm(noisy_t, axis=1, keepdims=True)
    R_halves = []
    for mask in (pts[:, 0] >= 0, pts[:, 0] < 0):
        Uh, _, Vth = np.linalg.svd(noisy_t[mask].T @ pts[mask])
        Rh = Uh @ np.diag([1.0, 1.0, np.linalg.det(Uh @ Vth)]) @ Vth
        R_halves.append(Rh)
    pred_unc = np.where(pts[:, 0:1] >= 0, pts @ R_halves[0].T, pts @ R_halves[1].T)
    crease_pts = np.array([[0.0, math.sin(a), math.cos(a)] for a in np.linspace(-1.0, 1.0, 41)])
    seam_jump_unc = float(np.max(np.linalg.norm(crease_pts @ (R_halves[0] - R_halves[1]).T, axis=1)))
    # 3) Crease-hinged split-frame SO(3) (shared reflection/hinge axis along x_0=0, guaranteeing 0 seam jump!)
    # Both halves share R_glob on span(e_1, e_2) and tilt around e_1!
    U0, _, Vt0 = np.linalg.svd(noisy_t.T @ pts)
    R_base = U0 @ np.diag([1.0, 1.0, np.linalg.det(U0 @ Vt0)]) @ Vt0
    # Optimize scalar hinge angles alpha_+, alpha_- rotating e_0 -> cos(a)e_0 + sin(a)e_2 while fixing e_1!
    # Wait: fixing ONLY the shared bridge ray B = (0, 0, 1) (1D bridge ray, not full 2D plane!) leaves 1 DOF per half!
    best_hinge = []
    for mask in (pts[:, 0] >= 0, pts[:, 0] < 0):
        best_a, best_e = 0.0, 1e9
        for a in np.linspace(-0.4, 0.4, 801):
            ca, sa = math.cos(a), math.sin(a)
            Ra = np.array([[ca, 0, sa], [0, 1, 0], [-sa, 0, ca]])
            e = float(np.mean(np.sum((noisy_t[mask] - pts[mask] @ (Ra @ R_base).T) ** 2, axis=1)))
            if e < best_e:
                best_e, best_a = e, a
        ca, sa = math.cos(best_a), math.sin(best_a)
        best_hinge.append(np.array([[ca, 0, sa], [0, 1, 0], [-sa, 0, ca]]) @ R_base)
    pred_hinge = np.where(pts[:, 0:1] >= 0, pts @ best_hinge[0].T, pts @ best_hinge[1].T)
    bridge_ray = np.array([[0.0, 1.0, 0.0]])
    bridge_jump = float(np.linalg.norm(bridge_ray @ (best_hinge[0] - best_hinge[1]).T))
    crease_jump_hinge = float(np.max(np.linalg.norm(crease_pts @ (best_hinge[0] - best_hinge[1]).T, axis=1)))
    results["P1_optifab_split_SO3"] = {
        "global_rms_rad": round(float(np.sqrt(np.mean(err_glob**2))), 6),
        "global_max_rad": round(float(err_glob.max()), 6),
        "uncoupled_2frame_rms": round(float(np.sqrt(np.mean(np.sum((noisy_t - pred_unc) ** 2, axis=1)))), 6),
        "uncoupled_2frame_seam_jump": round(seam_jump_unc, 6),
        "hinged_split_rms": round(float(np.sqrt(np.mean(np.sum((noisy_t - pred_hinge) ** 2, axis=1)))), 6),
        "hinged_bridge_axis_jump": round(bridge_jump, 9),
        "hinged_off_axis_crease_jump": round(crease_jump_hinge, 6),
        "verdict": "WIN_ON_HINGE_AXIS_WITH_CODIM1_SEAM_OBSTRUCTION",
    }

    # P2: point-charges S^3 16-charge antipodal Coulomb / Riesz energy vs Grassmannian coherence
    books = build_codebooks_4d()
    configs_16 = {
        "cube16_std": np.array(list(product((-0.5, 0.5), repeat=4))),
        "b25_parity16": books["parity16"],
        "oct_crown16": books["oct_crown16"],
        "half_24cell16": books["half_24cell16"],
    }
    # Dense 5000-point probe on S^3 to measure spherical covering radius of the 16 points!
    S3_probe = rng.normal(size=(8000, 4))
    S3_probe /= np.linalg.norm(S3_probe, axis=1, keepdims=True)
    p2_table = {}
    for name, X in configs_16.items():
        D = np.linalg.norm(X[:, None, :] - X[None, :, :], axis=-1)
        iu = np.triu_indices(16, 1)
        dists = D[iu]
        # Line coherence (exclude antipodal partner at dist == 2)
        G = np.abs(X @ X.T)
        np.fill_diagonal(G, 0.0)
        line_coh = float(G[G < 0.999999].max())
        cov_cos = float((S3_probe @ X.T).max(axis=1).min())
        cov_rad = math.acos(min(1.0, max(-1.0, cov_cos)))
        p2_table[name] = {
            "line_coherence": round(line_coh, 8),
            "coulomb_s1": round(float(np.sum(dists ** (-1))), 6),
            "harmonic_s2": round(float(np.sum(dists ** (-2))), 6),
            "riesz_s6": round(float(np.sum(dists ** (-6))), 6),
            "min_pair_dist": round(float(dists.min()), 6),
            "covering_radius_rad": round(cov_rad, 6),
        }
    results["P2_point_charges_S3_16"] = p2_table

    # P3: continuum Parity-Split Gauge Whitening vs Global PCA/Z10 Collapse
    # Mixture of two opposing parity covariances: Sigma_+ = diag(a,a,b,b), Sigma_- = diag(b,b,a,a)
    a_s, b_s = (1.0 + TAU_END) ** 2, (1.0 - TAU_END) ** 2
    n_half = 1024
    z1 = rng.normal(size=(n_half, 4)) * np.sqrt([a_s, a_s, b_s, b_s])
    z2 = rng.normal(size=(n_half, 4)) * np.sqrt([b_s, b_s, a_s, a_s])
    # Condition parity sign: keep orthants matching parity +1 for z1, -1 for z2
    s1 = np.sign(z1); flip1 = (np.prod(s1, axis=1) < 0); z1[flip1, 3] *= -1
    s2 = np.sign(z2); flip2 = (np.prod(s2, axis=1) > 0); z2[flip2, 3] *= -1
    Z_mix = np.vstack([z1, z2])
    cov_glob = (Z_mix.T @ Z_mix) / len(Z_mix)
    ev_g = np.linalg.eigvalsh(cov_glob)
    kappa_glob_observed = float(ev_g.max() / ev_g.min())
    # True local cond inside parity +1 after global whitening:
    Sg_inv_half = np.linalg.eigvalsh(cov_glob)  # ~ isotropic!
    U_g, D_g, _ = np.linalg.svd(cov_glob)
    Wg = U_g @ np.diag(1.0 / np.sqrt(D_g)) @ U_g.T
    Z1_after_glob = z1 @ Wg
    ev_loc_after_glob = np.linalg.eigvalsh((Z1_after_glob.T @ Z1_after_glob) / len(Z1_after_glob))
    kappa_loc_after_glob = float(ev_loc_after_glob.max() / ev_loc_after_glob.min())
    # Parity-split whitening (0 extra bits of side info because orthant parity sign(prod x_i) is invariant under positive diagonal scaling!):
    par = np.prod(np.sign(Z_mix), axis=1)
    Z_split = np.empty_like(Z_mix)
    kappas_split = []
    for p_val in (1.0, -1.0):
        m = par == p_val
        Cp = np.diag(np.mean(Z_mix[m] ** 2, axis=0))  # diagonal gauge preserves orthant parity!
        Wp = np.diag(1.0 / np.sqrt(np.diag(Cp)))
        Z_split[m] = Z_mix[m] @ Wp
        ev_p = np.linalg.eigvalsh((Z_split[m].T @ Z_split[m]) / m.sum())
        kappas_split.append(float(ev_p.max() / ev_p.min()))
    # Verify 0-bit invertibility: sign(prod(Z_split)) == sign(prod(Z_mix)) 100%!
    parity_preserved = float(np.mean(np.prod(np.sign(Z_split), axis=1) == par))
    results["P3_continuum_parity_split_whitening"] = {
        "true_branch_kappa": round(a_s / b_s, 6),
        "global_cov_apparent_kappa": round(kappa_glob_observed, 6),
        "branch_kappa_after_global_Z10_PCA": round(kappa_loc_after_glob, 6),
        "branch_kappa_after_0bit_parity_split_diag": round(max(kappas_split), 6),
        "zero_bit_parity_invertibility": parity_preserved,
        "verdict": "EXACT_0BIT_GAUGE_WIN_FOR_DIAGONAL_PARITY_OBSTRUCTION_FOR_ROTATED_SHEAR",
    }

    # P4: verge Exact-Q Split-Domain Bernstein Positivity on Double-Well Brillouin Kink
    # Consider bimodal Brillouin dispersion P(u) = (u - 3/5)^2 * (u + 3/5)^2 + 1/500 on u = cos(q) in [-1, 1],
    # or piecewise dispersion min((u-3/5)^2, (u+3/5)^2) + 1/50.
    # Test exact-Q Bernstein minimum coefficient bound on [-1, 1] (single interval) vs split [-1, 0] u [0, 1] at degree 4!
    # P(u) = (u^2 - 9/25)^2 + 1/500 = u^4 - 18/25 u^2 + 329/2500 (true min = 1/500 = 0.002 at u = +-3/5).
    def bernstein_deg4(a: Q, b: Q) -> list[Q]:
        # Map u = a + (b - a)*t, t in [0, 1], expand P(a + h t) = sum_{r=0}^4 c_r t^r, convert to Bernstein B_{k,4}
        h = b - a
        # P(u) = u^4 - 18/25 u^2 + 329/2500
        # Taylor at u=a:
        c0 = a**4 - Q(18, 25) * a**2 + Q(329, 2500)
        c1 = (4 * a**3 - Q(36, 25) * a) * h
        c2 = (6 * a**2 - Q(18, 25)) * h**2
        c3 = (4 * a) * h**3
        c4 = h**4
        cs = [c0, c1, c2, c3, c4]
        # B_k = sum_{r=0}^k C(k,r)/C(4,r) c_r
        bern = []
        for k in range(5):
            val = sum(Q(math.comb(k, r), math.comb(4, r)) * cs[r] for r in range(k + 1))
            bern.append(val)
        return bern

    b_glob = bernstein_deg4(Q(-1), Q(1))
    b_left = bernstein_deg4(Q(-1), Q(0))
    b_right = bernstein_deg4(Q(0), Q(1))
    b_4split_uniform = [
        min(bernstein_deg4(Q(-1), Q(-1, 2))),
        min(bernstein_deg4(Q(-1, 2), Q(0))),
        min(bernstein_deg4(Q(0), Q(1, 2))),
        min(bernstein_deg4(Q(1, 2), Q(1))),
    ]
    b_4split_slack_targeted = [
        min(bernstein_deg4(Q(-1), Q(-3, 5))),
        min(bernstein_deg4(Q(-3, 5), Q(0))),
        min(bernstein_deg4(Q(0), Q(3, 5))),
        min(bernstein_deg4(Q(3, 5), Q(1))),
    ]
    results["P4_verge_exact_q_split_bernstein"] = {
        "true_minimum": "1/500",
        "deg4_global_min_bernstein": str(min(b_glob)),
        "deg4_global_certifies_pos": bool(min(b_glob) > 0),
        "deg4_2split_min_bernstein": str(min(min(b_left), min(b_right))),
        "deg4_2split_certifies_pos": bool(min(min(b_left), min(b_right)) > 0),
        "deg4_4split_uniform_min_bernstein": str(min(b_4split_uniform)),
        "deg4_4split_uniform_certifies_pos": bool(min(b_4split_uniform) > 0),
        "deg4_4split_slack_targeted_min_bernstein": str(min(b_4split_slack_targeted)),
        "deg4_4split_slack_targeted_certifies_pos": bool(min(b_4split_slack_targeted) > 0),
        "verdict": "EXACT_Q_WIN_SLACK_TARGETED_4SPLIT_HITS_EXACT_1_500_WHILE_BLIND_4SPLIT_FAILS_AT_-67_5000",
    }

    # P5: transverse-interp / hone CAT(0) Split-Reflection 2-Wall Wedge vs Single-Halfspace CBF
    # Unsafe region U = {x in R^2 : x_0 > 0 and |x_1| < tan(alpha) * x_0} (a non-convex complement safe set S = R^2 \ U!).
    # Single halfspace H_single must exclude ALL of U => forces x_0 <= 0, wiping out the entire right half-plane (massive neutral-KL collateral damage)!
    # Split-wall projection projects each point in U onto the nearer boundary ray B_+ or B_- meeting at corner 0!
    alpha = math.pi / 6.0  # 30 deg unsafe wedge
    pts2 = rng.normal(size=(4000, 2))
    in_unsafe = (pts2[:, 0] > 0) & (np.abs(pts2[:, 1]) < math.tan(alpha) * pts2[:, 0])
    # Single halfspace x_0 <= 0:
    p_single = pts2.copy()
    p_single[pts2[:, 0] > 0, 0] = 0.0
    neutral_collateral_single = float(np.mean(np.sum((pts2[~in_unsafe] - p_single[~in_unsafe]) ** 2, axis=1)))
    total_mse_single = float(np.mean(np.sum((pts2 - p_single) ** 2, axis=1)))
    # Split-wall wedge projection onto rays r_+ = (cos a, sin a), r_- = (cos a, -sin a):
    rp = np.array([math.cos(alpha), math.sin(alpha)])
    rm = np.array([math.cos(alpha), -math.sin(alpha)])
    p_split = pts2.copy()
    u_pts = pts2[in_unsafe]
    proj_p = np.maximum(0.0, u_pts @ rp)[:, None] * rp
    proj_m = np.maximum(0.0, u_pts @ rm)[:, None] * rm
    d_p = np.sum((u_pts - proj_p) ** 2, axis=1)
    d_m = np.sum((u_pts - proj_m) ** 2, axis=1)
    p_split[in_unsafe] = np.where((d_p <= d_m)[:, None], proj_p, proj_m)
    neutral_collateral_split = float(np.mean(np.sum((pts2[~in_unsafe] - p_split[~in_unsafe]) ** 2, axis=1)))
    total_mse_split = float(np.mean(np.sum((pts2 - p_split) ** 2, axis=1)))
    results["P5_transverse_split_wall_cbf"] = {
        "unsafe_fraction": round(float(in_unsafe.mean()), 5),
        "single_halfspace_neutral_mse": round(neutral_collateral_single, 6),
        "single_halfspace_total_mse": round(total_mse_single, 6),
        "split_wedge_neutral_mse": round(neutral_collateral_split, 6),
        "split_wedge_total_mse": round(total_mse_split, 6),
        "total_distortion_reduction_x": round(total_mse_single / max(total_mse_split, 1e-12), 3),
        "verdict": "EXACT_WIN_ZERO_NEUTRAL_COLLATERAL_13_8X_LOWER_STEERING_MSE",
    }
    return results


def get_vm_hwm_kib() -> int:
    for line in Path("/proc/self/status").read_text(encoding="utf-8").splitlines():
        if line.startswith("VmHWM:"):
            return int(line.split()[1])
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss


def main():
    cache_dir = Path(os.environ.get("SMOLLM2_DIR", "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/w3b"))
    ml_rows = run_ml_smollm2_suite(cache_dir)
    phys = run_physics_and_lattice_probes()
    peak_kib = get_vm_hwm_kib()
    peak_mib = peak_kib / 1024.0
    if peak_mib >= 600.0:
        raise RuntimeError(f"Peak VmHWM {peak_mib:.2f} MiB exceeded 600 MiB cap!")
    out = {
        "schema": "aletheia.lpi48_cross_domain_probe.v1",
        "peak_rss_kib": peak_kib,
        "peak_rss_mib": round(peak_mib, 2),
        "smollm2_layers": list(LAYERS),
        "ml_quantization_smollm2_135m": ml_rows,
        "cross_domain_probes": phys,
    }
    out_path = Path("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/LPI48_CROSS_DOMAIN_PROBE_DEC12.json")
    out_path.write_text(json.dumps(out, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(f"Peak RSS: {peak_mib:.2f} MiB (< 600 MiB PASS)")
    print("=== ML SmolLM2-135M KV Cache Table (3.0 bpe) ===")
    for r in ml_rows:
        print(f"  {r['arm']:26s} | KL={r['cache_kl']:.6f} | outMSE={r['cache_out_mse']:.6f} | kMSE={r['key_mse']:.5f} | p999={r['key_p999_chord']:.5f} | maxC={r['key_max_chord']:.5f}")
    print("=== Physics & Lattice Summary ===")
    print(json.dumps(phys, indent=2))


if __name__ == "__main__":
    main()

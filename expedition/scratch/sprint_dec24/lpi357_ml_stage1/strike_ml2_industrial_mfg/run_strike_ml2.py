#!/usr/bin/env python3
"""LPI-357 Strike ML-2: industrial/manufacturing quantization operators on REAL
cached open-weight tensors (CPU-only, zero GPU, zero downloads).

Preregistered Stage-1 protocol (see BRIEF_STRIKE_ML2_INDUSTRIAL_MFG.md):
  SEEDS = (101, 202, 303, 404, 505); group size 64 along input dim; symmetric
  per-(row,group) absmax grid, qmax = 2^(bits-1)-1, scales FIXED from the
  original tensor for every method (matched bit budget: bits + 16/64 bpw).

  2A Controlled Implosion: sensitivity-ordered block rounding; after each block
     is rounded, its protected-direction error E_j V_j is exactly cancelled by a
     minimum-norm update on the remaining working-copy columns that lies in the
     span of V_R (protected rows), so feedback has zero component on unprotected
     input directions: dA_R = -E_j V_j (V_R^T V_R + ridge I)^-1 V_R^T.
     Baselines: simultaneous RTN, random-order implosion (matched-compute null),
     textbook column-wise GPTQ (Hessian from calibration, seed 101 only,
     secondary reference; the gate compares RTN and random-order only).
     Protected basis V = top-16 right singular vectors of W (data-free).
     Calibration model: X = 3*Z[:, :16] @ V.T + 0.5*Z (anisotropic, seeded);
     held-out draw seed+1000; scrambled null = column-permuted X (seed+2000).
     KG-ML2A (primary fixture: Inkling router, W3 and W4): protected drift AND
     router top-8 flip reduced >=30% vs RTN and >=15% vs random-order, with
     unprotected Frobenius and held-out KL <= 1.05x RTN.

  2B Schroeder prime-width QRD: Q_p = DHT_p diag(chi_p), DHT the real orthogonal
     Hartley matrix (cas kernel, orthogonal for ANY width), chi_p the Legendre
     sign sequence (chi(0)=+1): the real +-1 phase form of Schroeder's QRD.
     Mixed-radix Kronecker factorization covers real non-2^k dims exactly
     (2304=2^8*3^2, 2560=2^9*5, 3072=2^10*3, 10240=2^11*5): zero padding.
     Baselines: identity, zero-padded FWHT (stores next-2^k entries), Haar
     (primes <=257 only, memory cap). KG-ML2B: zero padding on non-2^k widths,
     mean W3/W4 MSE reduction vs identity >=20%, mean QRD MSE <= mean FWHT MSE.

  2C layer-rotation interleaving: Givens pair-rotation of each layer's input
     space by l*theta before W3 rounding, inverse-rotated after; linear stack
     with RMS renormalization (proxy, no learned gammas). KG-ML2C part 1:
     67 deg AND golden angle beat ALL rational controls (0, 90, 60 deg) on
     worst-case depth amplification max_l ||e_l||/||e_{l-1}|| in >=4/5 seeds.
     Part 2: SIMP p=1->2->3 continuation with Helmholtz (r^2=1, 3 Jacobi iters,
     eta=0.5) 2:4 masks vs one-shot magnitude 2:4 at 50% sparsity; >=10% mean
     held-out multi-layer output MSE reduction.

  2D two-pass roughing/finishing: W3 base (scale s=amax/3) + 1-bit residual sign
     at DERIVED scale s/4 (zero extra stored bits; exactly 4+16/64 bpw, same as
     single-pass W4). Stoney bilateral balancing: residual-sign flips only
     (bit-preserving, <=2% of entries) on BOTH paired projections, cancelling
     output mean then skew drift (M_net -> 0). KG-ML2D: mean-shift <=0.75x
     single-pass (mean over seeds) AND beats unpaired two-pass in >=4/5 seeds.

Determinism: single-threaded BLAS, seeded default_rng only, float64 for 2A/2B,
float32 for 2C/2D stacks. results_ml2.json + stdout are parity artifacts
(byte-identical across -I -B / -I -O -B / -I -B -W error). Latency/RSS/wall go
to run_meta.json (non-parity). Zero bare asserts (AST self-audit at startup).
"""
import os

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_v] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

import ast
import gc
import hashlib
import json
import resource
import struct
import sys
import time

import numpy as np

WORKDIR = os.path.dirname(os.path.abspath(__file__))
HUB = "[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub"
SNAPS = {
    "inkling": (HUB + "/models--thinkingmachines--Inkling-2-Mini/snapshots/"
                "c9d028302cd0f035fdf8e7e91f089a4ce94d2195"),
    "dory": (HUB + "/models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/"
             "snapshots/d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be"),
    "gemma": (HUB + "/models--google--gemma-4-E4B-it/snapshots/"
              "4ecc2ba63bcac23ba4a767fc87025b1450f84c9c"),
}
FILES = {
    "inkling": "model-00001-of-00001.safetensors",
    "dory": "model-00001-of-00002.safetensors",
    "gemma": "model.safetensors",
}
SEEDS = (101, 202, 303, 404, 505)
GROUP = 64
R_PROT = 16
N_CALIB = 512
N_STACK = 256
HDR_CACHE = {}
META = {"latency_s": {}, "fixture_sha256": {}}


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def self_audit():
    with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
        tree = ast.parse(fh.read())
    for node in ast.walk(tree):
        if isinstance(node, ast.Assert):
            raise RuntimeError("bare assert found at line %d" % node.lineno)


def mem_available_kib():
    with open("/proc/meminfo", "r", encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("MemAvailable:"):
                return int(line.split()[1])
    raise RuntimeError("MemAvailable not found")


def peak_rss_mib():
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024.0


def header_of(path):
    if path not in HDR_CACHE:
        with open(path, "rb") as fh:
            n = struct.unpack("<Q", fh.read(8))[0]
            hdr = json.loads(fh.read(n))
        hdr.pop("__metadata__", None)
        HDR_CACHE[path] = (hdr, 8 + n)
    return HDR_CACHE[path]


def load_tensor(model, name, rows=None, cols=None, dtype=np.float64):
    """mmap the shard, copy ONLY the requested slice, bf16 -> f32 -> dtype."""
    path = os.path.join(SNAPS[model], FILES[model])
    hdr, base = header_of(path)
    if name not in hdr:
        raise RuntimeError("tensor %s missing in %s" % (name, path))
    info = hdr[name]
    shape = info["shape"]
    o0, o1 = info["data_offsets"]
    if len(shape) == 1:
        mm = np.memmap(path, dtype=np.uint8, mode="r", offset=base + o0,
                       shape=(o1 - o0,))
        raw = np.array(mm, dtype=np.uint8)
        if info["dtype"] == "BF16":
            require(o0 % 2 == 0, "unaligned bf16 offset")
            u16 = raw.view(np.uint16)
            out = (u16.astype(np.uint32) << 16).view(np.float32)
        elif info["dtype"] == "F32":
            out = raw.view(np.float32)
        else:
            raise RuntimeError("unsupported dtype " + info["dtype"])
        out = np.array(out, dtype=dtype)
    elif len(shape) == 2:
        require(info["dtype"] == "BF16", "2D fixture must be BF16")
        require(o0 % 2 == 0, "unaligned bf16 offset")
        r, c = shape
        mm = np.memmap(path, dtype=np.uint16, mode="r", offset=base + o0,
                       shape=(r, c))
        rsl = slice(0, r) if rows is None else slice(*rows)
        csl = slice(0, c) if cols is None else slice(*cols)
        u16 = np.array(mm[rsl, csl], dtype=np.uint16)
        out = np.array((u16.astype(np.uint32) << 16).view(np.float32),
                       dtype=dtype)
        raw = u16.tobytes()
    else:
        raise RuntimeError("unsupported rank")
    key = "%s/%s%s%s" % (model, name, rows or "", cols or "")
    META["fixture_sha256"][key] = hashlib.sha256(raw).hexdigest()
    return out


def grid_scales(W, bits, group):
    qmax = (1 << (bits - 1)) - 1
    m, n = W.shape
    require(n % group == 0, "input dim not divisible by group")
    Wg = W.reshape(m, n // group, group)
    amax = np.abs(Wg).max(axis=2, keepdims=True)
    scale = np.where(amax > 0, amax / qmax, np.ones_like(amax))
    return scale, qmax


def rtn(W, bits, group=GROUP):
    scale, qmax = grid_scales(W, bits, group)
    m, n = W.shape
    Wg = W.reshape(m, n // group, group)
    q = np.clip(np.rint(Wg / scale), -qmax, qmax)
    return (q * scale).reshape(m, n)


def protected_basis(W, r=R_PROT):
    m, n = W.shape
    if m <= n:
        G = W @ W.T
        w, U = np.linalg.eigh(G)
        k = min(r, m)
        w, U = w[-k:], U[:, -k:]
        require(float(w[0]) > 1e-12, "degenerate protected spectrum")
        V = W.T @ U / np.sqrt(w)[None, :]
    else:
        G = W.T @ W
        w, V = np.linalg.eigh(G)
        k = min(r, n)
        V = V[:, -k:]
    Q, _ = np.linalg.qr(V)
    return np.ascontiguousarray(Q)


def implosion(W, V, bits, order, ridge=1e-8):
    m, n = W.shape
    B = GROUP
    nb = n // B
    r = V.shape[1]
    scale, qmax = grid_scales(W, bits, B)
    A = W.copy()
    Q = np.empty_like(W)
    eye = np.eye(r)
    for pos, b in enumerate(order):
        sl = slice(b * B, (b + 1) * B)
        s = scale[:, b:b + 1, 0]
        q = np.clip(np.rint(A[:, sl] / s), -qmax, qmax)
        Q[:, sl] = q * s
        E = A[:, sl] - Q[:, sl]
        rem = order[pos + 1:]
        if len(rem) * B >= 2 * r:
            Ridx = np.concatenate([np.arange(bb * B, (bb + 1) * B)
                                   for bb in rem])
            Vr = V[Ridx, :]
            Gm = Vr.T @ Vr + ridge * eye
            Bc = -np.linalg.solve(Gm, (E @ V[sl, :]).T).T
            A[:, Ridx] += Bc @ Vr.T
    return Q


def cholesky_inv(H):
    L = np.linalg.cholesky(H)
    Li = np.linalg.solve(L, np.eye(H.shape[0]))
    return Li.T @ Li


def gptq(W, X, bits, damp=0.01):
    m, n = W.shape
    H = X.T @ X / X.shape[0]
    d = float(np.mean(np.diag(H)))
    require(d > 0, "degenerate calibration covariance")
    H = H + damp * d * np.eye(n)
    Hinv = cholesky_inv(H)
    scale, qmax = grid_scales(W, bits, GROUP)
    A = W.copy()
    Q = np.empty_like(W)
    for j in range(n):
        s = scale[:, j // GROUP]
        q = np.clip(np.rint(A[:, j] / s), -qmax, qmax)
        Q[:, j] = q * s
        e = (A[:, j] - Q[:, j]) / Hinv[j, j]
        if j + 1 < n:
            A[:, j + 1:] -= e[:, None] * Hinv[j, j + 1:][None, :]
    return Q


def softmax_kl(Y, Yq):
    def logsm(Z):
        mx = Z.max(axis=1, keepdims=True)
        e = Z - mx
        return e - np.log(np.exp(e).sum(axis=1, keepdims=True))
    lp, lq = logsm(Y), logsm(Yq)
    p = np.exp(lp)
    return float(np.mean(np.sum(p * (lp - lq), axis=1)))


def metrics_2a(W, Q, V, X, topk=None, bias=None):
    D = Q - W
    WV = W @ V
    DV = D @ V
    pn = float(np.linalg.norm(WV))
    require(pn > 0, "zero protected energy")
    Wperp = W - WV @ V.T
    Dperp = D - DV @ V.T
    upn = float(np.linalg.norm(Wperp))
    require(upn > 0, "zero unprotected energy")
    Y = X @ W.T
    Yq = X @ Q.T
    yn = float(np.sum(Y * Y))
    require(yn > 0, "zero output energy")
    out = {
        "prot_drift": float(np.linalg.norm(DV)) / pn,
        "unprot_drift": float(np.linalg.norm(Dperp)) / upn,
        "out_relmse": float(np.sum((Yq - Y) ** 2)) / yn,
        "out_kl": softmax_kl(Y, Yq),
    }
    if topk is not None:
        b = 0.0 if bias is None else bias[None, :]
        t1 = np.argsort(Y + b, axis=1)[:, -topk:]
        t2 = np.argsort(Yq + b, axis=1)[:, -topk:]
        s1 = np.sort(t1, axis=1)
        s2 = np.sort(t2, axis=1)
        out["flip_rate"] = float(np.mean(np.any(s1 != s2, axis=1)))
    return out


def calib_draw(rng, V, n_tok, dtype=np.float64):
    r = V.shape[1]
    Z = rng.standard_normal((n_tok, V.shape[0]))
    X = 3.0 * (Z[:, :r] @ V.T) + 0.5 * Z
    return np.ascontiguousarray(X, dtype=dtype)


def timed(tag, fn, *a, **kw):
    t0 = time.perf_counter()
    out = fn(*a, **kw)
    dt = time.perf_counter() - t0
    META["latency_s"].setdefault(tag, []).append(dt)
    return out


def exp2a():
    fixtures = [
        ("inkling_router_L0", "inkling", "model.llm.layers.0.mlp.gate.weight",
         None, None, 8, "model.llm.layers.0.mlp.gate.bias"),
        ("gemma_qproj_L0", "gemma",
         "model.language_model.layers.0.self_attn.q_proj.weight",
         None, None, None, None),
        ("dory_up_L1_slice", "dory", "model.layers.1.mixer.up_proj.weight",
         (0, 1024), None, None, None),
    ]
    results = {}
    for fname, model, tname, rows, cols, topk, bname in fixtures:
        W = load_tensor(model, tname, rows=rows, cols=cols, dtype=np.float64)
        V = protected_basis(W)
        bias = None if bname is None else load_tensor(model, bname)
        nb = W.shape[1] // GROUP
        sens = np.array([np.linalg.norm(W[:, b * GROUP:(b + 1) * GROUP]
                                        @ V[b * GROUP:(b + 1) * GROUP, :])
                         for b in range(nb)])
        order_sens = np.argsort(-sens, kind="stable")
        per_seed = {k: [] for k in
                    ("rtn", "implosion", "random_order", "gptq")}
        ho_seed = {k: [] for k in ("rtn", "implosion", "random_order")}
        null_seed = {k: [] for k in ("rtn", "implosion")}
        for bits in (3, 4):
            for seed in SEEDS:
                rng = np.random.default_rng(seed)
                X = calib_draw(rng, V, N_CALIB)
                Xho = calib_draw(np.random.default_rng(seed + 1000), V,
                                 N_CALIB)
                perm = np.random.default_rng(seed + 2000).permutation(
                    W.shape[1])
                order_rand = np.random.default_rng(seed + 3000).permutation(nb)
                Qs = {}
                Qs["rtn"] = timed("2a_rtn", rtn, W, bits)
                Qs["implosion"] = timed("2a_implosion", implosion, W, V, bits,
                                        order_sens)
                Qs["random_order"] = timed("2a_random_order", implosion, W, V,
                                           bits, order_rand)
                if seed == SEEDS[0]:
                    Qs["gptq"] = timed("2a_gptq", gptq, W, X, bits)
                for k, Q in Qs.items():
                    per_seed[k].append(metrics_2a(W, Q, V, X, topk, bias))
                    if k in ho_seed:
                        ho_seed[k].append(metrics_2a(W, Q, V, Xho, topk, bias))
                if bits == 4:
                    for k in ("rtn", "implosion"):
                        null_seed[k].append(metrics_2a(
                            W, Qs[k], V, X[:, perm], topk, bias))
            agg = {}
            for k, lst in per_seed.items():
                agg[k] = {m: float(np.mean([d[m] for d in lst]))
                          for m in lst[0]}
            for k, lst in ho_seed.items():
                agg[k + "_ho"] = {m: float(np.mean([d[m] for d in lst]))
                                  for m in lst[0]}
            if bits == 4:
                for k, lst in null_seed.items():
                    agg[k + "_scrambled_null"] = {
                        m: float(np.mean([d[m] for d in lst]))
                        for m in lst[0]}
            results.setdefault(fname, {})[str(bits)] = agg
        results[fname]["spec"] = {
            "model": model, "tensor": tname, "shape": list(W.shape),
            "slice_rows": rows, "topk": topk, "r_prot": V.shape[1],
        }
        del W, V, bias
        gc.collect()
    prim = results["inkling_router_L0"]
    gate = {}
    for bits in ("3", "4"):
        a = prim[bits]
        red_rtn_prot = 1.0 - a["implosion"]["prot_drift"] / a["rtn"]["prot_drift"]
        red_rand_prot = (1.0 - a["implosion"]["prot_drift"]
                         / a["random_order"]["prot_drift"])
        red_rtn_flip = 1.0 - a["implosion"]["flip_rate"] / max(
            a["rtn"]["flip_rate"], 1e-12)
        red_rand_flip = 1.0 - a["implosion"]["flip_rate"] / max(
            a["random_order"]["flip_rate"], 1e-12)
        reg_frob = a["implosion_ho"]["out_relmse"] / max(
            a["rtn_ho"]["out_relmse"], 1e-12)
        reg_kl = a["implosion_ho"]["out_kl"] / max(a["rtn_ho"]["out_kl"], 1e-12)
        ok = (red_rtn_prot >= 0.30 and red_rand_prot >= 0.15
              and red_rtn_flip >= 0.30 and red_rand_flip >= 0.15
              and reg_frob <= 1.05 and reg_kl <= 1.05)
        gate["w" + bits] = {
            "red_rtn_prot": red_rtn_prot, "red_rand_prot": red_rand_prot,
            "red_rtn_flip": red_rtn_flip, "red_rand_flip": red_rand_flip,
            "ho_frob_ratio_vs_rtn": reg_frob, "ho_kl_ratio_vs_rtn": reg_kl,
            "pass": bool(ok),
        }
    passed = all(g["pass"] for g in gate.values())
    verdict = "PROMOTE_TO_STAGE2" if passed else (
        "PARTIAL" if any(g["pass"] for g in gate.values()) else "FALSIFIED")
    return {"fixtures": results, "gate": gate, "verdict": verdict}


def legendre_signs(p):
    chi = np.ones(p)
    for n in range(1, p):
        if pow(n, (p - 1) // 2, p) != 1:
            chi[n] = -1.0
    return chi


def dht_matrix(p):
    n = np.arange(p)
    ang = 2.0 * np.pi * np.outer(n, n) / p
    return (np.cos(ang) + np.sin(ang)) / np.sqrt(p)


def qrd_prime(p):
    return dht_matrix(p) * legendre_signs(p)[None, :]


def factorize(n):
    fs = []
    d = 2
    while d * d <= n:
        while n % d == 0:
            fs.append(d)
            n //= d
        d += 1
    if n > 1:
        fs.append(n)
    return fs


def is_prime(p):
    if p < 2:
        return False
    d = 2
    while d * d <= p:
        if p % d == 0:
            return False
        d += 1
    return True


def mixed_apply(X, factors, inverse=False):
    """Kronecker of (DHT_p diag(chi_p)) applied along input axis, no padding."""
    out = X
    seq = list(reversed(factors)) if inverse else factors
    for p in seq:
        M = qrd_prime(p)
        if inverse:
            M = M.T
        lead = out.shape[0]
        rest = out.shape[1] // p
        t = out.reshape(lead, rest, p)
        out = (t @ M.T).reshape(lead, rest * p)
    return out


def fwht(X):
    a = X.copy()
    rows, n = a.shape
    h = 1
    while h < n:
        b = a.reshape(rows, n // (2 * h), 2, h)
        u = b[:, :, 0, :].copy()
        v = b[:, :, 1, :].copy()
        b[:, :, 0, :] = u + v
        b[:, :, 1, :] = u - v
        h *= 2
    return a / np.sqrt(n)


def next_pow2(n):
    k = 1
    while k < n:
        k *= 2
    return k


def crest_rows(X):
    rms = np.sqrt(np.mean(X * X, axis=1))
    require(bool(np.all(rms > 0)), "zero row in crest computation")
    return float(np.mean(np.max(np.abs(X), axis=1) / rms))


def quant_mse_cos(W, Q):
    mse = float(np.mean((Q - W) ** 2))
    wn = np.sqrt(np.sum(W * W, axis=1))
    qn = np.sqrt(np.sum(Q * Q, axis=1))
    den = wn * qn
    require(bool(np.all(den > 0)), "zero row in cosine computation")
    cos = float(np.mean(np.sum(W * Q, axis=1) / den))
    return mse, 1.0 - cos


def rotated_quant(W, fwd, inv, bits, group):
    Wr = fwd(W)
    Qr = rtn(Wr, bits, group)
    return inv(Qr)


def exp2b():
    out = {"primes": {}, "real_dims": {}}
    prime_src = [
        ("gemma_qproj", "gemma",
         "model.language_model.layers.0.self_attn.q_proj.weight", 64),
        ("inkling_router", "inkling", "model.llm.layers.0.mlp.gate.weight", 64),
    ]
    for p in (31, 61, 127, 257):
        Qp = qrd_prime(p)
        orth = float(np.linalg.norm(Qp.T @ Qp - np.eye(p)))
        require(orth < 1e-10, "QRD not orthogonal: %g" % orth)
        rng = np.random.default_rng(7000 + p)
        G = rng.standard_normal((p, p))
        Hq, Hr = np.linalg.qr(G)
        Hq = Hq * np.sign(np.diag(Hr))[None, :]
        pad = next_pow2(p)
        entry = {"orth_err": orth, "pad_fwht": pad,
                 "storage_ratio_fwht": pad / p, "storage_ratio_qrd": 1.0,
                 "sources": {}}
        x = rng.standard_normal(p)
        t0 = time.perf_counter()
        for _ in range(200):
            Qp @ x
        META["latency_s"]["2b_qrd_matvec_p%d" % p] = [
            (time.perf_counter() - t0) / 200.0]
        for sname, model, tname, nrows in prime_src:
            W = load_tensor(model, tname, rows=(0, nrows), cols=(0, p))
            crest0 = crest_rows(W)
            rec = {"crest_before": crest0}
            for bits in (3, 4):
                mse_id, cos_id = quant_mse_cos(W, rtn(W, bits, p))
                Wq = rotated_quant(W, lambda A: A @ Qp.T,
                                   lambda A: A @ Qp, bits, p)
                mse_q, cos_q = quant_mse_cos(W, Wq)
                Wpad = np.zeros((W.shape[0], pad))
                Wpad[:, :p] = W
                Qpad = fwht(Wpad)
                Qpad = rtn(Qpad, bits, pad)
                Qpad = fwht(Qpad)[:, :p]
                mse_h, cos_h = quant_mse_cos(W, Qpad)
                Wh = rotated_quant(W, lambda A: A @ Hq.T,
                                   lambda A: A @ Hq, bits, p)
                mse_ha, cos_ha = quant_mse_cos(W, Wh)
                rec["w%d" % bits] = {
                    "mse_identity": mse_id, "cos_identity": cos_id,
                    "mse_qrd": mse_q, "cos_qrd": cos_q,
                    "mse_fwht_padded": mse_h, "cos_fwht_padded": cos_h,
                    "mse_haar": mse_ha, "cos_haar": cos_ha,
                }
            rec["crest_qrd"] = crest_rows(W @ Qp.T)
            entry["sources"][sname] = rec
            del W
        out["primes"][str(p)] = entry
    dim_src = [
        ("inkling_router_2304", "inkling",
         "model.llm.layers.0.mlp.gate.weight", None),
        ("gemma_qproj_2560", "gemma",
         "model.language_model.layers.0.self_attn.q_proj.weight", (0, 256)),
        ("dory_up_3072", "dory", "model.layers.1.mixer.up_proj.weight",
         (0, 256)),
        ("gemma_gate_10240", "gemma",
         "model.language_model.layers.0.mlp.gate_proj.weight", (0, 128)),
    ]
    for dname, model, tname, rows in dim_src:
        W = load_tensor(model, tname, rows=rows)
        dim = W.shape[1]
        fs = factorize(dim)
        require(all(is_prime(f) for f in fs), "non-prime factor")
        require(int(np.prod(fs)) == dim, "factorization mismatch")
        rt = mixed_apply(mixed_apply(W, fs), fs, inverse=True)
        rt_err = float(np.max(np.abs(rt - W)))
        require(rt_err < 1e-9 * max(1.0, float(np.max(np.abs(W)))),
                "mixed-radix QRD roundtrip error %g" % rt_err)
        pad = next_pow2(dim)
        crest0 = crest_rows(W)
        rec = {"dim": dim, "factors": fs, "pad_fwht": pad,
               "storage_ratio_fwht": pad / dim, "storage_ratio_qrd": 1.0,
               "crest_before": crest0,
               "crest_qrd": crest_rows(mixed_apply(W, fs))}
        for bits in (3, 4):
            mse_id, cos_id = quant_mse_cos(W, rtn(W, bits, GROUP))
            Wq = rotated_quant(W, lambda A: mixed_apply(A, fs),
                               lambda A: mixed_apply(A, fs, inverse=True),
                               bits, GROUP)
            mse_q, cos_q = quant_mse_cos(W, Wq)
            Wpad = np.zeros((W.shape[0], pad))
            Wpad[:, :dim] = W
            Qpad = fwht(Wpad)
            Qpad = rtn(Qpad, bits, GROUP)
            Qpad = fwht(Qpad)[:, :dim]
            mse_h, cos_h = quant_mse_cos(W, Qpad)
            rec["w%d" % bits] = {
                "mse_identity": mse_id, "cos_identity": cos_id,
                "mse_qrd": mse_q, "cos_qrd": cos_q,
                "mse_fwht_padded": mse_h, "cos_fwht_padded": cos_h,
            }
        t0 = time.perf_counter()
        for _ in range(20):
            mixed_apply(W, fs)
        META["latency_s"]["2b_qrd_apply_%s" % dname] = [
            (time.perf_counter() - t0) / 20.0]
        out["real_dims"][dname] = rec
        del W
        gc.collect()
    gains = {b: [] for b in ("3", "4")}
    vs_h = {b: [] for b in ("3", "4")}
    pad_ok = True
    for grp in ("primes", "real_dims"):
        for key, rec in out[grp].items():
            srcs = rec["sources"] if grp == "primes" else {key: rec}
            for sname, r in srcs.items():
                if r.get("storage_ratio_qrd", 1.0) != 1.0:
                    pad_ok = False
                for b in ("3", "4"):
                    e = r["w" + b]
                    gains[b].append(1.0 - e["mse_qrd"] / e["mse_identity"])
                    vs_h[b].append(e["mse_qrd"] / e["mse_fwht_padded"])
    gate = {
        "zero_padding_nonpow2": bool(pad_ok),
        "mean_gain_vs_identity_w3": float(np.mean(gains["3"])),
        "mean_gain_vs_identity_w4": float(np.mean(gains["4"])),
        "min_gain_vs_identity": float(min(gains["3"] + gains["4"])),
        "mean_qrd_over_fwht_w3": float(np.mean(vs_h["3"])),
        "mean_qrd_over_fwht_w4": float(np.mean(vs_h["4"])),
    }
    ok_pad = gate["zero_padding_nonpow2"]
    ok_gain = (gate["mean_gain_vs_identity_w3"] >= 0.20
               and gate["mean_gain_vs_identity_w4"] >= 0.20)
    ok_h = (gate["mean_qrd_over_fwht_w3"] <= 1.0
            and gate["mean_qrd_over_fwht_w4"] <= 1.0)
    gate["pass"] = bool(ok_pad and ok_gain and ok_h)
    verdict = ("PROMOTE_TO_STAGE2" if gate["pass"] else
               "PARTIAL" if (ok_pad and (ok_gain or ok_h)) else "FALSIFIED")
    out["gate"] = gate
    out["verdict"] = verdict
    return out


def givens_rotate(W, theta, inverse=False):
    c, s = np.cos(theta), np.sin(theta)
    if inverse:
        s = -s
    m, n = W.shape
    t = W.reshape(m, n // 2, 2)
    a = t[:, :, 0].copy()
    b = t[:, :, 1].copy()
    out = np.empty_like(t)
    out[:, :, 0] = c * a + s * b
    out[:, :, 1] = -s * a + c * b
    return out.reshape(m, n)


def rmsnorm(h):
    return h / np.sqrt(np.mean(h * h, axis=1, keepdims=True) + 1e-6)


def stack_forward(mats, X):
    h = rmsnorm(X)
    hs = [h]
    for W in mats:
        h = rmsnorm(h @ W.T)
        hs.append(h)
    return hs


def helmholtz(rho, r2=1.0, iters=3):
    t = rho.copy()
    for _ in range(iters):
        p = np.pad(t, 1, mode="edge")
        nb = (p[:-2, 1:-1] + p[2:, 1:-1] + p[1:-1, :-2] + p[1:-1, 2:])
        t = (rho + r2 * nb) / (1.0 + 4.0 * r2)
    return t


def top2_mask(score):
    m, ng, four = score.shape
    idx = np.argpartition(-score, 1, axis=2)[:, :, :2]
    mask = np.zeros_like(score)
    np.put_along_axis(mask, idx, 1.0, axis=2)
    return mask


def simp_mask(W):
    m, n = W.shape
    g = np.abs(W).reshape(m, n // 4, 4)
    rho = g / (g.max(axis=2, keepdims=True) + 1e-12)
    mask = None
    for p in (1, 2, 3):
        tf = helmholtz(rho.reshape(m, n)).reshape(m, n // 4, 4)
        score = (tf ** p) * g
        mask = top2_mask(score)
        rho = 0.5 * rho + 0.5 * mask
    return mask.reshape(m, n)


def oneshot_mask(W):
    m, n = W.shape
    return top2_mask(np.abs(W).reshape(m, n // 4, 4)).reshape(m, n)


def exp2c():
    names = [
        "model.language_model.layers.0.self_attn.q_proj.weight",
        "model.language_model.layers.0.self_attn.o_proj.weight",
        "model.language_model.layers.1.self_attn.q_proj.weight",
        "model.language_model.layers.1.self_attn.o_proj.weight",
        "model.language_model.layers.2.self_attn.q_proj.weight",
    ]
    mats = [load_tensor("gemma", t, dtype=np.float32) for t in names]
    dim0 = mats[0].shape[1]
    phi_gold = (1.0 + np.sqrt(5.0)) / 2.0
    angles = {"deg0": 0.0, "deg90": 90.0, "deg60": 60.0,
              "deg67": 67.0, "golden": 360.0 / phi_gold ** 2}
    seeds_out = []
    for seed in SEEDS:
        rng = np.random.default_rng(seed)
        X = np.ascontiguousarray(rng.standard_normal((N_STACK, dim0)),
                                 dtype=np.float32)
        fp = stack_forward(mats, X)
        rec = {}
        for aname, deg in angles.items():
            qmats = []
            for l, W in enumerate(mats):
                th = np.deg2rad(deg * l)
                Wr = givens_rotate(W, th)
                Q = rtn(Wr, 3, GROUP)
                qmats.append(givens_rotate(Q, th, inverse=True))
            hs = stack_forward(qmats, X)
            errs = [float(np.linalg.norm(hs[i] - fp[i]))
                    for i in range(len(mats) + 1)]
            amps = [errs[i] / max(errs[i - 1], 1e-30)
                    for i in range(2, len(errs))]
            fn = float(np.sum(fp[-1] * fp[-1]))
            rec[aname] = {"worst_amp": float(max(amps)),
                          "final_relmse": errs[-1] ** 2 / fn}
        th_rand = np.random.default_rng(seed + 4000).uniform(
            0.0, 180.0, size=len(mats))
        qmats = []
        for l, W in enumerate(mats):
            th = np.deg2rad(th_rand[l])
            Q = rtn(givens_rotate(W, th), 3, GROUP)
            qmats.append(givens_rotate(Q, th, inverse=True))
        hs = stack_forward(qmats, X)
        errs = [float(np.linalg.norm(hs[i] - fp[i]))
                for i in range(len(mats) + 1)]
        amps = [errs[i] / max(errs[i - 1], 1e-30)
                for i in range(2, len(errs))]
        rec["random"] = {"worst_amp": float(max(amps)),
                         "final_relmse": errs[-1] ** 2 / float(np.sum(fp[-1] * fp[-1]))}
        Xho = np.ascontiguousarray(
            np.random.default_rng(seed + 5000).standard_normal(
                (N_STACK, dim0)), dtype=np.float32)
        fph = stack_forward(mats, Xho)
        fn = float(np.sum(fph[-1] * fph[-1]))
        simp_m = [W * simp_mask(W) for W in mats]
        one_m = [W * oneshot_mask(W) for W in mats]
        hs_s = stack_forward(simp_m, Xho)
        hs_o = stack_forward(one_m, Xho)
        rec["simp_mse"] = float(np.sum((hs_s[-1] - fph[-1]) ** 2)) / fn
        rec["oneshot_mse"] = float(np.sum((hs_o[-1] - fph[-1]) ** 2)) / fn
        seeds_out.append(rec)
    wins67 = sum(1 for r in seeds_out if r["deg67"]["worst_amp"] < min(
        r["deg0"]["worst_amp"], r["deg90"]["worst_amp"],
        r["deg60"]["worst_amp"]))
    winsg = sum(1 for r in seeds_out if r["golden"]["worst_amp"] < min(
        r["deg0"]["worst_amp"], r["deg90"]["worst_amp"],
        r["deg60"]["worst_amp"]))
    simp_red = float(np.mean([1.0 - r["simp_mse"] / r["oneshot_mse"]
                              for r in seeds_out]))
    simp_wins = sum(1 for r in seeds_out if r["simp_mse"] < r["oneshot_mse"])
    gate = {
        "wins_deg67_vs_all_rational": wins67,
        "wins_golden_vs_all_rational": winsg,
        "rotation_pass": bool(wins67 >= 4 and winsg >= 4),
        "simp_mean_mse_reduction": simp_red,
        "simp_seed_wins": simp_wins,
        "simp_pass": bool(simp_red >= 0.10),
        "mean_worst_amp": {a: float(np.mean([r[a]["worst_amp"]
                                             for r in seeds_out]))
                           for a in list(angles) + ["random"]},
        "mean_final_relmse_w3": {a: float(np.mean([r[a]["final_relmse"]
                                                   for r in seeds_out]))
                                 for a in list(angles) + ["random"]},
    }
    gate["pass"] = bool(gate["rotation_pass"] and gate["simp_pass"])
    verdict = ("PROMOTE_TO_STAGE2" if gate["pass"] else
               "PARTIAL" if (gate["rotation_pass"] or gate["simp_pass"])
               else "FALSIFIED")
    del mats
    gc.collect()
    return {"stack": names, "seeds": seeds_out, "gate": gate,
            "verdict": verdict}


def two_pass(W, bits=3):
    """W3 base + 1-bit residual sign at derived scale s/4: exactly 4 bpw + 1
    scale per group, identical storage to single-pass W4."""
    scale, qmax = grid_scales(W, bits, GROUP)
    m, n = W.shape
    Wg = W.reshape(m, n // GROUP, GROUP)
    q = np.clip(np.rint(Wg / scale), -qmax, qmax)
    base = q * scale
    r = Wg - base
    sign = np.where(r >= 0, 1.0, -1.0)
    recon = base + sign * (scale / 4.0)
    return recon.reshape(m, n), q, sign, scale


def two_pass_recon(q, sign, scale):
    return (q * scale + sign * (scale / 4.0)).reshape(
        q.shape[0], q.shape[1] * GROUP)


def flip_budget(sign):
    return int(0.02 * sign.size)


def balance_mean(recon_q, sign, scale, target, sens, budget):
    """Greedy residual-sign flips reducing |target_i|; sens[j] = mean effect
    of a unit recon change at column j. recon delta of a flip = -sign*s/2."""
    m = sign.shape[0]
    ng = sign.shape[1]
    cand = np.argsort(-np.abs(sens))[:8]
    flips = 0
    tgt = target.copy()
    for j in cand:
        gj = j // GROUP
        sg = scale[:, gj:gj + 1]
        delta = -sign[:, gj, j % GROUP] * (sg[:, 0] / 2.0) * sens[j]
        new = tgt + delta
        take = np.abs(new) < np.abs(tgt)
        if flips + int(take.sum()) > budget:
            break
        sign[take, gj, j % GROUP] *= -1.0
        tgt = np.where(take, new, tgt)
        flips += int(take.sum())
    return flips, tgt


def exp2d():
    pairs = []
    for l in (1, 3, 6):
        U = load_tensor("dory", "model.layers.%d.mixer.up_proj.weight" % l,
                        rows=(0, 1024), dtype=np.float32)
        D = load_tensor("dory", "model.layers.%d.mixer.down_proj.weight" % l,
                        cols=(0, 1024), dtype=np.float32)
        pairs.append((U, D))
    d = pairs[0][0].shape[1]

    def phi(z):
        r = np.maximum(z, 0.0)
        return r * r

    def forward(pq, X):
        h = rmsnorm(X)
        for (U, D), (QU, QD) in zip(pairs, pq):
            z = h @ QU.T
            a = phi(z)
            h = rmsnorm(h + a @ QD.T)
        return h

    seeds_out = []
    for seed in SEEDS:
        rng = np.random.default_rng(seed)
        X = np.ascontiguousarray(rng.standard_normal((N_STACK, d)),
                                 dtype=np.float32)
        fp = forward(pairs, X)
        fn = float(np.sqrt(np.mean(fp * fp)))
        require(fn > 0, "zero stack output")
        rec = {}
        for method in ("single_w4", "two_pass", "two_pass_bilateral"):
            pq = []
            flips_total = 0
            for (U, D) in pairs:
                if method == "single_w4":
                    QU, QD = rtn(U, 4), rtn(D, 4)
                else:
                    QU, qU, sU, scU = two_pass(U)
                    QD, qD, sD, scD = two_pass(D)
                    if method == "two_pass_bilateral":
                        mx = X.mean(axis=0)
                        mu = ((QU - U) @ X.T).mean(axis=1)
                        f1, _ = balance_mean(qU, sU, scU, mu, mx,
                                             flip_budget(sU))
                        QU = two_pass_recon(qU, sU, scU)
                        P = phi(X @ QU.T)
                        mP = P.mean(axis=0)
                        drift = P @ QD.T - phi(X @ U.T) @ D.T
                        my = drift.mean(axis=0)
                        f2, my2 = balance_mean(qD, sD, scD, my, mP,
                                               flip_budget(sD))
                        QD = two_pass_recon(qD, sD, scD)
                        drift = P @ QD.T - phi(X @ U.T) @ D.T
                        dc = drift - drift.mean(axis=0, keepdims=True)
                        Pc = P - mP[None, :]
                        skew = np.mean(dc ** 3, axis=0)
                        C = (dc * dc).T @ Pc / X.shape[0]
                        f3 = 0
                        cand = np.argsort(-np.abs(C), axis=1)[:, :8]
                        for rep in range(4):
                            for i in range(QD.shape[0]):
                                if f3 >= flip_budget(sD):
                                    break
                                j = int(cand[i, rep])
                                gj = j // GROUP
                                delta = (-sD[i, gj, j % GROUP]
                                         * (scD[i, gj, 0] / 2.0))
                                ds = 3.0 * delta * C[i, j]
                                if abs(skew[i] + ds) < abs(skew[i]):
                                    sD[i, gj, j % GROUP] *= -1.0
                                    skew[i] += ds
                                    f3 += 1
                        QD = two_pass_recon(qD, sD, scD)
                        flips_total += f1 + f2 + f3
                pq.append((QU, QD))
            hq = forward(pq, X)
            drift = hq - fp
            ms = float(np.mean(np.abs(drift.mean(axis=0)))) / fn
            rel = float(np.linalg.norm(drift)) / float(np.linalg.norm(fp))
            dc = drift - drift.mean(axis=0, keepdims=True)
            sk = float(np.mean(np.abs(np.mean(dc ** 3, axis=0)))) / (fn ** 3)
            rec[method] = {"mean_shift": ms, "drift_rel": rel,
                           "skew_shift": sk, "flips": flips_total}
        seeds_out.append(rec)
    ms_single = float(np.mean([r["single_w4"]["mean_shift"] for r in seeds_out]))
    ms_bal = float(np.mean([r["two_pass_bilateral"]["mean_shift"]
                            for r in seeds_out]))
    ms_unp = float(np.mean([r["two_pass"]["mean_shift"] for r in seeds_out]))
    wins = sum(1 for r in seeds_out
               if r["two_pass_bilateral"]["mean_shift"]
               < r["two_pass"]["mean_shift"])
    cut = 1.0 - ms_bal / max(ms_single, 1e-30)
    gate = {
        "mean_shift_single_w4": ms_single,
        "mean_shift_two_pass": ms_unp,
        "mean_shift_bilateral": ms_bal,
        "cut_vs_single": cut,
        "wins_vs_unpaired": wins,
        "mean_drift_rel": {m: float(np.mean([r[m]["drift_rel"]
                                             for r in seeds_out]))
                           for m in ("single_w4", "two_pass",
                                     "two_pass_bilateral")},
        "pass": bool(cut >= 0.25 and wins >= 4),
    }
    verdict = ("PROMOTE_TO_STAGE2" if gate["pass"] else
               "PARTIAL" if (cut >= 0.25 or wins >= 4) else "FALSIFIED")
    del pairs
    gc.collect()
    return {"pairs": "dory layers 1,3,6 up[:1024,:]/down[:,:1024], relu2, "
                     "residual+rmsnorm proxy stack",
            "seeds": seeds_out, "gate": gate, "verdict": verdict}


def write_json(path, obj):
    data = json.dumps(obj, sort_keys=True, indent=1, allow_nan=False) + "\n"
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(data)
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def main():
    t_start = time.perf_counter()
    self_audit()
    avail = mem_available_kib()
    require(avail > 1_500_000, "MemAvailable guard: <1.5 GiB free")
    require(np.__version__ >= "2.0", "numpy>=2 required")
    results = {
        "strike": "LPI-357_ML2_industrial_mfg",
        "seeds": list(SEEDS), "group": GROUP,
        "exp2a": exp2a(),
        "exp2b": exp2b(),
        "exp2c": exp2c(),
        "exp2d": exp2d(),
    }
    rss = peak_rss_mib()
    require(rss < 512.0, "peak RSS %.1f MiB exceeds 512 MiB cap" % rss)
    sha = write_json(os.path.join(WORKDIR, "results_ml2.json"), results)
    meta = {
        "argv": sys.argv[1:], "python": sys.version.split()[0],
        "numpy": np.__version__,
        "flags": {"O": not __debug__, "W_error": sys.flags.warnoptions},
        "wall_s": time.perf_counter() - t_start,
        "peak_rss_mib": rss, "mem_available_kib_start": avail,
        "latency_s_mean": {k: float(np.mean(v))
                           for k, v in META["latency_s"].items()},
        "fixture_sha256": META["fixture_sha256"],
    }
    write_json(os.path.join(WORKDIR, "run_meta.json"), meta)
    g2a, g2b, g2c, g2d = (results["exp2a"]["gate"], results["exp2b"]["gate"],
                          results["exp2c"]["gate"], results["exp2d"]["gate"])
    print("STRIKE_ML2 LPI-357 industrial_mfg R4")
    print("KG-ML2A verdict=%s w3_pass=%s w4_pass=%s "
          "red_rtn_prot_w3=%.4f red_rand_prot_w3=%.4f "
          "red_rtn_flip_w3=%.4f red_rand_flip_w3=%.4f" % (
              results["exp2a"]["verdict"], g2a["w3"]["pass"],
              g2a["w4"]["pass"], g2a["w3"]["red_rtn_prot"],
              g2a["w3"]["red_rand_prot"], g2a["w3"]["red_rtn_flip"],
              g2a["w3"]["red_rand_flip"]))
    print("KG-ML2B verdict=%s zero_pad=%s gain_id_w3=%.4f gain_id_w4=%.4f "
          "qrd_over_fwht_w3=%.4f qrd_over_fwht_w4=%.4f" % (
              results["exp2b"]["verdict"], g2b["zero_padding_nonpow2"],
              g2b["mean_gain_vs_identity_w3"],
              g2b["mean_gain_vs_identity_w4"],
              g2b["mean_qrd_over_fwht_w3"], g2b["mean_qrd_over_fwht_w4"]))
    print("KG-ML2C verdict=%s wins67=%d wins_golden=%d rot_pass=%s "
          "simp_red=%.4f simp_pass=%s" % (
              results["exp2c"]["verdict"], g2c["wins_deg67_vs_all_rational"],
              g2c["wins_golden_vs_all_rational"], g2c["rotation_pass"],
              g2c["simp_mean_mse_reduction"], g2c["simp_pass"]))
    print("KG-ML2D verdict=%s cut_vs_single=%.4f wins_unpaired=%d pass=%s" % (
        results["exp2d"]["verdict"], g2d["cut_vs_single"],
        g2d["wins_vs_unpaired"], g2d["pass"]))
    print("RESULTS_SHA256 %s" % sha)


if __name__ == "__main__":
    main()

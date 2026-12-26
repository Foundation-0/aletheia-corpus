#!/usr/bin/env python3
"""LPI-357 Strike ML-2. Offline CPU slice proxies, not full model inference.

See ../BRIEF_STRIKE_ML2_INDUSTRIAL_MFG.md. No continuous corrections are
retained in quantized weights. All scores use the decoded fixed-bit grids.
Nondeterministic measurements go only to run_meta.json.
"""
import os

for _v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS",
           "NUMEXPR_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
    os.environ[_v] = "1"
os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["HF_HUB_OFFLINE"] = "1"

import ast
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
N_CALIB = 256
N_STACK = 128
HDR_CACHE = {}
META = {"latency_s": {}}
FIXTURES = {}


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


ROUTER = "model.llm.layers.0.mlp.gate.weight"
GEMMA = "model.language_model.layers.{}.{}.weight"
DORY = "model.layers.{}.mixer.{}_proj.weight"


def load_tensor(model, name, rows=None, cols=None, dtype=np.float64):
    path = os.path.join(SNAPS[model], FILES[model])
    hdr, base = header_of(path)
    info = hdr[name]
    shape = info["shape"]
    start, end = info["data_offsets"]
    fmt = {"BF16": "<u2", "F32": "<f4"}[info["dtype"]]
    require(end - start == np.prod(shape) * np.dtype(fmt).itemsize,
            "unexpected tensor size")
    bounds = (rows, cols)[:len(shape)]
    for n, bound in zip(shape, bounds):
        require(bound is None or 0 <= bound[0] < bound[1] <= n, "bad slice")
    mm = np.memmap(path, dtype=fmt, mode="r", offset=base + start, shape=tuple(shape))
    raw = mm[tuple(slice(*b) if b else slice(None) for b in bounds)].copy()
    key = f"{model}/{name}{rows or ''}{cols or ''}"
    FIXTURES[key] = dict(tensor=name, model=model, shape=shape, bounds=bounds,
                         dtype=info["dtype"], slice_shape=raw.shape,
                         sha256=hashlib.sha256(raw).hexdigest())
    if fmt == "<u2":
        raw = (raw.astype("<u4") << 16).view("<f4")
    require(np.isfinite(raw).all() and np.any(raw), "empty or nonfinite fixture")
    return raw.astype(dtype, copy=False)


def mean(values):
    return float(np.mean(list(values)))


def average(records):
    return {k: mean(r[k] for r in records) for k in records[0]}


def verdict(passed, partial):
    return "PROMOTE_TO_STAGE2" if passed else "PARTIAL" if partial else "FALSIFIED"


def scrambled(x, seed):
    return np.ascontiguousarray(x[:, np.random.default_rng(seed + 2000).permutation(x.shape[1])])


def grid_scales(W, bits, group):
    qmax = (1 << (bits - 1)) - 1
    m, n = W.shape
    require(n % group == 0, "input dim not divisible by group")
    Wg = W.reshape(m, n // group, group)
    amax = np.abs(Wg).max(axis=2, keepdims=True)
    scale = np.where(amax > 0, amax / qmax, np.ones_like(amax))
    scale = scale.astype(np.float16).astype(W.dtype)
    require(np.all(scale > 0), "scale underflow")
    return scale, qmax


def rtn(W, bits, group=GROUP):
    scale, qmax = grid_scales(W, bits, group)
    m, n = W.shape
    Wg = W.reshape(m, n // group, group)
    q = np.clip(np.rint(Wg / scale), -qmax, qmax)
    return (q * scale).reshape(m, n)


def softmax_kl(Y, Yq):
    def logsm(Z):
        mx = Z.max(axis=1, keepdims=True)
        e = Z - mx
        return e - np.log(np.exp(e).sum(axis=1, keepdims=True))
    lp, lq = logsm(Y), logsm(Yq)
    p = np.exp(lp)
    return float(np.mean(np.sum(p * (lp - lq), axis=1)))


def timed(tag, fn, *a, **kw):
    t0 = time.perf_counter()
    out = fn(*a, **kw)
    dt = time.perf_counter() - t0
    META["latency_s"].setdefault(tag, []).append(dt)
    return out


def sequential(W, bits, order, basis=None, calibration=None):
    """Round blocks, then refit the live suffix. Never store the refit itself.

    With basis V solve D_fixed V_fixed + d_live V_live = 0 (minimum norm).
    This stronger condition also kills the cross block until the final RTN.
    GPTQ-style control solves the damped output LS problem instead, in token
    space via the dual normal equations, with no protected directions.
    """
    idx = np.arange(W.shape[1]).reshape(-1, GROUP)[order].ravel()
    w = np.ascontiguousarray(W[:, idx])
    scales, qmax = grid_scales(w, bits, GROUP)
    q = np.empty_like(w)
    if basis is not None:
        design = np.ascontiguousarray(basis[idx])
        ridge = 0.
    else:
        design = np.ascontiguousarray(calibration[:, idx].T)
        ridge = 0.01 * np.sum(design ** 2) / len(idx)
    gram = design.T @ design + ridge * np.eye(design.shape[1])
    drift = np.zeros((len(W), design.shape[1]))
    worst = 0.
    for b in range(len(order)):
        sl = slice(b * GROUP, (b + 1) * GROUP)
        v = design[sl]
        if b:
            coeff = np.linalg.solve(gram, -drift.T).T
            if basis is not None:
                live = design[b * GROUP:]
                worst = max(worst, float(np.linalg.norm(drift + coeff @ (live.T @ live))))
            target = w[:, sl] + coeff @ v.T
        else:
            target = w[:, sl]
        s = scales[:, b]
        q[:, sl] = s * np.clip(np.rint(target / s), -qmax, qmax)
        gram -= v.T @ v
        drift += (q[:, sl] - w[:, sl]) @ v
    if basis is not None:
        require(worst < 1e-10, "live projection failed")
    decoded = q[:, np.argsort(idx)]
    original_scale, _ = grid_scales(W, bits, GROUP)
    codes = decoded.reshape(len(W), -1, GROUP) / original_scale
    require(np.array_equal(codes, np.rint(codes)) and np.max(np.abs(codes)) <= qmax,
            "non-grid feedback leaked into output")
    return decoded, worst


def top8(y, bias):
    scores = 1 / (1 + np.exp(-y)) + bias
    return np.sort(np.argsort(scores, axis=1, kind="stable")[:, -8:])


def router_metrics(W, Q, U, V, bias, probes):
    d = Q - W
    dv = d @ V
    scale = np.linalg.norm(W @ V)
    result = dict(prot_drift=float(np.linalg.norm(dv) / scale),
                  hinge_frob=float(np.linalg.norm(dv - U @ (U.T @ dv))),
                  unprot_drift=float(np.linalg.norm(d - dv @ V.T) /
                                     np.linalg.norm(W - (W @ V) @ V.T)))
    for split, (x, y, ids) in probes.items():
        yq = x @ Q.T
        result[split + "_kl"] = softmax_kl(y, yq)
        result[split + "_frob"] = float(np.linalg.norm(yq - y) / np.linalg.norm(y))
        result[split + "_flip"] = float(np.mean(np.any(top8(yq, bias) != ids, axis=1)))
    return result


def router_gate(a):
    q = a["implosion"]
    g = {}
    for baseline in ("rtn", "random_order"):
        for k in ("prot_drift", "cal_flip", "held_flip"):
            g[f"{k}_cut_vs_{baseline}"] = 1 - q[k] / a[baseline][k]
        for k in ("frob", "kl"):
            g[f"perp_{k}_ratio_vs_{baseline}"] = q["perp_" + k] / a[baseline]["perp_" + k]
    g["pass"] = all(g[f"{k}_cut_vs_{ref}"] >= cut
                    for ref, cut in (("rtn", .30), ("random_order", .15))
                    for k in ("prot_drift", "cal_flip")) and all(
                        g[f"perp_{k}_ratio_vs_rtn"] <= 1.05 for k in ("frob", "kl"))
    return g


def exp2a():
    W = load_tensor("inkling", ROUTER)
    bias = load_tensor("inkling", ROUTER.replace(".weight", ".bias"))
    eig, u = np.linalg.eigh(W @ W.T)
    U = u[:, -R_PROT:]
    V = W.T @ U / np.sqrt(eig[-R_PROT:])
    require(np.linalg.norm(V.T @ V - np.eye(R_PROT)) < 1e-10, "bad SVD basis")
    blocks = W.shape[1] // GROUP
    sensitivity = np.linalg.norm(W.reshape(len(W), blocks, GROUP).transpose(1, 0, 2)
                                 @ V.reshape(blocks, GROUP, -1), axis=(1, 2))
    order = np.argsort(-sensitivity, kind="stable")

    def draw(seed):
        rng = np.random.default_rng(seed)
        return (3 * rng.standard_normal((N_CALIB, R_PROT)) @ V.T
                + .5 * rng.standard_normal((N_CALIB, W.shape[1])))

    results, gate = {}, {}
    for bits in (3, 4):
        key = f"w{bits}"
        ref = timed(key + "_rtn", rtn, W, bits)
        guard = timed(key + "_implosion", sequential, W, bits, order, V)
        records = []
        for seed in SEEDS:
            x, held = draw(seed), draw(seed + 1000)
            probes = {}
            for split, z in dict(cal=x, held=held, scrambled=scrambled(x, seed),
                                 perp=held - (held @ V) @ V.T).items():
                y = z @ W.T
                probes[split] = z, y, top8(y, bias)
            perm = np.random.default_rng(seed + 3000).permutation(blocks)
            methods = dict(rtn=(ref, 0.), implosion=guard,
                           random_order=timed(key + "_random", sequential, W, bits, perm, V),
                           gptq=timed(key + "_gptq", sequential, W, bits, order, None, x))
            entry = {"seed": seed}
            for name, (q, residual) in methods.items():
                entry[name] = router_metrics(W, q, U, V, bias, probes)
                if name in ("implosion", "random_order"):
                    entry[name]["max_live_residual"] = residual
            records.append(entry)
        agg = {m: average([r[m] for r in records]) for m in methods}
        results[key] = dict(seeds=records, means=agg)
        gate[key] = router_gate(agg)
    passes = [g["pass"] for g in gate.values()]
    gate["pass"] = all(passes)
    return dict(router=ROUTER, rank=R_PROT, topk=8, tokens=N_CALIB, bits=results,
                protocol="Top SVD pairs. Sigmoid+bias top8, logit softmax KL. "
                         "Cal flips, independent held-out perpendicular output Frobenius/KL vs RTN. "
                         "Hinge Frobenius uses (I-UU.T)(Q-W)V after final rounding.",
                gate=gate, verdict=verdict(all(passes), any(passes)))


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


def qrd_plan(n):
    """C_p[i,j]=exp(2πi ((i-j)^2 mod p)/p)/sqrt(p), odd prime p.
    Bundle binary factors in a separate normalized Sylvester transform.
    Treat adjacent real rows as real/imaginary parts, p real codes per row.
    """
    fs = factorize(n)
    h = 2 ** fs.count(2)
    odd = np.ones((1, 1), dtype=complex)
    for p in fs:
        if p != 2:
            j = np.arange(p)
            residues = (j[:, None] - j) ** 2 % p
            odd = np.kron(odd, np.exp((2j * np.pi / p) * residues) / np.sqrt(p))
    require(h * len(odd) == n, "QRD width")
    orth = float(np.sqrt(h) * np.linalg.norm(odd.conj().T @ odd - np.eye(len(odd))))
    require(orth < 1e-10, "nonunitary chirp")

    def apply(x, inverse=False):
        require(len(x) % 2 == 0 and x.shape[1] == n, "expected pairs of rows")
        z = (x[::2] + 1j * x[1::2]).reshape(-1, h, len(odd))
        z = z @ (odd.conj() if inverse else odd.T)
        if h > 1:
            # Each odd-factor coordinate gets its own h-point transform.
            z = fwht(z.transpose(0, 2, 1).reshape(-1, h))
            z = z.reshape(-1, len(odd), h).transpose(0, 2, 1)
        out = np.empty_like(x)
        out[::2], out[1::2] = z.real.reshape(-1, n), z.imag.reshape(-1, n)
        return out

    return apply, orth


def haar_image(w, seed):
    """Apply a Haar draw restricted to the row span, without n² storage.
    If W.T=U R, Haar @ U is a uniform frame. Compare errors in this frame
    (MSE and row cosines are unchanged by applying the orthogonal inverse).
    """
    _, r = np.linalg.qr(w.T)
    g = np.random.default_rng(seed).standard_normal((w.shape[1], len(r)))
    q, t = np.linalg.qr(g)
    image = (r.T @ (q * np.sign(np.diag(t))).T)
    require(np.allclose(image @ image.T, w @ w.T, atol=1e-11), "Haar gram mismatch")
    return image


def bench_matvec(tag, fn, vector):
    fn(vector)
    start = time.perf_counter()
    for _ in range(20):
        fn(vector)
    META["latency_s"][tag] = [(time.perf_counter() - start) / 20]


def transform_trial(w, apply, padded, seed, prime):
    n = w.shape[1]
    z = apply(w)
    wp = fwht(np.pad(w, ((0, 0), (0, padded - n))))
    err = float(np.max(np.abs(apply(z, True) - w)))
    require(err < 1e-11 and np.max(np.abs(fwht(wp)[:, :n] - w)) < 1e-11,
            "transform roundtrip")
    images = dict(identity=w, qrd=z, fwht=wp, haar=haar_image(w, seed))
    rec = {"qrd_roundtrip_max": err}
    for name, image in images.items():
        rec[name + "_crest"] = crest_rows(image)
        for bits in (3, 4):
            group = image.shape[1] if prime else GROUP
            q = rtn(image, bits, group)
            ref = w
            if name == "qrd":
                q = apply(q, True)
            elif name == "fwht":
                q = fwht(q)[:, :n]
            elif name == "haar":
                ref = image
            mse, cos = quant_mse_cos(ref, q)
            rec[f"{name}_w{bits}_mse"] = mse
            rec[f"{name}_w{bits}_cos_error"] = cos
    return rec


def transform_summary(cases, split):
    out = {}
    for bits in (3, 4):
        metrics = [case[split] for case in cases]
        q = f"qrd_w{bits}_mse"
        gain = [1 - m[q] / m[f"identity_w{bits}_mse"] for m in metrics]
        ratio = [m[q] / m[f"fwht_w{bits}_mse"] for m in metrics]
        out[f"mean_gain_vs_identity_w{bits}"] = mean(gain)
        out[f"mean_qrd_over_fwht_w{bits}"] = mean(ratio)
    return out


def exp2b():
    cases = {}
    sources = [("gemma", GEMMA.format(0, "self_attn.q_proj"), 2560),
               ("inkling", ROUTER, 2304), ("dory", DORY.format(1, "up"), 3072),
               ("gemma", GEMMA.format(0, "mlp.down_proj"), 10240)]
    for model, tensor, width in sources:
        widths = [31, 61, 127, 257, width] if model == "inkling" or width == 2560 else [width]
        for n in widths:
            key = f"{model}_{n}"
            prime, pad = n != width, next_pow2(n)
            require(pad > n, "expected nonbinary width")
            apply, orth = qrd_plan(n)
            trials = []
            for seed in SEEDS:
                start = int(np.random.default_rng(seed).integers(0, 128 - 32 + 1))
                w = load_tensor(model, tensor, (start, start + 32), (0, n))
                if seed == SEEDS[0]:
                    bench_matvec(key + "_qrd_pair", apply, w[:2])
                    bench_matvec(key + "_fwht_pair",
                                 lambda x: fwht(np.pad(x, ((0, 0), (0, pad - n)))), w[:2])
                    bench_matvec(key + "_identity_pair", np.copy, w[:2])
                trials.append(dict(seed=seed, row_start=start,
                                   real=transform_trial(w, apply, pad, seed, prime),
                                   scrambled=transform_trial(scrambled(w, seed), apply,
                                                             pad, seed, prime)))
            stored = dict(qrd=apply(w).shape[1], fwht=pad, identity=n, haar=n)
            cost = {f"w{b}": {k: b * d + 16 * (1 if prime else d // GROUP)
                               for k, d in stored.items()} for b in (3, 4)}
            cases[key] = dict(tensor=tensor, dim=n, factors=factorize(n), prime=prime,
                              orth_err=orth, stored=stored, bits_per_row=cost, seeds=trials,
                              real=average([t["real"] for t in trials]),
                              scrambled=average([t["scrambled"] for t in trials]))
    gate = transform_summary(cases.values(), "real")
    pad_ok = all(c["stored"]["qrd"] == c["dim"] and
                 all(row["qrd"] <= row["fwht"] for row in c["bits_per_row"].values())
                 for c in cases.values())
    gain_ok = all(gate[f"mean_gain_vs_identity_w{b}"] >= .20 for b in (3, 4))
    fwht_ok = all(gate[f"mean_qrd_over_fwht_w{b}"] <= 1 for b in (3, 4))
    gate.update(zero_padding_nonpow2=pad_ok, identity_pass=gain_ok,
                fwht_pass=fwht_ok, **{"pass": pad_ok and gain_ok and fwht_ok})
    return dict(cases=cases, gate=gate, scrambled=transform_summary(cases.values(), "scrambled"),
                by_width_type={label: transform_summary([c for c in cases.values()
                               if c["prime"] == prime], "real")
                               for label, prime in (("prime", True), ("native", False))},
                protocol="Unitary quadratic chirp on paired real rows, binary factors FWHT. "
                         "One scale per prime row or padded counterpart, group64 on native widths. "
                         "Mean of case ratios of five-seed means. Haar via uniform row frame.",
                verdict=verdict(gate["pass"], pad_ok and (gain_ok or fwht_ok)))


def givens_rotate(W, theta, inverse=False):
    c, s = np.cos(theta), np.sin(theta)
    if theta % (np.pi / 2) == 0:
        c, s = round(c), round(s)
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
    return h / np.sqrt(np.mean(h * h, axis=1, keepdims=True))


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
    idx = np.argsort(-score, axis=2, kind="stable")[:, :, :2]
    mask = np.zeros_like(score)
    np.put_along_axis(mask, idx, 1.0, axis=2)
    return mask


def simp_mask(W):
    m, n = W.shape
    g = np.abs(W).reshape(m, n // 4, 4)
    peak = g.max(axis=2, keepdims=True)
    rho = np.divide(g, peak, out=np.zeros_like(g), where=peak > 0)
    for p in (1, 2, 3):
        tf = helmholtz(rho.reshape(m, n)).reshape(m, n // 4, 4)
        score = (tf ** p) * g
        mask = top2_mask(score)
        rho = 0.5 * rho + 0.5 * mask
    return mask.reshape(m, n)


def oneshot_mask(W):
    m, n = W.shape
    return top2_mask(np.abs(W).reshape(m, n // 4, 4)).reshape(m, n)


def stack_draw(seed, n):
    return np.random.default_rng(seed).standard_normal((N_STACK, n), dtype=np.float32)


def rotate_quant(w, degrees):
    theta = np.deg2rad(degrees % 360)
    return givens_rotate(rtn(givens_rotate(w, theta), 3), theta, inverse=True)


def layer_trial(mats, masks, angles, seed, null):
    n = mats[0].shape[1]
    x, ho = stack_draw(seed, n), stack_draw(seed + 5000, n)
    if null:
        x, ho = scrambled(x, seed), scrambled(ho, seed)
    fp = stack_forward(mats, x)
    rec = {}
    for name, increments in angles.items():
        qmats = [rotate_quant(w, deg) for w, deg in zip(mats, increments)]
        hs = stack_forward(qmats, x)
        errors = [float(np.linalg.norm(a - b)) for a, b in zip(hs[1:], fp[1:])]
        amps = [y / x0 for x0, y in zip(errors, errors[1:])]
        rec[name] = dict(worst_amp=max(amps), depth_errors=errors,
                         final_mse=float(np.mean((hs[-1] - fp[-1]) ** 2)))
    target = stack_forward(mats, ho)[-1]
    for name, pruned in masks.items():
        y = stack_forward(pruned, ho)[-1]
        rec[name + "_mse"] = float(np.mean((y - target) ** 2))
    require(rec["deg0"] == rec["deg90"], "group RTN quadrant mismatch")
    return rec


def layer_gate(records):
    gate = {}
    for a in ("deg67", "golden"):
        gate["wins_" + a + "_vs_all_rational"] = sum(
            r[a]["worst_amp"] < min(r[c]["worst_amp"] for c in ("deg0", "deg90", "deg60"))
            for r in records)
    rotation = min(gate.values()) >= 4
    red = mean(1 - r["simp_mse"] / r["oneshot_mse"] for r in records)
    gate.update(rotation_pass=rotation, simp_pass=red >= .10, simp_mean_mse_reduction=red,
                simp_seed_wins=sum(r["simp_mse"] < r["oneshot_mse"] for r in records),
                mean_worst_amp={a: mean(r[a]["worst_amp"] for r in records)
                                for a in ("deg0", "deg90", "deg60", "deg67", "golden", "random")})
    gate["pass"] = rotation and gate["simp_pass"]
    return gate


def exp2c():
    names = [GEMMA.format(i // 2, "self_attn." + ("q_proj" if i % 2 == 0 else "o_proj"))
             for i in range(5)]
    bound = (0, 1024)
    mats = [load_tensor("gemma", t, bound, bound, np.float32) for t in names]
    masks = {}
    for name, fn in (("simp", simp_mask), ("oneshot", oneshot_mask)):
        pruned = []
        for w in mats:
            mask = fn(w)
            require(np.all(mask.reshape(-1, 4).sum(axis=1) == 2), "bad 2:4 mask")
            pruned.append(w * mask)
        masks[name] = pruned
    steps = dict(deg0=0., deg90=90., deg60=60., deg67=67., golden=360 / ((1 + np.sqrt(5)) / 2)**2)
    angles = {k: np.arange(len(names)) * step for k, step in steps.items()}
    records = []
    for seed in SEEDS:
        angles["random"] = np.random.default_rng(seed + 4000).uniform(0, 180, len(names))
        records.append(dict(seed=seed, random_degrees=angles["random"].tolist(),
                            real=layer_trial(mats, masks, angles, seed, False),
                            scrambled=layer_trial(mats, masks, angles, seed, True)))
    gate = layer_gate([r["real"] for r in records])
    return dict(stack=names, steps=steps, seeds=records, gate=gate,
                protocol="RMS-normalized linear proxy, W3 input Givens. Worst adjacent "
                         "error norm ratio from depth 2. Separate 2:4 held-out BF16 pruning, "
                         "SIMP p=1,2,3 with Helmholtz r²=1, three Jacobi steps per p.",
                scrambled=layer_gate([r["scrambled"] for r in records]),
                verdict=verdict(gate["pass"], gate["rotation_pass"] or gate["simp_pass"]))


def two_pass(w):
    """Return decoded W3 + one sign at s/4 and its other legal sign choice."""
    scale, _ = grid_scales(w, 3, GROUP)
    base = rtn(w, 3)
    delta = np.where(w >= base, np.float32(.25), np.float32(-.25))
    delta.reshape(scale.shape[0], -1, GROUP)[:] *= scale
    return base + delta, base - delta


def raw_moments(w):
    # Third central moment from three raw moments allows exact updates after a flip.
    w = w.astype(np.float64)
    return np.stack([w.mean(axis=1), (w * w).mean(axis=1), (w * w * w).mean(axis=1)])


def moments(raw):
    a, b, c = raw
    return np.stack((a, c - 3 * a * b + 2 * a ** 3))


def balance(up, down):
    """Pair U rows with D columns. Minimize the net change of mean and third
    central moment, normalized by a common channel RMS and its cube.
    Alternate the two sides. Each group gets at most one sign flip per row.
    """
    qu, alt_u = two_pass(up)
    qd, alt_d = two_pass(down)
    ref_u, ref_d = raw_moments(up), raw_moments(down.T)
    target = moments(ref_u) + moments(ref_d)
    rms = np.sqrt((ref_u[1] + ref_d[1]) / 2)
    units = np.stack((rms, rms ** 3))
    require(np.all(units > 0), "dead channel")
    raw = [raw_moments(qu), raw_moments(qd.T)]

    def residual():
        return (moments(raw[0]) + moments(raw[1]) - target) / units

    def report():
        net = residual()
        return dict(mean_abs=float(np.abs(net[0]).mean()),
                    third_abs=float(np.abs(net[1]).mean()),
                    net_rms=float(np.sqrt(np.mean(net * net))),
                    exact_zero=bool(np.all(net == 0)))

    before = report()
    flips = [0, 0]
    rows, n = up.shape
    require(up.shape == down.T.shape, "invalid pair")
    for start in range(0, n, GROUP):
        sl = slice(start, start + GROUP)
        for i, (q, alt) in enumerate(((qu, alt_u), (qd.T, alt_d.T))):
            a, b = q[:, sl].astype(np.float64), alt[:, sl].astype(np.float64)
            changes = np.stack((b - a, b * b - a * a, b * b * b - a * a * a)) / n
            candidates = raw[i][:, :, None] + changes
            other = moments(raw[1-i]) - target
            net = (moments(candidates) + other[:, :, None]) / units[:, :, None]
            loss = (net * net).sum(axis=0)
            j = loss.argmin(axis=1)
            take = np.flatnonzero(loss[np.arange(rows), j] < (residual() ** 2).sum(axis=0))
            k = j[take]
            raw[i][:, take] = candidates[:, take, k]
            q[take, start + k] = alt[take, start + k]
            flips[i] += len(take)
    predicted = residual()
    raw = [raw_moments(qu), raw_moments(qd.T)]
    require(np.max(np.abs(residual() - predicted)) < 1e-10, "moment update mismatch")
    require(max(flips) <= .02 * up.size, "flip cap exceeded")
    return qu, qd, dict(before=before, after=report(), flips_up_down=flips)


def pair_forward(h, up, down):
    return rmsnorm(h + np.maximum(h @ up.T, 0) ** 2 @ down.T)


def output_drift(fp, q):
    d = q - fp
    scale = float(np.sqrt(np.mean(fp * fp)))
    return dict(mean_shift=float(np.abs(d.mean(axis=0)).mean()) / scale,
                drift_rel=float(np.linalg.norm(d) / np.linalg.norm(fp)),
                skew_shift=float(np.abs(moments(raw_moments(q.T))[1]
                                        - moments(raw_moments(fp.T))[1]).mean()) / scale ** 3)


def pair_gate(records):
    methods = ("single_w4", "two_pass", "bilateral")
    avg = {m: average([r[m] for r in records]) for m in methods}
    cut = 1 - avg["bilateral"]["mean_shift"] / avg["single_w4"]["mean_shift"]
    drift_cut = 1 - avg["bilateral"]["drift_rel"] / avg["single_w4"]["drift_rel"]
    wins = sum(r["bilateral"]["mean_shift"] < r["two_pass"]["mean_shift"] for r in records)
    return {"means": avg, "cut_vs_single": cut, "wins_vs_unpaired": wins,
            "output_drift_cut_vs_single": drift_cut, "pass": cut >= .25 and wins >= 4}


def exp2d():
    # Stream one layer, batching all seeds and independent input permutations.
    x = [stack_draw(s, 3072) for s in SEEDS]
    h = rmsnorm(np.concatenate(x + [scrambled(a, s) for a, s in zip(x, SEEDS)]))
    states = dict.fromkeys(("fp", "single_w4", "two_pass", "bilateral"), h)
    logs = {}
    for layer in (1, 3, 6):
        u = load_tensor("dory", DORY.format(layer, "up"), rows=(0, 1024), dtype=np.float32)
        d = load_tensor("dory", DORY.format(layer, "down"), cols=(0, 1024), dtype=np.float32)
        states["fp"] = pair_forward(states["fp"], u, d)
        states["single_w4"] = pair_forward(states["single_w4"], rtn(u, 4), rtn(d, 4))
        states["two_pass"] = pair_forward(states["two_pass"], two_pass(u)[0], two_pass(d)[0])
        qu, qd, logs[str(layer)] = balance(u, d)
        states["bilateral"] = pair_forward(states["bilateral"], qu, qd)
        del u, d, qu, qd
    records = []
    for i, seed in enumerate(SEEDS):
        r = {"seed": seed}
        for name, offset in (("real", i), ("scrambled", i + len(SEEDS))):
            sl = slice(offset * N_STACK, (offset + 1) * N_STACK)
            r[name] = {k: output_drift(states["fp"][sl], v[sl])
                       for k, v in states.items() if k != "fp"}
        records.append(r)
    gate = pair_gate([r["real"] for r in records])
    return dict(seeds=records, gate=gate, moments=logs,
                protocol="Dory 1/3/6, squared ReLU residual + RMS. Dense 4.25 bpw: "
                         "W4 or W3 plus sign at scale/4. M_net is the paired sum of "
                         "row/column mean and third central moment shifts in channel RMS units. "
                         "Weight-only sign fit. Gate on final normalized mean shift.",
                scrambled=pair_gate([r["scrambled"] for r in records]),
                verdict=verdict(gate["pass"], gate["cut_vs_single"] >= .25 or
                                gate["wins_vs_unpaired"] >= 4))


def write_json(path, obj):
    data = json.dumps(obj, sort_keys=True, indent=1, allow_nan=False) + "\n"
    fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_TRUNC, 0o600)
    with os.fdopen(fd, "w", encoding="utf-8") as fh:
        fh.write(data)
    return hashlib.sha256(data.encode("utf-8")).hexdigest()


def main():
    start = time.perf_counter()
    self_audit()
    avail = mem_available_kib()
    require(avail > 1_500_000, "insufficient MemAvailable")
    results = dict(strike="LPI-357_ML2_industrial_mfg", seeds=SEEDS, group=GROUP,
                   snapshots=SNAPS, shards=FILES, fixtures=FIXTURES, stack_tokens=N_STACK,
                   probes="Synthetic Gaussian inputs. A adds independent N(0,9) top-16 "
                          "coordinates to N(0,0.25) noise. Null permutes input columns per seed. "
                          "B permutes weight columns. No null samples enter primary means.",
                   grid="Signed symmetric absmax RTN, FP16 scales. Dense except 2:4 pruning.")
    for label, fn in zip("abcd", (exp2a, exp2b, exp2c, exp2d)):
        results["exp2" + label] = timed("exp2" + label, fn)
        require(peak_rss_mib() < 512, "RSS limit exceeded")
    digest = write_json(os.path.join(WORKDIR, "results_ml2.json"), results)
    rss = peak_rss_mib()
    require(rss < 512, "RSS limit exceeded")
    meta = dict(python=sys.version.split()[0], numpy=np.__version__,
                argv=sys.orig_argv, wall_s=time.perf_counter() - start, peak_rss_mib=rss,
                mem_available_kib_start=avail, results_sha256=digest,
                latency_s_mean={k: mean(v) for k, v in META["latency_s"].items()})
    write_json(os.path.join(WORKDIR, "run_meta.json"), meta)
    for label in "abcd":
        exp = results["exp2" + label]
        print("KG-ML2" + label.upper(), exp["verdict"], "pass=" + str(exp["gate"]["pass"]))
    print("RESULTS_SHA256", digest)


if __name__ == "__main__":
    main()

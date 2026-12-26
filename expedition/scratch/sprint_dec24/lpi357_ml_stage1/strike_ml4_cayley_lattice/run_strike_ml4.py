#![REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
"""Offline, single-threaded, FP64 ML-4 slice benchmark. Add --r4 for parity checks."""
import os

os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1", OMP_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", NUMEXPR_NUM_THREADS="1",
                  BLIS_NUM_THREADS="1", VECLIB_MAXIMUM_THREADS="1")
import ast
import hashlib
import json
import math
from pathlib import Path
import resource
import signal
import struct
import subprocess
import sys
import time

PYTHON = "[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3"
SOURCE = Path(__file__).resolve()
ROOT = SOURCE.parent
RESULT = ROOT / "results_ml4.json"
HUB = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub")
SEEDS = (101, 202, 303, 404, 505)
BITS = (3, 4)
G = 64
RANK = 16
N = 256
RSS_KIB = 4 * 1024**2
WALL = 180
SNAPS = {
    "inkling": ("thinkingmachines/Inkling-2-Mini", "c9d028302cd0f035fdf8e7e91f089a4ce94d2195",
                "model-00001-of-00001.safetensors"),
    "dory": ("nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16", "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be",
             "model-00001-of-00002.safetensors"),
    "gemma": ("google/gemma-4-E2B-it", "4adf15748de9e1a0097b6274cee9c15836c41c37", "model.safetensors"),
}
GATE = "model.llm.layers.0.mlp.gate."
GEMMA = "model.language_model.layers.0."
WIDTHS = {
    1536: ("gemma", GEMMA + "self_attn.q_proj.weight"),
    2304: ("inkling", GATE + "weight"),
    3072: ("dory", "model.layers.1.mixer.up_proj.weight"),
    6144: ("gemma", GEMMA + "mlp.down_proj.weight"),
}
VOTERS = (1536, 2304, 3072)
FIXTURES = {}


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def write_json(path, data):
    blob = (json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()
    tmp = path.with_suffix(".tmp")
    tmp.write_bytes(blob)
    tmp.replace(path)
    return blob


def verify():
    """Record child peak RSS separately. Only the parent measures wall time."""
    report = {"python": PYTHON, "source_sha256": sha(SOURCE.read_bytes()), "modes": [],
              "env": {k: os.environ[k] for k in ("CUDA_VISIBLE_DEVICES", "HF_HUB_OFFLINE")},
              "bare_asserts": 0, "wall_limit_s": WALL, "rss_limit_kib": RSS_KIB}
    first = None
    for idx, flags in enumerate(("-I -B", "-I -O -B", "-I -B -W error"), 1):
        out = ROOT / f"mode{idx}.stdout"
        err = ROOT / f"mode{idx}.stderr"
        start = time.monotonic()
        with out.open("wb") as stdout, err.open("wb") as stderr:
            with subprocess.Popen([PYTHON, *flags.split(), SOURCE.name], cwd=ROOT,
                                  stdout=stdout, stderr=stderr) as child:
                _, status, usage = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(status)
        wall = time.monotonic() - start
        require(child.returncode == 0 and not err.stat().st_size, f"{flags} failed, see {err.name}")
        require(wall < WALL and usage.ru_maxrss < RSS_KIB, f"{flags} over budget")
        pair = (RESULT.read_bytes(), out.read_bytes())
        require(first is None or pair == first, f"{flags} byte mismatch")
        first = pair
        jr, sr = map(sha, pair)
        require(jr.encode() in pair[1], "stdout does not identify this result")
        row = dict(flags=flags, exit_code=child.returncode, wall_s=round(wall, 6),
                   peak_rss_kib=usage.ru_maxrss, json_sha256=jr, stdout_sha256=sr,
                   stderr_bytes=err.stat().st_size, json_bytes=len(pair[0]), stdout_bytes=len(pair[1]))
        report["modes"].append(row)
        print(flags, f"{wall:.3f}s", usage.ru_maxrss, "KiB", jr, sr, flush=True)
    report.update(byte_identical=True, stdout_byte_identical=True, json_byte_identical=True,
                  zero_stderr=True, verdict="PASS")
    write_json(ROOT / "r4.json", report)


if __name__ == "__main__":
    require(sys.executable == PYTHON, "use the pinned interpreter")
    require(not any(isinstance(t, ast.Assert) for t in ast.walk(ast.parse(SOURCE.read_bytes()))),
            "bare assertion in runner")
    if sys.argv[1:] == ["--r4"]:
        verify()
        sys.exit(0)
    require(len(sys.argv) == 1, "expected no arguments or --r4")
    signal.alarm(WALL)

import numpy as np
from numpy.linalg import norm


def load(key, model, tensor, start, count, width=None):
    """Full contiguous rows only. All bounds are half-open. Hash original bytes."""
    repo, revision, shard = SNAPS[model]
    path = HUB / ("models--" + repo.replace("/", "--")) / "snapshots" / revision / shard
    with path.open("rb") as f:
        size, = struct.unpack("<Q", f.read(8))
        require(0 < size < 16 * 1024**2, "bad header")
        desc = json.loads(f.read(size))[tensor]
        begin, end = desc["data_offsets"]
        shape = desc["shape"]
        tail = [] if width is None else [width]
        require(shape[1:] == tail and 0 <= start < start + count <= shape[0], "bad slice")
        fmt = "<f4" if width is None else "<u2"
        require(desc["dtype"] == ("F32" if width is None else "BF16"), "unexpected dtype")
        stride = np.dtype(fmt).itemsize * (width or 1)
        require(0 <= begin and end - begin == stride * shape[0] and
                8 + size + end <= os.fstat(f.fileno()).st_size, "shard bounds")
        pos = 8 + size + begin + stride * start
        f.seek(pos)
        buf = f.read(stride * count)
    raw = np.frombuffer(buf, dtype=fmt).reshape(count, *tail)
    FIXTURES[key] = dict(repo=repo, snapshot=revision, shard=shard, tensor=tensor,
                         shape=shape, dtype=desc["dtype"], tensor_data_offsets=[begin, end],
                         rows=[start, start + count], columns=[0, width] if width else None,
                         file_bytes=[pos, pos + len(buf)], slice_shape=raw.shape, sha256=sha(buf))
    if width:
        raw = (raw.astype("<u4") << 16).view("<f4")
    require(np.all(np.isfinite(raw)) and np.any(raw), "invalid slice")
    return raw.astype(np.float64)


def avg(entries):
    entries = list(entries)
    return {k: float(np.mean([r[k] for r in entries])) for k in entries[0]}


def scramble(x, seed):
    return np.ascontiguousarray(x[:, np.random.default_rng(seed + 2000).permutation(x.shape[1])])


def grid(w, bits):
    cap = 2**(bits - 1) - 1
    blocks = w.reshape(len(w), -1, G)
    peak = np.abs(blocks).max(axis=2, keepdims=True)
    scales = np.where(peak > 0, peak / cap, 1.).astype(np.float16).astype(float)
    require(np.all(scales > 0) and np.isfinite(scales).all(), "invalid FP16 scale")
    q = np.clip(np.rint(blocks / scales), -cap, cap).astype(np.int8)
    return q.reshape(w.shape), scales, cap


def decode(q, scales):
    return (q.reshape(len(q), -1, G) * scales).reshape(q.shape)


def bit_cost(rows, d, bits):
    require(d % G == 0, "incomplete group")
    total = rows * (bits * d + 16 * (d // G))
    return dict(code_bits=rows * bits * d, scale_bits=rows * 16 * (d // G),
                total_bits=total, bits_per_row=total // rows)


# KG-ML4A
def fwht(x, d):
    a = x.copy(order="C").reshape(-1, d)
    h = 1
    while h < d:
        pairs = a.reshape(-1, 2, h)
        u, v = pairs[:, 0].copy(), pairs[:, 1].copy()
        pairs[:, 0], pairs[:, 1] = u + v, u - v
        h *= 2
    return a.reshape(x.shape) / np.sqrt(d)


def haar(d):
    # One full frozen Haar basis per width. Row slices and probes vary by seed.
    a = np.random.default_rng([101, d, 41]).standard_normal((d, d))
    q, r = np.linalg.qr(a)
    q *= np.sign(np.diagonal(r))
    del r, a
    gram = q.T @ q
    gram.flat[::d+1] -= 1
    return q, float(norm(gram))


def tr(x):
    return x.swapaxes(-1, -2)


def cayley(a, alpha):
    i = np.eye(a.shape[-1])
    # I+A and I-A commute. Batched solves avoid inverses.
    return np.linalg.solve(i + alpha * a, i - alpha * a)


def skew(g):
    a = g - tr(g)
    return a / np.maximum(norm(a, axis=(-2, -1), keepdims=True), 1e-30)


def c1(w):
    """One tangent per group. Minimize sum of squared row peaks along it."""
    blocks = w.reshape(len(w), -1, G).transpose(1, 0, 2)
    g = np.zeros_like(blocks)
    idx = np.argmax(np.abs(blocks), axis=-1, keepdims=True)
    np.put_along_axis(g, idx, np.take_along_axis(blocks, idx, axis=-1), axis=-1)
    a = skew(tr(g) @ blocks)
    loss = lambda x: np.square(np.max(np.abs(x), axis=-1)).sum(axis=1)
    initial = loss(blocks)
    best = initial.copy()
    q = np.broadcast_to(np.eye(G), a.shape).copy()
    step = np.zeros(len(blocks))
    for alpha in (.03125, .0625, .125, .25, .5, 1.):
        cand = cayley(a, alpha)
        value = loss(blocks @ tr(cand))
        take = value < best
        q[take], best[take], step[take] = cand[take], value[take], alpha
    require(best.sum() < initial.sum(), "C1 did not lower peak loss")
    orth = norm(tr(q) @ q - np.eye(G))
    def apply(x, inverse=False):
        t = x.reshape(len(x), -1, G).transpose(1, 0, 2)
        return (t @ (q if inverse else tr(q))).transpose(1, 0, 2).reshape(x.shape)
    return apply, dict(orth_right=float(orth), orth_left=0., step=step.tolist(),
                       peak_loss_ratio=float(best.sum()/initial.sum()))


def c2(w):
    """One simultaneous left/right fourth-moment descent step, true native dimensions.

    G = W**3. Right skew G.T W - W.T G has support in span([W.T,G.T]).
    Apply the exact full-width Cayley map as identity plus a rank <= 2m update.
    """
    g = w**3
    u, _ = np.linalg.qr(np.concatenate((w.T, g.T), axis=1))
    left = skew(g @ w.T)
    right = skew((g @ u).T @ (w @ u))
    small_i = np.eye(u.shape[1])
    def rotate(x, l, delta):
        return l @ (x + ((x @ u) @ delta.T) @ u.T)
    initial = float(np.sum(w**4))
    best = initial
    ql, change, step = np.eye(len(w)), np.zeros_like(small_i), (0., 0.)
    # Independent radii, same initial tangent point. No probes, quantizer or bit data.
    for sl in (.00390625, .015625, .0625, .25, 1.):
        l = cayley(left, sl)
        for sr in (.0625, .125, .25, .5, 1., 2.):
            delta = cayley(right, sr) - small_i
            z = rotate(w, l, delta)
            loss = float(np.sum(np.square(np.square(z))))
            if loss < best:
                ql, change, step, best = l, delta, (sl, sr), loss
    # Q = I + U D U.T. Factor its full Gram defect U M U.T, including U's FP defect.
    require(best < initial and min(step) > 0, "C2 did not take a bilateral descent step")
    gram = u.T @ u
    r = np.linalg.cholesky(gram).T
    m = change + change.T + change.T @ gram @ change
    def apply(x, inverse=False):
        return rotate(x, ql.T, change.T) if inverse else rotate(x, ql, change)
    return apply, dict(orth_left=float(norm(ql.T @ ql - np.eye(len(w)))),
                       orth_right=float(norm(r @ m @ r.T)), step=step,
                       fourth_loss_ratio=best/initial)


def channels(z):
    a = np.abs(z)
    rms = np.sqrt(np.mean(z*z, axis=1, keepdims=True))
    require(np.all(rms > 0), "empty channel")
    ratio = a / rms
    return dict(worst_crest=float(ratio.max()), outlier_fraction=float((ratio > 3.).mean()),
                worst_outlier_fraction=float((ratio > 3.).mean(axis=1).max()),
                mean_group_peak_sq=float(np.mean(a.reshape(-1, G).max(axis=1)**2)))


def transform_trial(w, probes, h, orth_h):
    d = w.shape[1]
    pad = 1 << (d - 1).bit_length()
    def padded(x, inverse=False):
        if inverse:
            return fwht(x, pad)[:, :d]
        return fwht(np.pad(x, ((0, 0), (0, pad - d))), pad)
    # Normalized Sylvester columns are exactly sign-balanced. Only their
    # common squared norm can differ from one in the represented matrix.
    pad_defect = math.sqrt(pad) * abs(pad * (1. / math.sqrt(pad))**2 - 1)
    transforms = {
        "identity": (lambda x, inverse=False: x, dict(orth_right=0., orth_left=0.)),
        "padded_fwht": (padded, dict(orth_right=pad_defect, orth_left=0.)),
        "block64_fwht": (lambda x, inverse=False: fwht(x, G), dict(orth_right=0., orth_left=0.)),
        "haar": (lambda x, inverse=False: x @ (h if inverse else h.T),
                 dict(orth_right=orth_h, orth_left=0.)),
        "C1": c1(w), "C2": c2(w),
    }
    clean = {k: norm(x @ w.T) for k, x in probes.items()}
    results = {}
    for name, (apply, meta) in transforms.items():
        z = apply(w)
        rt = float(np.max(np.abs(apply(z, True) - w)))
        expected = pad if name == "padded_fwht" else d
        require(rt < 1.e-11 and z.shape == (len(w), expected), f"bad round trip or storage {name}")
        result = dict(transform=meta, roundtrip_max=rt, pre=channels(z))
        for b in BITS:
            codes, s, _ = grid(z, b)
            rounded = decode(codes, s)
            error = apply(rounded, True) - w
            metrics = dict(mse=float(np.mean(error**2)), **channels(rounded))
            for kind, x in probes.items():
                l2 = float(norm(x @ error.T))
                metrics[kind + "_l2"] = l2
                metrics[kind + "_rel_l2"] = l2 / float(clean[kind])
            result[f"w{b}"] = metrics
        results[name] = result
    return results


QUALITY = ("mse", "gaussian_l2", "t4_l2")
REFS = ("identity", "padded_fwht", "block64_fwht")


def compare_a(cases, name, split):
    means, votes, orth = {}, {}, 0.
    for n, case in cases.items():
        means[n] = {}
        votes[n] = {}
        trials = [t[split] for t in case["seeds"]]
        for t in trials:
            info = t[name]["transform"]
            orth = max(orth, info["orth_right"], info["orth_left"])
        for bit in ("w3", "w4"):
            ratios = {ref: [{k: t[name][bit][k] / t[ref][bit][k] for k in QUALITY}
                            for t in trials] for ref in REFS}
            means[n][bit] = {ref: avg(rs) for ref, rs in ratios.items()}
            win = {r: [max(row.values()) <= (.80 if r == "identity" else 1.)
                       for row in ratios[r]] for r in REFS}
            win["both_fwht"] = [a and b for a, b in zip(win["padded_fwht"], win["block64_fwht"])]
            votes[n][bit] = win
    def joined(bit_keys, ref, minimum):
        return [sum(all(votes[n][k][ref][i] for k in bit_keys)
                    for n in VOTERS) >= minimum for i in range(len(SEEDS))]
    counts = {}
    for label, keys in (("w3", ["w3"]), ("w4", ["w4"]), ("joint", ["w3", "w4"])):
        passes = {r: joined(keys, r, 3 if r == "identity" else 2) for r in (*REFS, "both_fwht")}
        passes["all"] = [a and b for a, b in zip(passes["identity"], passes["both_fwht"])]
        counts[label] = {k: sum(v) for k, v in passes.items()}
    identity = all(max(means[n][k]["identity"].values()) <= .80
                   for n in VOTERS for k in ("w3", "w4"))
    joint = counts["joint"]
    passed = orth <= 1e-12 and identity and joint["both_fwht"] >= 4
    partial = (orth <= 1e-12 and identity and joint["padded_fwht"] >= 4 and
               joint["block64_fwht"] < 4)
    return dict(mean_paired_ratios=means, seed_votes=votes, seed_counts=counts,
                identity_all_widths=identity, max_orth=orth,
                verdict="PASS" if passed else "PARTIAL" if partial else "FALSIFIED")


def gate_a():
    cases = {}
    for d, (model, tensor) in WIDTHS.items():
        h, err = haar(d)
        pad = 1 << (d-1).bit_length()
        cost = {f"w{b}": {kind: dict(stored_columns=k, **bit_cost(32, k, b),
                                    bits_per_native_weight=(b+16/G)*k/d)
                          for kind, k in (("native", d), ("padded_fwht", pad))} for b in BITS}
        require(err < 1e-12, "Haar orthogonality")
        rows = []
        for seed in SEEDS:
            key = f"{model}_{d}_{seed}"
            start = int(np.random.default_rng(seed).integers(0, 97))
            w = load(key, model, tensor, start, 32, d)
            rng = np.random.default_rng([seed, d, 40001])
            probes = dict(gaussian=rng.standard_normal((N, d)),
                          t4=rng.standard_t(4, (N, d))/np.sqrt(2.))
            rows.append(dict(seed=seed, fixture=key, row_start=start,
                             real=transform_trial(w, probes, h, err),
                             scrambled=transform_trial(scramble(w, seed), probes, h, err)))
        del h
        cases[d] = dict(model=model, tensor=tensor, width=d, seeds=rows, cost=cost,
                        padding_columns=pad-d, voting=d in VOTERS)
    gate = {k: compare_a(cases, k, "real") for k in ("C1", "C2")}
    null = {k: compare_a(cases, k, "scrambled") for k in ("C1", "C2")}
    verdict = next(v for v in ("PASS", "PARTIAL", "FALSIFIED")
                   if v == "FALSIFIED" or any(t["verdict"] == v for t in gate.values()))
    return dict(verdict=verdict, gate=gate, scrambled=null, cases=cases, protocol=dict(
        voting_widths=VOTERS, supplemental_width=6144, rows_per_seed=32, probes_per_law=N,
        score="Native inverse and crop before MSE or output error. L2 over the full probe matrix. "
              "Paired ratios for MSE, Gaussian and unit-variance t4 L2 must each meet the bound. "
              "Identity uses five-seed mean ratios per width and bit. Both FWHTs must lose or tie "
              "on the same >=2 voting widths at both bits in >=4 paired seeds. Also report stricter "
              "all-in-one seed counts. No pooling candidates, widths, or laws.",
        channels="Quantizer frame. Channel = row. Crest = max abs / row RMS. Outliers exceed "
                 "3 row RMS. Report pre-RTN and dequantized statistics.",
        null="Recompute all methods on the same column permutation of W, RNG seed+2000.",
        haar="Frozen independent full Haar Q per width via Gaussian QR with positive diagonal, "
             "RNG [101,width,41]. Five crop/probe seeds share Q.",
        C1="One right Cayley step per 64 columns for sum of squared row maxima.",
        C2="Independent full-width right and 32-dimensional left Cayley steps for sum W^4.",
        cost="Codes and FP16 scales only. Padded FWHT stores the full next power of two. "
             "Cayley requires compatible neighboring linear maps for free absorption. "
             "Unfused rotations and their storage are not free. No end-to-end speed claim."))


# KG-ML4B. Preserve ML-2A's order, live suffix solve, grids and probe law.
def implosion(w, scales, cap, order, v):
    idx = np.arange(w.shape[1]).reshape(-1, G)[order].ravel()
    design = np.ascontiguousarray(v[idx])
    ref = np.ascontiguousarray(w[:, idx])
    gram = design.T @ design
    drift = np.zeros((len(w), RANK))
    codes = np.empty(w.shape, dtype=np.int8)
    worst = 0.
    for b, col in enumerate(order):
        sl = slice(b * G, (b + 1) * G)
        block = design[sl]
        target = ref[:, sl]
        if b:
            coeff = np.linalg.solve(gram, -drift.T).T
            live = design[b * G:]
            worst = max(worst, float(norm(drift + coeff @ (live.T @ live))))
            target = target + coeff @ block.T
        s = scales[:, col]
        q = np.clip(np.rint(target/s), -cap, cap).astype(np.int8)
        codes[:, idx[sl]] = q
        gram -= block.T @ block
        drift += (s * q - ref[:, sl]) @ block
    require(worst < 1e-10 and norm((decode(codes, scales)-w) @ v - drift) < 1e-12,
            "live solve or code reordering failed")
    return codes, worst


def repair(w, q0, s, cap, v, paired, limits):
    """Disjoint moves per row. Test the exact change of ||e||² for e=(q*s-w)V.

    R1 tests all signed coordinates. R2 tests every ordered pair in each group,
    using a cached squared distance matrix of the 64 basis rows per group.
    Neither routine has access to activations, logits or labels.
    """
    m, d = w.shape
    q = q0.copy()
    initial = (decode(q0, s)-w) @ v
    drift = initial.copy()
    used = np.zeros_like(q, dtype=bool)
    min_drop = math.inf
    v2 = np.sum(v*v, axis=1).reshape(-1, G)
    if paired:
        vg = v.reshape(-1, G, RANK)
        dist = v2[:, :, None] + v2[:, None, :] - 2*(vg @ tr(vg))
        dist[:, np.arange(G), np.arange(G)] = np.inf
    for i, budget in enumerate(limits):
        scale = s[i]
        block = q[i].reshape(-1, G)
        if paired:
            cost = dist * (scale**2)[:, :, None]
            scratch = np.empty_like(cost)
            cost[block == cap, :] = np.inf
            tr(cost)[block == -cap, :] = np.inf
        for _ in range(int(budget)):
            dot = (v @ drift[i]).reshape(-1, G)
            if paired:
                lin = 2*scale*dot
                np.subtract(lin[:, :, None], lin[:, None, :], out=scratch)
                scratch += cost
                flat = int(scratch.argmin())
                if scratch.flat[flat] >= 0:
                    break
                g, rem = divmod(flat, G*G)
                a, b = divmod(rem, G)
                j, k = g*G+a, g*G+b
                step = scale[g, 0] * (v[j] - v[k])
                sign = 1
            else:
                loss = scale * (scale*v2 - 2*np.abs(dot))
                loss[(block == cap) & (dot < 0)] = np.inf
                loss[(block == -cap) & (dot > 0)] = np.inf
                loss.reshape(-1)[used[i]] = np.inf
                j = int(loss.argmin())
                if loss.flat[j] >= 0:
                    break
                sign = -1 if dot.flat[j] > 0 else 1
                step = sign * scale[j//G, 0] * v[j]
            e = drift[i] + step
            drop = float(drift[i] @ drift[i] - e @ e)
            require(drop > 0 and not used[i, j], "invalid coordinate move")
            min_drop = min(min_drop, drop)
            drift[i] = e
            q[i, j] += sign
            used[i, j] = True
            if paired:
                require(not used[i, k] and j != k, "invalid swap")
                q[i, k] -= 1
                used[i, k] = True
                cost[g, [a, b], :] = np.inf
                cost[g, :, [a, b]] = np.inf
    edits = q - q0
    counts = np.count_nonzero(edits, axis=1)
    moves = counts // (2 if paired else 1)
    require(np.array_equal(used, edits != 0) and np.all(moves <= limits), "move accounting")
    if paired:
        require(not np.any(edits.reshape(-1, G).sum(axis=1)) and
                np.array_equal(decode(q, s).sum(axis=1), decode(q0, s).sum(axis=1)),
                "group or row mean changed")
    check = (decode(q, s)-w) @ v
    require(np.max(np.abs(q)) <= cap and norm(check-drift) < 1e-12 and
            norm(check) < norm(initial), "lattice or descent failure")
    return q, moves, dict(moves_by_row=moves.tolist(), moves=int(moves.sum()),
                          changed_codes=int(counts.sum()), min_step_squared_drop=min_drop,
                          objective_norm_before=float(norm(initial)), objective_norm_after=float(norm(check)))


def random_edits(q0, target, cap, rng):
    """Reassign the same signed steps within each row/group, without replacement."""
    out = q0.copy()
    edits = (target-q0).reshape(-1, G)
    groups = out.reshape(-1, G)
    for g in np.flatnonzero(np.any(edits, axis=1)):
        signs = edits[g][edits[g] != 0]
        # Rejection samples a uniform feasible ordered tuple, with distinct indices.
        for _ in range(10000):
            idx = rng.permutation(G)[:len(signs)]
            moved = groups[g, idx] + signs
            if np.max(np.abs(moved)) <= cap:
                groups[g, idx] = moved
                break
        else:
            raise RuntimeError("could not match random control")
    change = (out-q0).reshape(-1, G)
    require(all(np.array_equal((edits == k).sum(axis=1), (change == k).sum(axis=1))
                for k in (-1, 1)), "perturbation budget mismatch")
    return out


def top8(y, bias):
    scores = 1. / (1. + np.exp(-y)) + bias
    return np.sort(np.argsort(scores, axis=1, kind="stable")[:, -8:])


def logsm(y):
    t = y - y.max(axis=1, keepdims=True)
    return t - np.log(np.exp(t).sum(axis=1, keepdims=True))


def make_probes(w, bias, v, seed):
    def draw(key):
        rng = np.random.default_rng(key)
        return (3 * rng.standard_normal((N, RANK)) @ v.T
                + .5 * rng.standard_normal((N, w.shape[1])))
    cal, held = draw(seed), draw(seed + 1000)
    probes = {}
    for name, x in dict(cal=cal, held=held, perp=held - (held @ v) @ v.T,
                        scrambled_cal=scramble(cal, seed), scrambled_held=scramble(held, seed)).items():
        y = x @ w.T
        probes[name] = (x, y, top8(y, bias), logsm(y))
    return probes


def score_b(w, bias, u, v, decoded, probes):
    d = decoded - w
    dv, wv = d @ v, w @ v
    out = dict(protected_norm=float(norm(dv)), prot_drift=float(norm(dv)/norm(wv)),
               hinge_frob=float(norm(dv-u @ (u.T @ dv))),
               unprot_drift=float(norm(d-dv @ v.T)/norm(w-wv @ v.T)))
    # Cov(x) = 9 VV.T + 0.25 I. Split population logit error energy exactly.
    parallel = 9.25 * norm(dv)**2
    perpendicular = .25 * norm(d - dv @ v.T)**2
    out["expected_perp_energy_fraction"] = float(perpendicular/(parallel + perpendicular))
    for key, (x, y, ids, lp) in probes.items():
        yq = x @ decoded.T
        flips = np.any(top8(yq, bias) != ids, axis=1)
        out[key + "_flip"] = float(flips.mean())
        out[key + "_flip_count"] = int(flips.sum())
        out[key + "_frob"] = float(norm(yq-y)/norm(y))
        out[key + "_kl"] = float(np.mean(np.sum(np.exp(lp)*(lp-logsm(yq)), axis=1)))
        if key == "held":
            # Finite draws can have a cross term. Use sum of the component energies.
            a = (x @ v) @ dv.T
            p = yq - y - a
            out["held_perp_energy_fraction"] = float(norm(p)**2 / (norm(a)**2 + norm(p)**2))
    return out


# Unlike ML-2A, the flip gates use independent held-out tokens.
ML2A = {
    3: dict(hinge=0.03633708795195402, held_rtn=0.69375, held_ci=0.63125,
            cal_rtn=0.69140625, cal_ci=0.6515625),
    4: dict(hinge=0.015579300634625846, held_rtn=0.384375, held_ci=0.346875,
            cal_rtn=0.38671875, cal_ci=0.3453125),
}
REPAIRS = ("ci_R1", "ci_R2", "rtn_R1", "rtn_R2")


def gate_b_method(rows, means, name, bits):
    per_seed = []
    for row in rows:
        r = row["scores"]
        y, rt, ci = r[name], r["rtn"], r["ci"]
        held = y["held_flip"]
        random = r[name + "_random"]["held_flip"]
        null = r[name + "_null"]["held_flip"]
        per_seed.append(dict(seed=row["seed"], hinge_cut=1-y["hinge_frob"]/ci["hinge_frob"],
                             protected_cut=1-y["protected_norm"]/ci["protected_norm"],
                             cut_vs_rtn=1-held/rt["held_flip"], cut_vs_random=1-held/random,
                             cut_vs_ml2_random_order=1-held/r["ml2_random_order"]["held_flip"],
                             null_minus_real=null-held, scrambled_probe_minus_real=y["scrambled_held_flip"]-held,
                             perp_frob_ratio=y["perp_frob"]/rt["perp_frob"],
                             perp_kl_ratio=y["perp_kl"]/rt["perp_kl"],
                             held_kl_ratio=y["held_kl"]/rt["held_kl"]))
    y, rt, ci = means[name], means["rtn"], means["ci"]
    plain = [row["scores"][name]["held_flip"] for row in rows]
    null = [row["scores"][name + "_null"]["held_flip"] for row in rows]
    probe = [row["scores"][name]["scrambled_held_flip"] for row in rows]
    gate = dict(hinge_cut=1-y["hinge_frob"]/ci["hinge_frob"],
                hinge_cut_rounded_reference=1-y["hinge_frob"]/{3:.0363, 4:.0156}[bits],
                protected_cut=1-y["protected_norm"]/ci["protected_norm"],
                cut_vs_rtn=1-y["held_flip"]/rt["held_flip"],
                cut_vs_random=1-y["held_flip"]/means[name + "_random"]["held_flip"],
                perp_frob_ratio=y["perp_frob"]/rt["perp_frob"],
                perp_kl_ratio=y["perp_kl"]/rt["perp_kl"],
                held_kl_ratio=y["held_kl"]/rt["held_kl"],
                flip_pass_count=sum(s["cut_vs_rtn"] >= .30 and s["cut_vs_random"] >= .15 for s in per_seed),
                rtn_pass_count=sum(s["cut_vs_rtn"] >= .30 for s in per_seed),
                random_pass_count=sum(s["cut_vs_random"] >= .15 for s in per_seed),
                perp_pass_count=sum(max(s["perp_frob_ratio"], s["perp_kl_ratio"]) <= 1.05 for s in per_seed),
                null_wins=sum(s["null_minus_real"] > 0 for s in per_seed),
                basis_range_gap=min(null)-max(plain), probe_range_gap=min(probe)-max(plain),
                paired=per_seed)
    gate["checks"] = dict(hinge=gate["hinge_cut"] >= .80, flips=gate["flip_pass_count"] >= 4,
                           perpendicular=max(gate["perp_frob_ratio"], gate["perp_kl_ratio"]) <= 1.05,
                           null=gate["basis_range_gap"] > 0 and gate["probe_range_gap"] > 0)
    gate["pass"] = all(gate["checks"].values())
    return gate


def router_bit(w, bias, u, v, order, bits):
    rtn, scales, cap = grid(w, bits)
    ci, live = implosion(w, scales, cap, order, v)
    scales.flags.writeable = False
    bases = dict(ci=ci, rtn=rtn)
    fixed = dict(rtn=rtn, ci=ci)
    audit, budgets = {}, {}
    for name in REPAIRS:
        base, method = name.split("_")
        paired = method == "R2"
        limits = np.full(len(w), 16 if paired else 32)
        fixed[name], budgets[name], audit[name] = repair(w, bases[base], scales, cap, v, paired, limits)
    rows = []
    for seed in SEEDS:
        methods = fixed.copy()
        perm = np.random.default_rng(seed + 3000).permutation(len(order))
        methods["ml2_random_order"], rand_live = implosion(w, scales, cap, perm, v)
        null_v = scramble(v.T, seed).T.copy()
        null_audit = {}
        for k, name in enumerate(REPAIRS):
            base, method = name.split("_")
            start = bases[base]
            rng = np.random.default_rng([seed, 40002, bits, k])
            methods[name + "_random"] = random_edits(start, fixed[name], cap, rng)
            methods[name + "_null"], _, null_audit[name] = repair(
                w, start, scales, cap, null_v, method == "R2", budgets[name])
        # Freeze ALL methods for this trial before drawing either probe split.
        probes = make_probes(w, bias, v, seed)
        scores, hashes = {}, {}
        for name, q in methods.items():
            require(q.dtype == np.int8 and np.max(np.abs(q)) <= cap, "off-grid result")
            hashes[name] = sha(q.tobytes())
            scores[name] = score_b(w, bias, u, v, decode(q, scales), probes)
        rows.append(dict(seed=seed, scores=scores, code_sha256=hashes, null_audit=null_audit,
                         random_order_live_max=rand_live))
    means = {k: avg(row["scores"][k] for row in rows) for k in rows[0]["scores"]}
    ref = ML2A[bits]
    require(abs(means["ci"]["hinge_frob"] - ref["hinge"]) < 1e-12 and
            all(means[m][f"{p}_flip"] == ref[f"{p}_{m}"] for m in ("rtn", "ci")
                for p in ("cal", "held")), "failed ML-2A regression check")
    gate = {name: gate_b_method(rows, means, name, bits) for name in REPAIRS}
    return dict(seeds=rows, means=means, gate=gate, repair_audit=audit,
                ci_live_max=live, ml2a_reproduced=True, grid=bit_cost(len(w), w.shape[1], bits),
                scale_sha256=sha(scales.astype("<f2").tobytes()), added_bits=0, bias_bits=bias.size*32)


def gate_b():
    w = load("router", "inkling", GATE + "weight", 0, 128, 2304)
    bias = load("bias", "inkling", GATE + "bias", 0, 128)
    require(FIXTURES["router"]["sha256"] == "76cce867357e0bdec001d6fefef4f0bec214870a84e956c693cfc29e70d31f46"
            and FIXTURES["bias"]["sha256"] == "e9ca3f3938ca131425d7ee0c03c681a640aedd41d2f16f533f746c15ba250814",
            "ML-2A fixture drift")
    eig, u = np.linalg.eigh(w @ w.T)
    u = u[:, -RANK:]
    v = w.T @ u / np.sqrt(eig[-RANK:])
    require(norm(v.T @ v - np.eye(RANK)) < 1e-10, "nonorthonormal basis")
    blocks = w.shape[1] // G
    sensitivity = norm(w.reshape(len(w), blocks, G).transpose(1, 0, 2)
                       @ v.reshape(blocks, G, -1), axis=(1, 2))
    order = np.argsort(-sensitivity, kind="stable")
    trials = {f"w{b}": router_bit(w, bias, u, v, order, b) for b in BITS}
    passes = {name: all(t["gate"][name]["pass"] for t in trials.values()) for name in REPAIRS}
    return dict(verdict="PASS" if any(passes.values()) else "FALSIFIED",
                pass_both_bits=passes, bits=trials, rank=RANK, top_k=8, order=order.tolist(),
                original_ml2a=ML2A, probe_count_per_split=N,
                protocol=dict(
                    split="ML-2A x=3*N(0,I16)@V.T+0.5*N(0,I2304), calibration seed, held seed+1000. "
                          "No activation fitting. Perpendicular probes remove held projection onto V.",
                    metric="Sigmoid(logits)+F32 bias, stable unordered top-8 set disagreement per token. "
                           "KL on logit softmax. Perpendicular relative Frobenius and KL ratios of means. "
                           "Optimize ||DV||^2. Gate on ML-2A ||(I-UU.T)DV|| vs reproduced unrounded baseline.",
                    diagnostic="Perpendicular share of the sum of squared parallel and perpendicular "
                               "logit errors (excluding sample cross term). Exact expectation uses "
                               "probe variances 9.25 on V and 0.25 off V.",
                    repair="Each row uses up to 32 disjoint unit edits or 16 disjoint within-group swaps. "
                           "Greedy strict descent to cap or local minimum, RTN or CI starts. Frozen scales.",
                    control="Random legal reassignment of identical signed edit counts per row/group. "
                            "Original random block-order CI recorded separately.",
                    null="Permute rows of V (input columns) with seed+2000, same start and real move cap "
                         "per row. Also scramble columns of cal/held probes as a separate test. Clear "
                         "separation interpreted as non-overlapping seed ranges favoring the repair. "
                         "Report paired differences as well. Same method must pass both bits."))


def main():
    a = gate_a()
    b = gate_b()
    payload = dict(strike="ML-4", seeds=SEEDS, group=G, bits=BITS, numpy=np.__version__,
                   grid="Symmetric signed RTN (ties to even), max abs / (2^(b-1)-1), FP16 scale. "
                        "All arithmetic after loading/scale rounding in FP64.",
                   provenance="Rows, columns and absolute shard bytes are half-open. SHA-256 on raw "
                              "slice bytes before decoding. Tensor data offsets relative to data section.",
                   fixtures=FIXTURES, KG_ML4A=a, KG_ML4B=b)
    require(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < RSS_KIB, "RSS limit reached")
    data = write_json(RESULT, payload)
    print("KG-ML4A", a["verdict"])
    print("KG-ML4B", b["verdict"])
    print("results_ml4.json SHA-256", sha(data))


if __name__ == "__main__":
    main()

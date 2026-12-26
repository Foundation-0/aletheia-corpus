#![REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
"""Offline ML-1 projection experiments. Run with -I -B, add --r4 for all modes."""
import os

os.environ.update(CUDA_VISIBLE_DEVICES="", HF_HUB_OFFLINE="1",
                  OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1", OMP_NUM_THREADS="1")
import hashlib
import json
import math
import mmap
from pathlib import Path
import resource
import struct
import subprocess
import sys


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


ROOT = Path(__file__).resolve().parent
PYTHON = "[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3"
RESULT = ROOT / "results_ml1.json"
MIB = 1 << 20


def memory_guard():
    available = next(int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    require(available >= 512 * 1024, "MemAvailable below 512 MiB")
    require(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 300 * 1024,
            "Peak RSS reached 300 MiB")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def parity():
    rows = ["flags\tjson_sha256\tstdout_sha256\tpeak_rss_KiB"]
    expected = None
    for flags in ("-I -B", "-I -O -B", "-I -B -W error"):
        memory_guard()
        # wait4 reports this child's peak, independent of preceding modes.
        with subprocess.Popen([PYTHON, *flags.split(), __file__], cwd=ROOT,
                              stdout=subprocess.PIPE) as proc:
            out = proc.stdout.read()
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            require(proc.returncode == 0, flags + " failed")
        blob = RESULT.read_bytes()
        require(usage.ru_maxrss < 300 * 1024, "RSS limit")
        require(blob == out and (expected is None or expected == blob), "R4 parity failed")
        expected = blob
        rows.append(f"{flags}\t{digest(blob)}\t{digest(out)}\t{usage.ru_maxrss}")
    log = "\n".join(rows) + "\n"
    (ROOT / "r4.tsv").write_text(log)
    print(log, end="")


memory_guard()
if __name__ == "__main__" and sys.argv[1:] == ["--r4"]:
    parity()
    sys.exit(0)

import numpy as np
from numpy.linalg import norm

D = 256
I = np.eye(D)
SEEDS = (101, 202, 303, 404, 505)
HUB = Path("[REDACTED_SECRET:unix_home_path]/.cache/huggingface/hub")
DORY = HUB / "models--nvidia--NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16/snapshots" / (
    "d6a003a0790b0bf3b9b03a3b3f9e452b4b50d5be/model-00001-of-00002.safetensors")
GEMMA = HUB / "models--google--gemma-4-E2B-it/snapshots" / (
    "4adf15748de9e1a0097b6274cee9c15836c41c37/model.safetensors")
DORY_NAMES = [f"model.layers.{i}.mixer.{kind}_proj.weight"
              for i, kind in [(14, "out"), (15, "down"), (19, "o"), (20, "down")]]
GEMMA_NAMES = [f"model.language_model.layers.{i}.mlp.down_proj.weight" for i in range(4, 12)]


def crop(path, name, manifest):
    """Map just the byte range spanning one strided top-left crop. Close before returning."""
    memory_guard()
    with path.open("rb") as f:
        size, = struct.unpack("<Q", f.read(8))
        require(0 < size < 8 * MIB, "Bad safetensors header")
        desc = json.loads(f.read(size))[name]
        rows, cols = desc["shape"]
        start, stop = desc["data_offsets"]
        require(desc["dtype"] == "BF16" and min(rows, cols) >= D and
                0 <= start < stop and stop - start == 2 * rows * cols, name)
        pos = 8 + size + start
        base = pos - pos % mmap.ALLOCATIONGRANULARITY
        length = pos - base + 2 * ((D - 1) * cols + D)
        require(length < 16 * MIB and 8 + size + stop <= os.fstat(f.fileno()).st_size, name)
        with mmap.mmap(f.fileno(), length, access=mmap.ACCESS_READ, offset=base) as buf:
            raw = np.ndarray((D, D), "<u2", buf, pos - base, strides=(cols * 2, 2)).copy()
    w = (raw.astype("<u4") << 16).view("<f4").astype(float)
    require(np.isfinite(w).all() and norm(w) > 0, "Invalid weight")
    manifest[name] = dict(path=str(path.relative_to(HUB)), source=desc, crop_sha256=digest(raw.tobytes()),
                          mapped_bytes=length, frobenius=float(norm(w)))
    memory_guard()
    return w


def quant(x, bits):
    hi = 2 ** (bits - 1) - 1
    scale = np.max(abs(x), axis=-1, keepdims=True) / hi
    scale = np.where(scale > 0, scale, 1.)
    return np.clip(np.rint(x / scale), -hi, hi) * scale


def rel(x, ref):
    return float(norm(x - ref) / norm(ref))


def drift(x, ref):
    # Rows are examples. KL uses hidden coordinates as proxy logits.
    def logp(v):
        u = v - v.max(axis=-1, keepdims=True)
        return u - np.log(np.exp(u).sum(axis=-1, keepdims=True))

    if np.array_equal(x, ref):
        return dict(relative_l2=0., cosine_loss=0., kl=0.)
    p = logp(ref)
    cosine = (x * ref).sum(-1) / (norm(x, axis=-1) * norm(ref, axis=-1))
    return dict(relative_l2=rel(x, ref), cosine_loss=float(np.mean(1 - cosine)),
                kl=float(np.mean((np.exp(p) * (p - logp(x))).sum(-1))))


def haar(rng, n, rank):
    q, r = np.linalg.qr(rng.normal(size=(n, rank)))
    return q * np.sign(np.diag(r))


def cycle(weights, bits):
    # One recurrent step reuses four residual blocks. Same scale for W and Q(W).
    result = I
    for w in weights:
        v = quant(w, bits) if bits else w
        result = (I + .08 * math.sqrt(D) * v / norm(w)) @ result
    return result


def correction(clean, kicked, calibration):
    """Ridge fit the one-loop residual, then project its symmetric part onto damping."""
    x, y = kicked @ calibration, clean @ calibration
    gram = x @ x.T
    reg = .1 * np.trace(gram) / D
    a = np.linalg.solve(gram + reg * I, x @ (y - x).T).T
    j = (a - a.T) / 2
    eig, basis = np.linalg.eigh(-(a + a.T) / 2)
    damping = (basis * np.maximum(eig, 1e-5)) @ basis.T
    require(norm(j + j.T) < 1e-12 and np.linalg.eigvalsh(damping).min() > 0, "J or M")
    ops = {}
    for name, turn, gamma in (("both", 1, 1), ("skew", 1, 0), ("gradient", 0, 1)):
        half = .5 * (turn * j - gamma * damping)
        op = np.linalg.solve(I - half, I + half)
        if gamma:
            require(norm(op, 2) < 1, "Dissipative Cayley not contractive")
        else:
            require(norm(op.T @ op - I) < 1e-10, "Skew lost orthogonality")
        ops[name] = op
    return ops


def trajectory(clean, kicked, op, inputs):
    # One W4 cycle supplies the nonzero h0 error. No oracle in subsequent steps.
    ref = own = clean @ inputs
    noisy = impulse = kicked @ inputs
    initial = float(norm(noisy - ref))
    require(initial > 0, "Empty kick")
    jc, jq = op @ clean, op @ kicked
    result = {"initial_kick": initial, "rho_w4": float(max(abs(np.linalg.eigvals(jq)))),
              "rho_clean": float(max(abs(np.linalg.eigvals(jc)))), "steps": {}}
    for k in range(1, 9):
        ref, own = clean @ ref, jc @ own
        noisy, impulse = jq @ noisy, jc @ impulse
        if k in (4, 6, 8):
            result["steps"][k] = dict(
                repeated=drift(noisy.T, own.T), common=drift(noisy.T, ref.T),
                isolated=drift(impulse.T, own.T), clean_overhead=rel(own, ref),
                recovery=float(norm(noisy - own) / initial),
                isolated_recovery=float(norm(impulse - own) / initial))
    return result


def experiment_a(weights):
    clean, kicked = cycle(weights, None), cycle(weights, 4)
    trials = []
    for seed in SEEDS:
        memory_guard()
        rng = np.random.default_rng(seed)
        # Independent calibration and OOD batches, with common channel anisotropy.
        scale = np.geomspace(.5, 2., D)[:, None]
        calibration = scale * rng.normal(size=(D, 256))
        test = scale * rng.standard_t(4, size=(D, 48)) / math.sqrt(2)
        test[::17] *= 2
        ops = correction(clean, kicked, calibration)
        arms = {name: trajectory(clean, kicked, op, test) for name, op in {**ops, "raw": I}.items()}
        # Scramble the correction inputs, undo the basis change at its output.
        # All arms see the identical W4 error and common clean reference.
        sign = rng.choice([-1., 1.], size=D)
        rot = haar(rng, D, D)
        for name, null in (("sign", sign[:, None] * ops["both"] * sign),
                           ("orthogonal", rot.T @ ops["both"] @ rot)):
            arms[name] = trajectory(clean, kicked, null, test)
        # Second null definition: transform the held-out batch before the whole stack.
        arms["input_sign"] = trajectory(clean, kicked, ops["both"], sign[:, None] * test)
        arms["input_orthogonal"] = trajectory(clean, kicked, ops["both"], rot @ test)
        scores = {name: a["steps"][8]["common"]["cosine_loss"] for name, a in arms.items()}
        improvements = {name: 1 - scores["both"] / scores[name] for name in
                        ("skew", "gradient", "sign", "orthogonal", "raw",
                         "input_sign", "input_orthogonal")}
        own = {name: a["steps"][8]["repeated"]["cosine_loss"] for name, a in arms.items()}
        own_win = own["both"] <= .85 * min(own["gradient"], own["skew"])
        trials.append(dict(seed=seed, arms=arms, improvements=improvements, own_win=own_win,
                           beats_both=min(improvements["skew"], improvements["gradient"]) >= .15))
    wins = sum(t["beats_both"] for t in trials)
    def paired_sign(name):
        count = sum(t["improvements"][name] > 0 for t in trials)
        return dict(wins=count, p_one_sided=sum(math.comb(5, n) for n in range(count, 6)) / 32)

    nulls = {name: paired_sign(name) for name in ("sign", "input_sign", "orthogonal",
                                                 "input_orthogonal")}
    overhead = max(s["clean_overhead"] for t in trials for s in t["arms"]["both"]["steps"].values())
    means = {name: float(np.mean([t["arms"][name]["steps"][8]["common"]["cosine_loss"]
                                  for t in trials])) for name in arms}
    return dict(trials=trials, joint_wins=wins, nulls=nulls,
                own_reference_joint_wins=sum(t["own_win"] for t in trials),
                max_clean_overhead=overhead, k8_mean_cosine_loss=means,
                verdict="PROMOTE_TO_STAGE2" if wins >= 4 and nulls["input_sign"]["p_one_sided"] < .05
                and overhead <= .05
                else "FALSIFIED")


def unit(x):
    n = norm(x, axis=0, keepdims=True)
    require(np.min(n) > 1e-14, "Degenerate vector")
    return x / n


def perpendicular(q, v):
    return v - q @ (q.T @ v)


def evaluate(delta, base, target):
    """Columns are target key then retained anchors. Read out actual edited values."""
    edited = base + delta
    return dict(error=rel(edited[:, 0] - base[:, 0], target),
                anchor=float(norm(edited[:, 1:] - base[:, 1:], axis=0).max()))


def capped(update, cap):
    # Stay on the feasible side even if the BLAS norm rounds upward.
    update *= min(1., cap * (1 - 8 * np.finfo(float).eps) / norm(update))
    require(norm(update) <= cap, "Frobenius cap exceeded")
    return update


def lora(rng, q, k, target, rank, tau):
    """Projected gradient on both low-rank factors. Clamp their product after each step."""
    left = haar(rng, D, rank)
    right = np.linalg.qr(perpendicular(q, rng.normal(size=(D, rank))))[0]
    left *= math.sqrt(tau / math.sqrt(rank))
    right *= math.sqrt(tau / math.sqrt(rank))
    kp = perpendicular(q, k)
    for _ in range(32):
        residual = target - left @ (right.T @ k)
        dl = np.outer(residual, right.T @ k)
        dr = np.outer(kp, left.T @ residual)
        left += .5 * dl
        right += .5 * dr
        frob = math.sqrt(float(np.sum((left.T @ left) * (right.T @ right))))
        factor = math.sqrt(min(1., tau / frob))
        left *= factor
        right *= factor
    update = capped(left @ right.T, tau)
    require(norm(update @ q) < 1e-11, "LoRA constraints")
    singular = np.linalg.svd(np.linalg.qr(left, mode="r") @ np.linalg.qr(right, mode="r").T,
                             compute_uv=False)
    return update, int(np.sum(singular > 1e-12))


def layer_data(weights, rotations, first, rng):
    # The key stream is frozen and distinct from the additive value stream.
    # Orthogonal polar transport fixes sin(theta). The second pass allows it to vary.
    x = first
    layers = []
    for i, w in enumerate(weights):
        q = np.linalg.qr(x[:, 1:])[0]
        kp = perpendicular(q, x[:, 0])
        sine = float(norm(kp))
        sub = np.linalg.qr(perpendicular(q, rng.normal(size=(D, 16))))[0]
        random_k = sub @ (sub.T @ kp)
        y = w @ x
        layers.append((x, y, kp, random_k, sine))
        if rotations is not None:
            x = rotations[i] @ x
        else:
            x = unit(x + np.tanh(D * y / norm(w)) / math.sqrt(D))
    return layers


def distribute(layers, target, tau, depth):
    """Use equal l1-of-Frobenius caps. Scale back only when recall would overshoot."""
    active = layers[:depth]
    capacity = sum(tau * row[4] for row in active)
    base = sum(row[1] for row in active)
    results = {}
    for method in ("perp", "random16", "naive", "single_total"):
        keys = {"perp": [row[2] for row in active],
                "random16": [row[3] for row in active],
                "naive": [row[0][:, 0] for row in active],
                "single_total": [active[0][2]]}[method]
        cap = tau * depth / len(keys)
        amount = min(cap, 1. / sum(float(norm(k)) for k in keys))
        delta = np.zeros_like(base)
        spent = 0.
        for key, (x, *_) in zip(keys, active[:len(keys)], strict=True):
            edit = capped(amount * np.outer(target, unit(key)), cap)
            cost = float(norm(edit))
            spent += cost
            delta += edit @ x
        require(spent <= tau * depth, "Total budget exceeded")
        results[method] = dict(**evaluate(delta, base, target), spent=spent)
        if method == "naive":
            shrink = min(1., .01 / max(results[method]["anchor"], 1e-15))
            results["naive_anchor_capped"] = dict(**evaluate(shrink * delta, base, target),
                                                   spent=spent * shrink)
        else:
            require(results[method]["anchor"] < 1e-10, "Exact anchor violation")
    require(abs(results["perp"]["error"] - max(0., 1 - capacity)) < 1e-10,
            "Depth capacity mismatch")
    return dict(depth=depth, capacity=capacity, methods=results)


def experiment_b(weights):
    rotations = []
    for w in weights:
        u, _, vh = np.linalg.svd(w, full_matrices=False)
        rotations.append(u @ vh)
    records = []
    worst_gap = {4: 0., 16: 0.}
    for seed in SEEDS:
        for p in (16, 64, 128):
            memory_guard()
            rng = np.random.default_rng([seed, p])
            q = haar(rng, D, p)
            k = math.sqrt(.75) * q @ unit(rng.normal(size=p)) + .5 * unit(
                perpendicular(q, rng.normal(size=D)))
            target = unit(rng.normal(size=D))
            x = np.column_stack((k, q))
            kp = perpendicular(q, k)
            require(abs(norm(kp) - .5) < 1e-12 and abs(norm(k) - 1) < 1e-12, "Key geometry")
            exact = np.outer(target, kp) / (kp @ kp)
            require(norm(exact @ k - target) < 1e-12 and norm(exact @ q) < 1e-12
                    and abs(norm(exact) - 2) < 1e-12, "Minimum-norm witness")
            transports = {"fixed": layer_data(weights, rotations, x, rng),
                          "varying": layer_data(weights, None, x, rng)}
            base = weights[0] @ x
            for tau in (.15, .50):
                rank1 = capped(exact.copy(), tau)
                best = evaluate(rank1 @ x, base, target)
                require(abs(best["error"] - (1 - .5 * tau)) < 1e-12 and best["anchor"] < 1e-12
                        and norm(rank1) <= tau, "Rank-1 saturation")
                ranks = {1: dict(**best, frobenius=float(norm(rank1)))}
                for rank in (4, 16):
                    edit, actual_rank = lora(rng, q, k, target, rank, tau)
                    metrics = evaluate(edit @ x, base, target)
                    advantage = best["error"] - metrics["error"]
                    worst_gap[rank] = max(worst_gap[rank], advantage)
                    ranks[rank] = dict(**metrics, frobenius=float(norm(edit)),
                                       numerical_rank=actual_rank, advantage=advantage)
                    require(metrics["anchor"] < 1e-10 and actual_rank == rank, "Clamped LoRA")
                runs = {}
                for mode, layers in transports.items():
                    sines = [row[4] for row in layers]
                    if mode == "fixed":
                        require(max(abs(s - .5) for s in sines) < 1e-12, "Angle changed")
                    runs[mode] = dict(sines=sines, depths=[distribute(layers, target, tau, l)
                                                          for l in (2, 4, 8)])
                records.append(dict(seed=seed, anchors=p, tau=tau, single=ranks, depth=runs))
    wall = max(worst_gap.values()) <= 1e-10
    summary = {}
    for mode in ("fixed", "varying"):
        gate = [r["depth"][mode]["depths"][-1]["methods"] for r in records if r["tau"] == .15]
        errors = [g["perp"]["error"] for g in gate]
        hits = sum(g["perp"]["error"] <= .10 and g["perp"]["anchor"] <= .01 and
                   g["perp"]["error"] < min(g["random16"]["error"], g["naive"]["error"])
                   for g in gate)
        summary[mode] = dict(gate_cells=hits, n=len(gate), min_recall=1 - max(errors),
                             max_recall=1 - min(errors), max_anchor=max(g["perp"]["anchor"] for g in gate),
                             means={m: {v: float(np.mean([g[m][v] for g in gate]))
                                        for v in ("error", "anchor")} for m in gate[0]})
    escape = summary["fixed"]["gate_cells"] == 15
    return dict(trials=records, max_positive_advantage=worst_gap, wall_pass=wall,
                escape_pass=escape, tau015_depth8=summary,
                verdict="PROMOTE_TO_STAGE2" if wall and escape else "PARTIAL" if wall else "FALSIFIED")


# C. Compare three fixed operators on the same 85 triples, ignoring channel 256.
WIDTH = 255
LENGTH = 24
CUTS = (1, 6, 15, 16, 17, 23)
ARMS = ("rms", "rms_llg", "ball")
PRECISIONS = ("fp", "w8a8", "w4a8")


def dot(x, y):
    return (x * y).sum(-1, keepdims=True)


def rms(x):
    return x / np.sqrt((x * x).mean(-1, keepdims=True) + 1e-6)


def mobius(a, x):
    aa, xx, ax = dot(a, a), dot(x, x), dot(a, x)
    return ((1 + 2 * ax + xx) * a + (1 - aa) * x) / (1 + 2 * ax + aa * xx)


def spin_maps(x, field):
    """Same bounded field, damping and angle. Exact S2 flow and H3 Cayley extension."""
    size = np.sqrt(dot(field, field))
    axis = field / np.maximum(size, 1e-30)
    strength = .30 * np.tanh(size)
    y, t = .5 * strength, .5 * strength
    phi = 2 * np.arctan(t)
    parallel = dot(axis, x)
    cross = np.cross(axis, x)
    tangent = x - parallel * axis
    # S2 action of P+ + exp(-y + i phi) P- in Bloch coordinates.
    c = np.tanh(y)
    llg = ((parallel + c) * axis + (np.cos(phi) * tangent + np.sin(phi) * cross)
           / np.cosh(y)) / (1 + parallel * c)
    # Cayley rotation followed by a Möbius translation parallel to its axis.
    rotated = ((1 - t*t) * x + 2*t * cross + 2*t*t * parallel * axis) / (1 + t*t)
    ball = mobius(np.tanh(.5 * y) * axis, rotated)
    return llg, ball


def causal_run(originals, weights, arm, bits):
    # Run all candidate update formulas at identical shape, selecting just one.
    # The ball path has no dependency on either RMSNorm result.
    shape = (*originals.shape[:-1], WIDTH // 3, 3)
    triples = originals.reshape(shape)
    square = dot(triples, triples)
    state = {"rms": rms(originals) / math.sqrt(3),
             "rms_llg": (triples / np.sqrt(square)).reshape(originals.shape),
             "ball": (triples / np.sqrt(1 + square)).reshape(originals.shape)}[arm]
    outputs = []
    counts = np.arange(1, LENGTH + 1)[None, :, None]
    for k in range(8):
        context = .75 * state + .25 * np.cumsum(state, axis=1) / counts
        normalized = rms(context)
        inputs = math.sqrt(3) * context if arm == "ball" else normalized
        dense = quant(inputs, 8) if bits else inputs
        field = dense @ weights[k % 4].T
        field = quant(field, 8) if bits else field
        plain = rms(state + .15 * field) / math.sqrt(3)
        sphere, ball = spin_maps(state.reshape(shape), field.reshape(shape))
        if arm == "rms_llg":
            require(np.max(abs(dot(sphere, sphere) - 1)) < 1e-11, "Sphere constraint")
            require(np.max(abs(sphere - ball)) < 1e-11, "Boundary twin mismatch")
        if arm == "ball":
            require(np.max(dot(ball, ball)) < 1, "Ball escaped")
        state = {"rms": plain, "rms_llg": sphere, "ball": ball}[arm].reshape(originals.shape)
        require(np.isfinite(state).all(), "Nonfinite state")
        outputs.append((state, inputs))
    return outputs


def prefix_check(states):
    maximum, changed = 0., 0
    for index, cut in enumerate(CUTS, start=1):
        a, b = states[0], states[index]
        changed += int(np.count_nonzero(a[:cut].view(np.uint64) != b[:cut].view(np.uint64)))
        maximum = max(maximum, float(np.max(abs(a[:cut] - b[:cut]))))
        require(np.max(abs(a[cut] - b[cut])) > 1e-8, "Insensitive current token")
    return maximum, changed


def crest(x):
    return float(np.mean(np.max(abs(x), axis=-1) / np.sqrt((x*x).mean(axis=-1))))


def experiment_c(weights):
    runs = []
    prepared = {}
    for precision, bits in zip(PRECISIONS, (0, 8, 4)):
        prepared[precision] = []
        for w in weights:
            w = w[:WIDTH, :WIDTH]
            v = quant(w, bits) if bits else w
            prepared[precision].append(v * math.sqrt(WIDTH) / norm(w))
    for seed in SEEDS:
        memory_guard()
        rng = np.random.default_rng(seed)
        x = rng.standard_t(4, size=(1 + len(CUTS), LENGTH, WIDTH)) / math.sqrt(2)
        for index, cut in enumerate(CUTS, start=1):
            x[index, :cut] = x[0, :cut]
        planted = x.copy()
        planted[:, :-1] += x[:, 1:]
        require(prefix_check(planted)[1] > 0, "Missed future read")
        for arm in ARMS:
            for precision in PRECISIONS:
                data = causal_run(x, prepared[precision], arm, precision != "fp")
                if precision == "fp":
                    reference = data
                steps = []
                for k, ((states, inputs), (clean, _)) in enumerate(zip(data, reference), start=1):
                    maximum, changes = prefix_check(states)
                    steps.append(dict(k=k, a3_max=maximum, a3_diffs=changes, crest=crest(states[0]),
                                      input_crest=crest(inputs[0]), **drift(states[0], clean[0])))
                runs.append(dict(seed=seed, arm=arm, precision=precision, steps=steps,
                                 k4_to_8=rel(data[-1][0][0], data[3][0][0]),
                                 drift_increase=steps[-1]["relative_l2"] - steps[3]["relative_l2"]))
    changes = sum(s["a3_diffs"] for row in runs for s in row["steps"])
    summary = {}
    wins = {"rms": [], "rms_llg": []}
    for precision in PRECISIONS:
        summary[precision] = {}
        for arm in ARMS:
            cells = [r for r in runs if r["precision"] == precision and r["arm"] == arm]
            end = {metric: float(np.mean([r["steps"][-1][metric] for r in cells]))
                   for metric in ("crest", "input_crest", "relative_l2", "cosine_loss", "kl")}
            end["k4_to_8"] = float(np.mean([r["k4_to_8"] for r in cells]))
            summary[precision][arm] = end
        if precision != "fp":
            group = summary[precision]
            for control in ("rms", "rms_llg"):
                for metric in ("crest", "relative_l2"):
                    ratio = group["ball"][metric] / group[control][metric]
                    group["ball"][metric + "_over_" + control] = ratio
                    wins[control].append(ratio < 1)

    def grade(flags):
        if changes or not any(flags):
            return "FALSIFIED"
        return "PROMOTE_TO_STAGE2" if all(flags) else "PARTIAL"

    combined = wins["rms"] + wins["rms_llg"]
    return dict(trials=runs, k8_means=summary, a3_bit_diffs=changes, cuts=CUTS,
                a3_comparisons=len(runs)*8*len(CUTS), planted_detected=True,
                wins=sum(combined), comparisons=len(combined), verdict=grade(combined),
                by_control={name: grade(flags) for name, flags in wins.items()})


def main():
    require(sys.argv[1:] == [], "Usage: run_strike_ml1.py [--r4]")
    manifest = {}
    dory = [crop(DORY, name, manifest) for name in DORY_NAMES]
    a = {"dory": experiment_a(dory)}
    c = experiment_c(dory)
    del dory
    gemma = [crop(GEMMA, name, manifest) for name in GEMMA_NAMES]
    a["gemma"] = experiment_a(gemma[:4])
    b = experiment_b(gemma)
    report = dict(
        scope="LPI-357 ML-1. Frozen top-left 256x256 BF16 crops. Synthetic states, no LM inference.",
        numpy=np.__version__, python=sys.version.split()[0], seeds=SEEDS, tensors=manifest,
        protocol={
            "A": [
                "Dory primary, Gemma replication. Each cycle = four listed projections in order.",
                "F_i = I + .08 sqrt(256) W_i / ||W_i||F. W4 nearest-even symmetric per output row.",
                "h0 = one full cycle. Repeated W4 vs isolated initial W4. One correction per later cycle.",
                "Ridge on 256 Gaussian pairs. Symmetric damping eigenvalue floor 1e-5, skew via Cayley.",
                "48 independent Student-t4 held-out columns with extra scale on every 17th channel.",
                "input_sign/input_orthogonal scramble test batch. sign/orthogonal conjugate correction only.",
                "Exact one-sided paired sign test vs input_sign. Other nulls and own-reference wins diagnostic.",
                "Common K8 cosine loss gates. Worst clean relative L2 at K4/6/8 gates. Own clean recovery.",
                "KL(clean||perturbed) on hidden softmax. rho = exact one-cycle Jacobian spectral radius."
            ],
            "A_layers": {"dory": DORY_NAMES, "gemma": GEMMA_NAMES[:4]},
            "B": [
                "Gemma 4..11, unit k,r and orthonormal anchors. Frozen keys, additive sum of edited W_l x_l.",
                "Fixed angle via polar(W_l), sensitivity via unit(x+tanh(256 W_l x/||W_l||F)/16).",
                "Identity value transport. Rank-4/16 projected factor descent, 32 steps. No target gain.",
                "Depth budget is sum of per-layer Frobenius caps. Single_total puts all on first layer.",
                "random16 optimizes inside random anchor-null subspace. Naive uses raw key, also shown capped.",
                "Gate at fixed angle across 15 seed by anchor pairs. Recovery = 1 - relative error."
            ],
            "C": [
                "Dory A order, one 255x255 crop/step. 85 triples, length 24, causal prefix mean mix .25.",
                "All formulas executed, same dense weights. Plain RMS, RMS-driven BoundedLLG, zero-RMS H3.",
                "S2 Bloch equivalent of bounded spinor multiplier exp(-y+i phi), verified on H3 boundary.",
                "A8 per-token dense inputs and field outputs. FP64 state, symmetric nearest-even W per row.",
                "Crest = mean token peak/RMS of state. K8 relative L2 vs own FP. k4_to_8 = state change.",
                "Bitwise suffix mutation test on each step. Require zero differences, strict lower mean crest",
                "and K8 L2 at both precisions vs both controls. Mixed wins with no leak are PARTIAL."
            ]},
        ML1A=a, ML1B=b, ML1C=c)
    memory_guard()
    payload = (json.dumps(report, allow_nan=False, sort_keys=True, indent=2) + "\n").encode()
    memory_guard()
    RESULT.write_bytes(payload)
    sys.stdout.buffer.write(payload)


if __name__ == "__main__":
    main()

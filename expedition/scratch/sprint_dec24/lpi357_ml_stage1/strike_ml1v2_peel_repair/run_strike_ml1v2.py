#![REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
"""ML-1v2. CPU-only projection experiments. Run with -I -B, add --r4 for all modes."""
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
import time


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


ROOT = Path(__file__).resolve().parent
PYTHON = "[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3"
RESULT = ROOT / "results_ml1v2.json"
MIB = 1 << 20


def memory_guard():
    available = next(int(line.split()[1]) for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    require(available >= 512 * 1024, "MemAvailable below 512 MiB")
    require(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss < 512 * 1024,
            "Peak RSS reached 512 MiB")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def parity():
    rows = ["flags\tjson_sha256\tstdout_sha256\tpeak_rss_KiB\tseconds"]
    expected = None
    for flags in ("-I -B", "-I -O -B", "-I -B -W error"):
        memory_guard()
        # wait4 reports this child's peak, independent of preceding modes.
        start = time.monotonic()
        with subprocess.Popen([PYTHON, *flags.split(), __file__], cwd=ROOT,
                              stdout=subprocess.PIPE) as proc:
            out = proc.stdout.read()
            _, status, usage = os.wait4(proc.pid, 0)
            proc.returncode = os.waitstatus_to_exitcode(status)
            require(proc.returncode == 0, flags + " failed")
        seconds = time.monotonic() - start
        require(seconds < 30, "30s runtime exceeded")
        blob = RESULT.read_bytes()
        require(usage.ru_maxrss < 512 * 1024, "RSS limit")
        require(blob == out and (expected is None or expected == blob), "R4 parity failed")
        expected = blob
        rows.append(f"{flags}\t{digest(blob)}\t{digest(out)}\t{usage.ru_maxrss}\t{seconds:.3f}")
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
GEMMA_NAMES = [f"model.language_model.layers.{i}.mlp.down_proj.weight" for i in range(4, 20)]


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



# ML-1 734000bb381b, in Dory order then Gemma 4..11.
ML1_HASHES = (
    "14c271a19e429966ec820951d622919f2d1bdcb28e9cfb73d2be73515b687a38",
    "80296ffc796b335894ef58df8fdd3633bedf9a3ab71b288b446c710dc9c3e4e7",
    "a02fb6ffb8bc9844f47b0cbbe65c6e00d2b56ee8eed133215695660201bab982",
    "1800f3985119b9e393ea925c3b0c758386bddcfa159c8bc962ad519c51995497",
    "e081d7af465b51075b78f1d07b22b26a96923b90a75c793b28f82ea4a39d7721",
    "e8f5971c28bf365f8c4c514fe09cd20a4e42b622760771b194e8902f27793588",
    "500f8c9fe98cb8ee4b213a6f762e37b58acfb97b888540d525499c8cdca0461d",
    "ade1aa3e5d9abfef0f26c59b2cf811e9b80ea5313468be09e62ea0b9290c21f7",
    "44f978f3170817ffa0b88a7a101e0e568590ba6113e5f504f1b8dbd0976c7758",
    "a6d9411a3df44a16a7c27a1f546997b6cc70727581af0da53f04f9e2ebe0a656",
    "26726da5b74ff8b29727b57bdc7370e78fc5e102f58b6a1cb3a53bb240d2467f",
    "c0029a8f2932a86ce24c1edc92e225b8e9e1dadc0e9777c75c369fc22a9b5949",
)


def cayley(generator):
    return np.linalg.solve(I - .5 * generator, I + .5 * generator)


def residual_operators(f, delta, calibration):
    """One split step of e' = J e - M e. Both generators use calibration only."""
    kick = delta @ calibration
    cov = kick @ kick.T
    values, vectors = np.linalg.eigh(cov)
    rates = .25 + 1.25 * values / (values + values.mean())
    m = (vectors * rates) @ vectors.T
    # Turn the transported kick away from the next forcing. For skew J,
    # <a,J b> = -<J a,b>. Polar factor maximizes the former at unit spectral norm.
    a, b = f @ kick, delta @ (f @ calibration)
    cross = a @ b.T
    skew = cross - cross.T
    # The skew polar factor is a quarter-turn on every nonzero mode.
    u, _, vh = np.linalg.svd(skew, full_matrices=False)
    polar = u @ vh
    j = polar - polar.T
    turn, damp = cayley(j), cayley(-m)
    require(norm(turn.T @ turn - I) < 1e-11 and norm(damp, 2) < 1 and
            np.linalg.eigvalsh(m).min() > 0, "Invalid split flow")
    return turn, damp


def gauge(w):
    """Reduce the sum of squared row peaks, a surrogate for W4 scale squared."""
    q, v = I, w
    rows = np.arange(D)
    # Tangent gradient for v -> exp(H) v exp(-H), with H skew.
    for step in range(16):
        idx = (rows, abs(v).argmax(axis=1))
        grad = np.zeros_like(v)
        grad[idx] = v[idx]
        g = grad @ v.T - v.T @ grad
        j = .5 * (g - g.T)
        eta = (.25 / math.sqrt(step + 1)) * math.sqrt(D) / norm(j)
        q = cayley(-eta * j) @ q
        v = q @ w @ q.T
    # Express the product as one Cayley Q=(I-J/2)(I+J/2)^-1.
    gen = np.linalg.solve(I + q, I - q)
    q1 = cayley(-(gen - gen.T))
    require(norm(q1 - q) < 1e-10 and norm(q1.T @ q1 - I) < 1e-11, "Cayley gauge")
    return q1


def gauge_cycle(weights, gauges):
    # Same original FP scale as ML-1. The residual representation preserves
    # exact zeros. Check the unfused FP round trip separately.
    fp, w4, unfused = I, I, I
    for w, q in zip(weights, gauges, strict=True):
        v = q @ w @ q.T
        def block(matrix):
            return I + .08 * math.sqrt(D) * matrix / norm(w)

        def fused(stored):
            return block(w + q.T @ (stored - v) @ q)

        fp = fused(v) @ fp
        stored = quant(v, 4)
        w4 = fused(stored) @ w4
        unfused = block(q.T @ v @ q) @ unfused
        require(rel(fused(stored), block(q.T @ stored @ q)) < 1e-12, "Gauge W4 round trip")
    require(rel(unfused, fp) < 1e-12, "Gauge round trip")
    return fp, w4, unfused


def run_path(inputs, initial, op, fp, propagate, flow):
    """Four dense products each step, including identity and zero controls."""
    state = initial @ inputs
    error = (initial - fp) @ inputs
    delta = op - fp
    states = [state]
    for _ in range(8):
        pre = propagate @ error + delta @ state
        error = flow @ pre
        state = op @ state + (error - pre)
        states.append(state)
    return states, error


def trajectory(f, raw, fp, w4, roundtrip, feedback, flow, inputs):
    # One identical ML-1 W4 h0, then eight controlled cycles. The injected
    # residual is computed at the noisy state, never at a held-out clean state.
    transport = fp if feedback else np.zeros_like(fp)
    delta = w4 - fp
    noisy, residual = run_path(inputs, raw, w4, fp, transport, flow)
    own, zero = run_path(inputs, f, fp, fp, transport, flow)
    require(not np.any(zero), "Nonzero clean accumulator")
    if feedback:
        require(rel(noisy[-1] - residual, own[-1]) < 1e-12, "Feedback identity")
    ref = [f @ inputs]
    check = [f @ inputs]
    for _ in range(8):
        ref.append(f @ ref[-1])
        check.append(roundtrip @ check[-1])
    initial = norm(noisy[0] - own[0])
    require(initial > 0, "Missing W4 kick")
    clean = [rel(x, y) for x, y in zip(own, ref, strict=True)]
    unfused = [rel(x, y) for x, y in zip(check, ref, strict=True)]
    scores = {}
    for k in (4, 6, 8):
        scores[k] = dict(**drift(noisy[k].T, own[k].T),
                         recovery=float(norm(noisy[k] - own[k]) / initial))
    return dict(steps=scores, clean_rel_l2=clean, unfused_max_rel_l2=max(unfused),
                cycle_kick_fro=float(norm(delta)), h0_kick=float(initial))


def summarize_a(trials):
    def sign_test(name):
        wins = sum(t["improvement"][name] > 0 for t in trials)
        n = len(trials)
        return dict(wins=wins, p=sum(math.comb(n, j) for j in range(wins, n+1)) / 2**n)

    nulls = {name: sign_test(name) for name in
             trials[0]["arms"] if name.endswith(("_sign", "_haar"))}
    means = {name: float(np.mean([t["arms"][name]["steps"][8]["cosine_loss"] for t in trials]))
             for name in trials[0]["arms"]}
    overhead = max(max(a["clean_rel_l2"]) for t in trials for a in t["arms"].values())
    unfolded = max(a["unfused_max_rel_l2"] for t in trials for a in t["arms"].values())
    require(max(overhead, unfolded) <= 1e-12, "Zero kick changed clean trajectory")
    joint = sum(t["joint_win"] for t in trials)
    gates = dict(clean=overhead < 1e-10, both_controls=joint >= 4,
                 input_sign=nulls["input_sign"]["p"] < .05,
                 correction_sign=nulls["correction_sign"]["p"] < .05)
    return dict(trials=trials, k8_mean_cosine_loss=means, joint_wins=joint,
                max_clean_rel_l2=overhead, unfused_max_rel_l2=unfolded,
                nulls=nulls, gates=gates, verdict="PASS" if all(gates.values()) else "KILL")


def experiment_a(weights, expected_raw):
    f, raw = cycle(weights, None), cycle(weights, 4)
    gauges = [gauge(w) for w in weights]
    plain = gauge_cycle(weights, [I]*4)
    rotated = gauge_cycle(weights, gauges)
    require(np.array_equal(f, plain[0]) and rel(raw, plain[1]) < 1e-14, "Raw cycle mismatch")
    trials = {"feedback": [], "gauge": []}
    for seed in SEEDS:
        memory_guard()
        rng = np.random.default_rng(seed)
        scale = np.geomspace(.5, 2., D)[:, None]
        calibration = scale * rng.normal(size=(D, 256))
        test = scale * rng.standard_t(4, size=(D, 48)) / math.sqrt(2)
        test[::17] *= 2
        sign = np.diag(rng.choice([-1., 1.], size=D))
        rot = haar(rng, D, D)
        turn, damp = residual_operators(f, raw - f, calibration)
        for method, rows in trials.items():
            feedback = method == "feedback"
            arms = {}
            for name, skew, gamma, scramble, inputs in (
                    ("raw", False, False, None, test),
                    ("skew", True, False, None, test),
                    ("gradient", False, True, None, test),
                    ("both", True, True, None, test),
                    ("correction_sign", True, True, sign, test),
                    ("correction_haar", True, True, rot, test),
                    ("input_sign", True, True, None, sign @ test),
                    ("input_haar", True, True, None, rot @ test)):
                operators = plain
                flow = (damp if gamma else I) @ (turn if feedback and skew else I)
                if not feedback and skew:
                    operators = rotated
                if scramble is not None:
                    flow = scramble.T @ flow @ scramble
                    if not feedback:
                        operators = gauge_cycle(weights, [scramble.T @ q @ scramble for q in gauges])
                arms[name] = trajectory(f, raw, *operators, feedback, flow, inputs)
            if not feedback:
                # Additional ML-1 style ablation holding the gauged W4 kick fixed.
                for label, basis in (("damping_sign", sign), ("damping_haar", rot)):
                    arms[label] = trajectory(f, raw, *rotated, False, basis.T @ damp @ basis, test)
            loss = {n: a["steps"][8]["cosine_loss"] for n, a in arms.items()}
            improvements = {n: 1 - loss["both"] / val for n, val in loss.items() if n != "both"}
            rows.append(dict(seed=seed, arms=arms, improvement=improvements,
                             joint_win=min(improvements["skew"], improvements["gradient"]) >= .15))
    result = {k: summarize_a(v) for k, v in trials.items()}
    for group in result.values():
        require(abs(group["k8_mean_cosine_loss"]["raw"] - expected_raw) < 1e-13, "ML-1 baseline")
    return result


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


TAU = .15
DEPTHS = (1, 4, 8, 12, 14, 16)


def readout(layers, target, directions):
    """Fit one common multiplier in [0,1] to avoid overshoot. No gain allowed."""
    base = sum(layer[1] for layer in layers)
    change = sum(directions)
    y = change[:, 0]
    factor = float(np.clip((target @ y) / (y @ y), 0., 1.))
    stats = evaluate(factor * change, base, target)
    return dict(**stats, recall=1 - stats["error"], scale=factor,
                max_layer_anchor=float(factor * max(norm(v[:, 1:], axis=0).max()
                                                    for v in directions)))


def layer(w, x):
    require(norm(x[:, 1:].T @ x[:, 1:] - np.eye(x.shape[1]-1)) < 1e-12 and
            abs(norm(x[:, 0]) - 1) < 1e-12, "Not an orthonormal anchor frame or unit key")
    q = np.linalg.qr(x[:, 1:])[0]
    kp = perpendicular(q, x[:, 0])
    return x, w @ x, q, kp, float(norm(kp))


def rank1(layers, target):
    directions = [capped(TAU * np.outer(target, unit(kp)), TAU) @ x
                  for x, _, _, kp, _ in layers]
    return readout(layers, target, directions)


def depth_sweep(layers, target, rng):
    controls = {"lora16": [], "random16": [], "naive": []}
    ranks = []
    for x, _, q, kp, _ in layers:
        k = x[:, 0]
        sub = np.linalg.qr(perpendicular(q, rng.normal(size=(D, 16))))[0]
        rand = sub @ (sub.T @ kp)
        update, rank = lora(rng, q, k, target, 16, TAU)
        ranks.append(rank)
        controls["lora16"].append(update @ x)
        for name, key in (("random16", rand), ("naive", k)):
            controls[name].append(capped(TAU * np.outer(target, unit(key)), TAU) @ x)
    require(min(ranks) == 16, "Rank collapse")
    records = []
    for depth in DEPTHS:
        active = layers[:depth]
        methods = {"perp": rank1(active, target)}
        for name, changes in controls.items():
            methods[name] = readout(active, target, changes[:depth])
        # ML-1 naive gets 1% total anchor drift, unlike exactly projected arms.
        naive = methods.pop("naive")
        shrink = min(1., .01 / max(naive["anchor"], 1e-15))
        delta = shrink * naive["scale"] * sum(controls["naive"][:depth])
        capped_stats = evaluate(delta, sum(row[1] for row in active), target)
        methods["naive_capped"] = dict(**capped_stats, recall=1 - capped_stats["error"],
                                       scale=shrink * naive["scale"],
                                       max_layer_anchor=shrink * naive["max_layer_anchor"])
        require(capped_stats["anchor"] <= .01 + 1e-12, "Naive cap")
        for name in ("lora16", "random16"):
            require(max(methods[name]["anchor"], methods[name]["max_layer_anchor"]) < 1e-12
                    and methods[name]["recall"] <= methods["perp"]["recall"] + 1e-10,
                    "Invalid projected control")
        records.append(dict(depth=depth, capacity=TAU*sum(row[4] for row in active),
                            prediction=min(1., .075 * depth), methods=methods))
    return records, ranks


def compact_wy(reflectors):
    """Product of Householder reflections in compact I - V T V^T form."""
    v = np.column_stack(reflectors)
    t = np.zeros((len(reflectors), len(reflectors)))
    direct = np.eye(5)
    for i, h in enumerate(reflectors):
        beta = 2 / float(h @ h)
        t[i, i] = beta
        t[:i, i] = -beta * t[:i, :i] @ (v[:, :i].T @ h)
        direct = direct @ (np.eye(5) - beta * np.outer(h, h))
    block = np.eye(5) - v @ t @ v.T
    require(norm(block - direct) < 1e-13 and norm(block.T @ block - np.eye(5)) < 1e-13,
            "Bad WY block")
    return block


def braids(rng):
    # Basis [k, c, d, e, b] where b lies in the original anchor/key plane.
    # Four Householder swaps give the 5-cycle k -> c -> d -> e -> b -> k.
    eye = np.eye(5)
    swap = compact_wy([eye[i] - eye[i+1] for i in range(4)])
    yield "wy_cycle", [np.linalg.matrix_power(swap, i) for i in range(1, 9)]
    random_blocks = []
    q = eye
    for _ in range(8):
        q = compact_wy(rng.normal(size=(5, 5))) @ q
        random_blocks.append(q)
    yield "wy_random", random_blocks
    for name, angle in (("planar67", math.radians(67)), ("golden", math.pi*(3-math.sqrt(5)))):
        blocks = []
        for i in range(1, 9):
            c, s = math.cos(i * angle), math.sin(i * angle)
            q = eye.copy()
            q[0, 0], q[0, 4], q[4, 0], q[4, 4] = c, -s, s, c
            blocks.append(q)
        yield name, blocks


def braid_test(weights, fixed, frames, target, rng):
    """Rotate in the transported frame. Only the local case omits anchor rotation."""
    result = {}
    for name, blocks in braids(rng):
        shared, local = [], []
        gram_gap = 0.
        for w, (x, *_), v, block in zip(weights[:8], fixed[:8], frames, blocks, strict=True):
            require(norm(v.T @ v - np.eye(5)) < 1e-12, "Bad O(5) frame")
            moved = x + v @ ((block - np.eye(5)) @ (v.T @ x))
            gram_gap = max(gram_gap, float(norm(moved.T @ moved - x.T @ x)))
            shared.append(layer(w, moved))
            local.append(layer(w, np.column_stack((moved[:, 0], x[:, 1:]))))
        pair = {}
        for mode, layers in (("shared", shared), ("local", local)):
            sines = [row[4] for row in layers]
            cap = TAU * sum(sines)
            stats = rank1(layers, target)
            pair[mode] = dict(**stats, sines=sines, capacity=cap,
                              prediction=min(1., cap), reaches_90=stats["recall"] >= .90 - 1e-12,
                              full_escape=cap >= 1 and stats["error"] < 1e-12)
        result[name] = dict(**pair, max_shared_gram_gap=gram_gap)
    return result


def experiment_b(weights):
    rotations = []
    for w in weights:
        u, _, vh = np.linalg.svd(w, full_matrices=False)
        rotations.append(u @ vh)
    trials = []
    for seed in SEEDS:
        for p in (16, 64, 128):
            memory_guard()
            rng = np.random.default_rng([seed, p])
            q = haar(rng, D, p)
            a = math.sqrt(.75) * q @ unit(rng.normal(size=p))
            u = unit(perpendicular(q, rng.normal(size=D)))
            k = a + .5 * u
            target = unit(rng.normal(size=D))
            x = np.column_stack((k, q))
            # Three additional directions orthogonal to the anchors and key.
            braid_rng = np.random.default_rng([seed, p, 5])
            extra = np.linalg.qr(perpendicular(np.column_stack((q, u)),
                                               braid_rng.normal(size=(D, 3))))[0]
            tangent = -.5 * unit(a) + math.sqrt(.75) * u
            frame = np.column_stack((k, extra, tangent))
            fixed, frames = [], []
            for i, (w, r) in enumerate(zip(weights, rotations, strict=True)):
                fixed.append(layer(w, x))
                if i < 8:
                    frames.append(frame)
                    frame = r @ frame
                x = r @ x
            depths, ranks = depth_sweep(fixed, target, rng)
            braid = braid_test(weights, fixed, frames, target, braid_rng)
            trials.append(dict(seed=seed, anchors=p, fixed_sines=[v[4] for v in fixed],
                               lora_ranks=ranks, depths=depths, braid=braid))
    return summarize_b(trials)


def summarize_b(trials):
    depths = {}
    for i, depth in enumerate(DEPTHS):
        rows = [trial["depths"][i]["methods"] for trial in trials]
        depths[depth] = {m: dict(mean_recall=float(np.mean([r[m]["recall"] for r in rows])),
                                 max_error=max(r[m]["error"] for r in rows),
                                 max_anchor=max(r[m]["anchor"] for r in rows))
                         for m in rows[0]}
    braids = {}
    for name in trials[0]["braid"]:
        records = [trial["braid"][name] for trial in trials]
        local = [r["local"] for r in records]
        braids[name] = dict(
            max_shared_gram_gap=max(r["max_shared_gram_gap"] for r in records),
            max_shared_sine_gap=max(abs(s - .5) for r in records for s in r["shared"]["sines"]),
            max_shared_recall_gap=max(abs(r["shared"]["recall"] - .60) for r in records),
            local_capacity_range=[fn(r["capacity"] for r in local) for fn in (min, max)],
            local_min_recall=min(r["recall"] for r in local),
            local_hits90=sum(r["reaches_90"] for r in local),
            local_full=sum(r["full_escape"] for r in local))
    depth_gap = max(abs(d["methods"]["perp"]["recall"] - d["prediction"])
                    for t in trials for d in t["depths"])
    fixed_gap = max(abs(s - .5) for t in trials for s in t["fixed_sines"])
    results = [r[m] for t in trials for r in t["braid"].values() for m in ("shared", "local")]
    braid_gap = max(abs(r["recall"] - r["prediction"]) for r in results)
    results.extend(d["methods"]["perp"] for t in trials for d in t["depths"])
    anchor = max(r["anchor"] for r in results)
    layer_anchor = max(r["max_layer_anchor"] for r in results)
    gates = dict(depth=depth_gap < 1e-10 and fixed_gap < 1e-12 and depths[14]["perp"]["max_error"] < 1e-12,
                 anchors=max(anchor, layer_anchor) < 1e-12,
                 rigid=all(max(r["max_shared_gram_gap"], r["max_shared_sine_gap"],
                               r["max_shared_recall_gap"]) < 1e-12 for r in braids.values()),
                 local=braid_gap < 1e-10 and braids["wy_cycle"]["local_full"] == len(trials))
    return dict(trials=trials, depths=depths, braids=braids, max_perp_anchor=anchor,
                max_perp_layer_anchor=layer_anchor, max_depth_gap=depth_gap, max_fixed_gap=fixed_gap,
                max_braid_gap=braid_gap, threshold=math.ceil(1/(TAU*.5)), gates=gates,
                verdict="PASS" if all(gates.values()) else "KILL")


def main():
    require(not sys.argv[1:], "Usage: run_strike_ml1v2.py [--r4]")
    manifest = {}
    dory = [crop(DORY, n, manifest) for n in DORY_NAMES]
    gemma = [crop(GEMMA, n, manifest) for n in GEMMA_NAMES]
    for name, expected in zip(DORY_NAMES + GEMMA_NAMES[:8], ML1_HASHES, strict=True):
        require(manifest[name]["crop_sha256"] == expected, "ML-1 fixture changed: " + name)
    a = dict(dory=experiment_a(dory, .010472431883631466),
             gemma=experiment_a(gemma[:4], .011499995190050048))
    b = experiment_b(gemma)
    verdicts = {method: "PASS" if all(model[method]["verdict"] == "PASS" for model in a.values())
                else "KILL" for method in ("feedback", "gauge")}
    report = dict(
        scope="LPI-357 ML-1v2. Real frozen BF16 top-left 256x256 crops, synthetic states, CPU FP64.",
        python=sys.version.split()[0], numpy=np.__version__, seeds=SEEDS, tensors=manifest,
        ml1_source_sha256="734000bb381be8b5b75b404d9f9d1841c32ef2725f4a88a0d1903bc130a2aee8",
        protocol=dict(
            A_layers=dict(dory=DORY_NAMES, gemma=GEMMA_NAMES[:4]),
            A=[
                "ML-1 four-block cycle F with I + 0.08 sqrt(d) W/||W||F. B is its W4 version.",
                "Per-row symmetric nearest-even W4 [-7,7]. Raw B initializes every noisy trajectory.",
                "256 Gaussian calibration columns. 48 independent Student-t4 test columns with ML-1 scales.",
                "K=1..8, x'=B x + (C-I) z. Four dense matmuls for all arms including raw, after setup.",
                "Exact dense residual side information. No inference cost or compression claim.",
                "Feedback z=F e+(B-F)x, e'=C z, e0=(B-F)input. Algebraically x-e follows clean F.",
                "Split C=cay(-M)cay(J), cay(A)=(I-A/2)^-1(I+A/2). J from skew lag polar.",
                "M uses raw calibration kick covariance, rate .25+1.25 lambda/(lambda+mean lambda).",
                "Gauge z=(B_g-F)x, C=cay(-M). Q per weight via 16 Cayley row-peak descent steps.",
                "B_g uses W+Q^T[W4(QWQ^T)-QWQ^T]Q. Unfused FP round trip also measured.",
                "Controls toggle J (or Q), M, or both off. Calibration and gauge setup are offline.",
                "Nulls use matched ML-1 diagonal signs or Haar. Input changes clean and W4 inputs.",
                "Correction conjugates C and any Q before quantization, keeping inputs fixed.",
                "Damping-only diagnostic conjugates C holding the gauged W4 kick fixed.",
                "K8 mean cosine loss vs own FP. KL uses hidden softmax. Recovery divides L2 error by h0 kick.",
                "Pass per model if worst clean rel L2 <1e-10, >=15% vs both in >=4 seeds, and both sign",
                "nulls one-sided paired sign p<.05 (ties count as nonwins). Haar diagnostic. No pooling."
            ],
            B_layers=GEMMA_NAMES, tau=TAU, depths=DEPTHS, anchor_counts=[16, 64, 128],
            B=[
                "Unit target, additive sum of edited W_l X_l, frozen keys, identity value transport.",
                "Recall=1-relative target error. Anchor=max column L2 change in summed output.",
                "ML-1 polar(W_l) transports the common key and anchor frame to the next layer.",
                "Each edit has Frobenius cap .15. Common multiplier in [0,1] minimizes final error.",
                "Projected LoRA16 uses 32 factor steps per layer. Random16 uses an anchor-null subspace.",
                "Naive uses the key and is rescaled to <=.01 aggregate anchor drift as in ML-1.",
                "O(5) frame [k,c,d,e,b], c,d,e extra orthogonal anchor-null directions, b tangent",
                "at k in its anchor/key plane. WY cycle uses four swaps, random uses five reflections.",
                "Apply powers 1..8 or cumulative random blocks. Planar angle starts at 30 degrees,",
                "advancing 67 or 180(3-sqrt(5)) degrees per layer. Shared rotates key and anchors,",
                "local rotates only the key against layer-local anchors. Constructed cycle gates escape."
            ],
            proof=[
                "For orthonormal anchors X, P=I-XX^T. Under joint orthogonal Q, P'=QPQ^T,",
                "so P'Qk=QPk. For a key rotation R and anchors QX, sine is invariant exactly when",
                "||X^T Q^T R k||=||X^T k||. It increases iff this projected norm decreases.",
                "For all keys, equality iff Q^T R preserves span(X), by equality of projector forms.",
                "If A_l X_l=0, ||A_l k_l||<=||A_l||F ||P_l k_l||<=tau s_l. Sum by triangle inequality.",
                "With unit target r, choose A_l=tau r (P_l k_l)^T/s_l (zero for s_l=0).",
                "All contributions align. Scaling by min(1,1/capacity) for positive capacity attains",
                "min(1,sum tau s_l). Exact recall iff capacity>=1. At s=.5 the least depth is 14.",
                "Local WY cycle has s=[1,1,1,sqrt(3)/2,.5,1,1,1], capacity .15(6.5+sqrt(3)/2)."
            ]),
        ML1A_v2=a, ML1B_v2=b, verdicts=dict(KG_ML1A_v2=verdicts, KG_ML1B_v2=b["verdict"]))
    payload = (json.dumps(report, allow_nan=False, sort_keys=True, indent=2) + "\n").encode()
    memory_guard()
    RESULT.write_bytes(payload)
    sys.stdout.buffer.write(payload)


if __name__ == "__main__":
    main()

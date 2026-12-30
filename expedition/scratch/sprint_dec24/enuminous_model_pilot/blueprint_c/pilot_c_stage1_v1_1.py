"""LPI-420-C frozen inputs, LUT4 math, search, CPU smoke and Stage-1 entry point."""
import argparse
import gzip
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
import statistics
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.dont_write_bytecode = True
CFG = json.loads((HERE / "stage1_c_v1_1.json").read_bytes())
ROOT = Path(CFG["output"])
GATE = CFG["gates"]
ARMS = ("rot_rsi", "rot_random", "unrotated_lut4")
CONTROLS = ARMS[1:]
BASIS = CFG["basis"]
GRID = BASIS["grid"]
WIDTH = BASIS["width"]


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def sha(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def canonical(obj):
    return json.dumps(obj, sort_keys=True, allow_nan=False, separators=(",", ":"))


def checked_json(path, expected):
    raw = path.read_bytes()
    require(digest(raw) == expected, f"content drift at {path}")
    return json.loads(raw)


def emit(path, obj):
    data = canonical(obj) + "\n"
    with path.open("x") as stream:
        stream.write(data)


def package_check(names):
    for name in names:
        require(importlib.metadata.version(name) == CFG["packages"][name],
                f"package version drift: {name}")


def gpu_hardware_gate():
    """Called only by the opt-in CUDA runtime."""
    import torch

    require(torch.cuda.device_count() == 1
            and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30,
            "requires one visible CUDA GPU with at least 7 GiB")
    return torch.cuda.get_device_name(0)


def model_pins(full=False):
    pins = CFG["base"]
    base = Path(pins["path"])
    require(base.name == pins["revision"], "base snapshot revision")
    for name, expected in pins["metadata_sha256"].items():
        require(sha(base / name) == expected, f"base metadata drift: {name}")
    weights = base / "model.safetensors"
    require(weights.stat().st_size == pins["weight_bytes"], "base weight size")
    with weights.open("rb") as stream:
        size = int.from_bytes(stream.read(8), "little")
        require(0 < size <= 100_000_000, "invalid safetensors header size")
        header = stream.read(size)
    require(digest(header) == pins["weight_header_sha256"], "base weight header drift")
    if full:
        require(sha(weights) == pins["weight_sha256"], "base weight payload drift")
    return base


def dataset(plan, count):
    import pyarrow.parquet as parquet

    path = Path(plan["path"])
    require(sha(path) == plan["sha256"], f"raw source drift at {path}")

    def texts():
        if path.suffix == ".gz":
            with gzip.open(path, "rt", encoding="utf8") as stream:
                for line in stream:
                    yield json.loads(line)[plan["field"]]
        else:
            rows = parquet.read_table(path, columns=[plan["field"]],
                                      use_threads=False)[plan["field"]].to_pylist()
            yield from reversed(rows) if plan["order"] == "reverse" else rows

    width = plan["width"]
    selected = {}
    for text in texts():
        raw = text.encode(plan["encoding"])
        gap = len(raw) - width
        if gap < 0:
            continue
        start = {"prefix": 0, "suffix": gap, "center": gap // 2}[plan["cut"]]
        selected[raw[start:start + width]] = None
        if len(selected) == count:
            break
    require(len(selected) == count, f"insufficient distinct source windows at {path}")
    return list(selected)


def gramset(rows):
    width = CFG["evaluation"]["overlap_bytes"]
    return {row[i:i + width] for row in rows for i in range(len(row) - width + 1)}


def register(seen, rows, name):
    new = gramset(rows)
    require(seen.isdisjoint(new), f"shared 64-byte fragment in {name}")
    seen.update(new)


def study_plan(name):
    item = CFG["studies"][name]
    plan = checked_json(HERE.parent / "studies" / (name + ".json"), item["input_plan"])
    require(item["artifact"] == plan["sha256"] and item["root"] == plan["root"]
            and item["seed"] == plan["seed"] + CFG["evaluation"]["seed_offset"]
            and item["study"] == "C-" + plan["study"] and item["count"] == 96,
            f"study plan drift: {name}")
    return plan


def select(rows, item):
    lock_fields = {k: v for k, v in item.items() if k != "lock"}
    require(digest(canonical(lock_fields).encode()) == item["lock"], "partition lock drift")
    indices = item["indices"]
    require(indices == sorted(set(indices)) and len(indices) == item["count"]
            and indices[0] >= CFG["evaluation"]["blueprint_b_rows"], "partition indices")
    selected = [rows[i] for i in indices]
    require(digest(b"".join(selected)) == item["selected"], "selected rows drift")
    return selected


def study_rows(name):
    item = CFG["studies"][name]
    return select(dataset(study_plan(name), max(item["indices"]) + 1), item)


def load_inputs():
    alternatives = checked_json(HERE.parent / "alternatives.json", CFG["alternatives_sha256"])
    require(alternatives["arms"]["C"] == CFG["studies"], "Blueprint C partition drift")
    train = dataset(CFG["train"], CFG["train"]["count"])
    start, stop = CFG["search"]["calibration"]
    calibration = train[start:stop]
    seen = gramset(train)
    require(seen, "empty WikiText windows")
    receipt = {"wiki_train_rows": len(train), "wiki_train_selected": digest(b"".join(train)),
               "calibration_rows": len(calibration),
               "calibration_selected": digest(b"".join(calibration)),
               "overlap_64grams": 0, "studies": {}}
    for name, item in CFG["studies"].items():
        other = alternatives["arms"]["A"][name]
        rows = dataset(study_plan(name), 1 + max(*item["indices"], *other["indices"]))
        b = rows[:CFG["evaluation"]["blueprint_b_rows"]]
        register(seen, b, "B/" + name)
        register(seen, select(rows, other), "A/" + name)
        register(seen, select(rows, item), "C/" + name)
        receipt["studies"][name] = dict(lock=item["lock"], rows=item["count"],
                                        seed=item["seed"], selected=item["selected"],
                                        b_rows=len(b), b_selected=digest(b"".join(b)))
    return calibration, receipt


def signs_for(widths):
    import numpy as np

    rng = np.random.Generator(np.random.PCG64(CFG["search"]["seed"]))
    return [(2 * rng.integers(0, 2, width) - 1).tolist() for width in widths]


def rotation_factors(x, signs, angles):
    require(x.shape[-1] == len(signs) and len(signs) % WIDTH == 0
            and len(angles) == BASIS["angles_per_layer"], "rotation shape")
    d = x.new_tensor(signs)
    phase = x.new_tensor([math.pi * angles[i % len(angles)] / 16
                          for i in range(len(signs) // 2)])
    return d, phase.cos(), phase.sin()


def apply_rotation(x, factors, inverse=False):
    import torch

    d, c, s = factors

    def givens(y, sine):
        a, b = y.reshape(*y.shape[:-1], -1, 2).unbind(-1)
        return torch.stack((a * c + b * sine, b * c - a * sine), -1).flatten(-2)

    def fwht(y):
        blocks = y.reshape(-1, WIDTH)
        for step in (1, 2, 4, 8, 16, 32):
            a, b = blocks.reshape(-1, 2, step).unbind(1)
            blocks = torch.stack((a + b, a - b), dim=1)
        return blocks.reshape(y.shape) / 8

    if inverse:
        return givens(fwht(x) * d, -s)
    return fwht(givens(x, s) * d)


def rotate(x, signs, angles, inverse=False):
    return apply_rotation(x, rotation_factors(x, signs, angles), inverse)


def orthogonality(signs, angles):
    import torch

    # Coordinates restart in each block because 32 pairs is divisible by four.
    eye = torch.eye(WIDTH, dtype=torch.float64)
    blocks = {tuple(signs[i:i + WIDTH]) for i in range(0, len(signs), WIDTH)}
    return max((t.T @ t - eye).abs().sum(-1).max().item()
               for d in blocks for t in (rotate(eye, d, angles),))


def quantize(w):
    import torch

    require(w.ndim == 2 and w.shape[1] % WIDTH == 0, "LUT4 group shape")
    lut = w.new_tensor(CFG["reference_lut4"]["levels"], dtype=torch.float16)
    levels = lut.float()
    edges = (levels[1:] + levels[:-1]) / 2
    x = w.float().reshape(-1, WIDTH)
    normalized = x / x.square().mean(-1, keepdim=True).sqrt().clamp_min(1e-20)
    indices = torch.bucketize(normalized, edges, right=False)
    ties = int((normalized == edges[indices.clamp_max(len(edges) - 1)]).sum().item())
    c = levels[indices]
    scale = ((x * c).sum(-1) / c.square().sum(-1)).half()
    require(bool(torch.isfinite(scale).all() and (scale >= 0).all()), "invalid LUT4 scales")
    packed = (indices[:, ::2] | (indices[:, 1::2] << 4)).to(torch.uint8)
    return (packed.reshape(w.shape[0], -1), scale.reshape(w.shape[0], -1), lut), ties


def decode(packed, scale, lut):
    import torch

    # Expand bounded strips of rows. Use the supplied table even on accelerators.
    expanded = torch.empty((packed.shape[0], 2 * packed.shape[1]),
                           device=packed.device, dtype=torch.float16)
    for start in range(0, packed.shape[0], 128):
        sl = slice(start, start + 128)
        q = packed[sl]
        lo = lut[(q & 15).long()]
        hi = lut[(q >> 4).long()]
        selected = torch.stack((lo, hi), -1).reshape(-1, WIDTH).float()
        block = (selected * scale[sl].reshape(-1, 1).float()).half()
        expanded[sl] = block.reshape(len(q), -1)
    return expanded


def relabel(packed, scale, lut):
    import torch

    perm = (5 * torch.arange(16, device=packed.device) + 3) % 16
    new = (perm[(packed & 15).long()] | (perm[(packed >> 4).long()] << 4)).byte()
    other = torch.empty_like(lut)
    other[perm] = lut
    return new, scale, other


def bitwise(a, b):
    import torch

    return (a.shape == b.shape and a.dtype == b.dtype
            and torch.equal(a.contiguous().view(torch.uint8), b.contiguous().view(torch.uint8)))


def fiber_checks():
    import torch

    lut = torch.tensor(CFG["reference_lut4"]["levels"], dtype=torch.float16)
    q = torch.arange(256, dtype=torch.uint8).reshape(8, 32)
    scale = torch.arange(1, 9).half().reshape(-1, 1) / 4
    expanded = decode(q, scale, lut)
    scalar = [float(lut[i]) * float(scale[k // 32]) for k in range(256)
              for i in (k & 15, k >> 4)]
    require(bitwise(expanded, torch.tensor(scalar, dtype=torch.float16).reshape(8, WIDTH)),
            "scalar/table parity on 256 packed bytes")
    permuted = decode(*relabel(q, scale, lut))
    require(bitwise(expanded, permuted), "bitwise S16 decode invariance")
    changed_lut = lut.clone()
    changed_lut[0] += 0.125
    changed_scale = scale.clone()
    changed_scale[0] *= 2
    require(not bitwise(expanded, decode(q, scale, changed_lut)), "table-blind dispatch")
    require(not bitwise(expanded, decode(q, changed_scale, lut)), "scale-blind dispatch")
    zero, ties = quantize(torch.zeros(1, WIDTH))
    require(ties == WIDTH and bool((zero[0] == 0x77).all()), "zero lower-bin tie")
    return {"max_abs_diff": (expanded - permuted).abs().max().item(),
            "bitwise": True, "scalar_bytes": 256, "centroid_and_scale_sensitive": True,
            "zero_ties": ties}


def position_metrics(teacher_logp, student_logits, targets):
    import torch

    logq = student_logits.float().log_softmax(-1)
    require(teacher_logp.shape == logq.shape, "teacher/student shape")
    kl = (teacher_logp.exp() * (teacher_logp - logq)).sum(-1, dtype=torch.float64)
    nll = -logq.gather(-1, targets.unsqueeze(-1)).squeeze(-1).double()
    require(bool(torch.isfinite(kl).all() and torch.isfinite(nll).all()), "nonfinite logits/loss")
    return kl, nll


def search(initial, score, budget):
    import numpy as np

    rng = np.random.Generator(np.random.PCG64(CFG["search"]["seed"]))
    coords = rng.integers(len(initial), size=budget)
    ranks = rng.integers(len(GRID) - 1, size=budget)
    uniform = rng.choice(GRID, size=(budget, len(initial))).tolist()
    champions, traces = {}, {}
    for arm in ARMS[:2]:
        best = tuple(initial)
        value = score(best)
        require(math.isfinite(value), "invalid initial objective")
        trace = [dict(angles=list(best), kl=value, accepted=True)]
        for coord, rank, fresh in zip(coords, ranks, uniform):
            mutated = list(best)
            mutated[coord] = [k for k in GRID if k != best[coord]][rank]
            proposal = tuple(mutated if arm == "rot_rsi" else fresh)
            candidate = score(proposal)
            require(math.isfinite(candidate), "invalid proposal objective")
            accepted = value - candidate > CFG["search"]["strict_gain"]
            trace.append(dict(angles=list(proposal), kl=candidate, accepted=accepted))
            if accepted:
                best, value = proposal, candidate
        champions[arm], traces[arm] = list(best), trace
    require(traces[ARMS[0]][0] == traces[ARMS[1]][0], "unmatched initial search score")
    return champions, traces


def contrasts(name, rows):
    import numpy as np

    plan = CFG["studies"][name]
    require(len(rows) == plan["count"], f"wrong row denominator for {name}")
    require([r["index"] for r in rows] == plan["indices"], "row order or selection drift")
    require(all(set(r["arms"]) == set(ARMS) and r["tokens"] > 0 for r in rows), "invalid row")
    table = {a: {k: np.asarray([r["arms"][a][k] for r in rows], dtype=np.float64)
                 for k in ("kl", "nll")} for a in ARMS}
    require(all(np.isfinite(v).all() for metrics in table.values() for v in metrics.values()),
            "nonfinite row metrics")
    rng = np.random.Generator(np.random.PCG64(plan["seed"]))
    draw = rng.integers(len(rows), size=(CFG["evaluation"]["bootstrap_reps"], len(rows)))
    result = {}
    for arm in CONTROLS:
        treatment, control = table["rot_rsi"], table[arm]
        gain = control["kl"] - treatment["kl"]
        lower = np.sort(gain[draw].mean(axis=1))[CFG["evaluation"]["bootstrap_sorted_index"]]
        result[arm] = dict(gain=float(gain.mean()), lower=float(lower),
                           nll_gain=float((control["nll"] - treatment["nll"]).mean()),
                           CAT=dict(full=float(treatment["kl"].mean()),
                                    ablated=float(control["kl"].mean())))
    return result


def summarize(results):
    gains = {name: min(x["gain"] for x in pairs.values()) for name, pairs in results.items()}
    macro = statistics.mean(gains.values())
    passed = macro >= GATE["macro_gain_min"] and all(
        x["gain"] > GATE["paired_gain_strict_min"]
        and x["lower"] > GATE["bootstrap_strict_min"] and x["nll_gain"] >= GATE["nll_gain_min"]
        for pairs in results.values() for x in pairs.values())
    return dict(macro_gain=macro, gains=gains, statistical_pass=passed)


def dry_run():
    import numpy as np

    package_check(("numpy", "pyarrow"))
    model_pins(full=True)
    _, inputs = load_inputs()
    rng = np.random.Generator(np.random.PCG64(421))
    x = rng.integers(-8, 9, (20, 128)).astype(np.float32) / 8
    w = rng.integers(-8, 9, (17, 128)).astype(np.float32) / 8
    signs, = signs_for([128])
    angles = [-2, -1, 1, 2]
    zeros = [0] * len(angles)
    y = x @ w.T
    exact = float(np.abs(y - numpy_rotate(x, signs, zeros) @ numpy_rotate(w, signs, zeros).T).max())
    error = float(np.abs(y - numpy_rotate(x, signs, angles) @ numpy_rotate(w, signs, angles).T).max())
    eye = np.eye(WIDTH, dtype=np.float64)
    transforms = [numpy_rotate(eye, signs[i:i + WIDTH], angles)
                  for i in range(0, len(signs), WIDTH)]
    orth = float(max(np.linalg.norm(t.T @ t - eye, ord=np.inf) for t in transforms))
    require(exact == 0 and error <= GATE["fp32_normalized_error_max"] * np.abs(y).max()
            and orth < GATE["orthogonality_inf_strict_max"], "basis equivalence")

    def log_softmax(logits):
        return logits - np.logaddexp.reduce(logits, axis=-1, keepdims=True)

    lp = log_softmax(y)

    def score(values):
        rx = x if values is None else numpy_rotate(x, signs, values)
        rw = w if values is None else numpy_rotate(w, signs, values)
        q, _ = numpy_quantize(rw)
        logq = log_softmax(rx @ numpy_decode(*q).astype(np.float32).T)
        return float((np.exp(lp) * (lp - logq)).sum(axis=-1, dtype=np.float64).mean())

    best, trace = search(zeros, score, CFG["search"]["proposals_per_rotated_arm"])
    for arm, proposals in trace.items():
        require(len(proposals) == CFG["search"]["proposals_per_rotated_arm"] + 1,
                f"incorrect calibration budget: {arm}")
        incumbent = proposals[0]
        for proposal in proposals[1:]:
            values = proposal["angles"]
            require(all(value in GRID for value in values), f"off-grid proposal: {arm}")
            if arm == "rot_rsi":
                require(sum(a != b for a, b in zip(values, incumbent["angles"], strict=True)) == 1,
                        "RSI proposal must change exactly one incumbent coordinate")
            gain = incumbent["kl"] - proposal["kl"]
            require(proposal["accepted"] == (gain > CFG["search"]["strict_gain"]),
                    f"incorrect greedy acceptance: {arm}")
            if proposal["accepted"]:
                incumbent = proposal
        require(best[arm] == incumbent["angles"], f"incorrect search champion: {arm}")
    q, _ = numpy_quantize(numpy_rotate(w, signs, angles))
    expanded = numpy_decode(*q).astype(np.float32)
    rx = numpy_rotate(x, signs, angles)
    reloaded = rx @ numpy_decode(*numpy_relabel(*q)).astype(np.float32).T
    online = rx @ expanded.T
    require(online.tobytes() == reloaded.tobytes(), "S16 logits changed")
    mse = float(((expanded - numpy_rotate(w, signs, angles)) ** 2).mean())
    require(mse > 0, "missing synthetic quantization error")
    from zoo_replay_c_v1_1 import fixture_rows

    pairs = contrasts("gsm", fixture_rows("gsm"))
    require(all(v["lower"] > 0 for v in pairs.values()), "positive bootstrap fixture failed")
    return dict(mode="synthetic_only", inputs=inputs, orthogonality_inf=orth,
                fp32_dyadic_max_abs=exact, fp32_nonzero_angle_max_abs=error, quantization_mse=mse,
                kl={**{arm: score(value) for arm, value in best.items()},
                    "unrotated_lut4": score(None)},
                calls={arm: len(values) for arm, values in trace.items()}, champions=best,
                s16=numpy_fiber_checks(), s16_logits_max_abs_diff=float(np.abs(online - reloaded).max()),
                paired_bootstrap=pairs)


def numpy_rotate(x, signs, angles):
    """Independent CPU reference for the torch butterflies and Givens order."""
    import numpy as np

    phase = np.asarray([math.pi * angles[i % len(angles)] / 16 for i in range(len(signs) // 2)],
                       dtype=x.dtype)
    c, s = np.cos(phase), np.sin(phase)
    a, b = x[..., ::2], x[..., 1::2]
    y = np.stack((a * c + b * s, b * c - a * s), -1).reshape(x.shape)
    blocks = (y * np.asarray(signs, dtype=x.dtype)).reshape(-1, WIDTH)
    for step in (1, 2, 4, 8, 16, 32):
        pairs = blocks.reshape(-1, 2, step)
        a, b = pairs[:, 0], pairs[:, 1]
        blocks = np.stack((a + b, a - b), axis=1)
    return blocks.reshape(x.shape) / 8


def numpy_quantize(w):
    import numpy as np

    lut = np.asarray(CFG["reference_lut4"]["levels"], dtype=np.float16)
    levels = lut.astype(np.float32)
    edges = (levels[1:] + levels[:-1]) / 2
    x = w.astype(np.float32).reshape(-1, WIDTH)
    normalized = x / np.maximum(np.sqrt((x * x).mean(axis=-1, keepdims=True)), 1e-20)
    indices = np.searchsorted(edges, normalized, side="left")
    ties = int(np.count_nonzero(normalized == edges[indices.clip(max=len(edges) - 1)]))
    c = levels[indices]
    scale = ((x * c).sum(-1) / (c * c).sum(-1)).astype(np.float16)
    require(np.isfinite(scale).all() and (scale >= 0).all(), "invalid reference LUT4 scales")
    packed = (indices[:, ::2] | (indices[:, 1::2] << 4)).astype(np.uint8)
    return (packed.reshape(len(w), -1), scale.reshape(len(w), -1), lut), ties


def numpy_decode(q, scale, lut):
    import numpy as np

    indices = np.stack((q & 15, q >> 4), -1).reshape(-1, WIDTH)
    return (lut[indices].astype(np.float32) * scale.reshape(-1, 1).astype(np.float32)
            ).astype(np.float16).reshape(len(q), -1)


def numpy_relabel(q, scale, lut):
    import numpy as np

    perm = (5 * np.arange(16, dtype=np.uint8) + 3) % 16
    other = np.empty_like(lut)
    other[perm] = lut
    return perm[q & 15] | (perm[q >> 4] << 4), scale, other


def numpy_fiber_checks():
    import numpy as np

    lut = np.asarray(CFG["reference_lut4"]["levels"], dtype=np.float16)
    q = np.arange(256, dtype=np.uint8).reshape(8, 32)
    scale = np.arange(1, 9, dtype=np.float16).reshape(-1, 1) / 4
    expanded = numpy_decode(q, scale, lut)
    scalar = np.asarray([float(lut[i]) * float(scale[k // 32, 0]) for k in range(256)
                         for i in (k & 15, k >> 4)], dtype=np.float16)
    require(expanded.tobytes() == scalar.tobytes(), "scalar/table parity on 256 packed bytes")
    permuted = numpy_decode(*numpy_relabel(q, scale, lut))
    require(expanded.tobytes() == permuted.tobytes(), "bitwise S16 decode invariance")
    changed_lut = lut.copy()
    changed_lut[0] += 0.125
    changed_scale = scale.copy()
    changed_scale[0] *= 2
    require(expanded.tobytes() != numpy_decode(q, scale, changed_lut).tobytes(), "table-blind dispatch")
    require(expanded.tobytes() != numpy_decode(q, changed_scale, lut).tobytes(), "scale-blind dispatch")
    zero, ties = numpy_quantize(np.zeros((1, WIDTH), dtype=np.float32))
    require(ties == WIDTH and (zero[0] == 0x77).all(), "zero lower-bin tie")
    return {"max_abs_diff": float(np.abs(expanded - permuted).max()),
            "bitwise": True, "scalar_bytes": 256, "centroid_and_scale_sensitive": True,
            "zero_ties": ties}


def main():
    sys.modules.setdefault("pilot_c_stage1_v1_1", sys.modules[__name__])
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--dry-run", action="store_true")
    modes.add_argument("--stage1", action="store_true")
    modes.add_argument("--study", choices=tuple(CFG["studies"]))
    parser.add_argument("--study-device", choices=("cpu", "cuda"), default="cpu")
    args = parser.parse_args()
    require(args.study or args.study_device == "cpu", "--study-device requires --study")
    os.environ.update(HF_HUB_OFFLINE="1", PYTHONDONTWRITEBYTECODE="1", TOKENIZERS_PARALLELISM="false")
    if args.stage1 or args.study_device == "cuda":
        os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
    else:
        os.environ.update(CUDA_VISIBLE_DEVICES="", OPENBLAS_NUM_THREADS="1")
    if args.dry_run:
        result = dry_run()
    else:
        from stage1_runtime_v1_1 import run_stage, run_study

        result = run_stage() if args.stage1 else run_study(args.study, args.study_device)
    print(canonical(result))


if __name__ == "__main__":
    main()

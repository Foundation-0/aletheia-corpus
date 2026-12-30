"""LPI-420 A2. Freeze a selective byte readout and score three preregistered studies.

The search operator follows enuminous/RSI at a306a7b (Matthew Chenoweth
Wright, MIT). See RSI_LICENSE.txt. Qwen 2.5 is used under Apache-2.0.
"""
import argparse
import gzip
import hashlib
import importlib.metadata
import json
import math
import os
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
import struct
import subprocess
import sys
import time

os.environ.update(HF_HUB_OFFLINE="1", TRANSFORMERS_OFFLINE="1",
                  PYTHONDONTWRITEBYTECODE="1", OPENBLAS_NUM_THREADS="1",
                  OMP_NUM_THREADS="1", MKL_NUM_THREADS="1")
import numpy as np

HERE = Path(__file__).resolve().parent
COMMON = HERE.parent
SPEC_PATH = HERE / "stage1_a2_v1_1.json"
CFG = json.loads(SPEC_PATH.read_bytes())
BASE = Path(CFG["base"]["snapshot"])
ROOT = Path(CFG["output"])
M, OPT, SEARCH, GATE = (CFG[k] for k in ("model", "optimizer", "search", "gate"))
STUDIES = CFG["studies"]
WEIGHT = BASE / "model.safetensors"


def require(ok, why):
    if not ok:
        raise ValueError(why)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path, sha=None):
    data = path.read_bytes()
    if sha is not None:
        require(digest(data) == sha, f"hash drift at {path}")
    return json.loads(data)


def emit(path, value):
    with path.open("x") as stream:
        print(canonical(value), file=stream)


def preregistration():
    return dict(spec=file_hash(SPEC_PATH), script=file_hash(Path(__file__)),
                replay=file_hash(HERE / "zoo_replay_a2_v1_1.py"),
                license=file_hash(HERE / "RSI_LICENSE.txt"))


def check_packages():
    for name, expected in CFG["packages"].items():
        require(importlib.metadata.version(name) == expected, f"package drift: {name}")


def read_plan(name):
    if name == "train":
        return CFG["train"]
    return read_json(COMMON / "studies" / f"{name}.json", STUDIES[name]["input_plan"])


def records(path, field, order):
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="utf8") as rows:
            for line in rows:
                yield json.loads(line)[field]
    else:
        import pyarrow.parquet as parquet

        rows = parquet.read_table(path, columns=[field], use_threads=False)[field].to_pylist()
        yield from reversed(rows) if order == "reverse" else rows


def byte_symbols():
    direct = [*range(33, 127), *range(161, 173), *range(174, 256)]
    symbols = {b: chr(b) for b in direct}
    for i, b in enumerate(sorted(set(range(256)) - symbols.keys())):
        symbols[b] = chr(256 + i)
    return [symbols[b] for b in range(256)]


def byte_ids():
    token_json = BASE / "tokenizer.json"
    raw = read_json(token_json, CFG["base"]["sha256"]["tokenizer.json"])
    require(raw["model"]["type"] == "BPE" and raw["decoder"]["type"] == "ByteLevel",
            "unexpected tokenizer model or decoder")
    vocab = raw["model"]["vocab"]
    ids = [vocab.get(symbol) for symbol in byte_symbols()]
    require(None not in ids and sorted(ids) == list(range(M["byte_vocab"])), "byte ID permutation drift")
    return np.asarray(ids, dtype=np.int64)


def bytes_xy(rows):
    raw = np.frombuffer(b"".join(rows), dtype=np.uint8).reshape(len(rows), M["context"] + 1)
    return raw[:, :-1], raw[:, 1:]


def weight_header(stream):
    length, = struct.unpack("<Q", stream.read(8))
    require(0 < length < 1_000_000, "invalid safetensors header length")
    return json.loads(stream.read(length))


def verify_base(*, full):
    require(full is True, "full raw checkpoint verification is mandatory")
    require(WEIGHT.resolve(strict=True).name == CFG["base"]["xet_blob_id"],
            "checkpoint cache object drift")
    require(file_hash(WEIGHT.resolve()) == CFG["base"]["weight_sha256"]
            == CFG["base"]["sha256"][WEIGHT.name], "raw base weight SHA-256 drift")
    for name, expected in CFG["base"]["sha256"].items():
        if name != WEIGHT.name:
            require(file_hash(BASE / name) == expected, f"base hash drift: {name}")
    config = read_json(BASE / "config.json")
    require(config["hidden_size"] == M["hidden"] and config["tie_word_embeddings"]
            and config["torch_dtype"] == CFG["base"]["dtype"]
            and config["architectures"] == ["Qwen2ForCausalLM"], "base architecture drift")
    with WEIGHT.open("rb") as stream:
        header = weight_header(stream)
        payload = stream.tell()
    tensors = [v for k, v in header.items() if k != "__metadata__"]
    require(all(v["dtype"] == "BF16" for v in tensors), "checkpoint dtype drift")
    count = sum(math.prod(v["shape"]) for v in tensors)
    require(count == CFG["base"]["parameters"] and WEIGHT.stat().st_size == payload + 2 * count,
            "checkpoint parameter count or size drift")
    return dict(id=CFG["base"]["id"], revision=CFG["base"]["revision"], parameters=count,
                payload_bytes=2 * count, byte_ids=byte_ids().tolist(),
                weight_sha256=CFG["base"]["weight_sha256"], xet_blob_id=CFG["base"]["xet_blob_id"])


def fixed_projection(ids):
    """Read just the 256 tied BF16 rows, and expand their bits exactly to FP32."""
    hidden = M["hidden"]
    with WEIGHT.open("rb") as stream:
        header = weight_header(stream)
        start = stream.tell() + header["model.embed_tokens.weight"]["data_offsets"][0]
        require(header["model.embed_tokens.weight"]["dtype"] == "BF16", "embedding dtype drift")
        chunks = []
        for idx in ids:
            stream.seek(start + int(idx) * hidden * 2)
            chunks.append(stream.read(hidden * 2))
    bits = np.frombuffer(b"".join(chunks), dtype="<u2").astype(np.uint32)
    return (bits << 16).view(np.float32).reshape(M["byte_vocab"], hidden)


def finite(*arrays):
    require(all(np.isfinite(array).all() for array in arrays), "nonfinite state or logits")


def initialized(hidden):
    rng = np.random.Generator(np.random.PCG64(OPT["seed"]))
    a = rng.standard_normal((M["rank"], hidden), dtype=np.float32) / np.float32(math.sqrt(hidden))
    b = np.zeros((M["byte_vocab"], M["rank"]), dtype=np.float32)
    return a, b


def readout_terms(hidden, fixed, a):
    return hidden @ fixed.T, hidden @ a.T


def logits(terms, folded_b):
    fixed, low_rank = terms
    result = fixed + low_rank @ folded_b.T
    finite(result)
    return result


def probabilities(z):
    shifted = z - z.max(axis=-1, keepdims=True)
    exp = np.exp(shifted)
    return exp / exp.sum(axis=-1, keepdims=True)


def utility_counts(counts):
    u = CFG["utility"]
    return u["correct"] * counts[..., 0] + u["wrong"] * counts[..., 1]


def train_readout(features, fixed, labels):
    a, b = initialized(features.shape[-1])
    params = (a, b)
    moments = [(np.zeros_like(p), np.zeros_like(p)) for p in params]
    beta1, beta2 = OPT["betas"]
    step = 0
    for _ in range(OPT["epochs"]):
        for start in range(0, len(labels), OPT["batch"]):
            stop = start + OPT["batch"]
            h = features[start:stop].reshape(-1, a.shape[-1])
            target = labels[start:stop].reshape(-1)
            terms = readout_terms(h, fixed, a)
            dz = probabilities(logits(terms, b))
            dz[np.arange(len(target)), target] -= 1
            dz /= np.float32(len(target))
            grad_a = (dz @ b).T @ h
            grad_b = dz.T @ terms[1]
            finite(grad_a, grad_b)
            norm = math.sqrt(float(np.sum(grad_a ** 2) + np.sum(grad_b ** 2)))
            require(math.isfinite(norm), "nonfinite gradient norm")
            clip = np.float32(min(1, OPT["clip"] / (norm + 1e-6)))
            step += 1
            for param, grad, (m, v) in zip(params, (grad_a, grad_b), moments, strict=True):
                grad *= clip
                m *= np.float32(beta1)
                m += np.float32(1 - beta1) * grad
                v *= np.float32(beta2)
                v += np.float32(1 - beta2) * grad ** 2
                denom = np.sqrt(v / np.float32(1 - beta2 ** step)) + np.float32(OPT["eps"])
                param *= np.float32(1 - OPT["lr"] * OPT["weight_decay"])
                param -= np.float32(OPT["lr"] / (1 - beta1 ** step)) * m / denom
    finite(a, b, *(arr for pair in moments for arr in pair))
    return a, b, step


def strict_gain(candidate, incumbent):
    return candidate - incumbent > SEARCH["strict_delta"]


def dataset(plan, count=None):
    path, width = Path(plan["path"]), M["context"] + 1
    require(plan["width"] == width and plan["encoding"] == "utf8", "input schema drift")
    require(file_hash(path) == plan["sha256"], f"dataset SHA-256 drift: {path}")
    chosen = {}
    for text in records(path, plan["field"], plan["order"]):
        raw = text.encode("utf8")
        gap = len(raw) - width
        if gap >= 0:
            start = {"prefix": 0, "suffix": gap, "center": gap // 2}[plan["cut"]]
            chosen[raw[start:start + width]] = None
            if len(chosen) == count:
                break
    require(count is None or len(chosen) == count, f"insufficient distinct rows: {path}")
    return list(chosen)


def grams(row):
    width = CFG["common"]["overlap_window_bytes"]
    return {row[i:i + width] for i in range(len(row) - width + 1)}


def register(seen, name, rows, *, within=False):
    local = set()
    for row in rows:
        words = grams(row)
        require(not within or local.isdisjoint(words), f"64-byte overlap within {name}")
        local.update(words)
    require(seen.isdisjoint(local), f"64-byte overlap at {name}")
    seen.update(local)


def alternatives():
    return read_json(COMMON / "alternatives.json", CFG["common"]["alternatives_sha256"])


def prior_partitions():
    alt = alternatives()
    require(alt["base_A"] == str(BASE) and alt["intersection_64grams"] == 0
            and all(CFG["base"]["sha256"][k] == v for k, v in alt["sha256"].items()),
            "prior alternatives drift")
    train = read_plan("train")
    wiki = dataset(train, train["count"])
    t0, t1 = OPT["train_slice"]
    c0, c1 = OPT["calibration_slice"]
    require((t0, t1, c0, c1, len(wiki)) == (0, 1024, 1024, 1280, 8192), "WikiText slice drift")
    partitions = dict(wiki_fit=wiki[t0:t1], wiki_calibration=wiki[c0:c1], wiki_unused=wiki[c1:])
    pools = {}
    for name in CFG["selection_order"]:
        plan = read_plan(name)
        # The gzip source is streamed and the fixed scan horizon exceeds the A2 lock.
        pool = dataset(plan, 1024 if name == "web" else None)
        pools[name] = pool
        count = CFG["common"]["b_partitions"]
        require(plan["count"] == count == 256, f"{name}: B count drift")
        partitions[f"B_{name}"] = pool[:count]
        for key, label in (("A", "A1"), ("C", "C")):
            lock = alt["arms"][key][name]
            indices = lock["indices"]
            require(lock["artifact"] == plan["sha256"] and lock["input_plan"] == STUDIES[name]["input_plan"]
                    and indices == sorted(set(indices)) and indices[0] >= count
                    and lock["count"] == len(indices) == 96
                    and lock["lock"] == digest(canonical({k: v for k, v in lock.items() if k != "lock"}).encode()),
                    f"{label}/{name}: prior lock drift")
            rows = [pool[idx] for idx in indices]
            require(digest(b"".join(rows)) == lock["selected"], f"{label}/{name}: bytes drift")
            partitions[f"{label}_{name}"] = rows
        require(set(alt["arms"]["A"][name]["indices"]).isdisjoint(alt["arms"]["C"][name]["indices"]),
                f"{name}: prior index reuse")
    seen = set()
    for name, rows in partitions.items():
        register(seen, name, rows)
    return partitions, seen, pools


def fresh_selection(name, seen, pool, alt):
    study = STUDIES[name]
    plan = read_plan(name)
    first = 1 + max(idx for arm in alt["arms"].values() for idx in arm[name]["indices"])
    scans = [(plan, pool, first)]
    if "supplement" in study:
        extra = study["supplement"]
        scans.append((extra, dataset(extra), 0))
    picks, rows = [], []
    for source, values, start in scans:
        for idx in range(start, len(values)):
            row = values[idx]
            words = grams(row)
            if words.isdisjoint(seen):
                seen.update(words)
                rows.append(row)
                picks.append(dict(index=idx, artifact=source["sha256"], sha256=digest(row)))
                if len(picks) == study["count"]:
                    return picks, rows
    raise ValueError(f"{name}: insufficient fresh windows")


def verify_inputs():
    partitions, seen, pools = prior_partitions()
    alt = alternatives()
    for name in CFG["selection_order"]:
        study = STUDIES[name]
        picks, rows = fresh_selection(name, seen, pools[name], alt)
        require(study["count"] == len(rows) == 128 and picks == study["picks"]
                and digest(b"".join(rows)) == study["selected"]
                and digest(canonical({k: v for k, v in study.items() if k != "lock"}).encode()) == study["lock"],
                f"{name}: A2 lock drift")
        partitions[f"A2_{name}"] = rows
    receipt = {name: dict(rows=len(rows), selected_sha256=digest(b"".join(rows)))
               for name, rows in partitions.items()}
    return partitions, dict(intersection_64grams=0, partitions=receipt)
GRID = np.asarray(SEARCH["grid"], dtype=np.float32)
INITIAL = SEARCH["grid"].index(SEARCH["initial"])
TEMPERATURES = SEARCH["temperatures"]
RANK = M["rank"]
SEEDS = SEARCH["seeds"]
TREATMENT, UNIFORM, GRAD, FROZEN, DET = "rsi_T", "uniform_T", "grad_T", "base_T", "rsi_det"
ENDPOINTS = (TREATMENT, DET)
COMPARATORS = GATE["comparators"]
ARM_NAMES = (FROZEN, GRAD, DET, *(f"{arm}_{seed:02d}" for arm in (TREATMENT, UNIFORM)
                                 for seed in SEEDS))
FILES = {GRAD: "grad_T", DET: "rsi_det", FROZEN: "base_T",
         f"{TREATMENT}_00": "rsi_seed0", f"{UNIFORM}_00": "uniform_seed0"}


def confidence(z, temperature, top):
    shifted = z - top[:, None]
    shifted /= np.float32(temperature)
    np.exp(shifted, out=shifted)
    return np.float32(1) / shifted.sum(axis=-1)


def decisions(z, labels, temperature):
    top = z.max(axis=1)
    prob = confidence(z, temperature, top)
    emit = prob >= np.float32(CFG["utility"]["threshold"])
    # At p >= 0.67 a tie for first cannot emit.
    correct = emit & (z[np.arange(labels.size), labels] == top)
    return correct, emit & ~correct


def counts_for_rows(z, labels, temperature):
    correct, wrong = decisions(z, labels.ravel(), temperature)
    return np.column_stack((correct.reshape(labels.shape).sum(axis=1),
                            wrong.reshape(labels.shape).sum(axis=1)))


class Calibration:
    """Score on calibration labels only, with cache-sized FP32 blocks."""

    def __init__(self, terms, b, labels):
        self.base, self.z = terms
        self.b = b
        self.labels = labels.ravel()
        self.blocks = [slice(start, start + 1024) for start in range(0, self.labels.size, 1024)]
        finite(self.base, self.z, b)

    def full(self, gains, block=slice(None)):
        return self.base[block] + self.z[block] @ (self.b * gains).T

    def score(self, gains, temperature):
        total = 0
        folded = self.b * gains
        for block in self.blocks:
            trial = self.base[block] + self.z[block] @ folded.T
            correct, wrong = decisions(trial, self.labels[block], temperature)
            total += int(correct.sum()) - 2 * int(wrong.sum())
        return total / self.labels.size

    def incumbent(self, gains, temperature):
        logits = self.full(gains)
        threshold = np.float32(CFG["utility"]["threshold"])
        top = logits.max(axis=1)
        prob = confidence(logits, temperature, top)
        # Clipping only moves saturated probabilities toward the threshold.
        clip = np.clip(prob, np.float32(1e-7), np.float32(1 - 1e-7))
        margin = np.log(clip / (1 - clip)) - np.log(threshold / (1 - threshold))
        emitted = prob >= threshold
        points = np.zeros(self.labels.size, dtype=np.int8)
        winner_matches = logits[np.arange(self.labels.size), self.labels] == top
        points[emitted] = np.where(winner_matches[emitted], 1, -2)
        return logits, margin, points, int(points.sum())

    def flip(self, gains, temperature, incumbent, coord, delta):
        logits, margin, points, total = incumbent
        # Any byte's softmax log odds can shift by at most the range of the
        # added logits divided by T. Outside that interval the emission and
        # its winner are fixed. A positive certified margin implies p > 1/2.
        radius = np.abs(self.z[:, coord] * np.float32(delta))
        radius *= np.ptp(self.b[:, coord]) / np.float32(temperature)
        uncertain = np.flatnonzero(np.abs(margin) <= radius + np.float32(1e-4))
        threshold = np.float32(CFG["utility"]["threshold"])
        for start in range(0, len(uncertain), 1024):
            idx = uncertain[start:start + 1024]
            trial = logits[idx] + (self.z[idx, coord:coord + 1] * np.float32(delta)) * self.b[:, coord]
            top = trial.max(axis=1)
            prob = confidence(trial, temperature, top)
            close_mask = np.abs(prob - threshold) <= np.float32(2e-5)
            close = idx[close_mask]
            if close.size:
                trial[close_mask] = self.base[close] + self.z[close] @ (self.b * gains).T
                top[close_mask] = trial[close_mask].max(axis=1)
                prob[close_mask] = confidence(trial[close_mask], temperature, top[close_mask])
            emit = prob >= threshold
            correct = emit & (trial[np.arange(idx.size), self.labels[idx]] == top)
            total += 3 * int(correct.sum()) - 2 * int(emit.sum()) - int(points[idx].sum())
        return total / self.labels.size

    def temperature(self, gains):
        z = self.full(gains)
        scores = [sum(int(c.sum()) - 2 * int(w.sum()) for c, w in
                      (decisions(z[block], self.labels[block], t) for block in self.blocks))
                  / self.labels.size for t in TEMPERATURES]
        best = max(range(len(scores)), key=scores.__getitem__)
        return TEMPERATURES[best], scores


def calibrate(terms, b, labels, workers):
    cal = Calibration(terms, b, labels)
    initial = np.full(RANK, INITIAL)
    base = np.zeros(RANK, dtype=np.int64)
    t_base, base_grid = cal.temperature(GRID[base])
    t_grad, grad_grid = cal.temperature(GRID[initial])
    initial_score = grad_grid[TEMPERATURES.index(t_grad)]
    initial_logits = cal.incumbent(GRID[initial], t_grad)

    def refit(best, pre, trace):
        t, grid = cal.temperature(GRID[best])
        return dict(gains=GRID[best].tolist(), temperature=t, temperature_utilities=grid,
                    shared_temperature=t_grad, pre_refit_utility=pre,
                    refit_utility=grid[TEMPERATURES.index(t)], initial_utility=initial_score,
                    evaluations=len(trace), proposals=trace)

    def run(job):
        arm, seed = job
        rng = np.random.Generator(np.random.PCG64(seed))
        budget = SEARCH["proposals"]
        coords = rng.integers(RANK, size=budget)
        alts = rng.integers(len(GRID) - 1, size=budget)
        vectors = rng.integers(len(GRID), size=(budget, RANK))
        best, best_score, current, trace = initial.copy(), initial_score, initial_logits, []
        for coord, replacement, vector in zip(coords, alts, vectors, strict=True):
            if arm == TREATMENT:
                candidate = best.copy()
                candidate[coord] = replacement + (replacement >= best[coord])
                delta = GRID[candidate[coord]] - GRID[best[coord]]
                score = cal.flip(GRID[candidate], t_grad, current, coord, delta)
            else:
                candidate = vector
                score = cal.score(GRID[candidate], t_grad)
            accepted = strict_gain(score, best_score)
            if accepted:
                best, best_score = candidate, score
                if arm == TREATMENT:
                    current = cal.incumbent(GRID[best], t_grad)
            trace.append([score, accepted])
        return f"{arm}_{seed:02d}", refit(best, best_score, trace)

    jobs = [(arm, seed) for seed in SEEDS for arm in (TREATMENT, UNIFORM)]
    with ThreadPoolExecutor(max_workers=workers) as pool:
        models = dict(pool.map(run, jobs))

    best, best_score, current, trace = initial.copy(), initial_score, initial_logits, []
    for pruning in (True, False):
        for coord in range(RANK):
            options = [0] if pruning else [idx for idx in range(len(GRID)) if idx != best[coord]]
            champion, high = best[coord], best_score
            entries = []
            for idx in options:
                candidate = best.copy()
                candidate[coord] = idx
                score = cal.flip(GRID[candidate], t_grad, current, coord,
                                 GRID[idx] - GRID[best[coord]])
                if strict_gain(score, high):
                    champion, high = idx, score
                entries.append((idx, score))
            trace.extend([[score, bool(idx == champion and champion != best[coord])] for idx, score in entries])
            if champion != best[coord]:
                best[coord], best_score = champion, high
                current = cal.incumbent(GRID[best], t_grad)
    models[DET] = refit(best, best_score, trace)
    for arm, indices, t, grid in ((FROZEN, base, t_base, base_grid), (GRAD, initial, t_grad, grad_grid)):
        models[arm] = dict(gains=GRID[indices].tolist(), temperature=t, temperature_utilities=grid,
                           utility=grid[TEMPERATURES.index(t)])
    require(models[DET]["evaluations"] == SEARCH["deterministic_proposals"]
            and all(models[key]["evaluations"] == SEARCH["proposals"] for key in ARM_NAMES
                    if key not in (FROZEN, GRAD, DET)), "proposal budget drift")
    return models


def state_for(a, b, model):
    return dict(A=a, B_folded=b * np.asarray(model["gains"], dtype=np.float32),
                temperature=np.array([model["temperature"]], dtype=np.float32))


def check_state(state, hidden):
    require(set(state) == {"A", "B_folded", "temperature"}, "unexpected adapter tensors")
    a, b, t = (state[name] for name in ("A", "B_folded", "temperature"))
    require(a.shape == (RANK, hidden) and b.shape == (M["byte_vocab"], RANK)
            and t.shape == (1,) and all(v.dtype == np.float32 for v in state.values())
            and float(t.item()) > 0, "adapter shape, dtype or temperature drift")
    finite(a, b, t)


def score_study(features, fixed, labels, a, b, models, loaded):
    require(features.shape == (*labels.shape, a.shape[1]) and features.dtype == np.float32
            and set(models) == set(ARM_NAMES) and set(loaded) == set(FILES), "study shape or arms drift")
    finite(features)
    terms = readout_terms(features.reshape(-1, a.shape[1]), fixed, a)
    rows, matched, hashes, max_diff = {}, {}, {}, 0.0
    for arm in ARM_NAMES:
        state = state_for(a, b, models[arm])
        check_state(state, a.shape[1])
        raw = logits(terms, state["B_folded"])
        z = raw / state["temperature"]
        finite(z)
        rows[arm] = counts_for_rows(raw, labels, state["temperature"][0]).tolist()
        hashes[arm] = digest(z.astype("<f4", copy=False).tobytes())
        if "shared_temperature" in models[arm]:
            matched[arm] = counts_for_rows(raw, labels, models[arm]["shared_temperature"]).tolist()
        if arm in loaded:
            cold = loaded[arm]
            check_state(cold, a.shape[1])
            cold_terms = readout_terms(features.reshape(-1, a.shape[1]), fixed, cold["A"])
            reopened = logits(cold_terms, cold["B_folded"]) / cold["temperature"]
            finite(reopened)
            max_diff = max(max_diff, float(np.max(np.abs(z - reopened))))
    require(max_diff <= GATE["max_abs_diff"], f"cold reload logit drift: {max_diff}")
    return dict(rows=rows, shared_temperature_rows=matched, logits_sha256=hashes,
                cold_reload_max_abs_diff=max_diff)


def contrasts(study, rows, width=M["context"]):
    n = study["count"]
    require(set(rows) == set(ARM_NAMES), "unexpected scoring arms")
    arrays = {name: np.asarray(value) for name, value in rows.items()}
    for counts in arrays.values():
        require(counts.shape == (n, 2) and counts.dtype.kind in "iu"
                and (counts >= 0).all() and (counts.sum(axis=1) <= width).all(), "invalid row counts")
    paired = {arm: np.stack([arrays[f"{arm}_{seed:02d}"] for seed in SEEDS])
              for arm in (TREATMENT, UNIFORM)}
    total = n * width
    scale = len(SEEDS)
    pooled = {arm: arrays[arm] * scale for arm in (DET, GRAD, FROZEN)}
    pooled.update({arm: counts.sum(axis=0) for arm, counts in paired.items()})
    rng = np.random.Generator(np.random.PCG64(study["seed"]))
    samples = rng.integers(n, size=(GATE["bootstrap_reps"], n))
    denominator = total * scale
    summaries = {arm: dict(utility=int(utility_counts(count).sum()) / denominator,
                           false=int(count[:, 1].sum()) / denominator,
                           coverage=int(count.sum()) / denominator)
                 for arm, count in pooled.items()}
    comparisons = {}
    for arm in ENDPOINTS:
        comparisons[arm] = {}
        for control in COMPARATORS:
            delta = pooled[arm] - pooled[control]
            d = utility_counts(delta)
            bound = np.sort(d[samples].sum(axis=1))[GATE["bootstrap_index"]]
            comparisons[arm][control] = dict(
                gain=int(d.sum()) / denominator, lower=int(bound) / denominator,
                delta_false=int(delta[:, 1].sum()) / denominator,
                delta_coverage=int(delta.sum()) / denominator,
                CAT=dict(full=-summaries[arm]["utility"], ablated=-summaries[control]["utility"]))
    seeds = {UNIFORM: utility_counts(paired[TREATMENT] - paired[UNIFORM]).sum(axis=1).tolist(),
             GRAD: utility_counts(paired[TREATMENT] - arrays[GRAD]).sum(axis=1).tolist()}
    return dict(metrics=summaries, comparisons=comparisons, seed_gain_points=seeds)
def configure_gpu():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") not in ("", None),
            "GPU worker requires one explicitly visible CUDA device")
    os.environ["CUBLAS_WORKSPACE_CONFIG"] = ":4096:8"
    import torch

    require(torch.cuda.device_count() == 1
            and torch.cuda.get_device_properties(0).total_memory >= 7 * 2**30,
            "requires one visible GPU with at least 7 GiB")
    props = torch.cuda.get_device_properties(0)
    device = dict(name=torch.cuda.get_device_name(0), total_bytes=props.total_memory)
    print(canonical(dict(gpu=device)), file=sys.stderr, flush=True)
    require(torch.cuda.is_bf16_supported(including_emulation=False), "native BF16 required")
    torch.use_deterministic_algorithms(True)
    torch.set_num_threads(1)
    torch.cuda.set_per_process_memory_fraction(GATE["allocator_cap_gib"] * 2**30 / props.total_memory)
    torch.cuda.reset_peak_memory_stats()
    return torch, device


def load_backbone(torch):
    from transformers import Qwen2ForCausalLM

    model, info = Qwen2ForCausalLM.from_pretrained(
        str(BASE), local_files_only=True, use_safetensors=True, dtype=torch.bfloat16,
        device_map={"": 0}, attn_implementation="sdpa", output_loading_info=True)
    for issue in ("missing_keys", "unexpected_keys", "mismatched_keys", "error_msgs"):
        require(not info.get(issue), f"base loading issue: {issue}: {info.get(issue)}")
    model.eval().requires_grad_(False)
    require(sum(p.numel() for p in model.parameters()) == CFG["base"]["parameters"]
            and model.lm_head.weight is model.model.embed_tokens.weight
            and all(p.dtype == torch.bfloat16 and p.device.type == "cuda"
                    for p in model.parameters()), "frozen backbone state drift")
    return model.model


def validate_peak(peak):
    require(math.isfinite(peak) and 0 < peak <= GATE["max_peak_reserved_gib"], "VRAM gate")


def gpu_peak(torch):
    torch.cuda.synchronize()
    peak = torch.cuda.max_memory_reserved() / 2**30
    validate_peak(peak)
    return peak


def extract_hidden(torch, model, ids, rows):
    from torch.nn.attention import SDPBackend, sdpa_kernel

    x, _ = bytes_xy(rows)
    features = np.empty((len(rows), M["context"], M["hidden"]), dtype=np.float32)
    with torch.inference_mode(), sdpa_kernel(SDPBackend.MATH):
        for start in range(0, len(rows), OPT["batch"]):
            stop = start + OPT["batch"]
            tokens = torch.from_numpy(ids[x[start:stop]]).to("cuda")
            hidden = model(input_ids=tokens, use_cache=False, output_hidden_states=False,
                           output_attentions=False).last_hidden_state
            features[start:stop] = hidden.to(device="cpu", dtype=torch.float32).numpy()
            finite(features[start:stop])
    return features




def parity_check(terms, b):
    base, z = (array[:1024] for array in terms)
    gains = np.ones(RANK, dtype=np.float32)
    original = base + z @ b.T
    maximum = 0.0
    for k in range(RANK):
        changed = gains.copy()
        changed[k] = GRID[k % len(GRID)]
        update = original + ((changed[k] - gains[k]) * z[:, k:k+1]) * b[:, k]
        full = base + z @ (b * changed).T
        maximum = max(maximum, float(np.max(np.abs(update - full))))
    require(maximum < 1e-5, f"incremental FP32 parity drift: {maximum}")
    return maximum


def adapter_path(arm):
    return ROOT / f"{FILES[arm]}.safetensors"


def feature_path(name):
    return ROOT / (CFG["calibration_artifact"] if name == "cal" else f"{name}.features.safetensors")


def load_models(frozen):
    from safetensors.numpy import load_file

    require(set(frozen["adapter_hashes"]) == set(FILES), "incomplete adapter hashes")
    loaded = {}
    for arm, expected in frozen["adapter_hashes"].items():
        path = adapter_path(arm)
        require(file_hash(path) == expected, f"{arm}: adapter hash drift")
        loaded[arm] = load_file(str(path))
        check_state(loaded[arm], M["hidden"])
    return loaded


def verify_calibration_payload(payload, labels):
    require(set(payload) == {"hidden", "labels"}
            and payload["hidden"].shape == (*labels.shape, M["hidden"])
            and payload["hidden"].dtype == np.float32
            and payload["labels"].dtype == np.uint8
            and np.array_equal(payload["labels"], labels), "feature/label alignment drift")
    finite(payload["hidden"])


def fit_worker():
    from safetensors.numpy import load_file, save_file

    check_packages()
    start = read_json(ROOT / "start.json")
    require(start["preregistration"] == preregistration()
            and start["base"] == verify_base(full=True), "fit preflight drift")
    train = read_plan("train")
    t0, t1 = OPT["train_slice"]
    c0, c1 = OPT["calibration_slice"]
    wiki = dataset(train, c1)
    for name, rows in (("wiki_fit", wiki[t0:t1]), ("wiki_calibration", wiki[c0:c1])):
        require(digest(b"".join(rows)) == start["inputs"]["partitions"][name]["selected_sha256"],
                f"{name}: input drift")
    torch, device = configure_gpu()
    ids = byte_ids()
    model = load_backbone(torch)
    with torch.inference_mode():
        for param in model.parameters():
            for chunk in param.flatten().split(2**20):
                require(torch.isfinite(chunk).all().item(), "nonfinite base parameter")
    features = extract_hidden(torch, model, ids, wiki)
    peak = gpu_peak(torch)
    del model
    fixed, labels = fixed_projection(ids), bytes_xy(wiki)[1]
    a, b, steps = train_readout(features[t0:t1], fixed, labels[t0:t1])
    require(a.size + b.size == M["trainable"] and steps == 128, "head parameter or step drift")
    cal_features, cal_labels = features[c0:c1], labels[c0:c1]
    path = feature_path("cal")
    save_file(dict(hidden=cal_features, labels=cal_labels.copy()), str(path))
    feature_sha256 = file_hash(path)
    terms = readout_terms(cal_features.reshape(-1, M["hidden"]), fixed, a)
    parity = parity_check(terms, b)
    search_started = time.monotonic()
    models = calibrate(terms, b, cal_labels, SEARCH["cpu_workers"])
    search_seconds = time.monotonic() - search_started
    hashes, reload_diffs = {}, {}
    for arm in FILES:
        path = adapter_path(arm)
        state = state_for(a, b, models[arm])
        save_file(state, str(path))
        hashes[arm] = file_hash(path)
        cold = load_file(str(path))
        check_state(cold, M["hidden"])
        cold_terms = readout_terms(cal_features.reshape(-1, M["hidden"]), fixed, cold["A"])
        before = logits(terms, state["B_folded"]) / state["temperature"]
        after = logits(cold_terms, cold["B_folded"]) / cold["temperature"]
        finite(before, after)
        reload_diffs[arm] = float(np.max(np.abs(before - after)))
    require(max(reload_diffs.values()) <= GATE["max_abs_diff"], "calibration cold reload drift")
    return dict(models=models, adapter_hashes=hashes, device=device, peak_reserved_gib=peak,
                optimizer_steps=steps, search_seconds=search_seconds, calibration_sha256=feature_sha256, incremental_max_abs_diff=parity,
                calibration_cold_reload_max_abs_diff=reload_diffs)


def capture_study(name):
    from safetensors.numpy import save_file

    frozen = read_json(ROOT / "freeze.json")
    require(frozen["preregistration"] == preregistration()
            and frozen["base"] == verify_base(full=True), "capture preflight drift")
    parts, inputs = verify_inputs()
    require(inputs == frozen["inputs"], "capture partition drift")
    rows, ids = parts[f"A2_{name}"], byte_ids()
    torch, device = configure_gpu()
    require(device == frozen["device"], "GPU changed between workers")
    features = extract_hidden(torch, load_backbone(torch), ids, rows)
    peak = gpu_peak(torch)
    labels = bytes_xy(rows)[1]
    path = feature_path(name)
    save_file(dict(hidden=features, labels=labels.copy()), str(path))
    loaded = load_models(frozen)
    grad = loaded[GRAD]
    scored = score_study(features, fixed_projection(ids), labels, grad["A"], grad["B_folded"],
                         frozen["models"], loaded)
    return dict(scored, selected_sha256=STUDIES[name]["selected"], device=device,
                peak_reserved_gib=peak, features_sha256=file_hash(path))


def stage1():
    started = time.monotonic()
    require(os.environ.get("CUDA_VISIBLE_DEVICES") not in (None, ""), "CUDA hidden")
    require(ROOT == Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-a2-v1_1")
            and ROOT.parent.resolve() == ROOT.parent, "output must use the pinned external root")
    check_packages()
    base = verify_base(full=True)
    _, inputs = verify_inputs()
    from zoo_replay_a2_v1_1 import external_modules

    external_modules()
    ROOT.mkdir(exist_ok=False)
    start = dict(base=base, inputs=inputs, preregistration=preregistration())
    emit(ROOT / "start.json", start)

    def worker(mode, *args, cpu=False):
        remaining = GATE["elapsed_strict_seconds"] - (time.monotonic() - started)
        require(remaining > 0, "elapsed time gate")
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="" if cpu else os.environ["CUDA_VISIBLE_DEVICES"])
        cmd = [sys.executable, "-I", "-B", __file__, mode, *args]
        # Each serial child writes exclusively in the fresh external release root.
        # Library output (including native fd 1) is diagnostic only.
        subprocess.run(cmd, env=env, timeout=remaining, check=True, stdout=sys.stderr)
        receipt = ROOT / "worker.json"
        result = read_json(receipt)
        receipt.unlink()
        return result

    try:
        frozen = dict(worker("--fit-worker"), **start)
        emit(ROOT / "freeze.json", frozen)
        for name in CFG["selection_order"]:
            emit(ROOT / f"{name}.json", worker("--capture-study", name))
        result = worker("--replay-worker", cpu=True)
        elapsed = time.monotonic() - started
        require(0 < elapsed < GATE["elapsed_strict_seconds"], "elapsed time gate")
        result.update(seconds=elapsed, preregistration=preregistration())
    except (ValueError, OSError, RuntimeError, subprocess.SubprocessError) as exc:
        emit(ROOT / "decision.json", dict(outcome="KILL", error=str(exc),
                                         seconds=time.monotonic() - started,
                                         preregistration=preregistration()))
        raise
    emit(ROOT / "decision.json", result)
    return result


def dry_run():
    from safetensors.numpy import load, save

    base = verify_base(full=True)
    partitions, overlap = verify_inputs()
    require(RANK == 32 and (M["hidden"] + M["byte_vocab"]) * RANK == M["trainable"] == 57344,
            "production head shape")
    require(bytes_xy([b"\x00\xc3\xa9" + bytes(range(126))])[1][0, 1] == 0xa9
            and byte_symbols()[32] == "Ġ", "causal byte indexing")
    require(not strict_gain(1e-12, 0) and strict_gain(math.nextafter(1e-12, math.inf), 0),
            "strict acceptance boundary")
    row = partitions["A2_gsm"][0]
    seen = grams(row)
    try:
        register(seen, "injected", [bytes([row[0] ^ 1]) + row[1:]])
    except ValueError as err:
        require("64-byte overlap" in str(err), "unexpected overlap fixture error")
    else:
        raise ValueError("duplicate gram escaped rejection")

    hidden, width = 40, 4
    rng = np.random.Generator(np.random.PCG64(420))
    x = rng.standard_normal((8, width, hidden), dtype=np.float32)
    fixed = rng.standard_normal((256, hidden), dtype=np.float32) / np.float32(4)
    y = rng.integers(256, size=x.shape[:2])
    fitted_a, fitted_b, steps = train_readout(x, fixed, y)
    require(steps == 1 and np.any(fitted_b), "gradient step failed")
    dense_b = rng.standard_normal((256, RANK), dtype=np.float32) / np.float32(8)
    terms = readout_terms(x.reshape(-1, hidden), fixed, fitted_a)
    # Spread known candidate winners across the confidence transition.
    terms[0][np.arange(y.size), y.ravel()] += np.linspace(4, 13, y.size, dtype=np.float32)
    terms[0][np.arange(y.size)[::3], (y.ravel()[::3] + 1) % M["byte_vocab"]] += 12
    parity = parity_check(terms, dense_b)
    scoring = Calibration(terms, dense_b, y)
    max_screened_gain = 0.0
    for t in (0.8, 1.5, 2.5):
        gains = np.ones(RANK, dtype=np.float32)
        incumbent = scoring.incumbent(gains, t)
        for coord in range(RANK):
            proposed = gains.copy()
            proposed[coord] = 0
            dense = scoring.score(proposed, t)
            max_screened_gain = max(max_screened_gain, abs(dense - incumbent[3] / y.size))
            require(scoring.flip(proposed, t, incumbent, coord, -1) == dense,
                    "screened coordinate score differs from dense scoring")
    require(max_screened_gain > 0, "screening fixture did not change utility")

    # Correct byte 1 and a CE direction pushing the wrong byte 0 near the threshold.
    # Calibration retains a nontrivial temperature and counts strict acceptances.
    toy_h = np.zeros((4, width, hidden), dtype=np.float32)
    toy_h[0, :, 0] = 1
    toy_h[..., 1] = 1
    toy_fixed = np.zeros_like(fixed)
    toy_fixed[1, 1] = 8
    toy_a = np.eye(RANK, hidden, dtype=np.float32)
    toy_b = np.zeros_like(fitted_b)
    toy_b[0, 0] = 9
    toy_y = np.ones(toy_h.shape[:2], dtype=np.uint8)
    toy_terms = readout_terms(toy_h.reshape(-1, hidden), toy_fixed, toy_a)
    models = calibrate(toy_terms, toy_b, toy_y, workers=1)
    require(json.loads(canonical(models)) == models, "full search receipt round-trip")
    validate_peak(GATE["max_peak_reserved_gib"])
    for arm in ARM_NAMES:
        model = models[arm]
        require(model["temperature"] in TEMPERATURES
                and model["temperature_utilities"][TEMPERATURES.index(model["temperature"])]
                == max(model["temperature_utilities"]), f"{arm}: bad temperature fit")
        require(model["temperature"] == TEMPERATURES[
            model["temperature_utilities"].index(max(model["temperature_utilities"]))],
                f"{arm}: temperature tie-break drift")
    require(any(step[1] for step in models[DET]["proposals"])
            and any(step[1] for step in models[f"{TREATMENT}_00"]["proposals"])
            and any(step[1] for step in models[f"{UNIFORM}_00"]["proposals"])
            and models[DET]["gains"][0] == 0.0
            and models[GRAD]["temperature"] != 1.0, "degenerate calibration fixture")
    loaded = {arm: load(save(state_for(toy_a, toy_b, models[arm]))) for arm in FILES}
    holdout_h = np.tile(toy_h, (32, 1, 1))
    holdout_y = np.tile(toy_y, (32, 1))
    scored = score_study(holdout_h, toy_fixed, holdout_y, toy_a, toy_b, models, loaded)
    comparisons = contrasts(STUDIES["gsm"], scored["rows"], width)
    known = dict(comparisons["comparisons"][DET][GRAD])
    require(scored["cold_reload_max_abs_diff"] == 0.0
            and known["gain"] > 0 and known["lower"] > 0, "fixture reload or bootstrap drift")
    forbidden = {"torch", "transformers", "jax", "tensorflow"}.intersection(sys.modules)
    require(not forbidden, f"dry-run imported ML runtime: {forbidden}")
    return dict(status="PASS", mode="CPU_NUMPY_FIXTURE", base=base, inputs=overlap,
                injected_overlap_detected=True, torch_imported=False, rank=RANK, trainable=M["trainable"],
                incremental_max_abs_diff=parity, cold_reload_max_abs_diff=scored["cold_reload_max_abs_diff"],
                seeds=SEEDS, grad_steps_fixture=steps, temperature={arm: model["temperature"]
                                                                   for arm, model in models.items()},
                search_proposals=SEARCH["proposals"], deterministic_proposals=SEARCH["deterministic_proposals"],
                shared_temperature={arm: dict(utility=model["pre_refit_utility"], temperature=model["shared_temperature"])
                                    for arm, model in models.items() if "shared_temperature" in model},
                contrasts=comparisons, preregistration=preregistration())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    for mode in ("dry-run", "verify-inputs", "stage1", "fit-worker", "replay-worker"):
        modes.add_argument("--" + mode, action="store_true",
                           help=argparse.SUPPRESS if mode.endswith("-worker") else None)
    modes.add_argument("--capture-study", choices=STUDIES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    sys.path.insert(0, str(HERE))
    if not (args.stage1 or args.fit_worker or args.capture_study):
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
    if args.dry_run:
        result = dry_run()
    elif args.verify_inputs:
        check_packages()
        _, inputs = verify_inputs()
        result = dict(inputs=inputs, base=verify_base(full=True), preregistration=preregistration())
    elif args.stage1:
        result = stage1()
    elif args.fit_worker:
        result = fit_worker()
    elif args.capture_study:
        result = capture_study(args.capture_study)
    else:
        from zoo_replay_a2_v1_1 import replay_measured

        result = replay_measured(check_decision=False)
    if args.fit_worker or args.capture_study or args.replay_worker:
        emit(ROOT / "worker.json", result)
    else:
        print(canonical(result))


if __name__ == "__main__":
    main()

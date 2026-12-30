"""LPI-420 A. Freeze a selective byte readout and score three preregistered studies.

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
import statistics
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
SPEC_PATH = HERE / "stage1_a.json"
CFG = json.loads(SPEC_PATH.read_bytes())
BASE = Path(CFG["base"]["snapshot"])
ROOT = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-qwen-rsi-stage1")
M, OPT, SEARCH, GATE = (CFG[k] for k in ("model", "optimizer", "search", "gate"))
STUDIES = CFG["studies"]
TREATMENT, CONTROL, DESCRIPTIVE = (SEARCH[k] for k in ("treatment", "comparator", "descriptive"))
ARMS = (TREATMENT, CONTROL, DESCRIPTIVE)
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
                replay=file_hash(HERE / "zoo_replay_a.py"))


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


def dataset(plan, count):
    path, width = Path(plan["path"]), M["context"] + 1
    require(plan["width"] == width and plan["encoding"] == "utf8", "input schema drift")
    require(file_hash(path) == plan["sha256"], f"source drift at {path}")
    chosen = {}
    for text in records(path, plan["field"], plan["order"]):
        raw = text.encode(plan["encoding"])
        gap = len(raw) - width
        if gap >= 0:
            start = {"prefix": 0, "suffix": gap, "center": gap // 2}[plan["cut"]]
            chosen[raw[start:start + width]] = None
            if len(chosen) == count:
                return list(chosen)
    raise ValueError(f"insufficient distinct rows in {path}")


def grams(row):
    width = CFG["common"]["overlap_window_bytes"]
    return {row[i:i + width] for i in range(len(row) - width + 1)}


def register(seen, name, rows):
    current = set().union(*(grams(row) for row in rows))
    require(seen.isdisjoint(current), f"64-byte overlap at {name}")
    seen.update(current)


def select_study(name, plan, rows, lock):
    keys = {k: v for k, v in lock.items() if k != "lock"}
    require(digest(canonical(keys).encode()) == lock["lock"], f"{name}: study lock drift")
    require(lock["root"] == plan["root"] and lock["artifact"] == plan["sha256"],
            f"{name}: source lock drift")
    indices = lock["indices"]
    require(indices == sorted(set(indices)) and len(indices) == lock["count"] == 96
            and indices[0] >= CFG["common"]["b_partitions"], f"{name}: invalid selection")
    selected = [rows[i] for i in indices]
    require(digest(b"".join(selected)) == lock["selected"], f"{name}: selected bytes drift")
    return selected


def study_inputs(name):
    plan = read_plan(name)
    lock = STUDIES[name]
    return select_study(name, plan, dataset(plan, max(lock["indices"]) + 1), lock)


def verify_inputs():
    alt = read_json(COMMON / "alternatives.json", CFG["common"]["alternatives_sha256"])
    require(alt["arms"]["A"] == STUDIES and alt["base_A"] == str(BASE)
            and alt["intersection_64grams"] == GATE["overlap"]
            and all(CFG["base"]["sha256"][k] == v for k, v in alt["sha256"].items()),
            "alternatives contract drift")
    train = read_plan("train")
    train_rows = dataset(train, train["count"])
    fit_start, fit_end = OPT["train_slice"]
    cal_start, cal_end = OPT["calibration_slice"]
    require(fit_start == 0 < fit_end == cal_start < cal_end < len(train_rows)
            == CFG["common"]["all_wiki_prefixes"], "development slice drift")
    partitions = {"wiki_fit": train_rows[:fit_end], "wiki_calibration": train_rows[cal_start:cal_end],
                  "wiki_unused": train_rows[cal_end:]}
    for name, lock in STUDIES.items():
        plan = read_plan(name)
        rows = dataset(plan, 480)
        count_b = CFG["common"]["b_partitions"]
        require(count_b == plan["count"], f"{name}: Blueprint B count drift")
        b_rows = rows[:count_b]
        local = set().union(*(grams(row) for row in b_rows))
        kept = []
        for idx, row in enumerate(rows[count_b:], count_b):
            tokens = grams(row)
            if local.isdisjoint(tokens):
                local.update(tokens)
                kept.append(idx)
        partitions[f"B_{name}"] = b_rows
        for arm, start in (("A", 0), ("C", lock["count"])):
            reserved = alt["arms"][arm][name]
            require(reserved["indices"] == kept[start:start + lock["count"]],
                    f"{arm}/{name}: partition assignment drift")
            partitions[f"{arm}_{name}"] = select_study(name, plan, rows, reserved)
    seen, receipt = set(), {}
    for name, rows in partitions.items():
        register(seen, name, rows)
        receipt[name] = dict(rows=len(rows), selected_sha256=digest(b"".join(rows)))
    return dict(intersection_64grams=0, partitions=receipt)


def byte_symbols():
    direct = [*range(33, 127), *range(161, 173), *range(174, 256)]
    symbols = {b: chr(b) for b in direct}
    for i, b in enumerate(sorted(set(range(256)) - symbols.keys())):
        symbols[b] = chr(256 + i)
    return [symbols[b] for b in range(256)]


def byte_ids():
    from tokenizers import Tokenizer

    token_json = BASE / "tokenizer.json"
    raw = read_json(token_json, CFG["base"]["sha256"]["tokenizer.json"])
    require(raw["model"]["type"] == "BPE" and raw["decoder"]["type"] == "ByteLevel",
            "unexpected tokenizer model or decoder")
    tokenizer = Tokenizer.from_file(str(token_json))
    ids = [tokenizer.token_to_id(symbol) for symbol in byte_symbols()]
    require(None not in ids and sorted(ids) == list(range(M["byte_vocab"])), "byte ID permutation drift")
    require(tokenizer.decode([ids[0xc3], ids[0xa9]], skip_special_tokens=False) == "é",
            "ByteLevel tokenizer round trip failed")
    return np.asarray(ids, dtype=np.int64)


def bytes_xy(rows):
    raw = np.frombuffer(b"".join(rows), dtype=np.uint8).reshape(len(rows), M["context"] + 1)
    return raw[:, :-1], raw[:, 1:]


def weight_header(stream):
    length, = struct.unpack("<Q", stream.read(8))
    require(0 < length < 1_000_000, "invalid safetensors header length")
    return json.loads(stream.read(length))


def verify_base():
    for name, expected in CFG["base"]["sha256"].items():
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
                payload_bytes=2 * count, byte_ids=list(map(int, byte_ids())))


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


def counts_from_logits(z, labels):
    p = probabilities(z)
    winners = z.argmax(axis=-1)
    emit_byte = p.max(axis=-1) >= np.float32(CFG["utility"]["threshold"])
    return np.stack(((emit_byte & (winners == labels)).sum(axis=-1),
                     (emit_byte & (winners != labels)).sum(axis=-1)), axis=-1)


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


def gain_search(score):
    grid = np.asarray(SEARCH["grid"], dtype=np.float32)
    initial = np.array([SEARCH["grid"].index(value) for value in SEARCH["initial"]])
    rng = np.random.Generator(np.random.PCG64(SEARCH["seed"]))
    budget, rank = SEARCH["proposals"], M["rank"]
    coordinates = rng.integers(rank, size=budget)
    replacements = rng.integers(len(grid) - 1, size=budget)
    full_vectors = rng.integers(len(grid), size=(budget, rank))
    champions, traces = {}, {}
    for arm in (TREATMENT, CONTROL):
        best = initial.copy()
        initial_score = best_score = score(grid[best])
        require(math.isfinite(best_score), "nonfinite initial utility")
        trace = []
        for index, replacement, vector in zip(coordinates, replacements, full_vectors, strict=True):
            if arm == TREATMENT:
                proposal = best.copy()
                proposal[index] = replacement + (replacement >= best[index])
            else:
                proposal = vector
            candidate = score(grid[proposal])
            require(math.isfinite(candidate), "nonfinite proposal utility")
            accepted = strict_gain(candidate, best_score)
            if accepted:
                best, best_score = proposal, candidate
            trace.append(dict(proposal=grid[proposal].tolist(), utility=candidate, accepted=accepted))
        champions[arm] = grid[best]
        traces[arm] = dict(initial=initial_score, final=best_score, evaluations=len(trace) + 1,
                           proposals=trace)
    champions[DESCRIPTIVE] = grid[initial]
    return champions, traces


def contrasts(lock, rows, width=M["context"]):
    require(set(rows) == set(ARMS), "unexpected arm set")
    arrays = {arm: np.asarray(rows[arm]) for arm in ARMS}
    for count in arrays.values():
        require(count.shape == (lock["count"], 2) and count.dtype.kind in "iu"
                and np.all(count >= 0) and np.all(count.sum(axis=1) <= width),
                "invalid per-row correct/wrong counts")
    rng = np.random.Generator(np.random.PCG64(lock["seed"]))
    samples = rng.integers(lock["count"], size=(GATE["bootstrap_reps"], lock["count"]))
    treatment, control = arrays[TREATMENT], arrays[CONTROL]
    d = utility_counts(treatment) - utility_counts(control)
    bound = np.sort(d[samples].sum(axis=1))[GATE["bootstrap_index"]]
    total = lock["count"] * width
    return dict(gain=int(d.sum()) / total, lower=int(bound) / total,
                delta_false=int((treatment[:, 1] - control[:, 1]).sum()) / total,
                delta_coverage=int((treatment.sum(axis=1) - control.sum(axis=1)).sum()) / total,
                metrics={arm: dict(utility=int(utility_counts(a).sum()) / total,
                                   false=int(a[:, 1].sum()) / total,
                                   coverage=int(a.sum()) / total)
                         for arm, a in arrays.items()},
                CAT=dict(full=-int(utility_counts(treatment).sum()) / total,
                         ablated=-int(utility_counts(control).sum()) / total))


def summarize(results):
    require(set(results) == set(STUDIES), "incomplete study set")
    groups, gains = [], []
    for name, lock in STUDIES.items():
        gain = results[name]["gain"]
        gains.append(gain)
        groups.append(dict(id=lock["lock"], applicable=True, veto_on_failure=True,
                           polarity="positive" if gain > 0 else "negative" if gain < 0 else "neutral"))
    effects = [math.tanh(g / GATE["turtle_scale"]) for g in gains]
    score = statistics.mean(effects) * (1 - min(1.0, statistics.pstdev(effects)))
    macro = statistics.mean(gains)
    passed = macro >= GATE["min_macro"] and score >= GATE["min_turtle"] and all(
        r["gain"] > GATE["min_pair"] and r["lower"] > GATE["min_bootstrap"]
        and r["delta_false"] <= GATE["max_delta_false"]
        and r["delta_coverage"] >= GATE["min_delta_coverage"] for r in results.values())
    return dict(macro=macro, TURTLE=dict(evidence_groups=groups, invariant_score=score,
                                       minimum_groups=GATE["min_applicable_positives"],
                                       support_threshold=GATE["min_turtle"]), numeric_pass=passed)


def check_state(state, hidden):
    require(set(state) == {"A", "B_folded"}, "unexpected adapter tensors")
    a, b = state["A"], state["B_folded"]
    require(a.shape == (M["rank"], hidden) and b.shape == (M["byte_vocab"], M["rank"])
            and a.dtype == b.dtype == np.float32, "adapter shape or dtype drift")
    finite(a, b)


def score_state(features, fixed, labels, state):
    check_state(state, fixed.shape[-1])
    results = []
    for h, y in zip(features, labels, strict=True):
        z = logits(readout_terms(h, fixed, state["A"]), state["B_folded"])
        results.append(counts_from_logits(z, y))
    return np.stack(results).tolist()


def reload_difference(features, fixed, original, reloaded):
    width = fixed.shape[-1]
    check_state(original, width)
    check_state(reloaded, width)
    maximum = 0.0
    for h in features:
        before = logits(readout_terms(h, fixed, original["A"]), original["B_folded"])
        after = logits(readout_terms(h, fixed, reloaded["A"]), reloaded["B_folded"])
        maximum = max(maximum, float(np.max(np.abs(before - after))))
    require(maximum <= GATE["max_abs_diff"] and maximum == GATE["expected_abs_diff"],
            f"cold reload logits differ: {maximum}")
    return maximum


def adapter_path(arm):
    return ROOT / f"{arm}.safetensors"


def feature_path(name):
    return ROOT / f"{name}.features.safetensors"


def load_freeze():
    frozen = read_json(ROOT / "freeze.json")
    require(frozen["preregistration"] == preregistration()
            and set(frozen["models"]) == set(ARMS), "freeze drift")
    require(frozen["inputs"]["intersection_64grams"] == GATE["overlap"],
            "frozen overlap mismatch")
    return frozen


def load_adapter(arm, frozen):
    from safetensors.numpy import load_file

    path = adapter_path(arm)
    require(file_hash(path) == frozen["models"][arm], f"{arm}: adapter hash drift")
    return load_file(str(path))


def score_frozen(name, rows, features, ids, frozen):
    require(features.shape == (len(rows), M["context"], M["hidden"])
            and features.dtype == np.float32, "feature shape or dtype drift")
    lock = STUDIES[name]
    require(frozen["inputs"]["partitions"][f"A_{name}"]["selected_sha256"] == lock["selected"],
            "selected input differs from freeze")
    fixed, labels = fixed_projection(ids), bytes_xy(rows)[1]
    results, hashes = {}, {}
    for arm in ARMS:
        state = load_adapter(arm, frozen)
        check_state(state, M["hidden"])
        arm_counts, logit_hash = [], hashlib.sha256()
        for h, y in zip(features, labels, strict=True):
            z = logits(readout_terms(h, fixed, state["A"]), state["B_folded"])
            logit_hash.update(z.astype("<f4", copy=False).tobytes())
            arm_counts.append(counts_from_logits(z, y))
        results[arm] = np.stack(arm_counts).tolist()
        hashes[arm] = logit_hash.hexdigest()
    return dict(study=lock["lock"], selected_sha256=lock["selected"], rows=results,
                logits_sha256=hashes, contrasts=contrasts(lock, results))


def validate_peak(peak):
    require(math.isfinite(peak) and 0 < peak <= GATE["max_peak_reserved_gib"], "VRAM gate")


def study_replay(name, base_verified=False):
    from safetensors.numpy import load_file

    if not base_verified:
        verify_base()
    frozen = load_freeze()
    receipt = read_json(ROOT / f"{name}.json")
    path = feature_path(name)
    require(file_hash(path) == receipt["features_sha256"], "feature hash drift")
    payload = load_file(str(path))
    require(set(payload) == {"hidden"}, "unexpected feature tensors")
    scored = score_frozen(name, study_inputs(name), payload["hidden"], byte_ids(), frozen)
    # The cold CPU process recomputes every FP32 logit. Equal byte hashes bind
    # the complete ordered logit arrays in addition to the paired row counts.
    require(all(receipt[k] == v for k, v in scored.items()), f"{name}: cold study replay drift")
    validate_peak(receipt["peak_reserved_gib"])
    require(receipt["device"] == frozen["device"], "GPU device drift between workers")
    return dict(receipt, cold_reload_max_abs_diff=0.0)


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


def fit_worker():
    from safetensors.numpy import save_file

    check_packages()
    start = read_json(ROOT / "start.json")
    require(start["preregistration"] == preregistration(), "start receipt drift")
    torch, device = configure_gpu()
    ids = byte_ids()
    model = load_backbone(torch)
    # The pinned BF16 base, including the unused vocabulary rows, must be finite.
    with torch.inference_mode():
        for param in model.parameters():
            for chunk in param.flatten().split(2**20):
                require(torch.isfinite(chunk).all().item(), "nonfinite base parameter")
    plan = read_plan("train")
    t0, t1 = OPT["train_slice"]
    c0, c1 = OPT["calibration_slice"]
    wiki = dataset(plan, c1)
    for name, rows in (("wiki_fit", wiki[t0:t1]), ("wiki_calibration", wiki[c0:c1])):
        require(digest(b"".join(rows)) == start["inputs"]["partitions"][name]["selected_sha256"],
                f"{name}: input drift")
    features = extract_hidden(torch, model, ids, wiki)
    peak = gpu_peak(torch)
    del model
    fixed = fixed_projection(ids)
    _, labels = bytes_xy(wiki)
    a, b, steps = train_readout(features[t0:t1], fixed, labels[t0:t1])
    require(a.size + b.size == M["trainable"] and steps == 128, "head parameter or step drift")
    calibration = features[c0:c1]
    terms = readout_terms(calibration, fixed, a)

    def score(gains):
        counts = counts_from_logits(logits(terms, b * gains), labels[c0:c1])
        return int(utility_counts(counts).sum()) / labels[c0:c1].size

    champions, traces = gain_search(score)
    models, parity = {}, {}
    for arm, gains in champions.items():
        path = adapter_path(arm)
        require(not path.exists() and not path.is_symlink(), f"{arm}: output collision")
        state = dict(A=a, B_folded=b * gains)
        save_file(state, str(path), metadata={"arm": arm, "spec": start["preregistration"]["spec"]})
        models[arm] = file_hash(path)
        parity[arm] = reload_difference(calibration, fixed, state, load_adapter(arm, {"models": models}))
    return dict(models=models, device=device, peak_reserved_gib=peak, optimizer_steps=steps,
                gains={arm: values.tolist() for arm, values in champions.items()},
                calibration=traces, calibration_cold_reload_max_abs_diff=parity)


def capture_study(name):
    from safetensors.numpy import save_file

    frozen = load_freeze()
    torch, device = configure_gpu()
    require(device == frozen["device"], "study GPU differs from fitting GPU")
    rows, ids = study_inputs(name), byte_ids()
    features = extract_hidden(torch, load_backbone(torch), ids, rows)
    peak = gpu_peak(torch)
    scored = score_frozen(name, rows, features, ids, frozen)
    path = feature_path(name)
    require(not path.exists() and not path.is_symlink(), "study feature output collision")
    save_file({"hidden": features}, str(path), metadata={"study": scored["study"],
                                                         "selected_sha256": scored["selected_sha256"]})
    return dict(scored, peak_reserved_gib=peak, device=device, features_sha256=file_hash(path))


def stage1():
    started = time.monotonic()
    require(CFG["output"] == str(ROOT) and ROOT.parent.resolve() == ROOT.parent,
            "output must be under the pinned external release root")
    require(os.environ.get("CUDA_VISIBLE_DEVICES") not in ("", None), "CUDA hidden")
    check_packages()
    inputs, base = verify_inputs(), verify_base()
    ROOT.mkdir(exist_ok=False)
    emit(ROOT / "start.json", dict(inputs=inputs, base=base, preregistration=preregistration()))

    def worker(mode, *args, cpu=False):
        remaining = GATE["elapsed_strict_seconds"] - (time.monotonic() - started)
        require(remaining > 0, "time gate")
        env = dict(os.environ, CUDA_VISIBLE_DEVICES="" if cpu else os.environ["CUDA_VISIBLE_DEVICES"])
        raw = subprocess.check_output([sys.executable, "-I", "-B", __file__, mode, *args],
                                      env=env, timeout=remaining)
        return json.loads(raw)

    try:
        frozen = worker("--fit-worker")
        frozen.update(inputs=inputs, base=base, preregistration=preregistration())
        emit(ROOT / "freeze.json", frozen)
        for name in STUDIES:
            emit(ROOT / f"{name}.json", worker("--capture-study", name))
        verified = worker("--replay-worker", cpu=True)
        peaks = [frozen["peak_reserved_gib"], *verified["study_peaks_gib"].values()]
        elapsed = time.monotonic() - started
        validate_peak(max(peaks))
        require(elapsed < GATE["elapsed_strict_seconds"], "time gate")
        result = dict(verified, seconds=elapsed, peak_reserved_gib=max(peaks),
                      freeze_sha256=file_hash(ROOT / "freeze.json"), preregistration=preregistration())
    except (ValueError, OSError, subprocess.SubprocessError) as exc:
        emit(ROOT / "decision.json", dict(outcome="KILL", error=str(exc),
                                         seconds=time.monotonic() - started,
                                         preregistration=preregistration()))
        raise
    emit(ROOT / "decision.json", result)
    return result


def dry_run():
    from safetensors.numpy import load, save

    hidden, width, rank = 12, 4, M["rank"]
    require(1536 * rank + 256 * rank == M["trainable"], "production parameter count")
    raw = [bytes([value]) * (M["context"] + 1) for value in range(4)]
    seen = set()
    for i, row in enumerate(raw):
        register(seen, str(i), [row])
    try:
        register(seen, "injected", [bytes([8]) + raw[-1][1:]])
    except ValueError as error:
        require("64-byte overlap" in str(error), "unexpected overlap fixture error")
    else:
        raise ValueError("64-byte overlap was missed")
    x, y = bytes_xy([b"\x00\xc3\xa9" + bytes(range(126))])
    require(x[0, 1] == 0xc3 and y[0, 1] == 0xa9 and y[0, -1] == 125, "causal byte indexing")
    symbols = byte_symbols()
    require(len(set(symbols)) == 256 and symbols[32] == "Ġ", "byte symbol mapping")
    require(not strict_gain(0, 0) and not strict_gain(1e-12, 0)
            and strict_gain(math.nextafter(1e-12, math.inf), 0), "strict RSI boundary")
    rng = np.random.Generator(np.random.PCG64(420))
    features = rng.standard_normal((6, width, hidden), dtype=np.float32)
    fit_fixed = rng.standard_normal((256, hidden), dtype=np.float32) / np.float32(4)
    fit_labels = rng.integers(256, size=(6, width))
    a, b, steps = train_readout(features, fit_fixed, fit_labels)
    require(steps == 1 and np.any(b != 0), "finite gradient update failed")
    # One correct, one wrong, and one abstention at known logits.
    known = np.zeros((1, 3, 256), dtype=np.float32)
    known[0, :2, 2] = 10
    known_counts = counts_from_logits(known, np.array([[2, 3, 2]]))
    require(known_counts.tolist() == [[1, 1]] and utility_counts(known_counts).item() == -1,
            "selective utility drift")
    toy_h = np.zeros((6, width, hidden), dtype=np.float32)
    toy_h[..., 0] = 1
    fixed = np.zeros_like(fit_fixed)
    toy_a = np.eye(rank, hidden, dtype=np.float32)
    toy_b = np.zeros_like(b)
    toy_b[0, 0] = 9
    y = np.ones((6, width), dtype=np.int64)
    terms = readout_terms(toy_h, fixed, toy_a)

    def score(gains):
        return int(utility_counts(counts_from_logits(logits(terms, toy_b * gains), y)).sum()) / y.size

    champions, traces = gain_search(score)
    for arm, trace in traces.items():
        previous = np.asarray(SEARCH["initial"])
        require(trace["evaluations"] == SEARCH["proposals"] + 1
                and 0 < sum(step["accepted"] for step in trace["proposals"]) < SEARCH["proposals"],
                f"{arm}: unmatched budget or degenerate acceptance")
        for step in trace["proposals"]:
            proposal = np.asarray(step["proposal"])
            if arm == TREATMENT:
                require(np.count_nonzero(proposal != previous) == 1, "RSI changed multiple gains")
            if step["accepted"]:
                previous = proposal
        require(np.array_equal(previous, champions[arm]), "champion mismatch")
    state = dict(A=a, B_folded=b * champions[TREATMENT])
    cold = load(save(state))
    parity = reload_difference(features, fit_fixed, state, cold)
    require(score_state(features, fit_fixed, fit_labels, state)
            == score_state(features, fit_fixed, fit_labels, cold), "reload decision drift")
    rows = {TREATMENT: [[2, 0]] * 6, CONTROL: [[0, 1]] * 6, DESCRIPTIVE: [[0, 0]] * 6}
    paired = contrasts(dict(count=6, seed=420), rows, width)
    require(paired["gain"] == paired["lower"] == 1.0 and paired["delta_false"] == -.25,
            "paired bootstrap fixture failed")
    return dict(status="PASS", mode="CPU_SYNTHETIC", production_trainable=M["trainable"],
                synthetic_trainable=a.size + b.size, gradient_steps=steps, rank=rank,
                calibration_evals={arm: trace["evaluations"] for arm, trace in traces.items()},
                strict_delta=SEARCH["strict_delta"], utility_example=-1, paired=paired,
                cold_reload_max_abs_diff=parity, intersection_64grams=0,
                injected_overlap_detected=True, preregistration=preregistration())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    for mode in ("dry-run", "stage1", "verify-inputs", "fit-worker", "replay-worker"):
        modes.add_argument("--" + mode, action="store_true",
                           help=argparse.SUPPRESS if mode.endswith("-worker") else None)
    modes.add_argument("--study", choices=STUDIES, help="CPU replay of a frozen study")
    modes.add_argument("--capture-study", choices=STUDIES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if not (args.stage1 or args.fit_worker or args.capture_study):
        os.environ["CUDA_VISIBLE_DEVICES"] = ""
    if args.dry_run:
        result = dry_run()
    elif args.verify_inputs:
        check_packages()
        result = dict(inputs=verify_inputs(), base=verify_base(), preregistration=preregistration())
    elif args.stage1:
        result = stage1()
    elif args.fit_worker:
        result = fit_worker()
    elif args.capture_study:
        result = capture_study(args.capture_study)
    elif args.replay_worker:
        sys.path.insert(0, str(HERE))
        from zoo_replay_a import replay_measured

        result = replay_measured(check_decision=False)
    else:
        check_packages()
        result = study_replay(args.study)
    print(canonical(result))


if __name__ == "__main__":
    main()

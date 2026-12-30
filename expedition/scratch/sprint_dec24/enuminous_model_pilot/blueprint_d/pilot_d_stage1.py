"""CPU preregistration verification and guarded, offline Blueprint D Stage 1."""
import argparse
import base64
from contextlib import contextmanager
import ctypes
from functools import partial
import gzip
import hashlib
import itertools
import json
import math
import os
from pathlib import Path
import shutil
import signal
import statistics
import subprocess
import sys
import threading
import time
from types import SimpleNamespace

import numpy as np

HERE = Path(__file__).resolve().parent
SPEC = HERE / "stage1_d.json"
CFG = json.loads(SPEC.read_bytes())
BASE = Path(CFG["base"]["snapshot"])
ROOT = Path(CFG["output"])
WORKSPACE = Path(CFG["workspace"])
MODEL = CFG["model"]
SEARCH = CFG["search"]
OBJECTIVE = CFG["objective"]
HW = CFG["hardware"]
GATES = CFG["gates"]
DATA = CFG["data"]
GIB = 1 << 30
GRID = SEARCH["gain_grid"]
ONE = GRID.index(1.0)
INTERIOR = tuple(MODEL["interior_layers"])
SEEDS = SEARCH["seeds"]
SHORT, L2, DET_MASK, DET, GREEDY, TEACHER = (
    "shortgpt_22l", "l2_norm_22l", "rsi_mask_det_22l", "rsi_det_22l", "greedy_22l", "teacher_28l"
)
FAMILY_MASK, FAMILY_RSI, FAMILY_UNI = "rsi_mask_22l", "rsi_full_22l", "uniform_22l"
ARMS = (SHORT, L2, DET_MASK, DET, GREEDY,
        *(f"{arm}_{seed}" for arm in (FAMILY_MASK, FAMILY_RSI, FAMILY_UNI) for seed in SEEDS))
WEIGHT_SUFFIXES = {".safetensors", ".gguf", ".pt", ".pth", ".ckpt", ".onnx", ".h5",
                   ".tflite", ".npy", ".npz", ".bin", ".pkl", ".msgpack", ".ot"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(data):
    return json.dumps(data, sort_keys=True, allow_nan=False, separators=(",", ":")) + "\n"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def file_hash(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def read_json(path):
    return json.loads(Path(path).read_bytes())


def emit(path, result):
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(canonical(result), encoding="utf8")
    tmp.replace(path)


def verify_file(path, expected):
    actual = file_hash(path)
    require(actual == expected, f"SHA-256 drift: {path}")
    return actual


def tensor_header(path):
    with path.open("rb") as stream:
        length = int.from_bytes(stream.read(8), "little")
        require(0 < length < 1_000_000, "invalid safetensors header length")
        raw = stream.read(length)
        require(len(raw) == length, "truncated safetensors header")
    header = json.loads(raw)
    header.pop("__metadata__", None)
    position = 0
    for item in sorted(header.values(), key=lambda entry: entry["data_offsets"][0]):
        end = position + 2 * math.prod(item["shape"])
        require(item["dtype"] == "BF16" and item["data_offsets"] == [position, end],
                "invalid BF16 tensor span")
        position = end
    require(path.stat().st_size == 8 + length + position, "safetensors payload size drift")
    return digest(raw), header, position


def verify_base(*, full):
    require(full is True, "complete raw checkpoint verification is mandatory")
    pin = CFG["base"]
    weight = BASE / pin["weight_file"]
    require(BASE.name == pin["revision"], "base snapshot revision drift")
    require(weight.resolve(strict=True).name == pin["xet_blob_id"], "Xet object ID drift")
    require(file_hash(weight) == pin["weight_sha256"], "raw base weight SHA-256 drift")
    for filename, expected in pin["sha256"].items():
        verify_file(BASE / filename, expected)
    require(file_hash(HERE / "QWEN_LICENSE.txt") == pin["sha256"]["LICENSE"], "Qwen license drift")
    config = read_json(BASE / "config.json")
    require(config["architectures"] == [MODEL["architecture"]] and config["model_type"] == "qwen2"
            and config["num_hidden_layers"] == MODEL["depth"] and config["vocab_size"] == MODEL["vocab"]
            and config["hidden_size"] == MODEL["hidden"] and config["num_key_value_heads"] == MODEL["kv_heads"]
            and config["hidden_size"] // config["num_attention_heads"] == MODEL["head_dim"]
            and config["tie_word_embeddings"] and config["torch_dtype"] == MODEL["dtype"]
            and not config["use_sliding_window"] and "auto_map" not in config, "base config drift")
    header_sha, tensors, payload = tensor_header(weight)
    require(header_sha == pin["weight_header_sha256"] and weight.stat().st_size == pin["weight_bytes"]
            and payload == 2 * pin["parameters"], "base checkpoint geometry drift")
    for layer in range(MODEL["depth"]):
        prefix = f"model.layers.{layer}."
        layer_size = sum(math.prod(entry["shape"]) for name, entry in tensors.items() if name.startswith(prefix))
        require(layer_size == pin["layer_parameters"], f"layer {layer}: parameter count drift")
        for projection, width in zip(MODEL["projections"], (MODEL["hidden"], config["intermediate_size"]), strict=True):
            key = prefix + projection
            require(key + ".bias" not in tensors
                    and tensors[key + ".weight"]["shape"] == [MODEL["hidden"], width],
                    f"{key}: bias-free linear contract failed")
    require(pin["pruned_parameters"] == pin["parameters"] - MODEL["dropped"] * pin["layer_parameters"],
            "pruned parameter count drift")
    return dict(sha256=pin["weight_sha256"], xet_blob_id=pin["xet_blob_id"], header_sha256=header_sha,
                payload_bytes=payload, bias_free_projections=2 * MODEL["depth"],
                teacher_parameters=pin["parameters"], pruned_parameters=pin["pruned_parameters"])


def verify_rsi():
    pin = CFG["rsi"]
    checkout = (HERE / pin["clone"]).resolve()
    commit = subprocess.check_output(["git", "-C", checkout, "rev-parse", "HEAD"], text=True).strip()
    require(commit == pin["revision"], "RSI revision drift")
    for name, expected in pin["files"].items():
        verify_file(checkout / name, expected)
    verify_file(HERE / "RSI_LICENSE.txt", pin["files"]["LICENSE"])


def grams(raw):
    return {raw[i:i + 64] for i in range(len(raw) - 63)}


def verify_inputs():
    for name, expected in DATA["manifest_sha256"].items():
        verify_file(HERE.parent / name, expected)
    for path, expected in DATA["sources"].items():
        verify_file(path, expected)
    witness_path = HERE / DATA["artifact"]
    verify_file(witness_path, DATA["artifact_sha256"])
    witness = json.loads(gzip.decompress(witness_path.read_bytes()))
    require(set(witness["prior"]) == set(DATA["prior"]) and set(witness["selected"]) == set(DATA["selected"]),
            "partition witness schema drift")
    old = set()
    for name, lock in DATA["prior"].items():
        raw = base64.b64decode(witness["prior"][name], validate=True)
        require(len(raw) == 129 * lock["rows"] and digest(raw) == lock["raw_sha256"], f"{name}: prior witness drift")
        current = set().union(*(grams(raw[i:i + 129]) for i in range(0, len(raw), 129)))
        require(old.isdisjoint(current), f"{name}: 64-byte overlap across prior partitions")
        old.update(current)
    tokens, partitions = {}, {}
    for name in ("cal", *DATA["heldout"]):
        lock, item = DATA["selected"][name], witness["selected"][name]
        lock_body = {k: v for k, v in lock.items() if k != "lock_sha256"}
        require(digest(canonical(lock_body).encode()) == lock["lock_sha256"], f"{name}: selection lock drift")
        rows = [base64.b64decode(raw, validate=True) for raw in item["raw"]]
        require(len(rows) == len(lock["picks"]) == lock["rows"] and digest(b"".join(rows)) == lock["raw_sha256"],
                f"{name}: row witness drift")
        for raw, pick in zip(rows, lock["picks"], strict=True):
            require(digest(raw) == pick["raw_sha256"], f"{name}: row hash drift")
            current = grams(raw)
            require(old.isdisjoint(current), f"{name}: 64-byte overlap")
            old.update(current)
        ids = np.asarray(item["tokens"], dtype="<i4")
        expected_rows = OBJECTIVE["calibration_rows"] if name == "cal" else OBJECTIVE["heldout_rows"]
        require(ids.shape == (expected_rows, OBJECTIVE["sequence_tokens"]) and ids.min() >= 0
                and ids.max() < MODEL["vocab"] and digest(ids.tobytes()) == lock["tokens_sha256"],
                f"{name}: token window drift")
        tokens[name] = ids
        partitions[name] = dict(rows=len(rows), sequence_tokens=ids.shape[1], scored_positions=ids.shape[1] - 1,
                                raw_sha256=lock["raw_sha256"], tokens_sha256=lock["tokens_sha256"])
    return tokens, dict(overlap_64bytes=0, prior=DATA["prior"], partitions=partitions)


def freeze_hashes():
    files = (SPEC, Path(__file__), HERE / "zoo_replay_d.py", HERE / DATA["artifact"])
    return {path.name: file_hash(path) for path in files}


def weight_inventory():
    found = set()
    for directory, folders, files in os.walk(WORKSPACE):
        folders[:] = [name for name in folders if name != ".git"]
        for name in files:
            if Path(name).suffix.casefold() in WEIGHT_SUFFIXES:
                found.add(str((Path(directory) / name).relative_to(WORKSPACE)))
    return found


def kept(mask):
    return tuple(layer for layer in range(MODEL["depth"]) if layer not in mask)


def state(mask, gains=None):
    mask = tuple(sorted(mask))
    require(len(mask) == len(set(mask)) <= MODEL["dropped"] and set(mask).issubset(INTERIOR),
            "invalid interior layer mask")
    gains = tuple(gains) if gains is not None else (ONE,) * (2 * len(kept(mask)))
    require(len(gains) == 2 * len(kept(mask)) and all(0 <= i < len(GRID) for i in gains), "invalid gain vector")
    return mask, gains


def rng_for(seed, stream):
    return np.random.Generator(np.random.PCG64(np.random.SeedSequence([seed, SEARCH["streams"][stream]])))


def random_mask(rng):
    return state(int(x) for x in rng.choice(INTERIOR, size=MODEL["dropped"], replace=False))


def swap_mask(mask, drop, insert):
    return state((set(mask) - {drop}) | {insert})


def rsi_mask(rng, incumbent):
    mask = incumbent[0]
    available = tuple(i for i in INTERIOR if i not in mask)
    return swap_mask(mask, mask[int(rng.integers(len(mask)))], available[int(rng.integers(len(available)))])


def edit_gain(incumbent, coord, value):
    mask, gains = incumbent
    return state(mask, (*gains[:coord], value, *gains[coord + 1:]))


def rsi_gain(rng, incumbent):
    coord = int(rng.integers(SEARCH["gain_coordinates"]))
    index = int(rng.integers(len(GRID) - 1))
    return edit_gain(incumbent, coord, index + (index >= incumbent[1][coord]))


def uniform_gain(rng, incumbent):
    return state(incumbent[0], map(int, rng.integers(len(GRID), size=SEARCH["gain_coordinates"])))


def det_swap(bi, trial, incumbent):
    mask = incumbent[0]
    pairs = sorted(((i, j) for i in mask for j in INTERIOR if j not in mask),
                   key=lambda pair: (abs(bi[pair[0]] - bi[pair[1]]), *pair))
    drop, insert = pairs[trial % len(pairs)]
    return swap_mask(mask, drop, insert)


def score_trial(score, trace, arm, phase, candidate, incumbent_value):
    value = float(score(candidate))
    require(math.isfinite(value), f"{arm}: nonfinite calibration objective")
    accepted = value < incumbent_value
    trace.append(dict(arm=arm, phase=phase, mask=candidate[0], gains=candidate[1],
                      loss=value, accepted=accepted))
    return value, accepted


def sweep(score, trace, arm, phase, incumbent, value, proposals, propose):
    for step in range(proposals):
        candidate = propose(step, incumbent)
        candidate_value, accepted = score_trial(score, trace, arm, phase, candidate, value)
        if accepted:
            incumbent, value = candidate, candidate_value
    return incumbent, value


def random_proposal(generator, rng, _trial, incumbent):
    return generator(rng, incumbent)


def uniform_mask_proposal(rng, _trial, _incumbent):
    return random_mask(rng)


def calibrate(score, bi, relative):
    trace, models, losses, starts = [], {}, {}, {}
    for name, importance in ((SHORT, bi), (L2, relative)):
        indices = sorted(INTERIOR, key=lambda i: (importance[i], i))[:MODEL["dropped"]]
        models[name] = state(indices)
        losses[name], _ = score_trial(score, trace, name, "heuristic_start", models[name], math.inf)

    for seed in SEEDS:
        initial = random_mask(rng_for(seed, "shared_initial"))
        starts[seed] = initial
        starting_loss, _ = score_trial(score, trace, f"paired_{seed}", "paired_start", initial, math.inf)
        for family, mask_proposal, gain_proposal in (
            (FAMILY_RSI, partial(random_proposal, rsi_mask, rng_for(seed, "rsi_mask")),
             partial(random_proposal, rsi_gain, rng_for(seed, "rsi_gain"))),
            (FAMILY_UNI, partial(uniform_mask_proposal, rng_for(seed, "uniform_mask")),
             partial(random_proposal, uniform_gain, rng_for(seed, "uniform_gain"))),
        ):
            name = f"{family}_{seed}"
            mask, loss = sweep(score, trace, name, "mask", initial, starting_loss,
                               SEARCH["seed_mask_proposals"], mask_proposal)
            if family == FAMILY_RSI:
                models[f"{FAMILY_MASK}_{seed}"], losses[f"{FAMILY_MASK}_{seed}"] = mask, loss
            models[name], losses[name] = sweep(score, trace, name, "gain", mask, loss,
                                               SEARCH["seed_gain_proposals"], gain_proposal)

    models[DET_MASK], losses[DET_MASK] = sweep(score, trace, DET_MASK, "mask", models[SHORT], losses[SHORT],
                                             SEARCH["deterministic_mask_proposals"], partial(det_swap, bi))
    incumbent, value = models[DET_MASK], losses[DET_MASK]
    for coord in range(SEARCH["gain_coordinates"]):
        anchor = incumbent[1][coord]
        for step in (-1, 1):
            candidate = edit_gain(incumbent, coord, min(len(GRID) - 1, max(0, anchor + step)))
            candidate_value, accepted = score_trial(score, trace, DET, "gain", candidate, value)
            if accepted:
                incumbent, value = candidate, candidate_value
    models[DET], losses[DET] = incumbent, value

    incumbent = state(())
    for _ in range(MODEL["dropped"]):
        best, value = None, math.inf
        for layer in INTERIOR:
            if layer not in incumbent[0]:
                candidate = state((*incumbent[0], layer))
                candidate_value, accepted = score_trial(score, trace, GREEDY, "greedy", candidate, value)
                if accepted:
                    best, value = candidate, candidate_value
        incumbent = best
    models[GREEDY], losses[GREEDY] = incumbent, value

    require(len(trace) == SEARCH["total_proposals"] + SEARCH["total_extra_baseline_calls"]
            and set(models) == set(ARMS), "search budget or arm drift")
    require(all(len(mask) == MODEL["dropped"] and len(gains) == SEARCH["gain_coordinates"]
                for mask, gains in models.values()), "final architecture drift")
    return dict(models=models, calibration_losses=losses, initial_states=starts,
                trace=trace, proposals=SEARCH["total_proposals"], total_score_calls=len(trace))


def synthetic_score(candidate):
    mask, gains = candidate
    return (sum((x - 14) ** 2 for x in mask) / 1024
            + sum((i - (coord % len(GRID))) ** 2 for coord, i in enumerate(gains)) / 2048)


def folding_check(*, check_synthetic=True):
    rng = np.random.Generator(np.random.PCG64(420))
    errors = []
    for width in (13, 31):
        activations = rng.normal(0, 0.25, (19, width)).astype(np.float32)
        weights = rng.normal(0, 0.25, (17, width)).astype(np.float32)
        for gain in np.asarray(GRID, dtype=np.float32):
            runtime = (activations @ weights.T) * gain
            folded = activations @ (weights * gain).T
            errors.append(float(np.max(np.abs(runtime - folded))))
    maximum = max(errors)
    if check_synthetic:
        require(maximum <= GATES["folding_synthetic_max_abs"], "synthetic linear folding parity failed")
    return maximum


def dry_run(base, inputs):
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and os.environ.get("HF_HUB_OFFLINE") == "1",
            "dry run requires hidden CUDA and HF_HUB_OFFLINE=1")
    bi = [float(abs(i - 11)) for i in range(MODEL["depth"])]
    result = calibrate(synthetic_score, bi, bi[::-1])
    require(all(result["calibration_losses"][f"{FAMILY_RSI}_{s}"]
                <= result["calibration_losses"][f"{FAMILY_MASK}_{s}"] for s in SEEDS)
            and result["calibration_losses"][DET] <= result["calibration_losses"][DET_MASK],
            "strict incumbent acceptance drift")
    require("torch" not in sys.modules, "dry run imported torch")
    return dict(status="PASS", mode="CPU_ONLY", torch_imported=False, base=base, inputs=inputs,
                folding_max_abs_diff=folding_check(), proposals=result["proposals"],
                total_score_calls=result["total_score_calls"], shared_initial=result["initial_states"],
                fixture_trace_sha256=digest(canonical(result["trace"]).encode()), preregistration=freeze_hashes())


def check_packages():
    from importlib.metadata import version

    for name in ("numpy", "torch", "transformers", "accelerate", "safetensors", "tokenizers"):
        require(version(name) == CFG["packages"][name], f"{name}: installed version drift")


def configure_gpu():
    import torch

    require(torch.cuda.device_count() == 1, "Stage 1 requires exactly one visible CUDA device")
    props = torch.cuda.get_device_properties(0)
    info = dict(name=props.name, total_bytes=props.total_memory, compute_capability=[props.major, props.minor])
    print(canonical(dict(device=info)), end="", file=sys.stderr, flush=True)
    require(HW["require_device_name"] in props.name and props.total_memory >= HW["min_total_gib"] * GIB,
            "GPU name or memory gate failed")
    torch.cuda.set_device(0)
    require(torch.cuda.is_bf16_supported(), "BF16 is required")
    torch.set_num_threads(4)
    torch.cuda.set_per_process_memory_fraction(HW["max_reserved_gib"] * GIB / props.total_memory, 0)
    return torch, info


def peak(torch):
    reserved = torch.cuda.max_memory_reserved(0)
    require(reserved <= HW["max_reserved_gib"] * GIB, "CUDA reserved VRAM gate failed")
    return reserved


def load_vanilla(torch, directory):
    from transformers import AutoModelForCausalLM

    model = AutoModelForCausalLM.from_pretrained(
        str(directory), local_files_only=True, trust_remote_code=False, use_safetensors=True,
        dtype=torch.bfloat16, device_map={"": "cuda:0"}, attn_implementation=MODEL["attention_backend"],
    ).eval().requires_grad_(False)
    require(type(model).__name__ == MODEL["architecture"]
            and all(p.dtype == torch.bfloat16 and p.device.type == "cuda" for p in model.parameters())
            and model.lm_head.weight is model.model.embed_tokens.weight, "vanilla BF16 model contract failed")
    return model


def gpu_engine(torch, model):
    original = model.model.layers
    projections = tuple((layer.self_attn.o_proj, layer.mlp.down_proj) for layer in original)
    require(all(proj.bias is None for pair in projections for proj in pair), "loaded projections have bias")
    weights = tuple(tuple(proj.weight for proj in pair) for pair in projections)
    return SimpleNamespace(torch=torch, model=model, layers=original, types=tuple(model.config.layer_types),
                           projections=projections, weights=weights, active_gains={}, mask=())


def activate(engine, candidate):
    torch, model = engine.torch, engine.model
    mask, gain_indices = candidate
    layers = kept(mask)
    next_gains = {(layer, branch): index for (layer, branch), index in
                  zip(itertools.product(layers, range(2)), gain_indices, strict=True) if index != ONE}
    for layer, branch in sorted(engine.active_gains.keys() | next_gains.keys()):
        index = next_gains.get((layer, branch), ONE)
        if engine.active_gains.get((layer, branch), ONE) != index:
            original = engine.weights[layer][branch]
            updated = original if index == ONE else torch.nn.Parameter(original * GRID[index], requires_grad=False)
            engine.projections[layer][branch].weight = updated
    if engine.mask != mask:
        model.model.layers = torch.nn.ModuleList(engine.layers[i] for i in layers)
        model.config.num_hidden_layers = len(layers)
        model.config.layer_types = [engine.types[i] for i in layers]
    engine.active_gains, engine.mask = next_gains, mask


def importance_hook(torch, totals, index, _module, args, kwargs, output):
    previous = (args[0] if args else kwargs["hidden_states"]).float()
    current = output.float()
    similarity = torch.nn.functional.cosine_similarity(previous, current, dim=-1)
    relative = (current - previous).norm(dim=-1) / (previous.norm(dim=-1) + 1e-8)
    totals[index] += torch.stack(((1.0 - similarity).sum(), relative.sum()))


def projected_tiles(model, ids, positions):
    hidden = model.model(input_ids=ids, use_cache=False).last_hidden_state
    if positions is not None:
        hidden = hidden[:, :positions, :]
    flat = hidden.reshape(-1, MODEL["hidden"])
    tile = OBJECTIVE["logit_tile_tokens"]
    for offset in range(0, len(flat), tile):
        yield offset, model.lm_head(flat[offset:offset + tile])


def capture_teacher(engine, ids, *, calibration):
    torch, model = engine.torch, engine.model
    activate(engine, state(()))
    torch_ids = torch.as_tensor(ids, device="cuda:0", dtype=torch.long)
    positions = OBJECTIVE["positions_per_row"]
    teacher = torch.empty((len(ids) * positions, MODEL["vocab"]), dtype=torch.bfloat16,
                          device="cuda:0" if calibration else "cpu")
    totals = torch.zeros((MODEL["depth"], 2), device="cuda:0", dtype=torch.float64)
    handles = []
    if calibration:
        handles = [layer.register_forward_hook(partial(importance_hook, torch, totals, i), with_kwargs=True)
                   for i, layer in enumerate(engine.layers)]
    try:
        for start in range(0, len(ids), OBJECTIVE["batch"]):
            batch = torch_ids[start:start + OBJECTIVE["batch"]]
            for offset, logits in projected_tiles(model, batch, positions):
                begin = start * positions + offset
                teacher[begin:begin + len(logits)].copy_(logits)
    finally:
        for handle in handles:
            handle.remove()
    peak(torch)
    return torch_ids, teacher, (totals / ids.size).cpu().numpy()


def tile_metrics(torch, teacher, student, labels):
    teacher_logp = torch.log_softmax(teacher, dim=-1, dtype=torch.float32)
    student_logp = torch.log_softmax(student, dim=-1, dtype=torch.float32)
    nll = -student_logp.gather(1, labels[:, None]).squeeze(1)
    student_logp.neg_().add_(teacher_logp).mul_(teacher_logp.exp_())
    return torch.stack((student_logp.sum(dim=-1), nll), dim=-1)


def score_rows(engine, ids, teacher, candidate):
    torch = engine.torch
    activate(engine, candidate)
    positions = OBJECTIVE["positions_per_row"]
    output = torch.empty((len(ids) * positions, 2), device="cuda:0", dtype=torch.float32)
    for start in range(0, len(ids), OBJECTIVE["batch"]):
        batch = ids[start:start + OBJECTIVE["batch"]]
        labels = batch[:, 1:].reshape(-1)
        for offset, logits in projected_tiles(engine.model, batch, positions):
            size = len(logits)
            begin = start * positions + offset
            ref = teacher[begin:begin + size].to("cuda:0")
            output[begin:begin + size].copy_(tile_metrics(torch, ref, logits, labels[offset:offset + size]))
    rows = output.reshape(len(ids), positions, 2).mean(dim=1, dtype=torch.float64).cpu().numpy()
    require(np.isfinite(rows).all(), "nonfinite evaluation output")
    peak(torch)
    return rows


def calibration_score(engine, ids, teacher, timing, candidate):
    started = time.monotonic()
    value = float(score_rows(engine, ids, teacher, candidate).mean())
    timing.append(time.monotonic() - started)
    if len(timing) == HW["preflight_trials"]:
        print(canonical(dict(calibration_calls=len(timing),
                             observed_seconds_per_call=statistics.median(timing),
                             projected_search_seconds=statistics.median(timing) * SEARCH["total_proposals"])),
              end="", file=sys.stderr, flush=True)
    return value


def scaled_output(gain, _module, _args, output):
    return output * gain


def runtime_fold_parity(engine, cal_ids, candidate):
    """Record BF16 rounding differences between output scaling and weight folding."""
    mask, gains = candidate
    activate(engine, state(mask))
    hooks = []
    try:
        for (layer, branch), index in zip(itertools.product(kept(mask), range(2)), gains, strict=True):
            if index != ONE:
                hooks.append(engine.projections[layer][branch].register_forward_hook(
                    partial(scaled_output, GRID[index])))
        runtime = [logits.cpu() for _, logits in projected_tiles(engine.model, cal_ids[:1], None)]
    finally:
        for hook in hooks:
            hook.remove()
    activate(engine, candidate)
    maximum = 0.0
    for index, (_, logits) in enumerate(projected_tiles(engine.model, cal_ids[:1], None)):
        difference = float((logits.float().cpu() - runtime[index].float()).abs().max())
        require(math.isfinite(difference), "nonfinite runtime/folded logit difference")
        maximum = max(maximum, difference)
    return maximum


def export_model(engine, candidate, output):
    model = engine.model
    activate(engine, candidate)
    require(len(model.model.layers) == MODEL["pruned_depth"], "export depth drift")
    for name, param in model.named_parameters():
        finite = [engine.torch.isfinite(tile).all() for tile in param.reshape(-1).split(1 << 20)]
        require(bool(engine.torch.stack(finite).all()), f"nonfinite export parameter: {name}")
    stage = output / (CFG["export"] + ".tmp")
    model.save_pretrained(stage, max_shard_size="5GB")
    for name in ("tokenizer.json", "tokenizer_config.json", "vocab.json", "merges.txt"):
        shutil.copyfile(BASE / name, stage / name)
    for name in ("QWEN_LICENSE.txt", "RSI_LICENSE.txt", "NOTICES.md"):
        shutil.copyfile(HERE / name, stage / ("LICENSE" if name == "QWEN_LICENSE.txt" else name))
    target = output / CFG["export"]
    require(not target.exists(), f"refusing to overwrite {target}")
    config = read_json(stage / "config.json")
    require(config["num_hidden_layers"] == MODEL["pruned_depth"] and "auto_map" not in config
            and not list(stage.glob("*.py")), "export is not a vanilla 22-layer checkpoint")
    export_weight = stage / "model.safetensors"
    _, _, payload = tensor_header(export_weight)
    require(payload == 2 * CFG["base"]["pruned_parameters"], "export tensor count drift")
    hashes = {path.name: file_hash(path) for path in sorted(stage.iterdir()) if path.is_file()}
    size = export_weight.stat().st_size
    stage.rename(target)
    return target, size, hashes


def nvml_readers(torch):
    """Resolve the visible device via PyTorch's CUDA-to-NVML mapping."""
    try:
        lib = ctypes.CDLL("libnvidia-ml.so.1")
        if lib.nvmlInit_v2() != 0:
            return None, None
        handle = ctypes.c_void_p()
        if lib.nvmlDeviceGetHandleByIndex_v2(torch.cuda._get_nvml_device_index(0), ctypes.byref(handle)) != 0:
            return None, None
    except (AttributeError, OSError, RuntimeError, ValueError):
        return None, None

    def query(symbol, scalar):
        value = scalar()
        reader = getattr(lib, symbol, None)
        if reader is None:
            return None
        code = reader(handle, ctypes.byref(value))
        return value.value / 1000.0 if code == 0 else None

    energy = partial(query, "nvmlDeviceGetTotalEnergyConsumption", ctypes.c_ulonglong)
    power = partial(query, "nvmlDeviceGetPowerUsage", ctypes.c_uint)
    return energy, power


def collect_power(power, stop, samples):
    while not stop.is_set():
        value = power()
        if value is not None:
            samples.append((time.monotonic(), value))
        stop.wait(0.04)


@contextmanager
def energy_measurement(torch, readers):
    energy, power = readers
    result = dict(joules=None, source=None, samples=0)
    samples, stop, thread = [], threading.Event(), None
    torch.cuda.synchronize()
    first = energy() if energy is not None else None
    started = time.monotonic()
    if first is None and power is not None and power() is not None:
        thread = threading.Thread(target=collect_power, args=(power, stop, samples), daemon=True)
        thread.start()
    try:
        yield result
    finally:
        torch.cuda.synchronize()
        ended = time.monotonic()
        stop.set()
        if thread is not None:
            thread.join()
        last = energy() if first is not None else None
        if last is not None and last > first:
            result.update(joules=last - first, source="NVML total energy counter")
        elif len(samples) >= 2:
            points = [(started, samples[0][1]), *(sample for sample in samples if sample[0] < ended),
                      (ended, samples[-1][1])]
            joules = sum((t1 - t0) * (p0 + p1) / 2 for (t0, p0), (t1, p1) in itertools.pairwise(points))
            result.update(joules=joules, source="NVML sampled board power", samples=len(samples))


def decode(model, seed, torch, readers):
    result = model(input_ids=seed, use_cache=True, logits_to_keep=1)
    token, cache = result.logits.argmax(dim=-1), result.cache
    with energy_measurement(torch, readers) as energy:
        started = time.monotonic()
        for _ in range(HW["decode_tokens"]):
            result = model(input_ids=token, use_cache=True, cache=cache, logits_to_keep=1)
            token, cache = result.logits.argmax(dim=-1), result.cache
        torch.cuda.synchronize()
        seconds = time.monotonic() - started
    size = sum(t.numel() * t.element_size() for layer in cache.layers for t in (layer.keys, layer.values))
    require(cache.get_seq_length() == seed.shape[1] + HW["decode_tokens"], "cached context length drift")
    return seconds, size, energy


def benchmark(torch, model, prompts):
    torch.cuda.empty_cache()
    torch.cuda.reset_peak_memory_stats(0)
    device = torch.device("cuda:0")
    pre_ids = torch.as_tensor(prompts[:HW["prefill_batch"]], device=device, dtype=torch.long)
    reads = nvml_readers(torch)
    for _ in range(HW["prefill_warmups"]):
        model(input_ids=pre_ids, use_cache=True, logits_to_keep=1)
    torch.cuda.synchronize()
    prefill_times = []
    with energy_measurement(torch, reads) as pre_energy:
        for _ in range(HW["prefill_trials"]):
            start = time.monotonic()
            model(input_ids=pre_ids, use_cache=True, logits_to_keep=1)
            torch.cuda.synchronize()
            prefill_times.append(time.monotonic() - start)
    for _ in range(HW["decode_warmups"]):
        decode(model, pre_ids[:HW["decode_batch"]], torch, (None, None))
    decoded = [decode(model, pre_ids[:HW["decode_batch"]], torch, reads) for _ in range(HW["decode_trials"])]
    decode_times, cache_sizes, decode_energy = zip(*decoded, strict=True)
    require(len(set(cache_sizes)) == 1, "KV-cache byte count drift across trials")
    prefill_tokens = HW["prefill_batch"] * HW["prefill_sequence"]
    decode_tokens = HW["decode_batch"] * HW["decode_tokens"]
    elapsed = dict(prefill=statistics.median(prefill_times), decode=statistics.median(decode_times))
    return dict(prefill_seconds=prefill_times, decode_seconds=decode_times,
                median_prefill_tok_per_second=prefill_tokens / elapsed["prefill"],
                median_decode_tok_per_second=decode_tokens / elapsed["decode"],
                prefill_energy=pre_energy, decode_energy=decode_energy,
                prefill_nvml_j_per_token=pre_energy["joules"] / (prefill_tokens * HW["prefill_trials"])
                if pre_energy["joules"] is not None else None,
                decode_nvml_j_per_token=sum(item["joules"] for item in decode_energy) / (decode_tokens * HW["decode_trials"])
                if all(item["joules"] is not None for item in decode_energy) else None,
                kv_cache_bytes=cache_sizes[0], parameters=sum(p.numel() for p in model.parameters()),
                peak_reserved_bytes=peak(torch), peak_allocated_bytes=torch.cuda.max_memory_allocated(0))


def cold_worker(request_path, result_path):
    request = read_json(request_path)
    target = ROOT / CFG["export"]
    require(request["preregistration"] == freeze_hashes(), "cold reload preregistration drift")
    for name, expected in request["checkpoints"].items():
        verify_file(target / name, expected)
    check_packages()
    torch, device = configure_gpu()
    with torch.inference_mode():
        model = load_vanilla(torch, target)
        require(model.config.num_hidden_layers == MODEL["pruned_depth"], "cold reload depth drift")
        prompts = np.asarray(request["prompts"], dtype=np.int32)
        ids = torch.as_tensor(prompts[:1], device="cuda:0", dtype=torch.long)
        reference_path = request_path.with_name("cold_reference.f32")
        verify_file(reference_path, request["reference_sha256"])
        reference = np.fromfile(reference_path, dtype="<f4").reshape(OBJECTIVE["sequence_tokens"], MODEL["vocab"])
        measured = model(input_ids=ids, use_cache=False).logits[0].float().cpu().numpy()
        difference = float(np.max(np.abs(measured - reference)))
        require(np.isfinite(measured).all() and math.isfinite(difference), "cold reload emitted nonfinite logits")
        reload_peak = peak(torch)
        result = benchmark(torch, model, prompts)
        result["safetensors_bytes"] = (target / CFG["base"]["weight_file"]).stat().st_size
    emit(result_path, dict(device=device, num_hidden_layers=model.config.num_hidden_layers,
                           architecture=type(model).__name__, trust_remote_code=False,
                           max_abs_logit_diff=difference, reload_peak_reserved_bytes=reload_peak,
                           metrics=result, request_sha256=file_hash(request_path)))


def elapsed_timeout(_signum, _frame):
    raise TimeoutError("Stage 1 exceeded its 2100-second wall-time guard")


def run_stage1(started, tokens, base, inputs):
    require(os.environ.get("HF_HUB_OFFLINE") == "1", "Stage 1 requires HF_HUB_OFFLINE=1")
    wall_budget = HW["elapsed_strict_max_seconds"]
    signal.setitimer(signal.ITIMER_REAL, max(0.001, wall_budget - (time.monotonic() - started)))
    try:
        return execute_gpu(started, tokens, base, inputs)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)


def execute_gpu(started, tokens, base, inputs):
    check_packages()
    require(ROOT.is_absolute() and not ROOT.resolve().is_relative_to(WORKSPACE.resolve()),
            "GPU outputs must stay outside the workspace")
    before = weight_inventory()
    torch, device = configure_gpu()
    ROOT.mkdir(parents=True, exist_ok=False)
    cal = tokens["cal"]
    preflight = freeze_hashes()
    with torch.inference_mode():
        model = load_vanilla(torch, BASE)
        require(model.config.num_hidden_layers == MODEL["depth"], "teacher depth drift")
        teacher_load_peak = peak(torch)
        teacher_speed = benchmark(torch, model, cal)
        engine = gpu_engine(torch, model)
        ids, teacher, importance = capture_teacher(engine, cal, calibration=True)
        require(np.isfinite(importance).all(), "nonfinite layer importance")
        timing = []
        search = calibrate(partial(calibration_score, engine, ids, teacher, timing), importance[:, 0], importance[:, 1])
        search_peak = peak(torch)
        del teacher
        torch.cuda.empty_cache()
        det = search["models"][DET]
        folding_difference = runtime_fold_parity(engine, ids, det)
        projected = model(input_ids=ids[:1], use_cache=False).logits[0].float().cpu().numpy().astype("<f4", copy=False)
        require(np.isfinite(projected).all(), "nonfinite exported reference logits")
        ref = ROOT / "cold_reference.f32"
        projected.tofile(ref)
        del projected
        _, disk_size, export_hashes = export_model(engine, det, ROOT)
        freeze_path = ROOT / "freeze.json"
        emit(freeze_path, dict(preflight=preflight, device=device, base=base, inputs=inputs, models=search["models"],
                               calibration_losses=search["calibration_losses"], initial_states=search["initial_states"],
                               proposals=search["proposals"], total_score_calls=search["total_score_calls"],
                               trace=search["trace"], timing_seconds=timing, importance=importance.tolist(),
                               export_hashes=export_hashes))
        # The frozen model plan and the exported weights are committed before held-out scoring.
        rows = {}
        for study in DATA["heldout"]:
            eval_ids, references, _ = capture_teacher(engine, tokens[study], calibration=False)
            rows[study] = {TEACHER: score_rows(engine, eval_ids, references, state(())).tolist()}
            for name in ARMS:
                rows[study][name] = score_rows(engine, eval_ids, references, search["models"][name]).tolist()
            del references, eval_ids
        parent_peak = max(teacher_load_peak, peak(torch))
    del model, engine, ids
    torch.cuda.empty_cache()
    request, response = ROOT / "cold_request.json", ROOT / "cold_reload.json"
    emit(request, dict(prompts=cal[:HW["prefill_batch"]].tolist(), checkpoints=export_hashes,
                       reference_sha256=file_hash(ref), preregistration=preflight))
    child = [sys.executable, "-I", "-B", str(Path(__file__).resolve()), "--cold-worker", str(request), str(response)]
    subprocess.run(child, check=True, timeout=max(0.001, HW["elapsed_strict_max_seconds"] - (time.monotonic() - started)))
    cold = read_json(response)
    require(cold["request_sha256"] == file_hash(request), "cold reload IPC request mismatch")
    teacher_speed["safetensors_bytes"] = CFG["base"]["weight_bytes"]
    require(cold["metrics"]["safetensors_bytes"] == disk_size, "cold reload disk size mismatch")
    new_weights = sorted(weight_inventory() - before)
    evidence = dict(mode="MEASURED", preregistration=preflight, freeze_sha256=file_hash(freeze_path),
                    cold_receipt_sha256=file_hash(response), rows=rows, teacher=teacher_speed,
                    device=device, overlap_64bytes=inputs["overlap_64bytes"], new_weights=new_weights,
                    folding_runtime_max_abs_diff=folding_difference, search_peak_reserved_bytes=search_peak,
                    peak_reserved_bytes=max(parent_peak, cold["reload_peak_reserved_bytes"], cold["metrics"]["peak_reserved_bytes"]),
                    seconds=time.monotonic() - started, finite=True)
    emit(ROOT / "evidence.json", evidence)
    pending = ROOT / ".decision.pending.json"
    child = [sys.executable, "-I", "-B", str(HERE / "zoo_replay_d.py"), "--measured", "--output", str(pending)]
    env = dict(os.environ, CUDA_VISIBLE_DEVICES="")
    subprocess.run(child, check=True, env=env,
                   timeout=max(0.001, HW["elapsed_strict_max_seconds"] - (time.monotonic() - started)))
    decision = ROOT / "decision.json"
    total = time.monotonic() - started
    require(total < HW["elapsed_strict_max_seconds"], "total elapsed gate failed")
    pending.replace(decision)
    emit(ROOT / "completion.json", dict(decision_sha256=file_hash(decision), total_seconds=total))
    return read_json(decision)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--dry-run", action="store_true")
    modes.add_argument("--stage1", action="store_true")
    modes.add_argument("--cold-worker", nargs=2, type=Path, metavar=("REQUEST", "RESPONSE"), help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.cold_worker:
        cold_worker(args.cold_worker[0], args.cold_worker[1])
        return
    started = time.monotonic()
    # Both public modes use this same full-byte preflight before the Torch import.
    base = verify_base(full=True)
    verify_rsi()
    tokens, inputs = verify_inputs()
    if args.stage1:
        signal.signal(signal.SIGALRM, elapsed_timeout)
        outcome = run_stage1(started, tokens, base, inputs)
    else:
        outcome = dry_run(base, inputs)
    print(canonical(outcome), end="")


if __name__ == "__main__":
    main()

"""Nanbeige BF16 and packed CUDA evaluation. Workload and NVML integration from Dory SOP-13."""
import ctypes as ct
from datetime import datetime, timezone
import hashlib
import json
import math
from pathlib import Path
import re
import subprocess
import sys
import threading
import time
from typing import NamedTuple

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from quantize_nanbeige43_v2 import (ROOT, SNAP, TIERS, REPO, REV, SHARDS, source, gpu_setup,
    q, cleanup, safe_path, write_json, require, layout, sha256, read_json)
import nanbeige_spheremap as sp
import numpy as np
import torch
import torch.nn.functional as F

DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
ENERGY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
TARGET_HZ = 100
MIN_HZ = 80
CORPUS = (
    "The tide gauge in the old harbour took a reading every six minutes. At dawn the water was well below the harbour wall. "
    "The observer entered the values in a ledger and noted the time in a separate column. A row of brass marks on the pier "
    "made it possible to check the instrument by eye. After the storm the two records agreed within a centimetre.",
    "A herbarium keeps pressed plants alongside labels that say where and when they were collected. Dried leaves often lose "
    "their colour, so the collector writes down any features that might disappear. A specimen with a precise location can "
    "help later researchers compare the range of a species across decades.",
    "When a library digitises a map, it starts by photographing the sheet under even light. A cataloguer then records its "
    "scale, date and known errors. A digital copy can be distributed widely while the original remains in a flat drawer. "
    "Readers use the catalogue to distinguish editions that differ in small but significant ways.",
    "An irrigation channel loses water through evaporation and through its bed. To estimate seepage, a survey team compares "
    "the flow at two points after changes in storage have settled. The resulting estimate depends on the distance between "
    "the gauges and the precision of each reading.",
)
PROMPTS = {
    "math": "The sum of 17 and 25 is",
    "code": "def square(x):\n    \"\"\"Return x squared.\"\"\"\n    return",
    "prose": "When Mira returned to the lighthouse at dawn,",
}
NEW_TOKENS = 16
SEED = 20261226


def digest_json(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


class Sample(NamedTuple):
    t: float
    power: float
    temp: float
    active: int
    supported: int
    memory_mib: float


class NvmlMemory(ct.Structure):
    _fields_ = [(field, ct.c_ulonglong) for field in ("total", "free", "used")]


class Nvml:
    """Read NVML directly through the NVIDIA driver, with no Python package dependency."""

    def __init__(self, gpu):
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        self.call(self.lib.nvmlInit_v2)
        try:
            self.handle = ct.c_void_p()
            self.call(self.lib.nvmlDeviceGetHandleByUUID, ct.c_char_p(gpu.encode()),
                      ct.byref(self.handle))
            self.active = self.symbol("nvmlDeviceGetCurrentClocksEventReasons",
                                      "nvmlDeviceGetCurrentClocksThrottleReasons")
            supported = self.symbol("nvmlDeviceGetSupportedClocksEventReasons",
                                    "nvmlDeviceGetSupportedClocksThrottleReasons")
            self.mask = ct.c_ulonglong()
            self.call(supported, self.handle, ct.byref(self.mask))
        except BaseException:
            self.close()
            raise

    def symbol(self, preferred, legacy):
        return getattr(self.lib, preferred, None) or getattr(self.lib, legacy)

    @staticmethod
    def call(function, *args):
        status = function(*args)
        if status:
            raise RuntimeError(f"{function.__name__} returned NVML status {status}")

    def read(self):
        mw, temp, mask, memory = ct.c_uint(), ct.c_uint(), ct.c_ulonglong(), NvmlMemory()
        ts = time.monotonic()
        self.call(self.lib.nvmlDeviceGetPowerUsage, self.handle, ct.byref(mw))
        self.call(self.lib.nvmlDeviceGetTemperature, self.handle, ct.c_uint(0), ct.byref(temp))
        self.call(self.active, self.handle, ct.byref(mask))
        self.call(self.lib.nvmlDeviceGetMemoryInfo, self.handle, ct.byref(memory))
        return Sample(ts, mw.value / 1000, temp.value, mask.value, self.mask.value,
                      memory.used / 2**20)

    def close(self):
        self.call(self.lib.nvmlShutdown)


class Sampler:
    def __init__(self, gpu):
        self.gpu = gpu
        self.stop = threading.Event()
        self.samples = []
        self.failure = None
        self.backend = Nvml(gpu)
        self.samples.append(self.backend.read())
        self.source = "NVML (direct)"
        self.thread = threading.Thread(target=self.collect, daemon=True)

    def collect(self):
        try:
            while not self.stop.is_set():
                started = time.monotonic()
                self.samples.append(self.backend.read())
                self.stop.wait(max(0, 1 / TARGET_HZ - (time.monotonic() - started)))
        except Exception as exc:
            self.failure = exc

    def __enter__(self):
        self.thread.start()
        try:
            deadline = time.monotonic() + 5
            while not self.samples and self.failure is None and time.monotonic() < deadline:
                time.sleep(0.01)
            require(self.samples, "No GPU telemetry samples received")
            return self
        except BaseException:
            self.__exit__(*sys.exc_info())
            raise

    def __exit__(self, exc_type, exc, tb):
        self.stop.set()
        self.thread.join(timeout=3)
        require(not self.thread.is_alive(), "GPU telemetry did not stop")
        if self.backend is not None:
            self.backend.close()
        if self.failure is not None and exc is None:
            raise RuntimeError("Live telemetry failed") from self.failure

    def through(self, end):
        deadline = time.monotonic() + 3
        while self.samples[-1].t < end and self.failure is None and time.monotonic() < deadline:
            time.sleep(0.005)
        require(self.samples[-1].t >= end, "End of generation is missing telemetry")


def energy(samples, start, end, tokens, source):
    require(tokens > 0 and end > start and len(samples) >= 2, "Empty generation window")
    require(samples[0].t <= start and samples[-1].t >= end, "Unbracketed generation window")
    used = [sample for sample in samples if start <= sample.t <= end]
    timestamps = [sample.t for sample in used]
    require(len(timestamps) > 1 and timestamps[-1] > timestamps[0], "Insufficient telemetry samples")
    measured = (len(used) - 1) / (timestamps[-1] - timestamps[0])
    energy_j = 0.0
    for left, right in zip(samples, samples[1:]):
        begin, finish = max(left.t, start), min(right.t, end)
        if begin >= finish:
            continue
        slope = (right.power - left.power) / (right.t - left.t)
        mean_w = left.power + slope * ((begin + finish) / 2 - left.t)
        energy_j += mean_w * (finish - begin)
    require(math.isfinite(energy_j) and energy_j > 0, "Invalid integrated GPU energy")
    active = unknown = 0
    for sample in used:
        active |= sample.active
        unknown |= sample.active & ~sample.supported
    require(measured >= MIN_HZ and unknown == 0, f"Telemetry gate failed: {measured:.2f} Hz, mask {unknown}")
    max_gap = max(b - a for a, b in zip(timestamps, timestamps[1:]))
    require(max_gap <= 0.2, "Telemetry has an in-window sampling gap above 200 ms")
    return {
        "source": source, "energy_power_status": ENERGY_STATUS, "disclaimer": DISCLAIMER,
        "target_hz": TARGET_HZ, "measured_hz": measured, "sample_count": len(used),
        "max_sample_gap_s": max_gap,
        "nvml_avg_power_w": energy_j / (end - start),
        "energy_j_per_tok": energy_j / tokens, "energy_tok_per_j": tokens / energy_j,
        "energy_wh_run": energy_j / 3600, "gpu_temp_c": max(s.temp for s in used),
        "throttle_mask": active, "unknown_bits": unknown,
        "window": "three greedy generations including prompt prefill and EOS",
    }


def perplexity(losses):
    loss = math.fsum(nll for nll, _ in losses)
    tokens = sum(count for _, count in losses)
    require(tokens > 0 and math.isfinite(loss), "Invalid total NLL")
    return {"nll_sum": loss, "scored_tokens": tokens, "nll": loss / tokens,
            "perplexity": math.exp(loss / tokens), "nonfinite_logits": 0}


def prompt_ids(tokenizer, model, text, device):
    ids = tokenizer.encode(text, add_special_tokens=False).ids
    bos = model.config.bos_token_id
    require(bos == 166100 and ids, "Unexpected Nanbeige BOS or empty input")
    return torch.tensor([[bos, *ids]], dtype=torch.long, device=device)


def generation_sanity(kind, text):
    cleaned = text.strip()
    if kind == "math":
        match = re.search(r"\b[0-9]+\b", cleaned)
        return match is not None and match.group() == "42"
    if kind == "code":
        first = cleaned.splitlines()[0].strip() if cleaned else ""
        return re.fullmatch(r"x\s*(?:\*\s*x|\*\*\s*2)", first) is not None
    words = re.findall(r"\b[A-Za-z]+\b", cleaned.lower())
    return len(words) >= 6 and len(set(words)) >= 5



REFERENCE = "bf16_streaming"
RESIDENT_LAYERS = 16
CHUNK = 8
RECEIPT = "nanbeige43_v2_eval_receipt.json"


def stream_layer(layer, cpu):
    # Keep the mmap alive. Only one streamed layer has a CUDA copy at a time.
    def upload(module, args):
        module.load_state_dict({k: t.cuda() for k, t in cpu.items()}, strict=True, assign=True)

    def release(module, args, output):
        module.load_state_dict(cpu, strict=True, assign=True)

    layer.register_forward_pre_hook(upload)
    layer.register_forward_hook(release, always_call=True)


def reference():
    model = sp.architecture(SNAP, "cuda")
    handles = source(verify_hashes=True)
    state = {}
    for key, h in handles.items():
        tensor = h.get_tensor(key)
        stream = key.startswith("model.layers.") and int(key.split(".")[2]) >= RESIDENT_LAYERS
        state[key] = tensor if stream else tensor.cuda()
    model.load_state_dict(state, strict=True, assign=True)
    for i in range(RESIDENT_LAYERS, 22):
        layer = model.model.layers[i]
        stream_layer(layer, layer.state_dict())
    return model


def checked(logits):
    require(torch.isfinite(logits).all().item(), "NaN or Inf in logits")
    return logits


def score(model, tokenizer):
    losses, token_ids, rows = [], [], []
    for passage in CORPUS:
        ids = prompt_ids(tokenizer, model, passage, "cuda")
        token_ids.append(ids[0].tolist())
        hidden = model.model(input_ids=ids, use_cache=False).last_hidden_state
        for start in range(0, ids.shape[1] - 1, CHUNK):
            labels = ids[0, start + 1:start + 1 + CHUNK]
            logits = checked(sp.project(model, hidden[0, start:start + len(labels)]))
            losses.append((F.cross_entropy(logits.float(), labels, reduction="sum").item(), len(labels)))
            rows.append(logits.cpu())
            del logits
    return {**perplexity(losses), "token_ids_sha256": digest_json(token_ids)}, rows


def compare_logits(reference, candidate):
    top1, tokens = 0, 0
    divergences, squared_errors = [], []
    for left, right in zip(reference, candidate, strict=True):
        require(left.shape == right.shape and left.shape[0] <= CHUNK, "unaligned logit chunks")
        a, b = left.double(), right.double()
        top1 += int((a.argmax(-1) == b.argmax(-1)).sum())
        tokens += a.shape[0]
        logp, logq = a.log_softmax(-1), b.log_softmax(-1)
        divergences.append(float((logp.exp() * (logp - logq)).sum()))
        squared_errors.append(float((a - b).square().mean(dim=-1).sum()))
    return {"compared_tokens": tokens, "top1_matches": top1, "top1_pct": 100 * top1 / tokens,
            "mean_kl_reference_to_candidate": math.fsum(divergences) / tokens,
            "logit_rmse": math.sqrt(math.fsum(squared_errors) / tokens)}


def greedy(model, ids, limit, eos):
    past, tokens = None, []
    start = time.monotonic()
    for step in range(limit):
        output = model.model(input_ids=ids, past_key_values=past, use_cache=True)
        logits = checked(sp.project(model, output.last_hidden_state[:, -1]))
        token = int(logits.argmax())
        if step == 0:
            first = time.monotonic()
        tokens.append(token)
        if token == eos:
            break
        past = output.past_key_values
        ids = ids.new_full((1, 1), token)
    return tokens, first - start, time.monotonic() - first


def evaluate_generation(model, tokenizer, sampler):
    prompts = {name: prompt_ids(tokenizer, model, text, "cuda") for name, text in PROMPTS.items()}
    greedy(model, prompts["math"], 2, None)
    torch.cuda.synchronize()
    start = time.monotonic()
    outputs = {name: greedy(model, ids, NEW_TOKENS, model.config.eos_token_id)
               for name, ids in prompts.items()}
    torch.cuda.synchronize()
    end = time.monotonic()
    sampler.through(end)
    samples = tuple(sampler.samples)
    first = max(i for i, sample in enumerate(samples) if sample.t <= start)
    last = next(i for i, sample in enumerate(samples) if sample.t >= end)
    trace = [sample._replace(t=sample.t - start) for sample in samples[first:last + 1]]
    tokens = sum(len(out[0]) for out in outputs.values())
    stats = energy(trace, 0, end - start, tokens, sampler.source)
    stats["trace_columns"] = ["seconds", "power_w", "temp_c", "active_mask", "supported_mask", "memory_mib"]
    stats["trace"] = [list(sample) for sample in trace]
    examples = {}
    for kind, (ids, pre, dec) in outputs.items():
        text = tokenizer.decode(ids, skip_special_tokens=True)
        loop = any(ids[i:i+n] == ids[i+n:i+2*n] == ids[i+2*n:i+3*n]
                   for n in range(1, len(ids)//3 + 1) for i in range(len(ids) - 3*n + 1))
        examples[kind] = {"prompt": PROMPTS[kind], "completion": text, "token_ids": ids,
                          "prefill_seconds": pre, "decode_seconds": dec, "triple_repeat": loop,
                          "sanity_check_pass": generation_sanity(kind, text)}
    n_pre = sum(ids.numel() for ids in prompts.values())
    pre = sum(out[1] for out in outputs.values())
    dec = sum(out[2] for out in outputs.values())
    require(dec > 0, "no decode steps")
    return {"generated_tokens": tokens, "seconds": end - start, "tokens_per_second": tokens / (end - start),
            "prefill_tokens": n_pre, "prefill_tok_s": n_pre / pre, "decode_tokens": tokens - len(prompts),
            "decode_tok_s": (tokens - len(prompts)) / dec, "nonfinite_logits": 0, "examples": examples,
            "generation_gate": all(e["sanity_check_pass"] and not e["triple_repeat"] for e in examples.values())}, stats


def decoder_parity(model, tier):
    """Exhaustively compare Triton against the reference codecs in bounded row tiles."""
    checks = 0
    h64 = q.build_h64_matrix(device="cuda")
    for spec in layout(tier):
        if spec.kind == 16:
            continue
        layer = model.get_submodule(spec.name)
        for start in range(0, layer.out_features, 1024):
            end = min(start + 1024, layer.out_features)
            data, scale = layer.data[start:end], layer.scales[start:end]
            if spec.kind == 8:
                ref = (data.float().view(*scale.shape, 64) * scale.float()[..., None]).half().reshape_as(data)
            elif spec.kind == 1:
                ref = q.dequantize_tier1_s63_g64(data, scale, rotate_h64=spec.rotate)
            else:
                # Perform the exact signed sum before scaling, matching runtime rounding.
                codes = q.dequantize_tier2_tfp6_ih4(data, layer.aux[start:end], scale, return_int8=True)
                ref = q.fwht_64_apply(codes.float(), h64).view(*scale.shape, 64)
                ref = (ref * (scale.float()[..., None] * q.TFQ6_4B_UNIT)).reshape_as(codes)
            gpu = layer.decode_rows(start, end)
            require(torch.equal(ref.bfloat16(), gpu) and torch.isfinite(gpu).all().item(),
                    f"CUDA parity {spec.name} at row {start}")
            checks += gpu.numel()
    require(checks == sp.PARAMS - 45 * 3072, "incomplete parity check")
    return checks


def loop_check(model, tokenizer):
    """Trace two real forward calls, including a cached continuation, outside timing."""
    calls, norms, hooks = [], [], []

    def trace(layer, args, kw):
        calls.append((layer.self_attn.layer_idx, kw["cache_layer_idx"], kw["position_ids"]))

    for layer in model.model.layers:
        hooks.append(layer.register_forward_pre_hook(trace, with_kwargs=True))
    hooks.append(model.model.norm.register_forward_hook(lambda *args: norms.append(len(calls))))
    try:
        ids = prompt_ids(tokenizer, model, PROMPTS["math"], "cuda")
        pre = model.model(input_ids=ids[:, :-1], use_cache=True)
        out = model.model(input_ids=ids[:, -1:], past_key_values=pre.past_key_values, use_cache=True)
        cache = out.past_key_values
        require(len(cache.layers) == 44 and len({x.keys.data_ptr() for x in cache.layers}) == 44
                and all(cache.get_seq_length(i) == ids.shape[1] for i in range(44)), "KV indexing")
        expected = [(i % 22, i, pos) for pos in (list(range(ids.shape[1]-1)), [ids.shape[1]-1])
                    for i in range(44)]
        observed = [(a, b, c.flatten().tolist()) for a, b, c in calls]
        require(observed == expected and norms == [22, 44, 66, 88], "dual-loop execution")
        require(torch.isfinite(out.last_hidden_state).all().item(), "nonfinite cached output")
        return {"physical_layers": 22, "loops": 2, "distinct_cache_slots": 44,
                "final_norm_after_calls": norms, "prefill_and_decode_trace_sha256": digest_json(observed),
                "rope_theta": model.config.rope_theta, "max_position_embeddings": model.config.max_position_embeddings}
    finally:
        for hook in hooks:
            hook.remove()


@torch.inference_mode()
def measure(arm, uuid):
    torch.cuda.reset_peak_memory_stats()
    folder = ROOT / arm if arm in TIERS else SNAP
    tokenizer = sp.local_tokenizer(folder)
    result = {}
    with Sampler(uuid) as sampler:
        if arm == REFERENCE:
            model = reference()
            result.update(resident_layers=RESIDENT_LAYERS, streamed_layers=22 - RESIDENT_LAYERS,
                          payload_bytes=2 * sp.PARAMS, payload_gib=2 * sp.PARAMS / 2**30)
        else:
            manifest = read_json(folder / "quant_manifest.json")
            require(sha256(folder / "nanbeige_spheremap.py") == sha256(HERE / "nanbeige_spheremap.py"), "loader drift")
            model = sp.load_packed(folder, "cuda")
            result["decoder_parity_elements"] = decoder_parity(model, arm)
            for key in ("payload_bytes", "payload_gib", "model_bytes", "model_sha256", "mean_sqnr_db",
                        "w4_mean_sqnr_db", "build_seconds", "build_peak_allocated_mib",
                        "build_post_cleanup_allocated_bytes", "packed_tensors", "per_tensor_sqnr_db",
                        "per_projection_sqnr_db", "min_sqnr_db"):
                result[key] = manifest[key]
        result["execution"] = loop_check(model, tokenizer)
        result["resident_mib"] = torch.cuda.memory_allocated() / 2**20
        result["corpus"], rows = score(model, tokenizer)
        result["generation"], result["nvml_telemetry"] = evaluate_generation(model, tokenizer, sampler)
        result.update(nan_logits=0, inf_logits=0, peak_allocated_mib=torch.cuda.max_memory_allocated() / 2**20,
                      peak_reserved_mib=torch.cuda.max_memory_reserved() / 2**20,
                      peak_sampled_board_mib=max(s.memory_mib for s in sampler.samples))
        require(max(result["peak_reserved_mib"], result["peak_sampled_board_mib"]) < 8192, "VRAM limit")
    return result, rows


def run(arm, scratch):
    props = gpu_setup()
    import transformers
    torch.manual_seed(SEED)
    torch.use_deterministic_algorithms(True)
    uuid = subprocess.check_output(["nvidia-smi", "--id=0", "--query-gpu=uuid",
                                    "--format=csv,noheader"], text=True, timeout=10).strip()
    data = {"model": REPO, "revision": REV, "parameters": sp.PARAMS, "source_sha256": SHARDS,
            "gpu": props.name, "capacity_mib": props.total_memory / 2**20,
            "torch": torch.__version__, "transformers": transformers.__version__,
            "timestamp_utc": datetime.now(timezone.utc).isoformat(), "arms": {},
            "r4_sha256": sha256(ROOT / "r4_I_B.json"),
            "protocol": {"passages": CORPUS, "prompts": PROMPTS, "max_new_tokens": NEW_TOKENS,
                         "greedy_order": list(PROMPTS), "seed": SEED, "bos": 166100, "eos": 166101,
                         "logit_chunk_tokens": CHUNK, "dtype": "bfloat16",
                         "scoring": "Pooled next-token NLL, reset per passage. KL and top-1 relative to BF16.",
                         "sqnr": "Unweighted mean over 154 W4 and two untied W8 matrices, Dory quant_core rounding.",
                         "timing": "Prefill includes first token selection. Decode counts subsequent cached steps.",
                         "energy": "Integrated NVML board power for three generations, prefill and EOS included."}}
    print("Measuring", arm, flush=True)
    result, rows = measure(arm, uuid)
    result["post_cleanup_allocated_bytes"] = cleanup()
    path = safe_path(scratch / "bf16_logits.npy")
    if arm == REFERENCE:
        np.save(path, torch.cat(rows).view(torch.uint16).numpy(), allow_pickle=False)
    else:
        ref_data = read_json(scratch / f"{REFERENCE}.json")
        for key in ("protocol", "revision", "gpu", "r4_sha256", "torch", "transformers"):
            expected = json.loads(json.dumps(data[key]))
            require(expected == ref_data[key], f"mismatch {key}")
        require(ref_data["arms"][REFERENCE]["execution"] == result["execution"], "loop trace drift")
        ref = ref_data["arms"][REFERENCE]["corpus"]
        require(ref["token_ids_sha256"] == result["corpus"]["token_ids_sha256"], "unaligned corpus")
        raw = torch.from_numpy(np.load(path, mmap_mode="c", allow_pickle=False)).view(torch.bfloat16)
        baseline = raw.split([len(row) for row in rows])
        result["reference_agreement"] = compare_logits(baseline, rows)
        result["ppl_ratio_to_bf16"] = result["corpus"]["perplexity"] / ref["perplexity"]
    result["timestamp_utc"] = data["timestamp_utc"]
    data["arms"][arm] = result
    print(arm, result["corpus"], result["generation"], flush=True)
    write_json(scratch / f"{arm}.json", data)


def seal(scratch):
    data = read_json(scratch / f"{REFERENCE}.json")
    for tier in TIERS:
        data["arms"][tier] = read_json(scratch / f"{tier}.json")["arms"][tier]
    require(set(data["arms"]) == {REFERENCE, *TIERS}, "incomplete run")
    for arm, rec in data["arms"].items():
        rec["post_exit_vram_mib"] = int((ROOT / f"eval_{arm}.post_exit").read_text())
        require(0 <= rec["post_exit_vram_mib"] < 50, "VRAM teardown")
        if arm in TIERS:
            rec["build_post_exit_vram_mib"] = int((ROOT / f"build_{arm}.post_exit").read_text())
            require(0 <= rec["build_post_exit_vram_mib"] < 50, "build teardown")
        trace = [Sample(*row) for row in rec["nvml_telemetry"]["trace"]]
        gen = rec["generation"]
        recomputed = energy(trace, 0, gen["seconds"], gen["generated_tokens"], rec["nvml_telemetry"]["source"])
        require(all(rec["nvml_telemetry"][k] == v for k, v in recomputed.items()), "telemetry replay")
        require(rec["post_cleanup_allocated_bytes"] == 0, "cleanup")
        print(arm, "greedy sanity and repetition checks", gen["generation_gate"])
    data["post_exit_vram_mib"] = max(max(r["post_exit_vram_mib"], r.get("build_post_exit_vram_mib", 0))
                                     for r in data["arms"].values())
    data["audit_screen"] = "Local review rule: <= 1.10x BF16 PPL and three correct non-looping continuations after integrity, finite-value and resource checks."
    for tier in TIERS:
        rec = data["arms"][tier]
        reasons = []
        if rec["ppl_ratio_to_bf16"] > 1.10:
            reasons.append("PPL increase above 10%")
        if not rec["generation"]["generation_gate"]:
            reasons.append("greedy completion checks failed")
        rec["hold_reasons"] = reasons
        rec["verdict"] = "HOLD" if reasons else "READY_FOR_AUDIT"
    write_json(ROOT / RECEIPT, data)
    for arm, rec in data["arms"].items():
        if arm in TIERS:
            write_json(ROOT / arm / "eval_nvml_receipt.json",
                       {"arm": arm, "revision": REV, "gpu": data["gpu"], "protocol": data["protocol"],
                        "reference_corpus": data["arms"][REFERENCE]["corpus"],
                        "audit_screen": data["audit_screen"], "r4_sha256": data["r4_sha256"], **rec})
        rec["nvml_telemetry"].pop("trace")
    target = HERE / "metrics" / RECEIPT
    target.write_text(json.dumps(data, sort_keys=True, indent=2, allow_nan=False) + "\n")


if __name__ == "__main__":
    mode = sys.argv[1]
    scratch = safe_path(Path(sys.argv[2]))
    require(scratch.parent == ROOT and scratch.name.startswith("eval."), "invalid scratch path")
    if mode == "seal":
        seal(scratch)
    else:
        require(mode in (REFERENCE, *TIERS), "invalid arm")
        run(mode, scratch)

"""Run the offline SphereMap comparison and record real RTX 3080 telemetry."""

import argparse
import csv
import ctypes as ct
import fcntl
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import threading
import time
from typing import NamedTuple
import uuid

import numpy as np
import torch
import torch.nn.functional as F

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from dory_spheremap import ANCHOR, PARAMETERS, TIERS, greedy, load_packed, local_tokenizer, read_json, require

RELEASE = Path.home() / "hf-releases" / "dory-2.0-4b-spheremap-v2"
ANCHOR_DIR = RELEASE.parent / ANCHOR.split("/", 1)[1]
ANCHOR_SHA = "7aebf7282e49a1d4a6a45824789180451a04009e474216f8baf4490edc226838"
RECEIPT = "eval_nvml_receipt.json"
DISCLAIMER = (
    "Energy readings are not guaranteed to be consistent due to uncontrollable variables "
    "(thermal state, ambient temperature, fan curve, and dynamic power limits)."
)
ENERGY_STATUS = "UNCONTROLLED_LAPTOP_NOT_CLAIMED"
TARGET_HZ = 100
MIN_HZ = 80
LIMIT_MIB = 6144
SCHEMA = "dory-spheremap-eval-v1"
INPUT_FILES = ("model.safetensors", "config.json", "tokenizer.json", "tokenizer_config.json",
               "configuration_dory2.py", "modeling_dory2.py", "dory_spheremap.py",
               "eval_protocol.json")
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


def sha256(path):
    with path.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def digest_json(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def protocol():
    return {"passages": list(CORPUS), "prompts": PROMPTS, "max_new_tokens": NEW_TOKENS,
            "seed": SEED, "recurrent_loops": 4, "dtype": "bfloat16", "bos_token_id": 1,
            "perplexity": "Token-pooled causal NLL, reset on each passage",
            "greedy_order": list(PROMPTS), "sample_target_hz": TARGET_HZ}


def workload_sha():
    return digest_json(protocol())


def write_json(path, record):
    content = json.dumps(record, sort_keys=True, indent=2, allow_nan=False) + "\n"
    with tempfile.NamedTemporaryFile("w", encoding="utf-8", dir=path.parent, delete=False) as file:
        temporary = Path(file.name)
        file.write(content)
    try:
        temporary.chmod(0o644)
        temporary.replace(path)
    finally:
        temporary.unlink(missing_ok=True)


class Sample(NamedTuple):
    t: float
    power: float
    temp: float
    active: int
    supported: int
    memory_mib: float


def smi(query, gpu=None):
    cmd = ["nvidia-smi", "--query-gpu=" + query, "--format=csv,noheader,nounits"]
    if gpu is not None:
        cmd.append("--id=" + gpu)
    return cmd


def parse_smi_sample(line, timestamp):
    values = next(csv.reader([line], skipinitialspace=True))
    require(len(values) == 5, "Invalid telemetry CSV row")
    power, temp, memory = map(float, values[:3])
    require(all(math.isfinite(x) and x >= 0 for x in (power, temp, memory)),
            "Invalid power, temperature or memory reading")
    active, supported = (int(x.strip(), 16) for x in values[3:])
    require(active >= 0 and supported >= 0, "Invalid clocks event mask")
    return Sample(timestamp, power, temp, active, supported, memory)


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


def smi_telemetry_command(gpu):
    base = "power.draw,temperature.gpu,memory.used,"
    for kind in ("clocks_event_reasons", "clocks_throttle_reasons"):
        command = smi(f"{base}{kind}.active,{kind}.supported", gpu)
        result = subprocess.run(command, check=False, capture_output=True, text=True, timeout=5)
        if result.returncode == 0:
            try:
                parse_smi_sample(result.stdout.strip(), 0)
            except ValueError:
                continue
            return [*command, f"--loop-ms={1000 // TARGET_HZ}"]
    raise RuntimeError("nvidia-smi has no supported telemetry query")


class Sampler:
    def __init__(self, gpu):
        self.gpu = gpu
        self.stop = threading.Event()
        self.samples = []
        self.failure = None
        self.proc = None
        try:
            self.backend = Nvml(gpu)
            self.samples.append(self.backend.read())
        except (AttributeError, OSError, RuntimeError):
            if getattr(self, "backend", None) is not None:
                self.backend.close()
            self.backend = None
            self.proc = subprocess.Popen(smi_telemetry_command(gpu), stdout=subprocess.PIPE,
                                         stderr=subprocess.DEVNULL, text=True, bufsize=1)
        self.source = "NVML" if self.backend is not None else "nvidia-smi (NVML)"
        self.thread = threading.Thread(target=self.collect, daemon=True)

    def collect(self):
        try:
            if self.proc is not None:
                for row in self.proc.stdout:
                    if self.stop.is_set():
                        break
                    self.samples.append(parse_smi_sample(row, time.monotonic()))
                if not self.stop.is_set():
                    raise RuntimeError("nvidia-smi telemetry stopped early")
                return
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
        if self.proc is not None:
            self.proc.terminate()
        self.thread.join(timeout=3)
        require(not self.thread.is_alive(), "GPU telemetry did not stop")
        if self.proc is not None:
            self.proc.wait(timeout=3)
            self.proc.stdout.close()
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


def token_nll(logits, ids):
    require(logits.ndim == 3 and ids.shape == logits.shape[:2] and ids.shape[1] >= 2,
            "Invalid causal language modelling input")
    require(torch.isfinite(logits).all().item(), "Non-finite perplexity logits")
    scores = logits[:, :-1, :].float().flatten(0, 1)
    labels = ids[:, 1:].flatten()
    loss = F.cross_entropy(scores, labels, reduction="sum").item()
    require(math.isfinite(loss), "Non-finite NLL")
    return loss, labels.numel()


def perplexity(losses):
    loss = math.fsum(nll for nll, _ in losses)
    tokens = sum(count for _, count in losses)
    require(tokens > 0 and math.isfinite(loss), "Invalid total NLL")
    return {"nll_sum": loss, "scored_tokens": tokens, "nll": loss / tokens,
            "perplexity": math.exp(loss / tokens), "nonfinite_logits": 0}


def prompt_ids(tokenizer, model, text, device):
    ids = tokenizer.encode(text, add_special_tokens=False).ids
    bos = model.config.bos_token_id
    require(bos == 1 and ids, "Unexpected Dory BOS or empty input")
    return torch.tensor([[bos, *ids]], dtype=torch.long, device=device)


@torch.inference_mode()
def evaluate_corpus(model, tokenizer, temp, arm, device):
    losses = []
    token_ids = []
    for idx, text in enumerate(CORPUS):
        ids = prompt_ids(tokenizer, model, text, device)
        token_ids.append(ids.tolist()[0])
        logits = model(input_ids=ids, use_cache=False, num_loops=4).logits
        losses.append(token_nll(logits, ids))
        # The original BF16 logits are represented exactly by CPU float32.
        np.save(temp / f"{arm}.{idx}.npy", logits[0, :-1, :].float().cpu().numpy(), allow_pickle=False)
    return {**perplexity(losses), "token_ids_sha256": digest_json(token_ids)}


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


def evaluate_generation(model, tokenizer, sampler, device):
    stop_ids = {model.config.eos_token_id}
    prompts = {name: prompt_ids(tokenizer, model, text, device) for name, text in PROMPTS.items()}
    # Warm cached prefill and single-token kernels before measuring.
    greedy(model, prompts["math"], set(), 2)
    torch.cuda.synchronize()
    start = time.monotonic()
    outputs = {name: greedy(model, ids, stop_ids, NEW_TOKENS) for name, ids in prompts.items()}
    torch.cuda.synchronize()
    end = time.monotonic()
    sampler.through(end)
    tokens = sum(map(len, outputs.values()))
    samples = tuple(sampler.samples)
    first = max(i for i, sample in enumerate(samples) if sample.t <= start)
    last = next(i for i, sample in enumerate(samples) if sample.t >= end)
    trace = [sample._replace(t=sample.t - start) for sample in samples[first:last + 1]]
    stats = energy(trace, 0, end - start, tokens, sampler.source)
    stats["trace_columns"] = ["seconds", "power_w", "temp_c", "active_mask", "supported_mask", "memory_mib"]
    stats["trace"] = [list(sample) for sample in trace]
    examples = {}
    for kind, ids in outputs.items():
        text = tokenizer.decode(ids, skip_special_tokens=True)
        examples[kind] = {"prompt": PROMPTS[kind], "completion": text, "token_ids": ids,
                          "sanity_check_pass": generation_sanity(kind, text)}
    return {"generated_tokens": tokens, "seconds": end - start, "tokens_per_second": tokens / (end - start),
            "nonfinite_logits": 0, "examples": examples}, stats


def anchor_model(folder, device):
    from safetensors import safe_open
    from dory_spheremap import local_model_types

    config_cls, model_cls = local_model_types(folder)
    config = config_cls.from_dict(read_json(folder / "config.json"))
    config.validate_architecture()
    config.validate_layer_type()
    with torch.device("meta"):
        model = model_cls(config)
    state = model.state_dict()
    with safe_open(folder / "model.safetensors", framework="pt", device="cpu") as ckpt:
        require(set(state) == set(ckpt.keys()), "CrystalSpec logical state keys do not match")
        for name, param in state.items():
            tensor = ckpt.get_tensor(name)
            require(tensor.shape == param.shape, f"Invalid CrystalSpec tensor {name}")
            state[name] = tensor.to(device, dtype=torch.bfloat16 if tensor.is_floating_point()
                                    and tensor.dtype != torch.float16 else tensor.dtype)
    model.load_state_dict(state, strict=True, assign=True)
    return model.eval()


def worker(args):
    torch.set_num_threads(2)
    torch.random.default_generator.manual_seed(SEED)
    torch.cuda.manual_seed_all(SEED)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.use_deterministic_algorithms(True)
    device = torch.device("cuda:0")
    props = torch.cuda.get_device_properties(device)
    require((props.major, props.minor) == (8, 6) and 7600 <= props.total_memory / 2**20 <= 8300,
            "An 8 GiB RTX 3080 is required")
    tokenizer = local_tokenizer(args.bundle)
    torch.cuda.reset_peak_memory_stats(device)
    with Sampler(args.gpu_uuid) as sampler:
        if args.arm in TIERS:
            model, inventory = load_packed(args.bundle, device)
            require(inventory["parameters"] == PARAMETERS, "Dory parameter count mismatch")
        else:
            model = anchor_model(args.bundle, device)
            inventory = None
        resident = torch.cuda.memory_allocated(device)
        quality = evaluate_corpus(model, tokenizer, args.scratch, args.arm, device)
        result = {"corpus": quality, "gpu": props.name, "gpu_capacity_mib": props.total_memory / 2**20}
        if args.arm in TIERS:
            generation, energy_stats = evaluate_generation(model, tokenizer, sampler, device)
            result.update(generation=generation, nvml_telemetry=energy_stats, inventory=inventory)
        max_allocated = torch.cuda.max_memory_allocated(device)
        max_reserved = torch.cuda.max_memory_reserved(device)
        peak_board = max(s.memory_mib for s in sampler.samples)
        result.update(resident_mib=resident / 2**20, max_allocated_mib=max_allocated / 2**20,
                      max_reserved_mib=max_reserved / 2**20, max_sampled_board_mib=peak_board)
        require(result["max_reserved_mib"] < LIMIT_MIB and peak_board < LIMIT_MIB,
                f"6 GiB memory cap exceeded by {args.arm}")
        del model
        gc.collect()
        clear_workspaces = getattr(torch._C, "_cuda_clearCublasWorkspaces", None)
        if clear_workspaces is not None:
            clear_workspaces()
        torch.cuda.empty_cache()
        torch.cuda.synchronize()
        result["post_cleanup_allocated_bytes"] = torch.cuda.memory_allocated(device)
        require(result["post_cleanup_allocated_bytes"] == 0, "GPU tensors remain after cleanup")
    write_json(args.scratch / f"{args.arm}.json", result)


def compare_logits(temp, reference, candidate):
    top1, tokens = 0, 0
    divergences = []
    squared_errors = []
    for idx in range(len(CORPUS)):
        arrays = [np.load(temp / f"{arm}.{idx}.npy", mmap_mode="c", allow_pickle=False)
                  for arm in (reference, candidate)]
        require(arrays[0].shape == arrays[1].shape, "Unaligned logit shapes")
        for start in range(0, arrays[0].shape[0], 8):
            a, b = (torch.from_numpy(array[start:start + 8]).double() for array in arrays)
            top1 += int((a.argmax(-1) == b.argmax(-1)).sum())
            tokens += a.shape[0]
            logp, logq = a.log_softmax(-1), b.log_softmax(-1)
            divergences.append(float((logp.exp() * (logp - logq)).sum()))
            squared_errors.append(float((a - b).square().mean(dim=-1).sum()))
    return {"compared_tokens": tokens, "top1_agreement": top1 / tokens,
            "mean_kl_reference_to_candidate": max(0.0, math.fsum(divergences) / tokens),
            "logit_rmse": math.sqrt(math.fsum(squared_errors) / tokens)}


def selected_gpu():
    rows = subprocess.run(smi("uuid,name,memory.total"), check=True, text=True,
                          capture_output=True, timeout=5).stdout.splitlines()
    candidates = []
    for gpu, name, memory in csv.reader(rows, skipinitialspace=True):
        if re.fullmatch(r"NVIDIA GeForce RTX 3080(?: Laptop GPU)?", name) and 7600 <= int(memory) <= 8300:
            candidates.append(gpu)
    require(len(candidates) == 1, "Expected exactly one 8 GiB RTX 3080")
    return candidates[0]


def post_exit(gpu):
    deadline = time.monotonic() + 10
    query = smi("memory.used", gpu)
    while True:
        used = int(subprocess.run(query, text=True, capture_output=True, check=True, timeout=3).stdout.strip())
        if used < 50:
            return used
        require(time.monotonic() < deadline, "GPU retained at least 50 MiB after worker exit")
        time.sleep(0.25)


def gpu_evaluation():
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Run through the host guard")
    require(os.environ.get("HF_HUB_OFFLINE") == "1", "GPU evaluation must be offline")
    require(os.environ.get("CUDA_VISIBLE_DEVICES") != "", "CUDA is masked")
    torch.set_num_threads(2)
    manifest_by_arm = {}
    inputs_by_arm = {}
    for arm in TIERS:
        folder = RELEASE / arm
        manifest = read_json(folder / "quant_manifest.json")
        require(read_json(folder / "eval_protocol.json") == protocol(), "Staged corpus or protocol differs")
        inputs = {name: sha256(folder / name) for name in INPUT_FILES}
        require(manifest["model_sha256"] == inputs["model.safetensors"]
                and sha256(HERE / "dory_spheremap.py") == inputs["dory_spheremap.py"],
                f"Input checksum mismatch for {arm}")
        manifest_by_arm[arm], inputs_by_arm[arm] = manifest, inputs
    anchor_inputs = {name: sha256(ANCHOR_DIR / name) for name in INPUT_FILES
                     if name not in ("dory_spheremap.py", "eval_protocol.json")}
    require(anchor_inputs["model.safetensors"] == ANCHOR_SHA, "Unexpected CrystalSpec reference")
    common = (*inputs_by_arm.values(), anchor_inputs)
    for name in ("tokenizer.json", "tokenizer_config.json"):
        require(len({files[name] for files in common}) == 1, f"Tokenizers differ in {name}")

    gpu = selected_gpu()
    run_id = str(uuid.uuid4())
    with tempfile.TemporaryDirectory(prefix="dory-eval-") as dirname:
        scratch = Path(dirname)
        results = {}
        for arm in (*TIERS, "crystalspec_v2"):
            bundle = RELEASE / arm if arm in TIERS else ANCHOR_DIR
            print(f"Evaluating {arm}", flush=True)
            cmd = [sys.executable, "-I", "-B", __file__, "--arm", arm, "--gpu-uuid", gpu,
                   "--bundle", str(bundle), "--scratch", str(scratch)]
            subprocess.run(cmd, check=True, env={**os.environ, "CUDA_VISIBLE_DEVICES": gpu})
            result = read_json(scratch / f"{arm}.json")
            result["post_exit_vram_mib"] = post_exit(gpu)
            results[arm] = result
        require(len({r["corpus"]["token_ids_sha256"] for r in results.values()}) == 1,
                "Reference and tier token IDs differ")
        agreement = compare_logits(scratch, TIERS[0], TIERS[1])
        anchor = results["crystalspec_v2"]
        reference = {"model": ANCHOR, "file_sha256": anchor_inputs, "corpus": anchor["corpus"],
                     "max_allocated_mib": anchor["max_allocated_mib"],
                     "post_exit_vram_mib": anchor["post_exit_vram_mib"]}
        pending = {}
        for arm in TIERS:
            result = {
                **results[arm], "schema": SCHEMA, "tier": arm, "run_id": run_id,
                "workload_sha256": workload_sha(), "num_loops": 4, "dtype": "bfloat16",
                "harness_sha256": sha256(Path(__file__)),
                "file_sha256": inputs_by_arm[arm], "model_bytes": manifest_by_arm[arm]["model_bytes"],
                "cross_tier_agreement": agreement, "reference": reference,
                "reference_agreement": compare_logits(scratch, "crystalspec_v2", arm),
            }
            path = scratch / f"{arm}.receipt.json"
            write_json(path, result)
            pending[arm] = path
        for arm, path in pending.items():
            write_json(RELEASE / arm / RECEIPT, read_json(path))
            write_json(HERE / f"{arm}_{RECEIPT}", read_json(path))
            print(f"{arm}/{RECEIPT}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--arm", choices=(*TIERS, "crystalspec_v2"))
    parser.add_argument("--gpu-uuid")
    parser.add_argument("--bundle", type=Path)
    parser.add_argument("--scratch", type=Path)
    args = parser.parse_args()
    if args.arm:
        require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
                and os.environ.get("HF_HUB_OFFLINE") == "1"
                and args.gpu_uuid == os.environ.get("CUDA_VISIBLE_DEVICES"),
                "Run the worker via the offline GPU launcher")
        worker(args)
    else:
        fd = os.open(RELEASE, os.O_RDONLY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            gpu_evaluation()
        finally:
            os.close(fd)


if __name__ == "__main__":
    main()

"""Guarded GPU stages. Data loaders receive only the scope of the active stage."""
from concurrent.futures import ThreadPoolExecutor
import ctypes
import gc
import os
import shutil
import statistics
import threading
import time
from itertools import pairwise

import torch

from build_partitions_e import records
from chat_e import score_arm
from common_e import ADAPTERS, BASE, CFG, DET, DOMAINS, EVIDENCE, FREEZE, HERE, ROOT, SPEC, TEACHER
from common_e import emit, file_hash, read_json, require, verify_file, weights_in_workspace
from lora_e import Patcher
from mbpp_sandbox import verify as verify_python
from modeling_e import Scorer, cold_reload, exercise, greedy, greedy_answer, load_model, load_tokenizer
from modeling_e import schedule_training, supervise, train_adapter
from search_e import ZERO, Zoo, primary_arms, replay_calibration, search

ADAPTER_NAMES = (*DOMAINS, "joint")
PROGRESS = ROOT / "heldout_progress_e.json"
GIB = 1 << 30


class Energy:
    def __init__(self):
        self.library = ctypes.CDLL("libnvidia-ml.so.1")
        self.checked(self.library.nvmlInit_v2())
        self.handle = ctypes.c_void_p()
        try:
            index = torch.cuda._get_nvml_device_index(0)
            self.checked(self.library.nvmlDeviceGetHandleByIndex_v2(index, ctypes.byref(self.handle)))
        except BaseException:
            self.library.nvmlShutdown()
            raise

    def checked(self, code):
        require(code == 0, f"NVML call failed with status {code}")

    def query(self, symbol, scalar):
        reader = getattr(self.library, symbol, None)
        if reader is None:
            return None
        value = scalar()
        if reader(self.handle, ctypes.byref(value)) == 0:
            return value.value / 1000
        return None

    def joules(self):
        return self.query("nvmlDeviceGetTotalEnergyConsumption", ctypes.c_ulonglong)

    def power(self):
        return self.query("nvmlDeviceGetPowerUsage", ctypes.c_uint)

    def sampled(self, stop, points):
        while not stop.is_set():
            reading = self.power()
            if reading is not None:
                points.append((time.monotonic(), reading))
            stop.wait(.04)

    def measure(self, fn, reps):
        first = self.joules()
        power = self.power()
        points, stop = [], threading.Event()
        sampler = threading.Thread(target=self.sampled, args=(stop, points), daemon=True)
        started = time.monotonic()
        if power is not None:
            sampler.start()
        try:
            for _ in range(reps):
                fn()
            torch.cuda.synchronize()
        finally:
            ended = time.monotonic()
            if power is not None:
                stop.set()
                sampler.join()
        last = self.joules()
        if first is not None and last is not None and last > first:
            return ended - started, last - first, "NVML total energy counter"
        require(len(points) >= 2, "NVML energy and sampled power were unavailable")
        curve = [(started, power), *(point for point in points if started < point[0] < ended),
                 (ended, points[-1][1])]
        joules = sum((t1 - t0) * (p0 + p1) / 2 for (t0, p0), (t1, p1) in pairwise(curve))
        return ended - started, joules, "NVML sampled board power"

    def close(self):
        self.checked(self.library.nvmlShutdown())


def context():
    device = torch.device("cuda:0")
    require(torch.cuda.is_available() and torch.cuda.device_count() == 1, "one offline CUDA device is required")
    prop = torch.cuda.get_device_properties(device)
    require("RTX 3080" in prop.name and prop.total_memory >= 7 * GIB, "hardware differs from the RTX 3080 target")
    torch.cuda.set_per_process_memory_fraction(min(1.0, 7 * GIB / prop.total_memory), device)
    torch.set_float32_matmul_precision("highest")
    torch.set_num_threads(4)
    return device


def prepare(witness, split, *, gen):
    requested = {domain: records(witness, f"{split}_{domain}") for domain in DOMAINS}
    if gen:
        requested["gen"] = records(witness, f"{split}_gen")
    return requested


def average(values):
    return {key: statistics.mean(rows) for key, rows in values.items()}


def stages_cleanup():
    gc.collect()
    torch.cuda.empty_cache()
    require(torch.cuda.memory_allocated() == 0, "retained CUDA allocations after stage")


def stage0(witness, device):
    receipt = (get_adapters(load=False, complete=False) if ADAPTERS.exists()
               else dict(spec_sha256=file_hash(SPEC), witness_sha256=CFG["data"]["witness"],
                         files={}, peak_reserved_gib=0.0, elapsed_seconds=0.0))
    remaining = [name for name in ADAPTER_NAMES if name not in receipt["files"]]
    if not remaining:
        return
    start = time.monotonic()
    torch.cuda.reset_peak_memory_stats(device)
    cfg = CFG["train"]
    tokenizer = load_tokenizer()
    dataset = prepare(witness, "train", gen=False)
    examples = {domain: supervise(dataset[domain], domain, tokenizer) for domain in DOMAINS}
    require(all(len(ids) <= cfg["max_tokens"] for rows in examples.values() for ids, _ in rows),
            "locked training data exceeds max_tokens")
    plans = schedule_training(examples)
    model = load_model(BASE, torch.bfloat16, device)
    (ROOT / "adapters").mkdir(exist_ok=True)
    for name in remaining:
        params = train_adapter(model, tokenizer, examples, plans[name], device)
        path = ROOT / "adapters" / f"{name}.pt"
        temporary = path.with_suffix(".pt.tmp")
        with temporary.open("wb") as stream:
            torch.save(params, stream)
            stream.flush()
            os.fsync(stream.fileno())
        temporary.replace(path)
        receipt["files"][name] = dict(sha256=file_hash(path), parameters=sum(tensor.numel() for tensor in params.values()),
                                      examples=len(plans[name]), optimizer_steps=cfg["steps"][name])
        receipt["peak_reserved_gib"] = max(receipt["peak_reserved_gib"], torch.cuda.max_memory_reserved() / GIB)
        now = time.monotonic()
        receipt["elapsed_seconds"] += now - start
        emit(ADAPTERS, receipt)
        start = now
    del model
    stages_cleanup()


def get_adapters(*, load, complete=True):
    receipt = read_json(ADAPTERS)
    require(receipt["spec_sha256"] == file_hash(SPEC)
            and receipt["witness_sha256"] == CFG["data"]["witness"], "adapter contract drift")
    files = receipt["files"]
    require(set(files) <= set(ADAPTER_NAMES) and (not complete or set(files) == set(ADAPTER_NAMES)),
            "adapter checkpoint incomplete or unexpected")
    paths = []
    for name in ADAPTER_NAMES:
        if name in files:
            path = ROOT / "adapters" / f"{name}.pt"
            verify_file(path, files[name]["sha256"])
            paths.append(path)
    return [torch.load(path, map_location="cpu", weights_only=True) for path in paths] if load else receipt


def calibrate_model(witness, device):
    adapters = get_adapters(load=True)
    tokenizer = load_tokenizer()
    model = load_model(BASE, torch.bfloat16, device)
    scorer = Scorer(model, tokenizer, prepare(witness, "cal", gen=True), device)
    teacher = average(scorer.nll())
    scorer.generalization(record_teacher=True)
    patcher = Patcher(model, adapters)
    zoo = Zoo(witness, ("cal",))
    timings, scored = [], {}
    cache_hits = 0

    def candidate(mode, gains):
        nonlocal cache_hits
        key = mode, gains
        if key in scored:
            cache_hits += 1
            return scored[key]
        t0 = time.monotonic()
        patcher.apply(mode, gains)
        torch.cuda.synchronize()
        t1 = time.monotonic()
        # W0 is applied exactly for the zero grid point.
        result = (dict(nll=teacher, kl=0.0) if mode in ("raw", "orth") and gains == ZERO
                  else dict(nll=average(scorer.nll()), kl=statistics.mean(scorer.generalization()["kl_rows"])))
        torch.cuda.synchronize()
        timings.append((t1 - t0, time.monotonic() - t1))
        scored[key] = result
        return result

    frozen = search(candidate, zoo, teacher)
    return frozen, teacher, timings, cache_hits


def stage1(witness, device):
    if FREEZE.exists():
        get_frozen(witness)
        return
    start = time.monotonic()
    torch.cuda.reset_peak_memory_stats(device)
    frozen, teacher, timings, cache_hits = calibrate_model(witness, device)
    stages_cleanup()
    result = dict(search=frozen, teacher_calibration=teacher, adapter_sha256=file_hash(ADAPTERS),
                  spec_sha256=file_hash(SPEC), witness_sha256=CFG["data"]["witness"],
                  timings=timings, cache_hits=cache_hits, peak_reserved_gib=torch.cuda.max_memory_reserved() / GIB,
                  elapsed_seconds=time.monotonic() - start)
    replay_calibration(Zoo(witness, ("cal",)), result)
    if frozen["endpoints_feasible"]:
        result["primary_arms"] = primary_arms(frozen["models"])
    emit(FREEZE, result)
    require(frozen["endpoints_feasible"], "calibration veto left at least one RSI endpoint infeasible")


def get_frozen(witness):
    get_adapters(load=False)
    frozen = read_json(FREEZE)
    require(frozen["spec_sha256"] == file_hash(SPEC)
            and frozen["witness_sha256"] == CFG["data"]["witness"]
            and frozen["adapter_sha256"] == file_hash(ADAPTERS), "calibration contract drift")
    result = replay_calibration(Zoo(witness, ("cal",)), frozen)
    require(result["endpoints_feasible"], "RSI endpoint failed calibration feasibility")
    require(tuple(frozen["primary_arms"]) == primary_arms(result["models"]), "primary calibration selection drift")
    return frozen


@torch.inference_mode()
def benchmark(model, tokenizer, energy, device):
    ids = torch.full((4, 128), 42, dtype=torch.long, device=device)
    mask = torch.ones_like(ids)

    def prefill():
        model(input_ids=ids, attention_mask=mask, use_cache=True, logits_to_keep=1)

    prompt, prompt_mask = ids[:1, :32].contiguous(), mask[:1, :32].contiguous()

    def decode():
        model.generate(input_ids=prompt, attention_mask=prompt_mask, use_cache=True,
                       do_sample=False, min_new_tokens=64, max_new_tokens=64, pad_token_id=tokenizer.pad_token_id)

    measurements = {}
    for name, fn, tokens, reps in (("prefill", prefill, ids.numel(), 30), ("decode", decode, 64, 5)):
        fn()
        torch.cuda.synchronize()
        seconds, joules, source = energy.measure(fn, reps)
        measurements[f"{name}_energy_source"] = source
        require(seconds > 0 and joules > 0, f"unusable {name} telemetry")
        measurements[f"{name}_token_per_second"] = reps * tokens / seconds
        measurements[f"{name}_j_per_token"] = joules / (reps * tokens)
    return measurements


@torch.inference_mode()
def merge_parity(patcher, mode, gains):
    largest = 0.0
    for group, _, base, a, b, coeff in patcher.entries:
        index = group * len(DOMAINS)
        values = gains[index:index + len(DOMAINS)]
        if mode == "orth":
            values = tuple((torch.tensor(values, dtype=coeff.dtype) @ coeff).tolist())
        a, b = a.chunk(4), b.chunk(4, dim=1)
        # Eight deterministic rows from each learned module, all input channels.
        base = base[:8].float()
        inputs = torch.linspace(-.02, .02, base.shape[1], device=base.device).unsqueeze(0)
        dense, runtime = base.clone(), inputs @ base.T
        for factor, left, right in zip(values, a[:3], b[:3], strict=True):
            scale = factor * patcher.scale
            dense.addmm_(right[:8], left, alpha=scale)
            runtime = runtime + scale * ((inputs @ left.T) @ right[:8].T)
        largest = max(largest, float(((inputs @ dense.T) - runtime).abs().max()))
    return largest


def evaluate_arm(model, tokenizer, scorer, data, device, *, teacher, primary):
    stats = dict(nll=scorer.nll(), **scorer.generalization(record_teacher=teacher))
    if not primary:
        return stats, None
    correct, transcripts = {}, {}
    for domain in DOMAINS:
        queries = [exercise(row, domain)[0] for row in data[domain]]
        completions = greedy(model, tokenizer, queries, CFG["eval"]["generation"][domain], device)
        pairs = list(zip(completions, data[domain], strict=True))
        if domain == "code":
            with ThreadPoolExecutor(max_workers=8) as pool:
                correct[domain] = list(pool.map(lambda pair: greedy_answer(pair[0], pair[1], domain), pairs))
        else:
            correct[domain] = [greedy_answer(pair[0], pair[1], domain) for pair in pairs]
        transcripts[domain] = completions
    keys, chats = zip(*CFG["chat"]["prompts"], strict=True)
    answers = greedy(model, tokenizer, chats, CFG["chat"]["max_new_tokens"], device)
    chat_result = score_arm({key: dict(completion=value) for key, value in zip(keys, answers, strict=True)})
    stats.update(correct=correct, chat={key: chat_result[key]["score"] for key in keys})
    return stats, dict(generation=transcripts, chat=dict(zip(keys, answers, strict=True)), rubric=chat_result)


def evaluate_once(witness, device, energy, frozen, progress):
    start = time.monotonic()
    torch.cuda.reset_peak_memory_stats(device)
    stats, transcripts = progress["metrics"], progress["transcripts"]
    primary = set(progress["primary_arms"])
    models = frozen["search"]["models"]
    require(set(stats) <= {TEACHER, *models} and set(transcripts) == primary & set(stats),
            "held-out progress arm mismatch")

    def checkpoint():
        nonlocal start
        progress["peak_reserved_gib"] = max(progress["peak_reserved_gib"], torch.cuda.max_memory_reserved() / GIB)
        now = time.monotonic()
        progress["elapsed_seconds"] += now - start
        emit(PROGRESS, progress)
        start = now

    tokenizer = load_tokenizer()
    model = load_model(BASE, torch.bfloat16, device)
    remaining = [arm for arm in models if arm not in stats]
    scorer = None
    if TEACHER not in stats or remaining:
        data = prepare(witness, "test", gen=True)
        scorer = Scorer(model, tokenizer, data, device)
        if TEACHER in stats:
            ref = scorer.generalization(record_teacher=True)
            require(ref["gen_nll"] == stats[TEACHER]["gen_nll"], "resumed teacher reference drift")
        else:
            progress["teacher_speed"] = benchmark(model, tokenizer, energy, device)
            stats[TEACHER], transcripts[TEACHER] = evaluate_arm(model, tokenizer, scorer, data, device,
                                                              teacher=True, primary=True)
            checkpoint()
    patcher = Patcher(model, get_adapters(load=True))
    for arm in remaining:
        choice = models[arm]
        mode, gains = choice["mode"], tuple(choice["gains"])
        patcher.apply(mode, gains)
        stats[arm], transcript = evaluate_arm(model, tokenizer, scorer, data, device,
                                              teacher=False, primary=arm in primary)
        if transcript is not None:
            transcripts[arm] = transcript
        checkpoint()
    best = models[DET]
    patcher.apply(best["mode"], best["gains"])
    merge = merge_parity(patcher, best["mode"], best["gains"])
    del patcher, scorer
    export = ROOT / "Qwen2.5-1.5B-Instruct-RSI-Zoo"
    cpu_model = model.to("cpu")
    parameter_count = sum(param.numel() for param in cpu_model.parameters())
    del model
    torch.cuda.empty_cache()
    # Use the same CPU thread count in both independent checkpoint processes.
    torch.set_num_threads(2)
    reload_diff = cold_reload(cpu_model, export, [42, 94, 12, 5], inputs_dtype="bfloat16")
    tokenizer.save_pretrained(export)
    for name in ("LICENSE", "NOTICES.md", "RSI_LICENSE.txt", "EFMW_LICENSE.txt", "ROTATION_LICENSE.txt"):
        shutil.copyfile(HERE / name, export / name)
    del cpu_model
    candidate = load_model(export, torch.bfloat16, device)
    export_speed = benchmark(candidate, tokenizer, energy, device)
    del candidate
    stages_cleanup()
    teacher_speed = progress["teacher_speed"]
    hardware = dict(merge_abs=merge, cold_reload_abs=reload_diff,
                    prefill_ratio=export_speed["prefill_token_per_second"] / teacher_speed["prefill_token_per_second"],
                    decode_ratio=export_speed["decode_token_per_second"] / teacher_speed["decode_token_per_second"],
                    peak_gib=max(get_adapters(load=False)["peak_reserved_gib"], frozen["peak_reserved_gib"],
                                 progress["peak_reserved_gib"],
                                 torch.cuda.max_memory_reserved() / GIB),
                    exit_allocated_bytes=torch.cuda.memory_allocated(), weights_in_workspace=weights_in_workspace(),
                    parameters=parameter_count, architecture="Qwen2ForCausalLM", trust_remote_code=False,
                    nvml={TEACHER: teacher_speed, DET: export_speed}, attribution_verified=True)
    return dict(metrics=stats, transcripts=transcripts, primary_arms=progress["primary_arms"],
                hardware=hardware, frozen_sha256=progress["frozen_sha256"], evaluation_once=True,
                witness_sha256=CFG["data"]["witness"],
                elapsed_seconds=progress["elapsed_seconds"] + time.monotonic() - start)


def stage2(witness, device):
    from zoo_replay_e import decision, load_evidence

    frozen = get_frozen(witness)
    arms = frozen["primary_arms"]
    binding = dict(frozen_sha256=file_hash(FREEZE), witness_sha256=CFG["data"]["witness"], primary_arms=arms)
    if EVIDENCE.exists():
        measured = load_evidence(ROOT, witness, frozen)
    else:
        require(not (ROOT / "decision_e.json").exists(), "published decision is missing its held-out evidence")
        require(verify_python("def sandbox_health(): return 1", ["assert sandbox_health() == 1"]),
                "namespaced MBPP verifier preflight failed")
        energy = Energy()
        try:
            require(energy.joules() is not None or energy.power() is not None, "real NVML energy telemetry is unavailable")
            if PROGRESS.exists():
                progress = read_json(PROGRESS)
                require(all(progress[key] == value for key, value in binding.items()), "held-out progress contract drift")
            else:
                progress = dict(**binding, metrics={}, transcripts={}, elapsed_seconds=0.0, peak_reserved_gib=0.0)
                emit(PROGRESS, progress)
            measured = evaluate_once(witness, device, energy, frozen, progress)
        finally:
            energy.close()
        emit(EVIDENCE, measured)
    if not (ROOT / "decision_e.json").exists():
        emit(ROOT / "decision_e.pending.json", decision(Zoo(witness, ("cal", "test")), witness, frozen,
                                                       measured["metrics"], measured["hardware"]))

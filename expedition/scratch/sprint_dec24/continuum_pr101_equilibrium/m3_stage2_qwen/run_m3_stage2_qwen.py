"""LPI-421 M3 stage-2. CPU modes never open a checkpoint or query CUDA."""
import argparse
from collections import Counter
from contextlib import ExitStack
import ctypes as ct
import gc
import json
import math
import os
from pathlib import Path
import resource
import statistics
import sys
import tempfile
import threading
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))  # Python -I omits the script directory.
from build_manifest import (EXPECTED, SNAPSHOT, WINDOW, canonical, require, sha,
                            snapshot_metadata, token_hash)

MANIFEST = ROOT / "manifest_128_docs.json"
RECEIPT = ROOT / "STAGE2_M3_VERDICT.json"
ARMS = ("teacher", "proj_only", "h64_only", "mz1_h64_lut4", "markov_h64_lut4",
        "scalar_gain_h64_lut4", "shuffled_lag_422", "current_ridge_64x64",
        "single_slot_8bit_h64_gain")
CANDIDATE, MARKOV, GAIN, SHUFFLE, RIDGE, GAIN8 = ARMS[3:]
BLOCKS = tuple(range(20, 24))
SHUFFLE_SEED = 422
SYNTHETIC_SEED = 42102
RIDGE_GRID = (.0001, .001, .01, .1, 1.)
FOLDS = 4
CHUNK = 8
WARMUPS = 5
REPEATS = 30
CAP = int(5.5 * (1 << 30))


def read_manifest():
    data = MANIFEST.read_bytes()
    m = json.loads(data)
    require(m["schema"] == 1 and m["model"] == snapshot_metadata() and
            m["tokenizer"]["revision"] == SNAPSHOT.name and
            m["window_positions"] == WINDOW and not m["add_special_tokens"] and
            m["cross_document_windows"] == m["train_test_overlap"] == 0,
            "Manifest/model metadata mismatch")
    tokenizer_bytes = (SNAPSHOT / "tokenizer.json").read_bytes()
    require(sha(tokenizer_bytes) == m["tokenizer"]["tokenizer_json_sha256"],
            "Tokenizer file digest mismatch")
    doc_hashes, windows = set(), set()
    pad = m["tokenizer"]["pad_token_id"]
    require(len(m["documents"]) == 128, "Expected 128 manifest entries")
    for kind in ("prose", "code"):
        docs = [d for d in m["documents"] if d["kind"] == kind]
        hashes = [d["document_sha256"] for d in docs]
        require(len(docs) == 64 and hashes == sorted(hashes), f"Incorrect {kind} manifest order")
        for index, doc in enumerate(docs):
            ids = doc["token_ids"]
            win_hash = token_hash(ids[:-1])
            require(doc["split"] == ("calibration" if index < 16 else "test") and
                    len(ids) == WINDOW + 1 and doc["nonpadding_tokens"] >= len(ids) and
                    all(type(i) is int and 0 <= i < EXPECTED["vocab_size"] and i != pad for i in ids) and
                    token_hash(ids) == doc["token_ids_sha256"] and
                    doc["document_sha256"] not in doc_hashes and win_hash not in windows,
                    "Invalid split, duplicate document/window, or invalid frozen tokens")
            doc_hashes.add(doc["document_sha256"])
            windows.add(win_hash)
    return m, sha(data)


def verify_frozen_files():
    required = {"build_manifest.py", "m3_codec_and_stats.py", "run_m3_stage2_qwen.py",
                MANIFEST.name, "PREREG_M3_STAGE2.md"}
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        require(name in required and name not in seen and sha((ROOT / name).read_bytes()) == digest,
                f"Frozen file digest mismatch for {name}")
        seen.add(name)
    require(seen == required, "Incomplete freeze checksum inventory")


class Projection:
    def __init__(self, width, drop, device):
        self.width = width
        self.drop = drop
        self.kept = torch.tensor([i for i in range(width // GROUP) if i != drop], device=device)
        self.dropped = slice(drop * GROUP, (drop + 1) * GROUP)

    def retain(self, x):
        return x.unflatten(-1, (-1, GROUP)).index_select(-2, self.kept)

    def lift(self, groups):
        out = groups.new_zeros(*groups.shape[:-2], self.width // GROUP, GROUP)
        out.index_copy_(-2, self.kept, groups)
        return out.flatten(-2)

    def discard(self, x):
        return x[..., self.dropped]


class Qwen:
    """Use the installed Qwen2 model's own causal mask, rotary and decoder layers."""
    def __init__(self, model, blocks=BLOCKS):
        from transformers.masking_utils import create_causal_mask

        self.model = model
        self.blocks = blocks
        self.width = model.config.hidden_size
        self.vocab = model.config.vocab_size
        self.device = model.model.embed_tokens.weight.device
        self.create_mask = create_causal_mask
        require(model.lm_head.weight is model.model.embed_tokens.weight and
                set(model.config.layer_types) == {"full_attention"} and not model.config.use_cache,
                "Unexpected Qwen tied-head, attention, or cache configuration")

    def prepare(self, ids):
        base = self.model.model
        x = base.embed_tokens(ids)
        pos = torch.arange(ids.shape[-1], device=x.device)[None]
        mask = self.create_mask(config=base.config, inputs_embeds=x, attention_mask=None,
                                cache=None, position_ids=pos)
        ctx = dict(position_ids=pos, position_embeddings=base.rotary_emb(x, pos),
                   attention_mask=mask, cache=None, use_cache=False)
        for i in range(self.blocks[0]):
            x = self.block(i, x, ctx)
        return x, ctx

    def block(self, i, x, ctx):
        return self.model.model.layers[i](x, **ctx)

    def finish(self, x, ctx):
        for i in range(self.blocks[-1] + 1, len(self.model.model.layers)):
            x = self.block(i, x, ctx)
        return self.model.model.norm(x)

    def logits(self, x):
        return self.model.lm_head(x)


class Synthetic:
    """Four deterministic nonlinear residual blocks with causal prefix mixing."""
    def __init__(self):
        self.blocks = (0, 1, 2, 3)
        self.width, self.vocab, self.device = 256, 97, torch.device("cpu")
        g = torch.Generator().manual_seed(SYNTHETIC_SEED)
        self.embedding = torch.randn(self.vocab, self.width, generator=g) * .3
        self.embedding.reshape(self.vocab, 4, GROUP)[:, 2] *= .25
        self.weight = torch.randn(4, self.width, self.width, generator=g) * .012

    def prepare(self, ids):
        x = self.embedding[ids]
        positions = torch.arange(1, ids.shape[-1]+1, dtype=x.dtype).reshape(1, -1, 1)
        return x, positions

    def block(self, i, x, positions):
        return x + .4 * torch.tanh((x + x.cumsum(dim=1) / positions) @ self.weight[i])

    def finish(self, x, ctx):
        return x * (x.square().mean(dim=-1, keepdim=True) + 1e-6).rsqrt()

    def logits(self, x):
        return (x @ self.embedding.T) * .125


def teacher(model, x, ctx):
    refs = []
    for i in model.blocks:
        x = model.block(i, x, ctx)
        refs.append(x)
    return refs


def active_arm(model, x, ctx, name, p, codec, fits, permutation, observe=None, guard=lambda: None):
    """Roll through blocks 20–23; the only cross-step lag state is packed."""
    bits = 8 if name == GAIN8 else 4
    lagged = name in (CANDIDATE, SHUFFLE)
    packed = name not in ("teacher", "proj_only")
    two_slots = packed and name not in ("h64_only", GAIN8)

    def store(z):
        retained = z.unflatten(-1, (-1, GROUP)) if name == "h64_only" else p.retain(z)
        return codec.encode(retained, bits) if packed else p.lift(retained)

    def load(state, dtype):
        if not packed:
            return state
        decoded = codec.decode(state, dtype)
        return decoded.flatten(-2) if name == "h64_only" else p.lift(decoded)

    dtype = x.dtype
    if name == "teacher":
        return teacher(model, x, ctx)[-1]
    current, previous = store(x), None
    del x
    for offset, i in enumerate(model.blocks):
        now = load(current, dtype)
        q = None
        if lagged and previous is not None:
            prior = load(previous, dtype)
            if name == SHUFFLE:
                prior = prior.index_select(-1, permutation)
            # Clone the dropped slice so no full prior block output stays alive.
            q = p.discard(model.block(i-1, prior, ctx)).clone(memory_format=torch.contiguous_format)
            del prior
        previous = current if two_slots else None
        if q is None:
            modified = now
        else:
            modified = now.clone()
            modified[..., p.dropped].add_(q)
        raw = model.block(i, modified, ctx)
        guard()
        if observe is not None:
            observe("raw", offset, (now, raw, q))
        if name in (GAIN, GAIN8, RIDGE):
            retained = p.retain(raw).float()
            if name == RIDGE:
                features = p.retain(now).float()
                retained = retained + (features.transpose(-3, -2) @ fits[RIDGE][offset]).transpose(-3, -2)
                del features
            else:
                retained = retained * fits[name][offset]
            corrected = p.lift(retained)
            del retained
        else:
            corrected = raw
        current = store(corrected)
        if observe is not None:
            observe("stored", offset, load(current, dtype))
        del now, modified, raw, corrected, q
    return load(current, dtype)


def calibrate(model, cal, guard):
    energy = np.zeros(model.width // GROUP)
    for ids in cal:
        entry, _ = model.prepare(ids[:, :-1])
        energy += entry.float().unflatten(-1, (-1, GROUP)).square().sum((0, 1, 3)).cpu().numpy()
        guard()
    require(np.isfinite(energy).all(), "Nonfinite calibration entry energy")
    p = Projection(model.width, int(energy.argmin()), model.device)
    codec = H64(model.device)
    permutation = torch.as_tensor(np.random.default_rng(SHUFFLE_SEED).permutation(model.width),
                                  device=model.device)
    g = model.width // GROUP - 1
    shape = (FOLDS, 4, g, GROUP, GROUP)
    gram = np.zeros(shape)
    cross = np.zeros(shape)
    target_sq = np.zeros((FOLDS, 4, g))
    gain = {name: np.zeros((4, 2)) for name in (GAIN, GAIN8)}
    fast_sums = np.zeros((4, 2))
    nonfinite = 0
    for d, ids in enumerate(cal):
        x, ctx = model.prepare(ids[:, :-1])
        refs = teacher(model, x, ctx)

        def fit_observer(stage, i, data):
            nonlocal nonfinite
            if stage != "raw":
                return
            now, raw, _ = data
            tgt = p.retain(refs[i]).double()
            z = p.retain(raw).double()
            gain[fit_name][i] += [(z*tgt).sum().item(), z.square().sum().item()]
            if fit_name == GAIN:
                features = p.retain(now).double().squeeze(0).transpose(0, 1)
                residual = (tgt-z).squeeze(0).transpose(0, 1)
                transposed = features.transpose(1, 2)
                fold = d % FOLDS
                gram[fold, i] += (transposed @ features).cpu().numpy()
                cross[fold, i] += (transposed @ residual).cpu().numpy()
                target_sq[fold, i] += residual.square().sum(dim=(1, 2)).cpu().numpy()
            nonfinite += int((~torch.isfinite(raw)).sum().item())

        for fit_name, codec_arm in ((GAIN, MARKOV), (GAIN8, GAIN8)):
            # Fit on uncorrected Markov trajectories, including the 8-bit arm.
            identity = {GAIN8: [1.] * 4}
            active_arm(model, x, ctx, codec_arm, p, codec, identity, permutation, fit_observer, guard)

        def fast_observer(stage, i, data):
            nonlocal nonfinite
            if stage != "raw" or data[2] is None:
                return
            now, raw, q = data
            diff = p.discard(raw).float() - p.discard(model.block(model.blocks[i], now, ctx)).float()
            fast_sums[i] += [diff.square().sum().item(), q.float().square().sum().item()]
            nonfinite += int((~torch.isfinite(diff)).sum().item() + (~torch.isfinite(q)).sum().item())

        active_arm(model, x, ctx, CANDIDATE, p, codec, {}, permutation, fast_observer, guard)
        guard()

    require(nonfinite == 0 and np.isfinite(gain[GAIN]).all() and np.isfinite(gain[GAIN8]).all(),
            f"Nonfinite calibration values ({nonfinite})")
    fits = {name: np.divide(sums[:, 0], sums[:, 1], out=np.ones(4),
                            where=sums[:, 1] > 0).tolist() for name, sums in gain.items()}
    fits[RIDGE], ridge = ridge_cv(gram, cross, target_sq, model.device)
    count = sum(ids.shape[1]-1 for ids in cal) * GROUP
    fast = fast_memory_report(model.blocks, fast_sums, count)
    report = dict(dropped_group=p.drop, group_mean_energy=(energy / count).tolist(), fast_memory=fast,
                  scalar_gains={k: fits[k] for k in gain}, ridge_cv=ridge, nonfinite_count=nonfinite)
    return p, codec, fits, permutation, report


def fast_memory_report(blocks, fast_sums, count):
    fast = {}
    for i, block in enumerate(blocks[1:], 1):
        diff_sq, lag_sq = fast_sums[i]
        ratio = float(math.sqrt(diff_sq / lag_sq)) if lag_sq > 0 else None
        fast[str(block)] = dict(ratio=ratio, rms_difference=math.sqrt(diff_sq/count),
                                rms_u=math.sqrt(lag_sq/count),
                                flagged=ratio is None or ratio > .2)
    return fast


def ridge_cv(gram, cross, target_sq, device):
    all_gram, all_cross = gram.sum(0), cross.sum(0)
    identity = np.eye(GROUP)

    def solve(g, c, strength):
        scale = np.maximum(np.trace(g, axis1=-2, axis2=-1) / GROUP, 1e-12)
        return np.linalg.solve(g + (strength * scale)[..., None, None] * identity, c)

    # CV scores summed across held-out rows, target channels and groups, per block.
    scores = []
    for strength in RIDGE_GRID:
        score = np.zeros(4)
        for fold in range(FOLDS):
            w = solve(all_gram-gram[fold], all_cross-cross[fold], strength)
            error = target_sq[fold] - 2*(w*cross[fold]).sum((-1, -2))
            error += (w*(gram[fold] @ w)).sum((-1, -2))
            score += error.sum(-1)
        scores.append(score)
    best = np.argmin(scores, axis=0)
    chosen = [RIDGE_GRID[i] for i in best]
    weights = [solve(all_gram[i], all_cross[i], chosen[i]) for i in range(4)]
    require(np.isfinite(weights).all() and np.isfinite(scores).all(), "Nonfinite ridge calibration")
    return (torch.as_tensor(np.stack(weights), dtype=torch.float32, device=device),
            dict(chosen_lambda=chosen, sse_by_lambda=np.stack(scores).tolist(), folds=FOLDS))


def count_bad(x):
    return (~torch.isfinite(x)).sum()


def logit_metrics(model, reference, result, targets, guarded):
    # O(chunk * vocab) workspace; no dense [256, vocab] logits.
    total = result.new_zeros(2, dtype=torch.float32)
    bad = torch.zeros((), device=result.device, dtype=torch.int64)
    for start in range(0, targets.shape[-1], CHUNK):
        end = start + CHUNK
        a = model.logits(reference[:, start:end]).float()
        b = model.logits(result[:, start:end]).float()
        bad += count_bad(a) + count_bad(b)
        la, lb = torch.log_softmax(a, -1), torch.log_softmax(b, -1)
        target = targets[:, start:end, None]
        # Mathematical KL is nonnegative. Clamp tiny FP32 cancellation per position.
        total[0] += (la.exp() * (la-lb)).sum(-1).clamp_min(0).sum()
        total[1] -= lb.gather(-1, target).sum()
        guarded()
    bad += count_bad(total)
    return (total/targets.numel()).tolist(), int(bad.item())


def evaluate(model, test, params, guard):
    p, codec, fits, permutation, _ = params
    metrics = {name: [] for name in ARMS}
    bad = 0
    for ids in test:
        x, ctx = model.prepare(ids[:, :-1])
        refs = teacher(model, x, ctx)
        reference = model.finish(refs[-1], ctx)
        bad += sum(int(count_bad(ref).item()) for ref in (*refs, x, reference))
        for name in ARMS:
            mse = x.new_zeros((), dtype=torch.float32)
            arm_bad = torch.zeros((), dtype=torch.long, device=x.device)

            def observe(stage, i, data):
                if stage == "raw":
                    now, raw, q = data
                    arm_bad.add_(count_bad(now) + count_bad(raw))
                    if q is not None:
                        arm_bad.add_(count_bad(q))
                else:
                    z = p.retain(data).float() - p.retain(refs[i]).float()
                    mse.add_(z.square().mean() / 4)
                    arm_bad.add_(count_bad(data))

            result = reference
            if name != "teacher":
                y = active_arm(model, x, ctx, name, p, codec, fits, permutation, observe, guard)
                result = model.finish(y, ctx)
                del y
            pair, bad_logits = logit_metrics(model, reference, result, ids[:, 1:], guard)
            bad += bad_logits + int((arm_bad + count_bad(result) + count_bad(mse)).item())
            metrics[name].append([v if math.isfinite(v) else None for v in (*pair, mse.item())])
            guard()
    return metrics, bad


def timing_windows(model, test, params, sync, clock, guard, power_context=None):
    p, codec, fits, permutation, _ = params
    budget = budgets(model.width, test[0].shape[1]-1, 4, model.vocab, CHUNK)
    require(budget["transient_components_bytes"]["logit_chunk_explicit_tensor_upper_bound"] <
            8 * (1 << 30), "Timing logit chunks exceed memory limit")
    times = {name: [] for name in (MARKOV, CANDIDATE)}
    token_count = 0
    with ExitStack() as stack:
        for trial in range(-WARMUPS, REPEATS):
            if trial == 0 and power_context is not None:
                stack.enter_context(power_context)
            ids = test[trial % len(test)][:, :-1]
            order = (MARKOV, CANDIDATE) if trial % 2 == 0 else (CANDIDATE, MARKOV)
            for name in order:
                sync()
                start = clock()
                x, ctx = model.prepare(ids)
                y = active_arm(model, x, ctx, name, p, codec, fits, permutation, guard=guard)
                hidden = model.finish(y, ctx)
                # Charge the same full head work without materializing all logits.
                for offset in range(0, ids.shape[-1], CHUNK):
                    logits = model.logits(hidden[:, offset:offset+CHUNK])
                    del logits
                sync()
                elapsed = clock()-start
                guard()
                del x, ctx, y, hidden
                if trial >= 0:
                    times[name].append(elapsed)
                    token_count += ids.numel()
    medians = {name: statistics.median(samples) for name, samples in times.items()}
    require(all(math.isfinite(t) and t > 0 for t in medians.values()), "Invalid prefill timing")
    return dict(median_seconds=medians, pairs=REPEATS, warmup_pairs=WARMUPS, samples_s=times,
                measured_tokens_both_arms=token_count,
                overhead=medians[CANDIDATE]/medians[MARKOV]-1)


def vendor_call(lib, name, *args):
    status = getattr(lib, name)(*args)
    if status:
        raise RuntimeError(f"{name} failed with NVML code {status}")


class NvmlMemory(ct.Structure):
    _fields_ = [("total", ct.c_ulonglong), ("free", ct.c_ulonglong), ("used", ct.c_ulonglong)]


class Nvml:
    def __init__(self):
        props = torch.cuda.get_device_properties(0)
        require("RTX 3080" in props.name, f"Unexpected device {props.name}")
        uuid = str(props.uuid)
        if not uuid.startswith("GPU-"):
            uuid = "GPU-" + uuid
        require(len(uuid) == 40, "Invalid CUDA GPU UUID")
        self.lib = ct.CDLL("libnvidia-ml.so.1")
        vendor_call(self.lib, "nvmlInit_v2")
        try:
            self.handle = ct.c_void_p()
            vendor_call(self.lib, "nvmlDeviceGetHandleByUUID", ct.c_char_p(uuid.encode()),
                        ct.byref(self.handle))
            self.name = props.name
        except BaseException:
            self.close()
            raise

    def close(self):
        vendor_call(self.lib, "nvmlShutdown")

    def power(self):
        mw = ct.c_uint()
        vendor_call(self.lib, "nvmlDeviceGetPowerUsage", self.handle, ct.byref(mw))
        return mw.value / 1000.0

    def memory(self):
        value = NvmlMemory()
        vendor_call(self.lib, "nvmlDeviceGetMemoryInfo", self.handle, ct.byref(value))
        return value.used

    def energy_counter(self):
        value = ct.c_ulonglong()
        status = self.lib.nvmlDeviceGetTotalEnergyConsumption(self.handle, ct.byref(value))
        if status == 3:  # NVML_ERROR_NOT_SUPPORTED
            return None
        if status:
            raise RuntimeError(f"nvmlDeviceGetTotalEnergyConsumption failed with NVML code {status}")
        return value.value / 1000.


class PowerSampling:
    def __init__(self, nvml):
        self.nvml = nvml
        self.samples = []
        self.stop = threading.Event()
        self.error = None
        self.peak_memory = 0

    def _sample(self):
        self.samples.append((time.perf_counter(), self.nvml.power()))
        self.peak_memory = max(self.peak_memory, self.nvml.memory())

    def _poll(self):
        try:
            while not self.stop.wait(.05):
                self._sample()
        except Exception as error:
            self.error = str(error)

    def __enter__(self):
        self.energy_start = self.nvml.energy_counter()
        self._sample()
        self.thread = threading.Thread(target=self._poll, daemon=True)
        self.thread.start()
        return self

    def __exit__(self, *exc):
        self.stop.set()
        self.thread.join()
        self._sample()
        self.energy_end = self.nvml.energy_counter()

    def report(self, tokens):
        require(not self.error and self.peak_memory <= CAP, self.error or
                "NVML device memory exceeded 5.5 GiB during prefill timing")
        duration = self.samples[-1][0] - self.samples[0][0]
        integrated = sum((t2-t1)*(p1+p2)/2 for (t1, p1), (t2, p2) in
                         zip(self.samples, self.samples[1:]))
        energy = integrated
        source = "trapezoidal_nvml_power"
        if self.energy_start is not None and self.energy_end is not None:
            energy = self.energy_end - self.energy_start
            source = "nvml_total_energy_counter"
        require(duration > 0 and energy > 0, "Invalid NVML timing energy")
        return dict(nvml_avg_power_w=integrated/duration, energy_j_per_tok=energy/tokens,
                    energy_method=source, power_samples=len(self.samples), measured_tokens=tokens,
                    peak_nvml_timing_device_bytes=self.peak_memory)


def atomic_receipt(path, record):
    with tempfile.NamedTemporaryFile(dir=path.parent, prefix=".verdict-", delete=False) as stream:
        tmp = Path(stream.name)
        try:
            stream.write(canonical(record))
            stream.flush()
            os.fsync(stream.fileno())
            os.replace(tmp, path)
            directory = os.open(path.parent, os.O_RDONLY | os.O_DIRECTORY)
            try:
                os.fsync(directory)
            finally:
                os.close(directory)
        finally:
            tmp.unlink(missing_ok=True)


def gpu_worker(manifest, record, nvml):
    from transformers import AutoModelForCausalLM

    def peak_guard():
        allocated = torch.cuda.max_memory_allocated()
        reserved = torch.cuda.max_memory_reserved()
        used = nvml.memory()
        record["peak_cuda_allocated_bytes"] = allocated
        record["peak_cuda_reserved_bytes"] = reserved
        record["peak_nvml_device_bytes_observed"] = max(
            used, record.get("peak_nvml_device_bytes_observed", 0))
        if max(allocated, reserved, used) > CAP:
            raise RuntimeError("Explicit 5.5 GiB peak CUDA/NVML memory guard tripped")

    with torch.no_grad():
        peak_guard()
        torch.set_num_threads(1)
        model = Qwen(AutoModelForCausalLM.from_pretrained(
            str(SNAPSHOT), local_files_only=True, dtype=torch.bfloat16, device_map={"": "cuda:0"},
            attn_implementation="sdpa", use_cache=False, use_safetensors=True,
            trust_remote_code=False).eval())
        peak_guard()
        require(model.model.lm_head.weight.dtype == torch.bfloat16 and model.device.type == "cuda",
                "Unexpected model device or inference dtype")
        cal, test = ([torch.tensor([d["token_ids"]], device=model.device)
                      for d in manifest["documents"] if d["split"] == split]
                     for split in ("calibration", "test"))
        params = calibrate(model, cal, peak_guard)
        record["calibration"] = params[-1]
        metrics, nonfinite = evaluate(model, test, params, peak_guard)
        record["metric_columns"] = ["forward_kl", "next_token_nll", "projected_mse"]
        record["test_document_order"] = [d["document_sha256"] for d in manifest["documents"]
                                         if d["split"] == "test"]
        record["document_metrics"] = metrics
        # Select the first 15 from each kind in frozen hash order, interleaved.
        time_test = [test[k] for pair in zip(range(15), range(48, 63)) for k in pair]
        sampler = PowerSampling(nvml)
        # Start power logging after warmups, so numerator and token count agree.
        timing = timing_windows(model, time_test, params, torch.cuda.synchronize,
                                time.perf_counter, peak_guard, sampler)
        record["timing"] = timing
        record.update(decision(metrics, params[-1]["fast_memory"], timing, nonfinite))
        record.update(sampler.report(timing["measured_tokens_both_arms"]))
        peak_guard()
        record["peak_host_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
        record["cleanup_pending"] = True
        atomic_receipt(RECEIPT, record)  # Persist the decision while the model is still live.


def gpu_run(manifest, digest):
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1",
            "GPU mode requires the host resource guard")
    require(os.environ.get("CUDA_VISIBLE_DEVICES") != "", "CUDA is explicitly hidden")
    require(os.environ.get("PYTORCH_CUDA_ALLOC_CONF") == "expandable_segments:True",
            "GPU mode requires expandable CUDA allocator segments")
    verify_frozen_files()
    record = dict(manifest_sha256=digest, verdict="STOP_KILL_GATE_TRIPPED",
                  failures=[], cuda_memory_cap_bytes=CAP)
    initialized = False
    nvml = None
    try:
        torch.cuda.init()
        initialized = True
        require(torch.cuda.device_count() == 1, "Expose exactly one guarded RTX 3080 to the process")
        device = torch.cuda.get_device_properties(0)
        require(device.total_memory >= CAP and torch.cuda.is_bf16_supported(),
                "Device does not meet the frozen BF16/VRAM requirements")
        torch.cuda.set_per_process_memory_fraction(CAP/device.total_memory, device=0)
        torch.cuda.reset_peak_memory_stats()
        nvml = Nvml()
        record["gpu_name"] = nvml.name
        gpu_worker(manifest, record, nvml)
    except BaseException as error:
        record["failures"].append(f"{type(error).__name__}: {error}")
        record["verdict"] = "STOP_KILL_GATE_TRIPPED"
        record["cleanup_pending"] = initialized
        record["peak_host_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024
        atomic_receipt(RECEIPT, record)
    finally:
        gc.collect()
        if initialized:
            try:
                torch.cuda.synchronize()
                torch.cuda.empty_cache()
                allocated = torch.cuda.memory_allocated()
                record["post_cleanup_cuda_allocated_bytes"] = allocated
                require(allocated == 0, f"CUDA cleanup leaked {allocated} allocated bytes")
            except Exception as error:
                record["failures"].append(f"cleanup: {error}")
                record["verdict"] = "STOP_KILL_GATE_TRIPPED"
        if nvml is not None:
            try:
                nvml.close()
            except Exception as error:
                record["failures"].append(f"NVML shutdown: {error}")
                record["verdict"] = "STOP_KILL_GATE_TRIPPED"
        record["cleanup_pending"] = False
        atomic_receipt(RECEIPT, record)
    return record


def exercise_qwen_adapter():
    # Random-weight tiny Qwen exercises the real decoder API and causal masks.
    from transformers import Qwen2Config, Qwen2ForCausalLM

    torch.manual_seed(SYNTHETIC_SEED)
    config = Qwen2Config(vocab_size=97, hidden_size=256, intermediate_size=256,
                         num_hidden_layers=6, num_attention_heads=4, num_key_value_heads=2,
                         use_cache=False, tie_word_embeddings=True)
    config._attn_implementation = "sdpa"
    model = Qwen2ForCausalLM(config).eval()
    adapter = Qwen(model, (1, 2, 3, 4))
    ids = torch.arange(19)[None]
    x, ctx = adapter.prepare(ids)
    rebuilt = adapter.logits(adapter.finish(teacher(adapter, x, ctx)[-1], ctx))
    stock = model(input_ids=ids, use_cache=False).logits
    require(torch.equal(rebuilt, stock), "Qwen split teacher differs from native CPU forward")
    require(torch.equal(adapter.prepare(ids)[0], x), "Qwen prefix is unstable")
    return True


def cpu_preflight(manifest, digest):
    torch.set_num_threads(1)
    parity_receipt = parity()
    require(stats_parity(), "Track B paired statistics parity")
    b = budgets()
    require(b["two_slot_lut4"] == dict(bytes_per_slot_token=828, bytes_per_token=1656,
                                     bytes_per_window=423936) and
            b["single_slot_uniform8"] == dict(bytes_per_token=1564, bytes_per_window=400384),
            "Frozen byte budget mismatch")
    generator = torch.Generator().manual_seed(SYNTHETIC_SEED + 1)
    windows = [torch.randint(0, 97, (1, 33), generator=generator) for _ in range(24)]
    model = Synthetic()
    with torch.no_grad():
        params = calibrate(model, windows[:8], lambda: None)
        p, codec, fits, permutation, cal_report = params
        require(p.drop == 2 and len(p.kept) == 3, "Unexpected calibration projection")
        entry, ctx = model.prepare(windows[8][:, :-1])
        projected = p.lift(p.retain(entry))
        require(torch.equal(entry-projected, torch.nn.functional.pad(
            p.discard(entry), (p.drop*GROUP, model.width-(p.drop+1)*GROUP))), "P/Q partition mismatch")
        tied_energies = np.ones(4)
        require(int(tied_energies.argmin()) == 0, "Projection tie-break failed")
        # Compare the packed-slot recurrence to a literal rolling-state oracle.
        def quantize(x):
            return p.lift(codec.decode(codec.encode(p.retain(x)), x.dtype))
        observed = {}
        for name in (CANDIDATE, SHUFFLE, MARKOV):
            first = quantize(entry)
            prev = None
            for i in model.blocks:
                current = first
                if prev is not None and name != MARKOV:
                    source = prev.index_select(-1, permutation) if name == SHUFFLE else prev
                    u = torch.zeros_like(current)
                    u[..., p.dropped] = p.discard(model.block(i-1, source, ctx))
                    current = current + u
                first, prev = quantize(model.block(i, current, ctx)), first
            require(torch.equal(first, active_arm(model, entry, ctx, name, p, codec, fits, permutation)),
                    f"Literal recurrence mismatch for {name}")
            observed[name] = tensor_hash(first)
        require(len(set(observed.values())) == 3, "Lag/shuffle paths did not produce distinct outputs")
        require(exercise_qwen_adapter(), "Random Qwen adapter parity failed")
        ref = model.finish(teacher(model, entry, ctx)[-1], ctx)
        other = model.finish(projected, ctx)
        targets = windows[8][:, 1:]
        chunked, bad = logit_metrics(model, ref, other, targets, lambda: None)
        a, z = (model.logits(x).log_softmax(-1) for x in (ref, other))
        dense = [(a.exp()*(a-z)).sum(-1).mean().item(),
                 -z.gather(-1, targets[..., None]).mean().item()]
        require(bad == 0 and np.allclose(chunked, dense, rtol=1e-6, atol=1e-7),
                "Chunked KL/NLL differs from dense oracle")
        rows, nonfinite = evaluate(model, windows[8:], params, lambda: None)
        counter = iter(range(2*(REPEATS+WARMUPS)*2))
        timing = timing_windows(model, windows[8:], params, lambda: None, lambda: next(counter),
                                lambda: None)
    verdict = decision(rows, cal_report["fast_memory"], timing, nonfinite)
    candidate = [[.5, 1., 0.]] * 16
    passes = {name: [[1., 1., 0.]] * 16 for name in ARMS}
    passes[CANDIDATE] = candidate
    okay = {"overhead": .19}
    quiet = {"21": {"flagged": False}}
    require(decision(passes, quiet, okay, 0)["verdict"] == "PROMOTE", "PROMOTE branch failed")
    with_zero = fast_memory_report((20, 21), np.zeros((2, 2)), 64)
    require(with_zero["21"]["ratio"] is None and with_zero["21"]["rms_u"] == 0,
            "Zero directional denominator handling failed")
    stops = decision(passes, with_zero, {"overhead": .21}, 1)
    require(set(stops["failures"]) == {"fast_memory_block_21", "prefill_overhead", "nonfinite_values"},
            "Operational kill-gate branches failed")
    weak = dict(passes, **{MARKOV: [[.5, .99, 0.]] * 16})
    require(len(decision(weak, quiet, okay, 0)["failures"]) == 4, "Contrast kill gates failed")
    zero = dict(passes, **{MARKOV: [[0., 1., 0.]] * 16})
    require(decision(zero, quiet, okay, 0)["contrasts"][MARKOV]["kl_ratio"] is None,
            "Undefined control KL ratio handling failed")
    with tempfile.TemporaryDirectory(dir=ROOT) as directory:
        path = Path(directory) / "receipt.json"
        atomic_receipt(path, verdict)
        require(path.read_bytes() == canonical(verdict), "Atomic receipt byte mismatch")
    require(nonfinite == 0 and all(len(rows[name]) == 16 for name in ARMS),
            "Synthetic arm coverage or finite metrics failed")
    return dict(status="PASS", manifest_sha256=digest, document_count=len(manifest["documents"]),
                parity=parity_receipt, track_b_stats_parity=True, native_random_qwen_cpu_parity=True,
                byte_budget=b, synthetic_calibration=cal_report,
                synthetic_test_means={name: np.asarray(values).mean(axis=0).tolist()
                                      for name, values in rows.items()},
                synthetic_verdict=verdict, recurrence_hashes=observed, clock="deterministic_stub")


def tensor_hash(x):
    return sha(x.contiguous().numpy().tobytes())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_mutually_exclusive_group(required=True)
    for name in ("preflight-cpu", "dry-run", "run-gpu"):
        modes.add_argument("--"+name, action="store_true")
    args = parser.parse_args()
    if args.run_gpu:
        os.environ.setdefault("PYTORCH_CUDA_ALLOC_CONF", "expandable_segments:True")
    else:
        require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU modes require CUDA_VISIBLE_DEVICES=''")
    require(os.environ.get("HF_HUB_OFFLINE") == "1" and sys.dont_write_bytecode,
            "Use HF_HUB_OFFLINE=1 and Python -B")

    global torch, np, H64, GROUP, budgets, decision, parity, stats_parity
    from m3_codec_and_stats import H64, GROUP, budgets, decision, np, parity, stats_parity, torch

    manifest, digest = read_manifest()
    if args.dry_run:
        output = dict(model=manifest["model"], tokenizer=manifest["tokenizer"], manifest_sha256=digest,
                      documents=dict(Counter(d["split"] for d in manifest["documents"])),
                      arms=ARMS, blocks=BLOCKS, batch_size=1, prefill_positions=WINDOW,
                      byte_budgets=budgets(), device_cap_bytes=CAP, logit_chunk_positions=CHUNK,
                      use_cache=False, ridge_grid=RIDGE_GRID)
    elif args.preflight_cpu:
        output = cpu_preflight(manifest, digest)
    else:
        output = gpu_run(manifest, digest)
    print(canonical(output).decode(), end="")
    return int(args.run_gpu and output["verdict"] != "PROMOTE")


if __name__ == "__main__":
    sys.exit(main())

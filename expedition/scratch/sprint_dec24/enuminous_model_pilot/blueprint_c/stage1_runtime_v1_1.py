"""Opt-in LFM3 runtime. The CPU scaffold never imports this module."""
import gc
import importlib
import json
import math
import os
from pathlib import Path
import statistics
import subprocess
import sys
import time
import types

import torch
from torch import nn
from torch.nn import functional as F
from safetensors.torch import load_file, save_file
from tokenizers import Tokenizer

import pilot_c_stage1_v1_1 as p

LAYERS = tuple(p.BASIS["linear_modules"])
LIMIT = p.GATE["elapsed_seconds_strict_max"]
FIXED = "fixed_hadamard_sign"  # Diagnostic only. Never included in p.ARMS or p.CONTROLS.
GIB = 2**30
PY_FILES = ("pilot_c_stage1_v1_1.py", "stage1_runtime_v1_1.py", "zoo_replay_c_v1_1.py", "stage1_c_v1_1.json")


def set_gpu():
    name = p.gpu_hardware_gate()
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cudnn.benchmark = False
    return name


def set_runtime(device):
    torch.set_num_threads(4 if device == "cpu" else 1)
    torch.use_deterministic_algorithms(True)
    p.package_check(p.CFG["packages"])


def teacher(base, device):
    # Import only the checked snapshot code. The synthetic package resolves its
    # relative imports without writing any Hugging Face dynamic-module cache.
    name = "_lpi420_pinned_lfm3"
    package = types.ModuleType(name)
    package.__path__ = [str(base)]
    sys.modules.setdefault(name, package)
    src = importlib.import_module(name + ".modeling_lfm3")
    # Keep the same stock torch convolution backend for all arms and replays.
    src.can_use_lfm3_conv = lambda _x, _w: False
    model, info = src.Lfm3ForCausalLM.from_pretrained(
        str(base), local_files_only=True, dtype=torch.bfloat16, device_map={"": device},
        attn_implementation="eager", output_loading_info=True)
    p.require(all(not info.get(k) for k in (
        "missing_keys", "unexpected_keys", "mismatched_keys", "error_msgs")),
        "LFM3 base did not load exactly")
    p.require(model.lm_head.weight is model.model.embed_tokens.weight, "LFM3 tied head drift")
    for layer in LAYERS:
        module = model.get_submodule(layer)
        p.require(isinstance(module, nn.Linear) and module.bias is None
                  and module.weight.shape == (2048, 7680), f"projection shape at {layer}")
    return model.eval()


class ExpandedLUT4(nn.Module):
    def __init__(self, expanded, signs, angles):
        super().__init__()
        self.weight = expanded.float()
        self.factors = (p.rotation_factors(self.weight, signs, angles)
                        if angles is not None else None)

    def forward(self, x):
        xf = x.float()
        if self.factors is not None:
            xf = p.apply_rotation(xf, self.factors)
        return F.linear(xf, self.weight).to(x.dtype)


class Projections:
    def __init__(self, model):
        self.model = model
        self.originals = [model.get_submodule(name) for name in LAYERS]
        self.signs = p.signs_for([m.in_features for m in self.originals])

    def split(self, vector):
        size = p.BASIS["angles_per_layer"]
        if vector is None:
            return [None] * len(LAYERS)
        p.require(len(vector) == len(LAYERS) * size and all(k in p.GRID for k in vector),
                  "invalid angle vector")
        return [vector[i:i + size] for i in range(0, len(vector), size)]

    def restore(self):
        for name, module in zip(LAYERS, self.originals):
            self.model.set_submodule(name, module)

    def pack(self, vector):
        state, ties = {}, 0
        for name, module, signs, angles in zip(LAYERS, self.originals, self.signs,
                                              self.split(vector)):
            chunks = []
            for w in module.weight.split(128):
                block = w.float() if angles is None else p.rotate(w.float(), signs, angles)
                packed, count = p.quantize(block)
                chunks.append(packed)
                ties += count
            codes, scales, tables = zip(*chunks)
            state[name + ".packed"] = torch.cat(codes)
            state[name + ".scales_f16"] = torch.cat(scales)
            state[name + ".lut_f16"] = tables[0].clone()
        return state, ties

    def implementation(self, state, vector, permuted=False, check_fiber=False):
        modules = []
        for name, signs, angles in zip(LAYERS, self.signs, self.split(vector)):
            q, scale, lut = tuple(state[name + suffix] for suffix in
                                  (".packed", ".scales_f16", ".lut_f16"))
            p.require(q.shape == (2048, 3840) and q.dtype == torch.uint8
                      and scale.shape == (2048, 120) and scale.dtype == torch.float16
                      and lut.shape == (16,) and lut.dtype == torch.float16, "packed layout drift")
            p.require(bool(torch.isfinite(scale).all() and (scale >= 0).all())
                      and p.bitwise(lut, lut.new_tensor(p.CFG["reference_lut4"]["levels"])),
                      "invalid frozen scale or table")
            packed = q, scale, lut
            use = p.relabel(*packed) if permuted else packed
            expanded = p.decode(*use)
            p.require(bool(torch.isfinite(expanded).all()), "nonfinite decoded weight")
            if check_fiber:
                other = p.relabel(*packed) if not permuted else packed
                p.require(p.bitwise(expanded, p.decode(*other)), f"S16 differs at {name}")
            modules.append(ExpandedLUT4(expanded, signs, angles))
        return modules

    def activate(self, modules):
        for path, module in zip(LAYERS, modules):
            self.model.set_submodule(path, module)


def tokenize(base, rows):
    tok = Tokenizer.from_file(str(base / "tokenizer.json"))
    data = tok.encode_batch([r.decode("utf8", errors="replace") for r in rows],
                            add_special_tokens=False)
    p.require(all(item.ids and len(item.ids) <= 512 for item in data), "invalid token sequence")
    return [item.ids for item in data]


def batches(model, tokens, device):
    size = p.CFG["evaluation"]["batch_size"]
    for start in range(0, len(tokens), size):
        group = tokens[start:start + size]
        length = max(map(len, group))
        context, labels, mask = [], [], []
        for row in group:
            pad = [model.config.pad_token_id] * (length - len(row))
            context.append([model.config.bos_token_id, *row[:-1], *pad])
            labels.append([*row, *pad])
            mask.append([True] * len(row) + [False] * len(pad))
        yield (torch.tensor(context, device=device), torch.tensor(labels, device=device),
               torch.tensor(mask, device=device))


def logits(model, ids, mask):
    return model(input_ids=ids, attention_mask=mask.long(), use_cache=False).logits[mask]


def references(model, batches_):
    return [logits(model, ids, mask).float().log_softmax(-1).cpu()
            for ids, _, mask in batches_]


def teacher_nll(batches_, reference, per_row):
    values = []
    for (_, labels, mask), lp in zip(batches_, reference, strict=True):
        loss = -lp.gather(-1, labels[mask].cpu().unsqueeze(-1)).squeeze(-1).double()
        p.require(bool(torch.isfinite(loss).all()), "nonfinite teacher loss")
        values.extend(loss.split(mask.sum(dim=1).tolist()))
    return [v.mean().item() for v in values] if per_row else torch.cat(values).mean().item()


def metrics(model, batches_, reference, per_row, capture=None, compare=None):
    totals, tokens = [], 0
    for (ids, labels, mask), lp in zip(batches_, reference, strict=True):
        out = logits(model, ids, mask)
        if capture is not None:
            capture.append(out.cpu())
        if compare is not None:
            p.require(p.bitwise(next(compare), out.cpu()), "S16 cold-reload logits differ")
        kl, nll = p.position_metrics(lp.to(ids.device), out, labels[mask])
        del out
        tokens += kl.numel()
        if per_row:
            lengths = mask.sum(dim=1).tolist()
            totals.extend(dict(kl=a.mean().item(), nll=b.mean().item())
                          for a, b in zip(kl.split(lengths), nll.split(lengths)))
        else:
            totals.append(kl.sum().item())
    return totals if per_row else math.fsum(totals) / tokens


def math_gate(projections, vector, probe):
    errors, orths, dense_fold_errors = [], [], []
    for module, signs, angles in zip(projections.originals, projections.signs,
                                     projections.split(vector)):
        w = module.weight[:32].float()
        x = probe[:, :w.shape[1]]
        rw = p.rotate(w, signs, angles)
        y = x @ w.T
        tx = p.rotate(x, signs, angles)
        errors.append((y - tx @ rw.T).abs().max().item() / max(1, y.abs().max().item()))
        orths.append(p.orthogonality(signs, angles))
        q, _ = p.quantize(rw)
        decoded = p.decode(*q).float()
        runtime = tx @ decoded.T
        folded = x @ p.rotate(decoded, signs, angles, inverse=True).T
        dense_fold_errors.append((runtime - folded).abs().max().item()
                                 / max(1, runtime.abs().max().item()))
    # This diagonal slice of SwiGLU is enough to test noncommutation with T.
    signs = projections.signs[0][:p.WIDTH]
    angles = projections.split(vector)[0]
    a, b = probe[:1, :p.WIDTH], probe[-1:, :p.WIDTH]
    post = p.rotate(F.silu(a) * b, signs, angles)
    pre = F.silu(p.rotate(a, signs, angles)) * p.rotate(b, signs, angles)
    commute = (post - pre).abs().max().item()
    p.require(commute > 0, "SwiGLU adjacent-weight fold counterexample failed")
    return dict(orthogonality_inf=max(orths), fp32_normalized_error=max(errors),
                dense_inverse_fold_normalized_error=max(dense_fold_errors),
                swiglu_noncommutation_max_abs=commute)


def bind_files():
    return {name: p.sha(p.HERE / name) for name in PY_FILES}


def validate_root(fresh=False):
    pinned = Path("[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-spheremap-rot-stage1-v1_1")
    p.require(p.ROOT == pinned and p.ROOT.resolve() == pinned, "unexpected output root")
    if fresh:
        p.require(not p.ROOT.exists(), f"output root already exists: {p.ROOT}")


def read_run():
    validate_root()
    frozen = json.loads((p.ROOT / "freeze.json").read_bytes())
    p.require(frozen["files"] == bind_files(), "frozen implementation drift")
    p.require(set(frozen["models"]) == set(p.ARMS), "missing or extra frozen model")
    for arm, expected in frozen["models"].items():
        p.require(p.sha(p.ROOT / (arm + ".safetensors")) == expected, "frozen model drift")
    p.require(p.sha(p.ROOT / "angles.json") == frozen["angles_sha256"], "frozen angles drift")
    p.require(p.sha(p.ROOT / (FIXED + ".safetensors")) == frozen["fixed_sha256"],
              "fixed diagnostic drift")
    return frozen, json.loads((p.ROOT / "angles.json").read_bytes())


def interleaved_timing(model, projections, states, angles, ids):
    """Same table decoder and compute dtype for all arms, then time online inference."""
    warmups = p.CFG["evaluation"]["timing_warmups_per_arm"]
    reps = p.CFG["evaluation"]["timing_iters_per_arm"]
    runtime = {a: projections.implementation(states[a], angles[a]) for a in p.ARMS}
    lengths = {k: {arm: [] for arm in p.ARMS} for k in ("forward_128", "cached_decode_1")}
    for mode, readings in lengths.items():
        caches = {}
        if mode == "cached_decode_1":
            for arm in p.ARMS:
                projections.activate(runtime[arm])
                caches[arm] = model(ids, use_cache=True, logits_to_keep=1).past_key_values
        for i in range(warmups + reps):
            for arm in p.ARMS[i % len(p.ARMS):] + p.ARMS[:i % len(p.ARMS)]:
                projections.activate(runtime[arm])
                torch.cuda.synchronize()
                start = time.perf_counter()
                if mode == "cached_decode_1":
                    model(ids[:, i % ids.shape[1]:i % ids.shape[1] + 1],
                          past_key_values=caches[arm], use_cache=True, logits_to_keep=1)
                else:
                    model(ids, use_cache=False)
                torch.cuda.synchronize()
                if i >= warmups:
                    readings[arm].append(time.perf_counter() - start)
    projections.restore()
    medians = {k: {a: statistics.median(v) for a, v in samples.items()}
               for k, samples in lengths.items()}
    return dict(samples=lengths, medians_seconds=medians,
                forward_throughput_ratio={a: medians["forward_128"]["unrotated_lut4"]
                                          / medians["forward_128"][a] for a in p.ARMS[:2]},
                cached_decode_overhead_ratio={a: medians["cached_decode_1"][a]
                                              / medians["cached_decode_1"]["unrotated_lut4"]
                                              for a in p.ARMS[:2]})


@torch.inference_mode()
def run_study(name, device):
    validate_root()
    gpu_name = set_gpu() if device == "cuda" else None
    set_runtime(device)
    frozen, angles = read_run()
    if device == "cuda":
        p.require(gpu_name == frozen["gpu"], "study hardware differs from freeze")
        torch.cuda.reset_peak_memory_stats()
    base = p.model_pins(full=True)
    rows = p.study_rows(name)
    model = teacher(base, device)
    projections = Projections(model)
    token_rows = tokenize(base, rows)
    tests = list(batches(model, token_rows, device))
    refs = references(model, tests)
    scores = {}
    angles[FIXED] = frozen["fixed_angles"]
    for arm in (*p.ARMS, FIXED):
        path = p.ROOT / (arm + ".safetensors")
        state = load_file(str(path), device=device)
        projections.activate(projections.implementation(state, angles[arm], check_fiber=True))
        original = []
        scores[arm] = metrics(model, tests, refs, per_row=True, capture=original)
        projections.restore()
        del state
        # Reopen the serialized codes for a second, independently labeled decode.
        state = load_file(str(path), device=device)
        projections.activate(projections.implementation(state, angles[arm], permuted=True))
        repeated = metrics(model, tests, refs, per_row=True, compare=iter(original))
        p.require(p.canonical(scores[arm]) == p.canonical(repeated),
                  f"S16 cold-reload KL/NLL failed: {name}/{arm}")
        del original
        projections.restore()
        del state
    per_row = [dict(index=i, tokens=len(tokens), arms={a: scores[a][j] for a in p.ARMS})
               for j, (i, tokens) in enumerate(zip(p.CFG["studies"][name]["indices"], token_rows))]
    result = dict(name=name, lock=p.CFG["studies"][name]["lock"], rows=per_row,
                  freeze_sha256=p.sha(p.ROOT / "freeze.json"), s16_max_abs_diff=0.0,
                  bitwise_cold_reload=True, device=device,
                  fixed_hadamard_sign=scores[FIXED], teacher_nll=teacher_nll(tests, refs, True),
                  s16_all_rows=dict(decode=0.0, logits=0.0, kl=0.0, nll=0.0))
    if device == "cuda":
        result["peak_reserved_gib"] = torch.cuda.max_memory_reserved() / GIB
    elif (p.ROOT / (name + ".json")).exists():
        gpu = json.loads((p.ROOT / (name + ".json")).read_bytes())
        p.require(gpu["freeze_sha256"] == result["freeze_sha256"]
                  and [r["tokens"] for r in gpu["rows"]] == [r["tokens"] for r in per_row],
                  "CPU/GPU receipt binding drift")
        result["cpu_gpu_max_abs"] = {k: max(abs(a["arms"][arm][k] - b["arms"][arm][k])
                                               for a, b in zip(per_row, gpu["rows"], strict=True)
                                               for arm in p.ARMS) for k in ("kl", "nll")}
    return result


@torch.inference_mode()
def run_stage():
    from zoo_replay_c_v1_1 import evaluate_studies, resource_checks

    validate_root(fresh=True)
    start = time.monotonic()
    gpu = set_gpu()
    print(f"Stage 1 GPU: {gpu}", file=sys.stderr, flush=True)
    set_runtime("cuda")
    calibration, input_receipt = p.load_inputs()
    base = p.model_pins(full=True)
    p.ROOT.mkdir()
    torch.cuda.reset_peak_memory_stats()

    def time_left():
        return LIMIT - (time.monotonic() - start)

    try:
        model = teacher(base, "cuda")
        for name, param in model.named_parameters():
            finite = all(bool(torch.isfinite(chunk).all()) for chunk in param.flatten().split(2**20))
            p.require(finite, f"nonfinite teacher parameter: {name}")
        projections = Projections(model)
        tokens = tokenize(base, calibration)
        cal = list(batches(model, tokens, "cuda"))
        refs = references(model, cal)
        initial = [p.CFG["search"]["initial_coordinate"]] * (len(LAYERS)
                                                           * p.BASIS["angles_per_layer"])

        calls = 0

        def score(value):
            nonlocal calls
            p.require(time_left() > 0, "elapsed limit exceeded during search")
            state, _ = projections.pack(value)
            projections.activate(projections.implementation(state, value))
            try:
                result = metrics(model, cal, refs, per_row=False)
                p.require(torch.cuda.max_memory_reserved() / GIB <= p.GATE["peak_reserved_gib_max"],
                          "peak reserved VRAM exceeded during search")
                calls += 1
                if calls == 1 or calls % 10 == 0 or calls == 65:
                    print(f"Calibration sweeps {calls}, elapsed {LIMIT-time_left():.2f}s",
                          file=sys.stderr, flush=True)
                return result
            finally:
                projections.restore()

        champions, traces = p.search(initial, score, p.CFG["search"]["proposals_per_rotated_arm"])
        champions["unrotated_lut4"] = None
        states, ties, model_sums = {}, {}, {}
        for arm, vector in champions.items():
            states[arm], ties[arm] = projections.pack(vector)
            path = p.ROOT / (arm + ".safetensors")
            save_file({k: t.cpu() for k, t in states[arm].items()}, str(path))
            model_sums[arm] = p.sha(path)
        p.emit(p.ROOT / "angles.json", champions)
        baseline = "unrotated_lut4"
        projections.activate(projections.implementation(states[baseline], champions[baseline]))
        baseline_kl = metrics(model, cal, refs, per_row=False)
        projections.restore()
        p.emit(p.ROOT / "search.json", dict(traces=traces, final_midpoint_ties=ties,
                                            teacher_calibration_nll=teacher_nll(cal, refs, False),
                                            unrotated_calibration_kl=baseline_kl))
        del refs, cal
        gen = torch.Generator(device="cpu").manual_seed(p.CFG["search"]["seed"])
        probe = torch.randn((6, 7680), generator=gen).to("cuda")
        checks = {arm: math_gate(projections, vector, probe) for arm, vector in champions.items()
                  if vector is not None}
        timing_tokens = [model.config.bos_token_id] + [k for row in tokens for k in row][:127]
        p.require(len(timing_tokens) == 128, "timing input too short")
        timing = interleaved_timing(model, projections, states, champions,
                                    torch.tensor([timing_tokens], device="cuda"))
        # Save the shared initial condition after the three-arm timing experiment.
        fixed, fixed_ties = projections.pack(initial)
        fixed_path = p.ROOT / (FIXED + ".safetensors")
        save_file({k: t.cpu() for k, t in fixed.items()}, str(fixed_path))
        del fixed
        peak = torch.cuda.max_memory_reserved() / GIB
        frozen = dict(files=bind_files(), inputs=input_receipt, models=model_sums, gpu=gpu,
                      fixed_sha256=p.sha(fixed_path), fixed_angles=initial, fixed_ties=fixed_ties,
                      angles_sha256=p.sha(p.ROOT / "angles.json"),
                      search_sha256=p.sha(p.ROOT / "search.json"), basis_checks=checks,
                      timing=timing, stage_peak_reserved_gib=peak,
                      finite_teacher_parameters=True,
                      fiber_fixture=p.fiber_checks())
        p.emit(p.ROOT / "freeze.json", frozen)
        del model, projections, states
        gc.collect()  # Release cyclic module references before starting fresh GPU studies.
        torch.cuda.empty_cache()
        reports = {}
        for name in p.CFG["studies"]:
            p.require(time_left() > 0, "elapsed limit exceeded before study")
            raw = subprocess.check_output(
                [sys.executable, "-I", "-B", str(p.HERE / "pilot_c_stage1_v1_1.py"),
                 "--study", name, "--study-device", "cuda"],
                env=os.environ.copy(), timeout=time_left())
            reports[name] = json.loads(raw)
            p.emit(p.ROOT / (name + ".json"), reports[name])
        result = evaluate_studies(reports)
        peak = max(peak, *(r["peak_reserved_gib"] for r in reports.values()))
        seconds = time.monotonic() - start
        checks = resource_checks(frozen, reports, peak, seconds)
        decision = dict(**result, checks=checks, gpu=gpu, peak_reserved_gib=peak, seconds=seconds,
                        receipts={name: p.sha(p.ROOT / (name + ".json")) for name in reports},
                        freeze_sha256=p.sha(p.ROOT / "freeze.json"))
        decision["outcome"] = ("REVIEW_FOR_PROMOTION" if result["evidence_pass"]
                               and all(checks.values()) else "KILL")
        p.emit(p.ROOT / "decision.json", decision)
        return decision
    except Exception as exc:
        p.emit(p.ROOT / "decision.json", dict(outcome="KILL", error=f"{type(exc).__name__}: {exc}",
                                             gpu=gpu, seconds=time.monotonic() - start,
                                             peak_reserved_gib=torch.cuda.max_memory_reserved() / GIB))
        raise

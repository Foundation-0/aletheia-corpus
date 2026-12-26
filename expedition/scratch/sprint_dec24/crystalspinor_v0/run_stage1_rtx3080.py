#!/usr/bin/env python3
"""Single guarded Stage-1 run. The render command collects post-process teardown."""
from __future__ import annotations

import argparse
from contextlib import contextmanager
from dataclasses import dataclass
import csv
import gc
import hashlib
import json
import math
import os
from pathlib import Path
import signal
import statistics
import subprocess
import sys
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

import crystalspinor_model as csm

ARMS = {
    "A1": "CrystalSpinor-0",
    "A2": "Local-LLG",
    "A3": "Looped-TF + RoPE",
    "A4": "gamma=0 (Lyapunov match tested)",
}
SEEDS = (0, 1, 2)
STEPS = {"T1": 600, "T2": 300, "T3": 350}
MODES = ("fp32", "q115_nearest", "q115_truncate", "w4a8")
BATCH = 32
LSB = 2 ** -15
TRAIN_SECONDS = 430
WORK_SECONDS = 705
VRAM_BYTES = int(6.8 * 2**30)
VERDICT = HERE / "STAGE1_VERDICT.json"

MOVING_FIELD = (
    "zero_precession_moving_field. At gamma=0 and alpha=1, any differentiable "
    "sphere trajectory is a solution under H(t)=s′(t), since s′ is tangent. "
    "A4 isolates the contribution of nonzero precession to dynamic-field phase "
    "mixing at matched measured contraction. The comparison requires a verified match."
)


def atomic_json(path, data):
    temp = path.with_suffix(".tmp")
    with temp.open("w") as handle:
        json.dump(data, handle, indent=2, allow_nan=False)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    temp.replace(path)


def finite(value):
    return value if math.isfinite(value) else None


class TFBlock(nn.Module):
    def __init__(self):
        super().__init__()
        self.norm1 = nn.RMSNorm(192, eps=1e-6)
        self.norm2 = nn.RMSNorm(192, eps=1e-6)
        self.qkv = nn.Linear(192, 576, bias=False)
        self.attn = nn.Linear(192, 192, bias=False)
        self.up = nn.Linear(192, 732, bias=False)
        self.down = nn.Linear(366, 192, bias=False)

    def forward(self, state, cos, sin, observe):
        batch, length, _ = state.shape
        q, k, v = self.qkv(observe("norm_attention", self.norm1(state))).reshape(
            batch, length, 3, 4, 48
        ).permute(2, 0, 3, 1, 4).unbind()
        def rotary(x):
            even, odd = x[..., ::2], x[..., 1::2]
            c, s = cos.to(x.dtype), sin.to(x.dtype)
            return torch.stack((even * c - odd * s, odd * c + even * s), dim=-1).flatten(-2)
        q = observe("rope_q", rotary(q))
        k = observe("rope_k", rotary(k))
        h = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        h = observe("attention", h.transpose(1, 2).reshape(batch, length, 192))
        state = observe("attention_residual", state + self.attn(h))
        a, b = self.up(observe("norm_mixer", self.norm2(state))).chunk(2, dim=-1)
        return observe("workspace", state + self.down(observe("swiglu", F.silu(a) * b)))


class LoopedTF(nn.Module):
    def __init__(self):
        super().__init__()
        self.token_embed = nn.Embedding(256, 192)
        self.blocks = nn.ModuleList([TFBlock(), TFBlock()])
        self.norm = nn.RMSNorm(192, eps=1e-6)
        self.head = nn.Linear(192, 256, bias=False)
        angle = torch.arange(512)[:, None] * (10000 ** (-torch.arange(24) / 24))
        self.register_buffer("cos", angle.cos(), persistent=False)
        self.register_buffer("sin", angle.sin(), persistent=False)

    def embed_on_sphere(self, ids):
        return csm.observe_activation("embedding", self.token_embed(ids))

    def workspace_step(self, state, anchor):
        length = state.shape[1]
        for block in self.blocks:
            state = block(state, self.cos[:length], self.sin[:length], csm.observe_activation)
        return state, ()

    def readout_logits(self, state):
        hidden = csm.observe_activation("exit", self.norm(state))
        return self.head(hidden), hidden


def model_for(arm):
    if arm == "A3":
        return LoopedTF()
    cfg = {
        "A1": {},
        "A2": {"enable_ewald": False, "ffn_spins": 270},
        "A4": {"enable_precession": False, "ffn_spins": 141},
    }[arm]
    return csm.CrystalSpinorModel(csm.CrystalSpinorConfig(**cfg))


def arm_counts():
    counts = {arm: sum(p.numel() for p in model_for(arm).parameters()) for arm in ARMS}
    if counts["A1"] != 815304 or (max(counts.values()) - min(counts.values())) >= 0.006 * counts["A1"]:
        raise ValueError(f"Parameter match failed: {counts}")
    return counts


def sha_bytes(contents):
    return hashlib.sha256(contents).hexdigest()


def corpus():
    cache = Path.home() / ".cache/huggingface/s49b_eval"
    val_path = cache / "wikitext2_val.txt"
    test_path = cache / "wikitext2_test.txt"
    val_bytes, test_bytes = val_path.read_bytes(), test_path.read_bytes()
    split = test_bytes.index(b"\n", len(test_bytes) - 131072) + 1
    train, evaluation = val_bytes + b"\n" + test_bytes[:split], test_bytes[split:]
    info = {
        "name": "WikiText-2 cached UTF-8, custom contiguous byte split",
        "sources": {str(val_path): sha_bytes(val_bytes), str(test_path): sha_bytes(test_bytes)},
        "split_test_at_byte": split,
        "train_bytes": len(train), "train_sha256": sha_bytes(train),
        "heldout_bytes": len(evaluation), "heldout_sha256": sha_bytes(evaluation),
    }
    return np.frombuffer(train, dtype=np.uint8), np.frombuffer(evaluation, dtype=np.uint8), info


def generator(task, seed, sample):
    return np.random.default_rng(np.random.SeedSequence([20261225, int(task[1]), seed, sample]))


def lm_batch(stream, rng, batch, length):
    offsets = rng.integers(0, len(stream) - length, batch)
    strip = stream[offsets[:, None] + np.arange(length + 1)]
    return strip[:, :-1], strip[:, 1:], None


def recall_batch(rng, batch, length, needles, decoy=False):
    innovations = rng.integers(0, 32, (batch, length))
    x = 32 + np.cumsum(innovations, axis=-1) % 32
    keys = np.stack([rng.choice(16, size=needles, replace=False) for _ in range(batch)])
    values = rng.integers(0, 16, (batch, needles))
    positions = np.sort(np.stack([rng.choice(np.arange(8, 41, 4), size=needles, replace=False)
                                  for _ in range(batch)]), axis=1)
    which = rng.integers(0, needles, batch)
    rows = np.arange(batch)
    x[rows[:, None], positions] = 80 + keys
    x[rows[:, None], positions + 1] = 96 + values
    # The query marker distinguishes reads from writes. Score only the value.
    x[:, length - 9] = 112
    x[:, length - 8] = 80 + keys[rows, which]
    target = values[rows, which].copy()
    if decoy:
        # Permute entire distractor and record prefixes, then rekey the queried
        # record, preserving the original query and its now-independent target.
        donors = np.roll(rows, 1)
        x[:, :48] = x[donors, :48]
        for row, donor in zip(rows, donors):
            queried_key = keys[row, which[row]]
            present = np.flatnonzero(keys[donor] == queried_key)
            chosen = present[0] if present.size else which[donor]
            x[row, positions[donor, chosen]] = 80 + queried_key
    return x, target + 96, length - 8


def math_batch(rng, batch, depths):
    # Binary prefix expressions on a comb tree, with independent left/right
    # order. Padding precedes the answer marker and cannot expose the label.
    x = np.full((batch, 32), 127, dtype=np.int64)
    targets = np.empty(batch, dtype=np.int64)
    for i in range(batch):
        parity = i % 2
        modulus = 2 if parity else 5
        depth = int(rng.integers(depths[0], depths[1] + 1))
        value = int(rng.integers(modulus))
        expr = [120 + value]
        for _ in range(depth):
            leaf = int(rng.integers(modulus))
            multiply = int(rng.integers(2)) if not parity else 0
            other = [120 + leaf]
            args = expr + other if rng.integers(2) else other + expr
            expr = [114 if parity else 115 + multiply] + args
            value = (value * leaf if multiply else value + leaf) % modulus
        x[i, :len(expr)] = expr
        x[i, -1] = 118 if parity else 119
        targets[i] = 120 + value
    return x, targets, 31


def move(batch, device):
    x, y, pos = batch
    return (torch.as_tensor(x.copy(), dtype=torch.long, device=device),
            torch.as_tensor(y.copy(), dtype=torch.long, device=device), pos)


def mixed_linear(module, x):
    with torch.autocast("cuda", torch.bfloat16):
        return F.linear(x, module.weight, module.bias).float()


def weights_quant(x, mode):
    if mode == "w4a8" and x.ndim >= 2:
        if x.ndim != 2:
            return x
        width = x.shape[-1]
        grouped = F.pad(x, (0, (-width) % 128)).reshape(x.shape[0], -1, 128)
        scale = grouped.abs().amax(-1, keepdim=True).clamp_min(1e-20) / 7
        return ((grouped / scale).round().clamp(-7, 7) * scale).flatten(1)[:, :width]
    if mode == "w4a8":
        return x  # Biases, RMS gains and scalar controls retain FP32.
    scale = (x.abs().amax().clamp_min(2 ** -30) / (1 - LSB)).log2().ceil().exp2()
    return q115(x / scale, mode) * scale


def q115(x, mode):
    y = x * 32768.0
    y = y.trunc() if mode == "q115_truncate" else y.round()
    return y.clamp(-32768, 32767) * LSB


class ActivationAudit:
    def __init__(self, mode, probe=False):
        self.mode = mode
        self.probe = probe
        self.residuals, self.clips, self.crest, self.poles, self.rates = [], [], [], [], []
        self.samples = 0
        self.maxima = []
        self.histogram = []
        self.scale = None
        self.selected_batch = True

    def __call__(self, name, x):
        if name == "pcs_contraction":
            if self.probe and self.selected_batch:
                flat = x.flatten()
                self.rates.append(flat[::max(1, flat.numel() // 64)][:64])
            return x
        sphere = name.startswith("sphere_")
        if self.mode == "fp32":
            if sphere and self.probe and self.selected_batch:
                crest = csm.compute_s_act(x).flatten()
                self.crest.append(crest.amax())
                self.histogram.append(crest[::max(1, crest.numel() // 64)][:64])
            return x
        if self.mode == "w4a8":
            self.scale = x.abs().amax().clamp_min(1e-20) / 127
            result = (x / self.scale).round().clamp(-127, 127) * self.scale
            error = (x - result).abs() / self.scale
        else:
            result = q115(x, self.mode)
            error = (x - result).abs() / LSB
        if self.probe and self.selected_batch:
            flat = error.flatten()
            self.maxima.append(flat.amax())
            self.residuals.append(flat[::max(1, flat.numel() // 64)][:64])
            self.samples += flat.numel()
            if self.mode.startswith("q115"):
                self.clips.append(((x < -1.0) | (x > 1.0 - LSB)).sum())
                if sphere:
                    self.poles.append(torch.stack((((x < -1.0) | (x > 1.0 - LSB)).sum(),
                                                   x.new_tensor(x.numel()))))
        return result

    def report(self):
        out = {}
        if self.residuals:
            residuals = torch.cat(self.residuals)
            out.update(max_residual_lsb=finite(torch.stack(self.maxima).amax().item()),
                       median_residual_lsb=finite(residuals.median().item()),
                       sampled_residuals=residuals.numel(), observed_values=self.samples,
                       half_lsb=0.5)
        if self.clips:
            out["clip_fraction"] = torch.stack(self.clips).sum().item() / self.samples
        if self.poles:
            clipped, total = torch.stack(self.poles).sum(0).tolist()
            out["sphere_clip_fraction"] = clipped / total
        if self.crest:
            out["s_act_max"] = finite(torch.stack(self.crest).amax().item())
            out["s_act_histogram"] = torch.histogram(torch.cat(self.histogram).cpu(),
                                                    bins=torch.tensor([0., 1.4, 1.6, 1.7, 1.7321, 10.])).hist.tolist()
        if self.rates:
            out["sticking_floor"] = sticking_floor(torch.cat(self.rates))
        return out


def sticking_floor(rates):
    r = rates.double()
    r = r[torch.isfinite(r) & (r >= 0) & (r < 1)]
    radii = (0.5 / (1 - r)).floor()
    # One signed code approaching zero is enough to falsify the scalar null.
    codes = torch.tensor([1, 2, 4, 8, 16, 32, 64], dtype=r.dtype, device=r.device)
    real = r[:, None] * codes
    fixed_even = (real.round() == codes).sum(0).tolist()
    fixed_trunc = (real.trunc() == codes).sum(0).tolist()
    return {"rates": r.numel(), "radii_lsb_max": radii.max().item() if r.numel() else None,
            "radii_lsb_median": radii.median().item() if r.numel() else None, "codes": codes.tolist(),
            "fixed_round_half_even": fixed_even, "fixed_truncate": fixed_trunc,
            "any_scalar_sticking": any(fixed_even) if r.numel() else None}


@contextmanager
def evaluation_mode(model, mode, audit):
    token = csm.activation_observer.set(audit)
    hooks = []
    original = []
    try:
        for module in model.modules():
            if isinstance(module, nn.Linear):
                module.forward = nn.Linear.forward.__get__(module)
                if mode != "fp32":
                    hooks.append(module.register_forward_pre_hook(
                        lambda _module, args: (audit("linear_input", args[0]),)))
                    if not (isinstance(model, LoopedTF) and module is model.head):
                        hooks.append(module.register_forward_hook(
                            lambda _module, _args, out: audit("linear_output", out)))
        if mode != "fp32":
            for parameter in model.parameters():
                original.append((parameter, parameter.data))
                parameter.data = weights_quant(parameter.data, mode)
        yield
    finally:
        for parameter, data in original:
            parameter.data = data
        for hook in hooks:
            hook.remove()
        if next(model.parameters()).is_cuda:
            for module in model.modules():
                if isinstance(module, nn.Linear):
                    module.forward = mixed_linear.__get__(module)
        csm.activation_observer.reset(token)


def readout(model, state, pos, audit=None):
    state = state if pos is None else state[:, pos:pos + 1]
    if audit is not None and audit.mode != "fp32" and isinstance(model, csm.CrystalSpinorModel):
        hidden = audit("sphere_exit", model.exit_head(state))
        weight = csm.project_unit_sphere(model.lm_head_weight)
        if audit.mode == "w4a8":
            weight = weights_quant(weight, audit.mode)
        else:
            weight = q115(weight, audit.mode)
        logits = F.linear(hidden, weight) * (model.cfg.logit_scale / math.sqrt(model.cfg.n_spins))
    else:
        logits, _ = model.readout_logits(state)
    return logits if pos is None else logits[:, 0]


def states(model, x, depth):
    anchor = model.embed_on_sphere(x)
    state = anchor
    for k in range(1, depth + 1):
        state, _ = model.workspace_step(state, anchor)
        yield k, state


def tallies(logits, target, task, groups=None):
    logits = logits.float().reshape(-1, 256)
    target = target.flatten()
    if not torch.isfinite(logits).all().item():
        return {"nonfinite": True}
    if task == "T2":
        logits, target = logits[:, 96:112], target - 96
    if task == "T3":
        logits, target = logits[:, 120:125], target - 120
        # Parity is a binary subtask.
        logits = logits.masked_fill(groups[:, None] & (torch.arange(5, device=logits.device) >= 2), -torch.inf)
    loss = F.cross_entropy(logits, target, reduction="sum").item()
    hit = logits.argmax(dim=-1) == target
    result = {"count": target.numel(), "sum_nll": loss, "correct": int(hit.sum().item())}
    if task == "T3":
        result["parity_correct"] = int((hit & groups).sum().item())
        result["parity_count"] = int(groups.sum().item())
        result["mod5_correct"] = result["correct"] - result["parity_correct"]
    return result


def combine(measures, task):
    if any("nonfinite" in measure for measure in measures):
        return {"nonfinite": True}
    first = measures[0]
    result = {key: sum(m[key] for m in measures) for key in first}
    count = result["count"]
    result["bpb" if task == "T1" else "loss_nats"] = result["sum_nll"] / (count * (math.log(2) if task == "T1" else 1))
    if task != "T1":
        result["accuracy_pct"] = result["correct"] * 100 / count
    if task == "T3":
        result["parity_accuracy_pct"] = result["parity_correct"] * 100 / result["parity_count"]
        result["mod5_accuracy_pct"] = result["mod5_correct"] * 100 / (count - result["parity_count"])
    return result


@dataclass
class Run:
    model: nn.Module
    optimizer: torch.optim.Optimizer
    data: dict


def train_step(run, task, seed, train):
    index = run.data["steps"]
    rng = generator(task, seed, index)
    model, opt = run.model, run.optimizer
    if task == "T1":
        batch = lm_batch(train, rng, BATCH, 128)
    elif task == "T2":
        batch = recall_batch(rng, BATCH, 128, (1, 4, 8)[index % 3])
    else:
        batch = math_batch(rng, BATCH, (1, 4))
    x, y, pos = move(batch, next(model.parameters()).device)
    start = time.monotonic()
    opt.param_groups[0]["lr"] = 3e-3 * (1 + math.cos(math.pi * index / STEPS[task])) / 2
    opt.zero_grad(set_to_none=True)
    with torch.autocast("cuda", dtype=torch.bfloat16, enabled=x.is_cuda and isinstance(model, LoopedTF)):
        for _, state in states(model, x, 4):
            pass
        logits = readout(model, state, pos)
        if task == "T2":
            logits, y = logits[:, 96:112], y - 96
        if task == "T3":
            logits, y = logits[:, 120:125], y - 120
            logits = logits.masked_fill((x[:, -1:] == 118) & (torch.arange(5, device=x.device) >= 2), -torch.inf)
        loss = F.cross_entropy(logits.float().reshape(-1, logits.shape[-1]), y.flatten())
    loss.backward()
    norm = nn.utils.clip_grad_norm_(model.parameters(), 1)
    if not torch.isfinite(norm).item():
        raise FloatingPointError(f"Nonfinite gradient at {task}, seed {seed}, step {index}")
    opt.step()
    opt.zero_grad(set_to_none=True)
    if x.is_cuda:
        torch.cuda.synchronize()
    run.data["steps"] += 1
    run.data["train_s"] += time.monotonic() - start
    run.data["tokens"] += x.numel()
    run.data["last_train_loss"] = loss.item()


def eval_cases(task, seed, heldout):
    if task == "T1":
        for length, depth in ((128, 4), (256, 4), (512, 8)):
            yield str(length), lm_batch(heldout, generator(task, seed, 10001), 8, length), (depth,)
    elif task == "T2":
        for needles in (1, 4, 8):
            yield f"recall_{needles}", recall_batch(generator(task, seed, 10001 + needles),
                                                     32, 512, needles), (4,)
        yield "decoy_1", recall_batch(generator(task, seed, 10002), 32, 512, 1, decoy=True), (4,)
    else:
        yield "id", math_batch(generator(task, seed, 10001), 64, (1, 4)), (4, 8, 12)
        yield "ood", math_batch(generator(task, seed, 10002), 64, (5, 8)), (1, 4, 8, 12)
        yield "shortcut_depth4", math_batch(generator(task, seed, 10003), 64, (4, 4)), (1,)


@torch.inference_mode()
def evaluate(run, task, seed, mode, heldout):
    result = {}
    audit = ActivationAudit(mode, probe=True)
    model = run.model
    start = time.monotonic()
    with evaluation_mode(model, mode, audit):
        for case, (x, y, pos), depths in eval_cases(task, seed, heldout):
            measures = {depth: [] for depth in depths}
            for offset in range(0, len(x), 8 if task != "T3" else 32):
                batch = 8 if task != "T3" else 32
                ids, target, _ = move((x[offset:offset + batch], y[offset:offset + batch], pos),
                                      next(model.parameters()).device)
                audit.selected_batch = offset == 0
                for k, state in states(model, ids, max(depths)):
                    if k in measures:
                        groups = ids[:, -1] == 118 if task == "T3" else None
                        measures[k].append(tallies(readout(model, state, pos, audit), target, task, groups))
            result[case] = {str(k): combine(part, task) for k, part in measures.items()}
        result["activation_audit"] = audit.report()
    run.data["eval"][mode] = result
    run.data["eval_s"] += time.monotonic() - start


@torch.inference_mode()
def recovery(model, ids):
    anchor = model.embed_on_sphere(ids)
    state = anchor
    for _ in range(4):
        state, _ = model.workspace_step(state, anchor)
    at_four = state
    v = state.reshape(*state.shape[:-1], -1, 3)
    index = torch.arange(v.numel(), device=v.device, dtype=v.dtype).reshape_as(v)
    direction = torch.sin(index * 0.732)
    unit = F.normalize(direction - (direction * v).sum(-1, keepdim=True) * v, dim=-1)
    kicked = (math.cos(.01) * v + math.sin(.01) * unit).reshape_as(state)
    norm4 = torch.linalg.vector_norm(state - kicked)
    kicks, distances = [], []
    for _ in range(8):
        state, _ = model.workspace_step(state, anchor)
        kicked, _ = model.workspace_step(kicked, anchor)
        kicks.append(torch.linalg.vector_norm(state - kicked))
        distances.append(torch.linalg.vector_norm(state - at_four))
    ratios = (torch.stack(kicks) / norm4).tolist()
    distance = torch.stack(distances).tolist()
    rate = math.log(max(ratios[3], 1e-30)) / 4 if math.isfinite(ratios[3]) else None
    return {"lambda_4_to_8": rate, "kick_ratios_k5_to_k12": list(map(finite, ratios)),
            "distance_from_s4_k5_to_k12": list(map(finite, distance))}


def fit_input(task, seed, heldout, sample):
    rng = generator(task, seed, sample)
    if task == "T1":
        return lm_batch(heldout, rng, 2, 128)
    if task == "T2":
        return recall_batch(rng, 2, 128, 4)
    return math_batch(rng, 4, (5, 8))


@torch.inference_mode()
def calibrate(a1, a4, task, seed, heldout):
    device = next(a1.model.parameters()).device
    fit_ids = move(fit_input(task, seed, heldout, 20001), device)[0]
    test_ids = move(fit_input(task, seed, heldout, 20002), device)[0]
    for run in (a1, a4):
        for module in run.model.modules():
            if isinstance(module, nn.Linear):
                module.forward = nn.Linear.forward.__get__(module)
    target = recovery(a1.model, fit_ids)["lambda_4_to_8"]
    grid = []
    for scale in (0.5, 0.75, 1.0, 1.25, 1.5, 2.0, 3.0):
        a4.model.cfg.dt = 0.5 * scale
        rate = recovery(a4.model, fit_ids)["lambda_4_to_8"]
        grid.append({"dt": a4.model.cfg.dt, "lambda": rate})
    candidates = [entry for entry in grid if entry["lambda"] is not None and target is not None]
    a4.model.cfg.dt = min(candidates, key=lambda g: abs(g["lambda"] - target))["dt"] if candidates else 0.5
    actual = []
    for run in (a1, a4):
        rec = recovery(run.model, test_ids)
        rate = rec["lambda_4_to_8"]
        actual.append(rate)
        cfg = run.model.cfg
        dt = cfg.dt
        rec["dt"] = dt
        if task == "T3":
            rotation = run.model.exit_head.rotation_matrix().double()
            rec["exit_kappa_max"] = finite(torch.linalg.cond(rotation).amax().item())
            try:
                cfg.dt = 2.5 * dt
                for _, state in states(run.model, test_ids, 12):
                    pass
                rec["cfl_2p5_finite"] = bool(torch.isfinite(readout(run.model, state, -2)).all().item())
            finally:
                cfg.dt = dt
        run.data["recovery"] = rec
    delta = abs(actual[1] - actual[0]) if None not in actual else None
    a4.data["calibration"] = {"target_fit": target, "grid": grid, "heldout_delta": delta,
                              "matched": delta is not None and delta <= 0.02 and max(actual) < 0}


class NVMLSampler:
    def __init__(self):
        self.samples = []
        self.process = subprocess.Popen(
            ["nvidia-smi", "--query-gpu=power.draw,memory.used", "--format=csv,noheader,nounits", "-i", "0", "-lms", "500"],
            stdout=subprocess.PIPE, text=True,
        )
        self.thread = threading.Thread(target=self.capture, daemon=True)
        self.thread.start()

    def capture(self):
        for row in csv.reader(self.process.stdout):
            if len(row) != 2:
                continue
            try:
                memory = int(row[1])
                power = float(row[0])
            except ValueError:
                continue
            self.samples.append((time.monotonic(), power, memory))

    def finish(self):
        self.process.terminate()
        self.thread.join(timeout=2)
        self.process.wait(timeout=3)
        self.process.stdout.close()
        points = self.samples.copy()
        if len(points) < 2:
            return {"method": "nvidia-smi/NVML, 500 ms", "samples": len(points)}
        energy = sum((t1 - t0) * (w0 + w1) / 2 for (t0, w0, _), (t1, w1, _) in zip(points, points[1:]))
        span = points[-1][0] - points[0][0]
        return {"method": "nvidia-smi/NVML, 500 ms trapezoidal gross board energy",
                "samples": len(points), "span_s": span, "joules": energy, "mean_w": energy / span,
                "peak_w": max(row[1] for row in points), "peak_vram_mib": max(row[2] for row in points)}


def gpu_snapshot():
    gpu = subprocess.check_output(
        ["nvidia-smi", "-i", "0", "--query-gpu=name,memory.total,memory.used,power.draw,uuid", "--format=csv,noheader,nounits"],
        text=True, timeout=5)
    apps = subprocess.check_output(
        ["nvidia-smi", "-i", "0", "--query-compute-apps=pid", "--format=csv,noheader,nounits"],
        text=True, timeout=5)
    name, total, used, power, uuid = (part.strip() for part in next(csv.reader([gpu])))
    return {"name": name, "total_mib": int(total), "used_mib": int(used), "power_w": finite(float(power)),
            "uuid": uuid, "compute_pids": [int(line) for line in apps.splitlines() if line.strip()]}


def new_runs(rows):
    runs = {}
    for task in STEPS:
        for seed in SEEDS:
            for arm in ARMS:
                torch.random.default_generator.manual_seed(seed)
                model = model_for(arm).cuda()
                if not isinstance(model, LoopedTF):
                    for module in model.modules():
                        if isinstance(module, nn.Linear):
                            module.forward = mixed_linear.__get__(module)
                opt = torch.optim.AdamW(model.parameters(), weight_decay=.01, lr=.003, fused=True)
                data = {"task": task, "seed": seed, "arm": arm, "steps": 0, "planned": STEPS[task],
                        "train_s": 0., "eval_s": 0., "tokens": 0, "eval": {}}
                rows.append(data)
                runs[task, seed, arm] = Run(model, opt, data)
    return runs


def execute(runs, payload, train, heldout, clock):
    # Each complete sweep advances all arms and seeds equally on each task.
    for step in range(max(STEPS.values())):
        for task, limit in STEPS.items():
            if step >= limit:
                continue
            for seed in SEEDS:
                for arm in ARMS:
                    train_step(runs[task, seed, arm], task, seed, train)
            if step == 0 or (step + 1) % 10 == 0:
                print(f"{task} completed matched step {step + 1}/{limit} at {clock():.1f}s", flush=True)
            if clock() >= TRAIN_SECONDS or torch.cuda.max_memory_reserved() >= VRAM_BYTES:
                payload["training_cutoff"] = ("time reservation for evaluation" if clock() >= TRAIN_SECONDS
                                              else "VRAM safety ceiling")
                break
        if "training_cutoff" in payload:
            break
    atomic_json(VERDICT, payload)
    for task in ("T3", "T1", "T2"):
        for seed in SEEDS:
            calibrate(runs[task, seed, "A1"], runs[task, seed, "A4"], task, seed, heldout)
        print(f"{task} calibration complete at {clock():.1f}s", flush=True)
    for mode in MODES:
        for task in STEPS:
            for seed in SEEDS:
                for arm in ARMS:
                    evaluate(runs[task, seed, arm], task, seed, mode, heldout)
            print(f"{task} {mode}: all arms × seeds evaluated at {clock():.1f}s", flush=True)
            atomic_json(VERDICT, payload)


class BudgetExpired(RuntimeError):
    pass


def timeout_handler(_signum, _frame):
    raise BudgetExpired("705-second GPU workload deadline reached")


def execute_guarded():
    if os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") != "1":
        raise SystemExit("Launch through the registered host_resource_guard.py command.")
    if os.environ.get("PYTORCH_ALLOC_CONF") != "expandable_segments:True":
        raise SystemExit("The registered allocator configuration is required.")
    initial = gpu_snapshot()
    if initial["name"] != "NVIDIA GeForce RTX 3080 Laptop GPU" or initial["total_mib"] != 8192:
        raise SystemExit(f"Unexpected target GPU: {initial}")
    train, heldout, dataset = corpus()
    payload = {"status": "RUNNING", "torch": torch.__version__, "dataset": dataset,
               "arms": ARMS, "parameters": arm_counts(), "moving_field": MOVING_FIELD,
               "initial_gpu": initial, "runs": []}
    atomic_json(VERDICT, payload)
    torch.set_num_threads(2)
    sampler = NVMLSampler()
    start = time.monotonic()
    signal.signal(signal.SIGALRM, timeout_handler)
    signal.setitimer(signal.ITIMER_REAL, WORK_SECONDS)
    runs = {}
    try:
        torch.cuda.set_per_process_memory_fraction(6.50 / 8, 0)
        runs = new_runs(payload["runs"])
        execute(runs, payload, train, heldout, lambda: time.monotonic() - start)
    except (BudgetExpired, RuntimeError, FloatingPointError) as error:
        payload["interruption"] = f"{type(error).__name__}: {error}"
        print(payload["interruption"], flush=True)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        payload["gpu_work_s"] = time.monotonic() - start
        payload["peak_torch_allocated_bytes"] = torch.cuda.max_memory_allocated()
        payload["peak_torch_reserved_bytes"] = torch.cuda.max_memory_reserved()
        payload["telemetry"] = sampler.finish()
        summarize(payload)
        payload["status"] = "PRE_TEARDOWN"
        atomic_json(VERDICT, payload)
        runs.clear()
        gc.collect()
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        payload["torch_allocated_after_teardown_bytes"] = torch.cuda.memory_allocated()
        payload["torch_reserved_after_teardown_bytes"] = torch.cuda.memory_reserved()
        payload["guarded_process_s"] = time.monotonic() - start
        payload["status"] = "WORKER_EXITING"
        atomic_json(VERDICT, payload)
    return 0


def metric(row, mode, case, k, key):
    return row.get("eval", {}).get(mode, {}).get(case, {}).get(str(k), {}).get(key)


def difference(left, right):
    return left - right if left is not None and right is not None else None


def extrema(values, *, largest=True):
    return (max if largest else min)(values) if values and None not in values else None


def record_gate(checks, names, trigger):
    data = dict(zip(names, checks))
    return {"metrics": data, "threshold_result": "MISSING" if None in checks else ("FAIL" if trigger(*checks) else "PASS")}


def summarize(payload):
    indexed = {(r["task"], r["seed"], r["arm"]): r for r in payload["runs"]}
    full = len(indexed) == 36 and all(r["steps"] == r["planned"] for r in indexed.values())
    metrics_complete = len(indexed) == 36 and all(set(r["eval"]) == set(MODES) for r in indexed.values())
    gates = {f"G{i}": {} for i in range(1, 6)}
    for seed in SEEDS:
        a = indexed.get(("T1", seed, "A1"), {})
        b = indexed.get(("T1", seed, "A3"), {})
        c = indexed.get(("T2", seed, "A1"), {})
        d = indexed.get(("T3", seed, "A1"), {})
        e = indexed.get(("T3", seed, "A4"), {})
        g = indexed.get(("T2", seed, "A2"), {})
        lm = lambda row, length, k, mode="fp32": metric(row, mode, str(length), k, "bpb")
        acc = lambda row, case, k, mode="fp32": metric(row, mode, case, k, "accuracy_pct")
        for key, cases, get, baseline in (
            ("T1", (("128", 4), ("256", 4), ("512", 8)), lm, a),
            ("T2", (("recall_1", 4), ("recall_4", 4), ("recall_8", 4)), acc, c),
            ("T3", (("id", 4), ("id", 8), ("id", 12), ("ood", 4), ("ood", 8), ("ood", 12)), acc, d),
        ):
            for mode in MODES[1:]:
                deltas = []
                for case, k in cases:
                    base, quant = get(baseline, case, k), get(baseline, case, k, mode)
                    deltas.append(difference(quant, base) if key == "T1" else difference(base, quant))
                gates["G1"].setdefault(str(seed), {})[f"{key}_{mode}_max_drop"] = extrema(deltas)
        qdrops = list(gates["G1"][str(seed)].values())
        hard_drops = [value is not None and value > (0.05 if i < 3 else 2) for i, value in enumerate(qdrops)]
        gates["G1"][str(seed)]["threshold_result"] = ("FAIL" if any(hard_drops) else
                                                      ("MISSING" if None in qdrops else "PASS"))
        rec = acc(c, "recall_1", 4)
        decoy = acc(c, "decoy_1", 4)
        local = difference(rec, acc(g, "recall_1", 4))
        gates["G2"][str(seed)] = record_gate([rec, decoy, local],
                                             ["single_recall_pct", "decoy_false_accept_pct", "local_margin_pp"],
                                             lambda recall, decoy, margin: recall < 85 or decoy > 15 or margin < 50)
        tax = difference(lm(a, 128, 4), lm(b, 128, 4))
        ood = difference(lm(a, 512, 8), lm(b, 512, 8))
        gates["G3"][str(seed)] = record_gate([tax, ood], ["id_tax_bpb", "ood_tax_bpb"],
                                             lambda id_tax, ood_tax: id_tax > .15 or ood_tax > 0)
        gaps = [difference(acc(d, "ood", k), acc(e, "ood", k)) for k in (8, 12)]
        phase_margin = statistics.mean(gaps) if None not in gaps else None
        matched = e.get("calibration", {}).get("matched")
        phase = record_gate([phase_margin if matched else None], ["mean_ood_margin_pp"],
                            lambda margin: margin <= 1.5)
        phase.update(matched=matched, k8_and_k12_margins_pp=gaps,
                     heldout_lambda_delta=e.get("calibration", {}).get("heldout_delta"),
                     a1_t1_advantage_bpb=difference(lm(indexed.get(("T1", seed, "A4"), {}), 512, 8), lm(a, 512, 8)),
                     a4_t1_lambda_matched=indexed.get(("T1", seed, "A4"), {}).get("calibration", {}).get("matched"))
        gates["G4"][str(seed)] = phase
        drop_id = extrema([difference(acc(d, "id", 4), acc(d, "id", k)) for k in (8, 12)])
        drop_ood = extrema([difference(acc(d, "ood", 4), acc(d, "ood", k)) for k in (8, 12)])
        numerical = any(d.get("eval", {}).get("fp32", {}).get(case, {}).get(str(k), {}).get("nonfinite", False)
                        for case in ("id", "ood") for k in (4, 8, 12))
        gates["G5"][str(seed)] = record_gate([drop_id, drop_ood], ["id_max_drop_pp", "ood_max_drop_pp"],
                                             lambda i, o: max(i, o) > 3)
        gates["G5"][str(seed)]["nonfinite"] = numerical
        if numerical:
            gates["G5"][str(seed)]["threshold_result"] = "FAIL"
    official = {}
    for gate, seeds in gates.items():
        statuses = [row["threshold_result"] for row in seeds.values()]
        if not full:
            official[gate] = "NOT_EVALUATED"
        elif "FAIL" in statuses:
            official[gate] = "FAIL"
        elif "MISSING" in statuses:
            official[gate] = "NOT_EVALUATED"
        else:
            official[gate] = "PASS"
    if not full or not metrics_complete or "NOT_EVALUATED" in official.values():
        verdict = "PARTIAL_WITH_DIAGNOSIS"
    elif "FAIL" in official.values():
        verdict = "KILLED"
    else:
        # The original protocol has stricter promotion bars than kill thresholds.
        verdict = "PARTIAL_WITH_DIAGNOSIS"
        payload["promotion_note"] = "Survived the hard kills. Promotion requires the stricter registered targets."
        promoted = []
        for seed in SEEDS:
            seed = str(seed)
            g1, g2, g3, g4, g5 = (gates[g][seed] for g in gates)
            r = indexed["T1", int(seed), "A1"]
            a2 = indexed["T2", int(seed), "A2"]
            a1 = indexed["T2", int(seed), "A1"]
            t3 = indexed["T3", int(seed), "A1"]
            crest_ok = all(indexed[t, int(seed), "A1"]["eval"]["fp32"]["activation_audit"].get("s_act_max", math.inf) <= 1.7321
                           and indexed[t, int(seed), "A1"]["eval"]["q115_nearest"]["activation_audit"].get("clip_fraction", 1.) == 0
                           for t in STEPS)
            tf = indexed["T1", int(seed), "A3"]
            tf_deg = difference(lm(tf, 512, 8, "q115_nearest"), lm(tf, 512, 8))
            a1_deg = difference(lm(r, 512, 8, "q115_nearest"), lm(r, 512, 8))
            r3 = t3.get("recovery", {})
            path = r3.get("distance_from_s4_k5_to_k12", [])[3:]
            promoted.append(crest_ok and tf_deg - a1_deg >= .25
                            and all(g1["T1_" + mode + "_max_drop"] <= .01 for mode in MODES[1:])
                            and all(g1[t + "_" + mode + "_max_drop"] <= .5 for t in ("T2", "T3") for mode in MODES[1:])
                            and g2["metrics"]["single_recall_pct"] >= 95 and g2["metrics"]["decoy_false_accept_pct"] <= 10
                            and acc(a1, "recall_4", 4) >= 80 and acc(a2, "recall_1", 4) <= 15
                            and g3["metrics"]["id_tax_bpb"] <= .08 and g3["metrics"]["ood_tax_bpb"] <= -.15
                            and (g4["metrics"]["mean_ood_margin_pp"] >= 5
                                 or (g4["a4_t1_lambda_matched"] and g4["a1_t1_advantage_bpb"] is not None
                                     and g4["a1_t1_advantage_bpb"] >= .03))
                            and r3.get("cfl_2p5_finite") and abs(r3.get("exit_kappa_max", 0.) - 1) < 1e-6
                            and len(path) > 1 and all(a >= b for a, b in zip(path, path[1:]))
                            and g5["metrics"]["id_max_drop_pp"] <= 1 and g5["metrics"]["ood_max_drop_pp"] <= -3)
        if all(promoted):
            verdict = "PROMOTE_TO_STAGE2"
    payload.update(verdict=verdict, registered_training_complete=full,
                   quantization_matrix_complete=metrics_complete, gates=official, per_seed_gates=gates)
    for row in payload["runs"]:
        row["train_tokens_per_s"] = row["tokens"] / row["train_s"] if row["train_s"] else None
        if row["task"] == "T1":
            row["drift_512_minus_128_bpb"] = {
                mode: difference(metric(row, mode, "512", 8, "bpb"), metric(row, mode, "128", 4, "bpb"))
                for mode in MODES
            }
    aggregate = {}
    for task in STEPS:
        aggregate[task] = {}
        for arm in ARMS:
            group = [indexed.get((task, seed, arm), {}) for seed in SEEDS]
            by_mode = {}
            for mode in MODES:
                examples = [row.get("eval", {}).get(mode, {}) for row in group]
                by_case = {}
                for case in sorted(set.intersection(*(set(e) for e in examples)) - {"activation_audit"}):
                    by_case[case] = {}
                    for k in examples[0][case]:
                        measurements = [e[case].get(k, {}) for e in examples]
                        keys = ("bpb", "accuracy_pct", "loss_nats", "parity_accuracy_pct", "mod5_accuracy_pct")
                        by_case[case][k] = {
                            key: {"mean": statistics.mean(m[key] for m in measurements),
                                  "sample_std": statistics.stdev(m[key] for m in measurements)}
                            for key in keys if all(key in m for m in measurements)
                        }
                by_mode[mode] = by_case
            aggregate[task][arm] = by_mode
    payload["three_seed_aggregates"] = aggregate


def reference_class_counts():
    counts = {}
    for seed in SEEDS:
        for label, (depths, sample) in {"id": ((1, 4), 10001), "ood": ((5, 8), 10002),
                                        "shortcut_depth4": ((4, 4), 10003)}.items():
            ids, y, _ = math_batch(generator("T3", seed, sample), 64, depths)
            parity = ids[:, -1] == 118
            entry = {
                "parity": np.bincount(y[parity] - 120, minlength=2).tolist(),
                "mod5": np.bincount(y[~parity] - 120, minlength=5).tolist(),
            }
            counts.setdefault(label, {})[str(seed)] = entry
    return counts


def render(payload):
    def display(value):
        return "—" if value is None else format(value, ".10g") if isinstance(value, float) else str(value)

    def get(row, task):
        if task == "T1":
            return [metric(row, "fp32", str(n), k, "bpb") for n, k in ((128, 4), (256, 4), (512, 8))]
        if task == "T2":
            return [metric(row, "fp32", c, 4, "accuracy_pct") for c in ("recall_1", "recall_4", "recall_8", "decoy_1")]
        return [metric(row, "fp32", c, k, "accuracy_pct") for c in ("id", "ood") for k in (4, 8, 12)]

    def telemetry_line():
        t = payload.get("telemetry", {})
        d = payload.get("post_exit_gpu", {})
        alloc = payload.get("torch_allocated_after_teardown_bytes")
        return (f"GPU work {display(payload.get('gpu_work_s'))} s. Peaks "
                f"{display(t.get('peak_vram_mib'))} MiB NVML and "
                f"{display(payload.get('peak_torch_reserved_bytes'))} B PyTorch reserved. "
                f"NVML mean {display(t.get('mean_w'))} W, peak {display(t.get('peak_w'))} W, "
                f"energy {display(t.get('joules'))} J over {display(t.get('span_s'))} s "
                f"({display(t.get('samples'))} samples). Final PyTorch {display(alloc)} B, "
                f"NVML {display(d.get('used_mib'))} MiB, compute processes {len(d.get('compute_pids', [])) if d else '—'}.")

    def stick_line():
        controls = payload.get("cpu_rounding_control", {})
        data = []
        for r in payload["runs"]:
            if r["arm"] == "A3":
                continue
            audit = r["eval"].get("fp32", {}).get("activation_audit", {}).get("sticking_floor")
            if audit:
                data.append(audit)
        if not data:
            return f"Scalar control q=15/16 at 8 LSB: nearest {controls.get('half_even_q15_16_at8', '—')}, truncate {controls.get('truncate_q15_16_at8', '—')}. Learned-array probes unavailable."
        rates = sum(p["rates"] for p in data)
        nearest = sum(p["fixed_round_half_even"][0] for p in data)
        trunc = sum(p["fixed_truncate"][0] for p in data)
        return f"Scalar 1-LSB probe on learned PCS rates fixed {nearest}/{rates} with nearest-even and {trunc}/{rates} with truncation."

    def residual_line():
        parts = []
        for mode in MODES[1:]:
            audits = [r["eval"].get(mode, {}).get("activation_audit", {})
                      for r in payload["runs"] if r["arm"] == "A1"]
            peaks = [audit["max_residual_lsb"] for audit in audits if audit.get("max_residual_lsb") is not None]
            medians = [audit["median_residual_lsb"] for audit in audits if audit.get("median_residual_lsb") is not None]
            if peaks and medians:
                parts.append(f"{mode} {max(peaks):.5g} / {min(medians):.5g}–{max(medians):.5g}")
        return ("A1 residuals in LSB, max / median range across observed task-seed rows. " + " · ".join(parts) + ".") if parts else "A1 residual measurements unavailable."

    rows = {(r["task"], r["seed"], r["arm"]): r for r in payload["runs"]}
    lines = ["# CrystalSpinor-0 Stage-1 receipt", "", f"**{payload['verdict']}**", "",
             "A1 CrystalSpinor-0 · A2 Local-LLG · A3 Looped-TF + RoPE · A4 gamma=0.",
             "T1 bpb at 128/512. T2 single-needle recall/decoy %. T3 OOD accuracy % at K=4/8/12.", "",
             "| Arm | Seed | T1 | T2 | T3 | Steps T1/T2/T3 |", "|---|---:|---:|---:|---:|---:|"]
    for arm in ARMS:
        for seed in SEEDS:
            t1, t2, t3 = (rows.get((t, seed, arm), {}) for t in STEPS)
            scores1 = get(t1, "T1")
            scores2 = get(t2, "T2")
            scores3 = get(t3, "T3")
            fields = [[scores1[0], scores1[2]], [scores2[0], scores2[3]], scores3[3:]]
            cells = [" / ".join(display(v) for v in values) for values in fields]
            steps = "/".join(display(r.get("steps")) for r in (t1, t2, t3))
            lines.append(f"| {arm} | {seed} | " + " | ".join(cells) + f" | {steps} |")
    gates = ", ".join(f"{gate} {status}" for gate, status in payload["gates"].items())
    abbreviations = {"PASS": "P", "FAIL": "F", "MISSING": "—"}
    flags = ", ".join(gate + " " + "/".join(abbreviations[seeds[str(seed)]["threshold_result"]] for seed in SEEDS)
                      for gate, seeds in payload["per_seed_gates"].items())
    lines += ["", f"Registered gates — {gates}.", f"Provisional seed flags 0/1/2 — {flags} (P pass, F fail).",
              "", stick_line(), residual_line(), "", telemetry_line(), "",
              f"Training cutoff — {payload.get('training_cutoff', payload.get('interruption', 'none'))}.",
              "", "See the report and verdict JSON for raw counts, losses, calibration and residuals."]
    (HERE.parent / "CRYSTALSPINOR_V0_STAGE1_RECEIPT.md").write_text("\n".join(lines) + "\n")
    report = ["# CrystalSpinor-0 RTX 3080 Stage-1 report", "", f"**{payload['verdict']}**", "",
              telemetry_line(), "", payload["moving_field"], "",
              "Trainable parameters by arm. " + ", ".join(f"{k} {ARMS[k]} {v:,}" for k, v in payload["parameters"].items()) + ".", "",
              f"Registered training complete — {payload['registered_training_complete']}. "
              f"Evaluation matrix complete — {payload['quantization_matrix_complete']}.",
              "", f"Training cutoff — {payload.get('training_cutoff', 'none')}. "
              f"Interruption — {payload.get('interruption', 'none')}.",
              "", "The gate table below gives the preregistered verdicts. Seed flags are diagnostic "
              "threshold comparisons at the actual training horizon, with MISSING for unavailable metrics.", "",
              "| Gate | Registered | Seed 0 | Seed 1 | Seed 2 |", "|---|---|---|---|---|"]
    for gate, status in payload["gates"].items():
        flags = [d["threshold_result"] for d in payload["per_seed_gates"][gate].values()]
        report.append(f"| {gate} | {status} | " + " | ".join(flags) + " |")
    dataset = payload["dataset"]
    a1_lm = [rows.get(("T1", seed, "A1"), {}) for seed in SEEDS]
    q115_drops = [payload["per_seed_gates"]["G1"][str(seed)].get("T1_q115_nearest_max_drop") for seed in SEEDS]
    rounding_gaps = [difference(metric(row, "q115_nearest", length, k, "bpb"),
                                metric(row, "q115_truncate", length, k, "bpb"))
                     for row in a1_lm for length, k in (("128", 4), ("256", 4), ("512", 8))]
    audits = [r["eval"].get("q115_nearest", {}).get("activation_audit", {})
              for r in payload["runs"] if r["arm"] == "A1"]
    clips = [a["clip_fraction"] * 100 for a in audits if "clip_fraction" in a]
    sphere_clips = [a["sphere_clip_fraction"] * 100 for a in audits if "sphere_clip_fraction" in a]
    if clips and sphere_clips and None not in q115_drops + rounding_gaps:
        report += ["", f"A1's worst nearest-even Q1.15 LM losses by seed were "
                   f"{', '.join(f'{loss:.6f}' for loss in q115_drops)} bpb. "
                   f"Changing to truncation moved any matched LM score by at most {max(map(abs, rounding_gaps)):.6f} bpb. "
                   f"Across A1 task-seed samples, {min(clips):.2f}–{max(clips):.2f}% of instrumented values "
                   f"were outside the representable Q1.15 range, versus {min(sphere_clips):.4f}–{max(sphere_clips):.4f}% "
                   "at sphere boundaries. The large maximum residuals reflect saturation."]
    attempts = [r["calibration"]["matched"] for r in payload["runs"] if "calibration" in r]
    if attempts:
        report += ["", f"A4 met the held-out contraction tolerance on {sum(attempts)}/{len(attempts)} task-seed pairs."]
    wall = payload.get("gpu_work_s")
    total_training = sum(r.get("train_s", 0.) for r in rows.values())
    if wall is not None and total_training and all(r["steps"] for r in rows.values()):
        projected = sum(r["train_s"] * r["planned"] / r["steps"] for r in rows.values())
        throughput = sum(r.get("tokens", 0) for r in rows.values()) / wall
        report += ["", f"The observed training rates project {projected / 60:.1f} minutes for the registered steps alone. "
                   f"Training used {total_training:.1f} measured seconds within {wall:.1f} seconds of GPU work, "
                   f"or {throughput:,.1f} training input tokens per second of total GPU work."]
    report += ["", "## Dataset and evaluation", "",
               f"{dataset['name']}. Train {dataset['train_bytes']:,} bytes "
               f"with SHA-256 `{dataset['train_sha256']}`. Held out {dataset['heldout_bytes']:,} bytes "
               f"with SHA-256 `{dataset['heldout_sha256']}`.",
               "", "The JSON records source digests, split offset, per-evaluation correct counts, "
               "summed cross-entropies, per-seed gate inputs, and the Lyapunov calibration grids.", "",
               "## FP32 measurements by seed", "",
               "All accuracy columns are in percent. T1 values are bits per byte. Three-seed summaries use sample standard deviation.", ""]
    labels = {
        "T1": "BPB 128 / 256 / 512",
        "T2": "Recall 1 / 4 / 8 / decoy",
        "T3": "ID K4 / K8 / K12 | OOD K4 / K8 / K12",
    }
    for task in STEPS:
        report += [f"### {task}", "", f"Metric order — {labels[task]}.", "",
                   "| Arm | Seed | Metrics in order | Train steps | Train seconds | Input tokens/s |",
                   "|---|---|---|---:|---:|---:|"]
        for arm in ARMS:
            for seed in SEEDS:
                row = rows.get((task, seed, arm), {})
                scores = " / ".join(display(v) for v in get(row, task))
                report.append(f"| {arm} | {seed} | {scores} | {display(row.get('steps'))} | "
                              f"{display(row.get('train_s'))} | {display(row.get('train_tokens_per_s'))} |")
            arm_rows = [rows.get((task, seed, arm), {}) for seed in SEEDS]
            def stat(values):
                return "—" if None in values else f"{display(statistics.mean(values))} ± {display(statistics.stdev(values))}"
            summary = " / ".join(stat(values) for values in zip(*(get(row, task) for row in arm_rows)))
            speed = stat([row.get("train_tokens_per_s") for row in arm_rows])
            report.append(f"| {arm} | mean ± SD | {summary} | — | — | {speed} |")
        report.append("")
    report += ["T3 Mod-5 multiplication skews the target mix toward zero. Uniform guessing is 20% on Mod-5 "
               "and 50% on parity. The depth-4 shortcut should also be compared with the observed class mix.", "",
               "| Seed | Mod-5 counts at depth 4 for labels 0–4 | Majority-class accuracy | A1 K=1 Mod-5 accuracy |",
               "|---:|---|---:|---:|"]
    for seed, counts in payload.get("t3_eval_class_counts", {}).get("shortcut_depth4", {}).items():
        mod5 = counts["mod5"]
        measured = metric(rows.get(("T3", int(seed), "A1"), {}), "fp32", "shortcut_depth4", 1, "mod5_accuracy_pct")
        report.append(f"| {seed} | {', '.join(map(str, mod5))} | {100 * max(mod5) / sum(mod5):.3g}% | {display(measured)} |")
    report.append("")
    report += ["## Quantization and digital-register nulls", "", stick_line(), residual_line(), "",
               "A half LSB is the interior nearest-even error ceiling. Truncation has an interior error below one LSB. "
               "Saturation can exceed both bounds. W4A8 activation residuals use the active tensor's dynamic scale. "
               "The scalar fixed-code replay uses the measured PCS contraction factors. A scalar sticking floor "
               "demonstrates a possible arithmetic mechanism, while the task comparison measures its end-to-end effect.", "",
               "| Task | Arm | Seed | Q1.15 nearest max / median | Q1.15 truncate max / median | W4A8 max / median |",
               "|---|---|---:|---:|---:|---:|"]
    for (task, seed, arm), row in rows.items():
        parts = []
        for mode in MODES[1:]:
            audit = row.get("eval", {}).get(mode, {}).get("activation_audit", {})
            parts.append(" / ".join(display(audit.get(k)) for k in ("max_residual_lsb", "median_residual_lsb")))
        report.append(f"| {task} | {arm} | {seed} | " + " | ".join(parts) + " |")
    report += ["", "The entries below give A1's worst loss versus FP32 over each task's gated conditions. "
               "T1 uses bpb, and T2 and T3 use percentage points. Negative values are improvements.", "",
               "| Task | Seed | Q1.15 nearest | Q1.15 truncate | W4A8 |", "|---|---:|---:|---:|---:|"]
    for task in STEPS:
        for seed in SEEDS:
            gauge = payload["per_seed_gates"]["G1"][str(seed)]
            deltas = [display(gauge.get(f"{task}_{mode}_max_drop")) for mode in MODES[1:]]
            report.append(f"| {task} | {seed} | " + " | ".join(deltas) + " |")
    report += ["", "## A4 contraction matching", "",
               "| Task | Seed | A1 held-out lambda | A4 held-out lambda | A4 dt | Match |",
               "|---|---:|---:|---:|---:|---|"]
    for task in STEPS:
        for seed in SEEDS:
            a1 = rows.get((task, seed, "A1"), {}).get("recovery", {})
            a4_row = rows.get((task, seed, "A4"), {})
            a4 = a4_row.get("recovery", {})
            matched = a4_row.get("calibration", {}).get("matched")
            report.append(f"| {task} | {seed} | {display(a1.get('lambda_4_to_8'))} | "
                          f"{display(a4.get('lambda_4_to_8'))} | {display(a4.get('dt'))} | {display(matched)} |")
    report += ["", "Quantization is scale-aware FP32 emulation at named tensor boundaries. "
               "The inner WY arithmetic stays FP32/complex64. The scalar probe separately tests recurrent register feedback.", "",
               "The runner wrote zero weight checkpoints. Existing workspace artifacts were left in place."]
    (HERE / "CRYSTALSPINOR_V0_STAGE1_REPORT.md").write_text("\n".join(report) + "\n")


def cpu_checks():
    train, heldout, dataset = corpus()
    result = {"dataset": dataset, "parameters": arm_counts()}
    torch.set_num_threads(2)
    for arm in ARMS:
        model = model_for(arm)
        opt = torch.optim.AdamW(model.parameters(), lr=.003)
        for task in STEPS:
            run = Run(model, opt, {"steps": 0, "tokens": 0, "train_s": 0., "eval_s": 0., "eval": {}})
            train_step(run, task, 0, train)
        test = torch.arange(16).view(1, -1)
        for mode in MODES:
            audit = ActivationAudit(mode, probe=True)
            with torch.inference_mode(), evaluation_mode(model, mode, audit):
                for _, state in states(model, test, 1):
                    out = readout(model, state, None, audit)
                    if not out.isfinite().all().item():
                        raise RuntimeError(f"Nonfinite smoke outputs in {arm}/{mode}")
                audit.report()
    r = sticking_floor(torch.tensor([.5, .75, .9375], dtype=torch.float64))
    if r["fixed_round_half_even"][:4] != [2, 2, 1, 1] or any(r["fixed_truncate"]):
        raise RuntimeError(f"Scalar rounding control failed: {r}")
    print(json.dumps(result, indent=2))
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--cpu-check", action="store_true")
    mode.add_argument("--finalize", action="store_true")
    args = parser.parse_args()
    if args.cpu_check:
        return cpu_checks()
    if args.finalize:
        payload = json.loads(VERDICT.read_text())
        payload["post_exit_gpu"] = gpu_snapshot()
        payload["stage_directory_checkpoint_paths"] = sorted(
            str(path.relative_to(HERE)) for path in HERE.rglob("*")
            if path.is_file() and path.suffix in {".pt", ".safetensors"}
        )
        payload["teardown_verified"] = (payload.get("torch_allocated_after_teardown_bytes") == 0
                                        and payload["post_exit_gpu"]["used_mib"] < 50
                                        and not payload["post_exit_gpu"]["compute_pids"])
        payload["cpu_rounding_control"] = {"q": 15 / 16, "formula_radius_lsb": 8,
                                           "half_even_q15_16_at8": 8, "truncate_q15_16_at8": 7}
        payload["t3_eval_class_counts"] = reference_class_counts()
        if payload["status"] != "WORKER_EXITING":
            payload.setdefault("interruption", "Worker stopped before final CUDA teardown record")
        summarize(payload)
        payload["status"] = "FINALIZED"
        atomic_json(VERDICT, payload)
        render(payload)
        return 0
    return execute_guarded()


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Stage-1B CPU smoke or guarded 870-second RTX 3080 Laptop protocol."""
from __future__ import annotations

import argparse
from collections import defaultdict
import csv
import gc
import hashlib
import io
import json
import math
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import threading
import time

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

import crystalspinor_model_v1b as model

SEEDS = (101, 202, 303)
TASKS = ("T1", "T2", "T3")
PHASES = {"warmup": 60, "track_e": 90, "track_l": 540, "eval": 150, "teardown": 30}
TRAIN_SECONDS = 36
BATCH, MICRO, TRAIN_STEPS = 32, 4, 450
VRAM = int(2.5 * 2**30)
MODES = {"fp32": None, "q115_nearest": model.NEAREST,
         "q115_truncate": model.TRUNCATE, "w4a8": None}
VERDICT = "STAGE1B_VERDICT.json"
REPORT = "CRYSTALSPINOR_V0_STAGE1B_REPORT.md"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def rng(task, seed, sample):
    return np.random.default_rng(np.random.SeedSequence([20261225, int(task[1]), seed, sample]))


def corpus(smoke):
    if smoke:
        data = np.frombuffer(bytes(range(32, 128)) * 64, dtype=np.uint8)
        return data[:4096], data[4096:5120], data[5120:], {"source": "CPU smoke fixture"}
    cache = Path.home() / ".cache/huggingface/s49b_eval"
    val_path, test_path = (cache / f"wikitext2_{part}.txt" for part in ("val", "test"))
    val, test = val_path.read_bytes(), test_path.read_bytes()
    split = test.index(b"\n", len(test) - 131072) + 1
    train, held = val + b"\n" + test[:split], test[split:]

    def digest(data):
        return hashlib.sha256(data).hexdigest()

    return tuple(np.frombuffer(part, dtype=np.uint8) for part in (train, held[:16384], held[16384:])) + ({
        "source": "Stage-1 cached WikiText-2 byte split, with disjoint Stage-1B calibration",
        "source_sha256": {str(val_path): digest(val), str(test_path): digest(test)},
        "test_split_byte": split, "calibration_bytes": 16384, "train_sha256": digest(train),
        "calibration_sha256": digest(held[:16384]), "eval_sha256": digest(held[16384:]),
    },)


def lm_batch(stream, random, batch, length):
    starts = random.integers(0, len(stream) - length, size=batch)
    strip = stream[starts[:, None] + np.arange(length + 1)]
    return strip[:, :-1], strip[:, 1:], None


def recall_batch(random, batch, length, needles=1, decoy=False):
    require(length >= 24 and 1 <= needles <= 8, "Invalid recall length or number of needles")
    x = random.integers(32, 64, size=(batch, length))
    x[:, 0] = 113
    slots = np.arange(4 if length < 64 else 8, min(length - 11, 41), 4)
    require(len(slots) >= needles, "Recall layout has too few binding slots")
    positions = np.sort(np.stack([random.choice(slots, needles, replace=False) for _ in range(batch)]), axis=-1)
    keys = np.stack([random.choice(16, needles, replace=False) for _ in range(batch)])
    values = random.integers(0, 16, (batch, needles))
    rows = np.arange(batch)
    choice = random.integers(0, needles, batch)
    wanted = values[rows, choice].copy()
    if decoy:
        # Independently redraw the written values while keeping the old answer.
        redraw = random.integers(0, 16, values.shape)
        values = redraw
    x[rows[:, None], positions] = 80 + keys
    x[rows[:, None], positions + 1] = 96 + values
    x[:, length - 9] = 112
    x[:, length - 8] = 80 + keys[rows, choice]
    return x, 96 + wanted, length - 8


def mod_step(value, leaf, modulus):
    return (value + leaf) % modulus


def math_batch(random, batch, depths, length=128):
    """Balanced operations, uniform independent leaves and addition/XOR at every node."""
    require(length >= 2 * depths[1] + 2, "Math expression does not fit")
    # Padding follows a sequence-final answer marker for each row, and is causal-masked
    # implicitly because only states at the row's marker enter the objective.
    x = np.full((batch, length), 127, dtype=np.int64)
    target, pos = np.empty(batch, dtype=np.int64), np.empty(batch, dtype=np.int64)
    for i in range(batch):
        parity = i % 2
        modulus = 2 if parity else 5
        depth = int(random.integers(depths[0], depths[1] + 1))
        value = int(random.integers(modulus))
        expr = [120 + value]
        for _ in range(depth):
            leaf = int(random.integers(modulus))
            other = [120 + leaf]
            expr = (expr + other if random.integers(2) else other + expr) + [114 if parity else 115]
            value = mod_step(value, leaf, modulus)
        x[i, :len(expr)] = expr
        x[i, len(expr)] = 118 if parity else 119
        target[i], pos[i] = 120 + value, len(expr)
    return x, target, pos


def batch_for(task, seed, sample, stream, batch, length, needles=1, decoy=False, depths=(1, 4)):
    random = rng(task, seed, sample)
    if task == "T1":
        return lm_batch(stream, random, batch, length)
    if task == "T2":
        return recall_batch(random, batch, length, needles, decoy)
    return math_batch(random, batch, depths, length)


def to_device(batch, device, slice_rows=slice(None)):
    x, y, position = batch
    x = torch.as_tensor(x[slice_rows].copy(), dtype=torch.long, device=device)
    y = torch.as_tensor(y[slice_rows].copy(), dtype=torch.long, device=device)
    if isinstance(position, np.ndarray):
        position = torch.as_tensor(position[slice_rows], device=device)
        position = (torch.arange(len(x), device=device), position)
    return x, y, position


def task_logits(net, state, ids, target, position, task, linear, boundary):
    logits = net.readout(state, position, linear, boundary)
    if task == "T2":
        return logits[:, 96:112], target - 96
    if task == "T3":
        parity = ids[position] == 118
        logits = logits[:, 120:125].masked_fill(
            parity[:, None] & (torch.arange(5, device=ids.device) >= 2), -torch.inf)
        return logits, target - 120
    return logits, target


def train_update(net, optimizer, task, seed, index, stream, device, smoke=False):
    length, count, micro = (32, 4, 2) if smoke else (128, BATCH, MICRO)
    needles = 1 if smoke else (1, 4, 8)[(index // len(TASKS)) % 3]
    batch = batch_for(task, seed, index, stream, count, length, needles=needles)
    optimizer.param_groups[0]["lr"] = .003 * (1 + math.cos(math.pi * index / TRAIN_STEPS)) / 2
    optimizer.zero_grad(set_to_none=True)
    linear = model.mixed_linear if device.type == "cuda" else model.direct_linear
    losses = []
    for start in range(0, count, micro):
        ids, target, position = to_device(batch, device, slice(start, start + micro))
        anchor = net.embed(ids)
        state = anchor
        for _ in range(4):
            state = net.refine(state, anchor, linear)
        logits, target = task_logits(net, state, ids, target, position, task, linear,
                                     model.identity_boundary)
        loss = F.cross_entropy(logits.flatten(0, -2), target.flatten())
        (loss / (count // micro)).backward()
        losses.append(loss.detach())
    norm = nn.utils.clip_grad_norm_(net.parameters(), 1.0)
    require(bool(norm.isfinite().item()), f"Nonfinite training gradient in {task}/{seed}/{index}")
    optimizer.step()
    return torch.stack(losses).mean().item(), count * length


class Audit:
    """Collect device-side reductions and copy grouped statistics when the run ends."""
    def __init__(self):
        self.groups = defaultdict(list)
        self.rate_pairs = []
        self.denominators = []
        self.crest = []

    def __call__(self, name, before, after, lsb):
        finite = before.isfinite()
        absolute = torch.where(finite, before.abs(), 0)
        q115 = name != "w4a8"
        low, high = (-32768, 32767) if q115 else (-127, 127)
        ratio = before / lsb
        residual = torch.where(finite, ((before - after) / lsb).abs(), 0)
        stats = torch.stack((absolute.amax(), residual.amax(),
                             ((ratio < low) | (ratio > high)).sum(), (~finite).sum()))
        self.groups[name].append((stats, before.numel()))

    def kernel(self, name, stats, count):
        reduced = torch.cat((stats[:, :2].amax(0), stats[:, 2:].sum(0)))
        self.groups[name].append((reduced, count))

    def rates(self, rate):
        # For code 1 and 2, compare both rounding rules on the same live rates.
        self.rate_pairs.append(torch.stack((torch.round(rate).eq(1).sum(),
                                            (2 * rate).round().eq(2).sum(),
                                            rate.trunc().eq(1).sum(),
                                            (2 * rate).trunc().eq(2).sum(),
                                            rate.new_tensor(rate.numel(), dtype=torch.int64))))

    def report(self):
        result = {}
        for name, values in self.groups.items():
            reduced = torch.stack([stats for stats, _ in values])
            peak, residual = reduced[:, :2].amax(0).tolist()
            clips, nonfinite = reduced[:, 2:].sum(0).tolist()
            result[name] = {"pre_store_peak": peak, "max_residual_lsb": residual,
                            "saturation": int(clips), "nonfinite": int(nonfinite),
                            "values": sum(count for _, count in values)}
        if self.rate_pairs:
            n1, n2, t1, t2, total = torch.stack(self.rate_pairs).sum(0).tolist()
            result["r_stick"] = {"nearest_code1": n1, "nearest_code2": n2,
                                 "truncate_code1": t1, "truncate_code2": t2, "rates": total}
        if self.crest:
            result["sphere_crest_max"] = torch.stack(self.crest).amax().item()
        if self.denominators:
            result["hopf_denominator_min"] = torch.stack(self.denominators).amin().item()
        return result


class Precision:
    def __init__(self, name, frozen=None, collect=None):
        self.name, self.frozen, self.collect = name, frozen, collect
        self.weights = {}
        self.audit = Audit()

    def linear(self, module, x, *, weight=None):
        if self.collect is not None:
            peak = x.abs().amax()
            self.collect[module] = torch.maximum(self.collect.get(module, peak), peak)
        xw = module.weight if weight is None else weight
        if self.name == "fp32":
            return F.linear(x, xw, module.bias)
        if module not in self.weights:
            if self.name == "w4a8":
                groups = F.pad(xw, (0, (-xw.shape[-1]) % 128)).unflatten(-1, (-1, 128))
                peak = groups.abs().amax(-1, keepdim=True)
                scale = torch.where(peak > 0, peak / 7, 1)
                quant = ((groups / scale).round().clamp(-7, 7) * scale).flatten(1)[:, :xw.shape[-1]]
                bias = module.bias
            else:
                quant, scale = model.pow2_q115(xw)
                self.audit("linear_weight", xw, quant, scale * model.LSB)
                bias = module.bias
                if bias is not None:
                    quant_bias, bias_scale = model.pow2_q115(bias)
                    self.audit("linear_bias", bias, quant_bias, bias_scale * model.LSB)
                    bias = quant_bias
            self.weights[module] = quant, bias
        quant, bias = self.weights[module]
        if self.name == "w4a8":
            peak = self.frozen[module]
            scale = torch.where(peak > 0, peak / 127, 1)
            activated = (x / scale).round().clamp(-127, 127) * scale
            self.audit("w4a8", x, activated, scale)
            return F.linear(activated, quant, bias)
        activated, scale = model.pow2_q115(x)
        self.audit("linear_input", x, activated, scale * model.LSB)
        raw = F.linear(activated, quant, bias)
        stored, out_scale = model.pow2_q115(raw)
        self.audit("linear_output", raw, stored, out_scale * model.LSB)
        return stored

    def boundary(self, name, x):
        # Both Q1.15 variants share the linear and sphere policy. Only recurrent
        # stores differ, so the comparison can isolate their effect on BPB.
        if MODES[self.name] is None:
            return x
        sphere = x.unflatten(-1, (-1, 3))
        crest = sphere.abs().amax(-1) / sphere.square().mean(-1).clamp_min(1e-30).sqrt()
        self.audit.crest.append(crest.amax())
        quant = model.q115(x)
        self.audit(name, x, quant, model.LSB)
        return quant


def eval_cases(seed, stream, smoke):
    sizes = (16, 32, 64) if smoke else (128, 256, 512)
    # Use the same long blocks and scored positions at every context length.
    big = sizes[-1]
    count = 1 if smoke else 8
    strip = lm_batch(stream, rng("T1", seed, 10001), count, big)
    for length in sizes:
        yield "T1", str(length), (strip[0].reshape(-1, length), strip[1].reshape(-1, length), None), (4,)
    for needles in ((1,) if smoke else (1, 4, 8)):
        yield "T2", f"recall_{needles}", recall_batch(rng("T2", seed, 10001 + needles),
                                                     2 if smoke else 16, big, needles), (4,)
    # Same record layout, same queries and same scored old values as the paired recall set.
    yield "T2", "decoy_1", recall_batch(rng("T2", seed, 10002), 2 if smoke else 16, big, 1, True), (4,)
    for label, depths in (("id", (1, 4)), ("ood", (5, 8))):
        size = 4 if smoke else 32
        yield "T3", label, math_batch(rng("T3", seed, 10001 + depths[0]), size, depths, 32), (1, 4, 8, 12)


def eval_one(net, task, batch, depths, precision, device, smoke, settings):
    out = {k: [] for k in depths}
    micro = 2 if smoke else 16
    linear, boundary = precision.linear, precision.boundary
    for offset in range(0, len(batch[0]), micro):
        ids, target, position = to_device(batch, device, slice(offset, offset + micro))
        anchor = net.embed(ids, boundary)
        state = anchor
        for k in range(1, max(depths) + 1):
            state = net.refine(state, anchor, linear, boundary, mode=MODES[precision.name],
                               audit=precision.audit if MODES[precision.name] else None,
                               **settings)
            if k not in out:
                continue
            logits, y = task_logits(net, state, ids, target, position, task, linear, boundary)
            correct = logits.argmax(-1).eq(y)
            loss = F.cross_entropy(logits.flatten(0, -2), y.flatten(), reduction="sum")
            margin = logits.topk(2, dim=-1).values.diff(dim=-1).abs().sum()
            row = [loss, correct.sum(), loss.new_tensor(y.numel()), margin]
            if task == "T3":
                parity = ids[position] == 118
                row += [(correct & parity).sum(), parity.sum(), (correct & ~parity).sum(), (~parity).sum()]
            out[k].append(torch.stack(row))
    result = {}
    for k, rows in out.items():
        loss, correct, total, margin, *separate = torch.stack(rows).sum(0).tolist()
        require(math.isfinite(loss) and math.isfinite(margin), f"Nonfinite loss or margin in {task} at K={k}")
        row = {"n": int(total), "correct": int(correct), "accuracy": correct / total,
               "mean_logit_margin": margin / total}
        if task == "T1":
            row["bpb"] = loss / total / math.log(2)
        if separate:
            row["parity_accuracy"] = separate[0] / separate[1]
            row["mod5_accuracy"] = separate[2] / separate[3]
        result[str(k)] = row
    return result


@torch.inference_mode()
def activation_calibration(net, seed, stream, device, smoke, settings):
    scales = {}
    p = Precision("fp32", collect=scales)
    for task in TASKS:
        length = (64 if smoke else 512) if task != "T3" else 32
        ids, _, _ = to_device(batch_for(task, seed, 20004, stream, 2, length), device)
        anchor = net.embed(ids)
        state = anchor
        for _ in range(4 if task != "T3" else 12):
            state = net.refine(state, anchor, p.linear, **settings)
        net.readout(state, linear=p.linear)
    return scales


@torch.inference_mode()
def recovery(net, ids, settings):
    anchor = net.embed(ids)
    state = anchor
    for _ in range(4):
        state = net.refine(state, anchor, **settings)
    spin = state.unflatten(-1, (-1, 3))
    vector = torch.arange(spin.numel(), device=spin.device, dtype=spin.dtype).reshape_as(spin)
    vector = (0.732 * vector).sin()
    tangent = F.normalize(vector - (vector * spin).sum(-1, keepdim=True) * spin, dim=-1)
    kicked = (math.cos(.01) * spin + math.sin(.01) * tangent).flatten(-2)
    distance = torch.linalg.vector_norm(state - kicked).clamp_min(1e-30)
    for _ in range(4):
        # Fuse the two copies in the independent batch dimension.
        state, kicked = net.refine(torch.cat((state, kicked)), torch.cat((anchor, anchor)),
                                  **settings).chunk(2)
    gain = (torch.linalg.vector_norm(state - kicked) / distance).item()
    return math.log(max(gain, 1e-30)) / 4 if math.isfinite(gain) else None


@torch.inference_mode()
def lyapunov(a, b, seed, cal, hold, device, smoke):
    # Fit jointly over task probes on calibration inputs only, then freeze one
    # setting for the one unified L4 checkpoint and test all three held-out tasks.
    pairs = {}
    for task in TASKS:
        length = 32 if smoke or task == "T3" else 128
        fit = to_device(batch_for(task, seed, 20001, cal, 2, length, depths=(5, 8)), device)[0]
        test = to_device(batch_for(task, seed, 20002, hold, 2, length, depths=(5, 8)), device)[0]
        pairs[task] = (fit, test)
    fit = torch.cat([F.pad(ids, (0, max(x.shape[-1] for x, _ in pairs.values()) - ids.shape[-1]), value=127)
                     for ids, _ in pairs.values()])
    target = recovery(a, fit, {})
    grid = []
    # Span effective damping in both directions; avoid the old upper dt ceiling.
    for factor in np.geomspace(1 / 32, 32, 21):
        settings = {"dt": .5 * math.sqrt(float(factor)), "alpha_scale": math.sqrt(float(factor))}
        grid.append({"settings": settings, "fit_lambda": recovery(b, fit, settings)})
    valid = [point for point in grid if point["fit_lambda"] is not None and target is not None]
    require(bool(valid), f"No finite L4 calibration candidates for seed {seed}")
    best = min(valid, key=lambda point: abs(point["fit_lambda"] - target))
    settings = best["settings"]
    held = {}
    for task, (_, ids) in pairs.items():
        first, fourth = recovery(a, ids, {}), recovery(b, ids, settings)
        delta = abs(first - fourth) if first is not None and fourth is not None else None
        held[task] = {"l1_lambda": first, "l4_lambda": fourth, "abs_delta": delta,
                      "matched": delta is not None and delta <= .02 and max(first, fourth) < 0}
    stressed = {}
    for label, net, cfg in (("L1", a, {}), ("L4", b, settings)):
        anchor = net.embed(pairs["T3"][1])
        state = anchor
        stress = {**cfg, "dt": 2.5 * cfg.get("dt", .5)}
        for _ in range(12):
            state = net.refine(state, anchor, **stress)
        stressed[label] = bool(state.isfinite().all().item())
    return {"fit_target": target, "grid": grid, "selected": best, "heldout": held,
            "dt_2p5_finite": stressed}, settings


def replay(net, ids, depth, *, seam, mode=None, alpha_recip=1.0, zero_bank=False):
    state = net.initial_state(len(ids), depth, mode, zero_bank=zero_bank)
    outputs = []
    for tick, event in enumerate(ids.unbind(1)):
        if tick == seam:
            serialized = io.BytesIO()
            torch.save({"tick": state.tick, "layers": [tuple(layer) for layer in state.layers]}, serialized)
            serialized.seek(0)
            checkpoint = torch.load(serialized, map_location=ids.device, weights_only=True)
            restored = model.StreamState(checkpoint["tick"], tuple(model.LayerState(*p)
                                                                    for p in checkpoint["layers"]))
            # Replay a rejected write from the same immutable input state, then roll back.
            net.step((event + 1) % 256, restored, mode=mode, alpha_recip=alpha_recip, zero_bank=zero_bank)
            state = restored
        out, state = net.step(event, state, mode=mode, alpha_recip=alpha_recip, zero_bank=zero_bank)
        outputs.append(out)
    return torch.stack(outputs, 1), state


def equal_carries(left, right):
    if left.tick != right.tick or len(left.layers) != len(right.layers):
        return False
    for a, b in zip(left.layers, right.layers):
        if not torch.equal(a.spin, b.spin):
            return False
        if (a.bank is None) != (b.bank is None):
            return False
        if a.bank is not None and not torch.equal(a.bank, b.bank):
            return False
    return True


@torch.inference_mode()
def track_e(device, smoke, out, check_budget):
    torch.random.default_generator.manual_seed(101)
    net = model.model_for("L1").to(device).eval()
    ids = torch.arange(34, device=device).reshape(2, 17)
    depth = 2 if smoke else 4
    for name, decay, zero_bank, mode in (
        ("E0", 1.0, True, None), ("E1", .85, False, None),
        ("E3", 1.0, False, model.NEAREST),
    ):
        check_budget()
        streamed, carry = replay(net, ids, depth, seam=8, mode=mode,
                                 alpha_recip=decay, zero_bank=zero_bank)
        direct, direct_carry = replay(net, ids, depth, seam=-1, mode=mode,
                                      alpha_recip=decay, zero_bank=zero_bank)
        exact = torch.equal(streamed, direct) and equal_carries(carry, direct_carry)
        require(exact, f"{name} changed after serialization and rollback")
        anchor = net.embed(ids)
        state = anchor
        for _ in range(depth):
            state = net.refine(state, anchor, mode=mode, alpha_recip=decay, zero_bank=zero_bank)
        whole = net.readout(state)
        diff = (whole - streamed).abs().amax().item()
        tolerance = 1e-5 if mode is None else .01
        require(diff < tolerance, f"{name} streaming trajectory mismatch of {diff}")
        carry_values = sum(s.spin.numel() + (s.bank.numel() if s.bank is not None else 0)
                           for s in carry.layers)
        out[name] = {"passed": True, "serialization_replay_bit_exact": exact,
                     "whole_sequence_max_logit_error": diff,
                     "whole_sequence_decisions_equal": bool(torch.equal(whole.argmax(-1), streamed.argmax(-1))),
                     "whole_sequence_tolerance": tolerance, "allocated_carry_bytes": carry_values * 4 + 8,
                     "q115_grid_equivalent_carry_bytes": carry_values * 2 + 8 if mode else None}
        if mode:
            require(all(torch.equal(layer.spin, model.q115(layer.spin)) and
                        (layer.bank is None or torch.equal(layer.bank, model.q115(layer.bank)))
                        for layer in carry.layers), "E3 state escaped Q1.15 grid")
    check_budget()
    # Static orthogonal keys. With beta=1 each write is an exact overwrite, and
    # a same-tick query exposes any accidental read-before-write implementation.
    key = torch.eye(4, device=device).repeat(4, 1).reshape(1, 16, 1, 4)
    value = torch.arange(1, 17, device=device, dtype=torch.float32).reshape(1, 16, 1, 1) / 32
    gate = torch.ones_like(value[..., 0])
    bank = key.new_zeros(1, 1, 1, 4)
    before, after = [], []
    for k, v, g in zip(key.unbind(1), value.unbind(1), gate.unbind(1)):
        old, _ = model.ewald_write(k, k, v, g, bank, read_before_write=True)
        result, bank = model.ewald_write(k, k, v, g, bank)
        before.append(old)
        after.append(result)
    whole, final = model.ewald_delta_chunked(key, key, value, gate, chunk_size=4)
    require(torch.equal(whole, value) and torch.equal(whole, torch.stack(after, 1))
            and torch.equal(final, bank) and not torch.equal(whole, torch.stack(before, 1)),
            "E2 read-after-write or static key control failed")
    out["E2"] = {"passed": True, "static_key_bit_exact": True, "read_before_write_detected": True}

    check_budget()
    out["E4"] = sticking_probe(device)
    # Gamma=0, H=s'(t) on an equatorial circle. Frozen-field exact slices
    # converge to the moving-field trajectory as the sampling step shrinks.
    errors = []
    for n in (8, 32, 128):
        t = torch.arange(n, dtype=torch.float64, device=device) / n
        field = torch.stack((-t.sin(), t.cos(), torch.zeros_like(t)), -1)[None, :, None]
        u, b, _ = model.build_pcs_factors(field, 1.0, 0.0, 1 / n)
        start = model.lift(field.new_tensor([[[1., 0., 0.]]]))
        path, _ = model.pcs_wy_scan_chunked(u, b, start)
        error = torch.linalg.vector_norm(path[0, -1, 0] -
                                         field.new_tensor((math.cos(1), math.sin(1), 0))).item()
        errors.append(error)
    require(errors[2] < errors[1] < errors[0] and errors[2] < .01, "Moving-field probe failed")
    out["E4"]["moving_field_gamma0_errors"] = errors


def sticking_probe(device):
    # A real PCS slice with a constant protected component and a contracting
    # component resolves the signed scalar witness inside the actual PCS store.
    codes = torch.arange(-2, 3, dtype=torch.float32, device=device)
    psi = torch.zeros(1, len(codes), 2, 2, device=device)
    psi[..., 0, 0] = .5
    psi[..., 1, 0] = codes * model.LSB
    field = torch.zeros(1, 12, len(codes), 3, device=device)
    field[..., 2] = 1
    u, beta, _ = model.build_pcs_factors(field, -math.log(.8), 0.)
    matrix = model.pcs_matrices(u, beta)
    output = {}
    for mode in (model.NEAREST, model.TRUNCATE):
        audit = Audit()
        path, _ = model.pcs_recurrent(matrix, psi, mode, 16, audit)
        final = (path[0, -1, :, 1, 0] / model.LSB).int().tolist()
        first = (path[0, 0, :, 1, 0] / model.LSB).int().tolist()
        output[mode] = {"first_codes": first, "final_codes": final,
                        "fixed_count": sum(x == y for x, y in zip(range(-2, 3), first)),
                        "audit": audit.report()}
    require(output[model.NEAREST]["final_codes"] == [-2, -1, 0, 1, 2]
            and output[model.TRUNCATE]["final_codes"] == [0] * 5,
            "E4 scalar PCS recurrence did not separate rounding modes")
    return {"passed": True, "q": "4/5", "fixture_codes": output}


class Deadline(RuntimeError):
    pass


class Guard:
    def __init__(self, device, sampler=None, start=None):
        self.device, self.sampler = device, sampler
        self.start = time.monotonic() if start is None else start
        self.end = self.start + sum(PHASES.values())
        self.phase_end = self.end

    def check(self, end=math.inf):
        if self.device.type == "cpu":
            return
        now = time.monotonic()
        if now >= min(end, self.phase_end, self.end):
            raise Deadline("Time budget reached")
        if (torch.cuda.max_memory_reserved() > VRAM or
                self.sampler is not None and self.sampler.peak_mib > VRAM / 2**20):
            raise Deadline("2.5 GiB VRAM ceiling exceeded")

    def phase(self, name, payload, function):
        start = time.monotonic()
        self.phase_end = min(self.end, start + PHASES[name])
        if self.device.type == "cuda":
            # A wall clock independent of the cooperative checks covers JIT and I/O.
            signal.setitimer(signal.ITIMER_REAL, max(.001, self.phase_end - start))
        try:
            if self.device.type == "cuda":
                print(f"{name} started with {PHASES[name]} s budget", flush=True)
            function()
        finally:
            if self.device.type == "cuda":
                signal.setitimer(signal.ITIMER_REAL, 0)
            payload["phase_seconds"][name] = time.monotonic() - start


class NVMLSampler:
    def __init__(self):
        self.points = []
        self.peak_mib = 0.
        self.proc = subprocess.Popen(["nvidia-smi", "-i", "0", "--query-gpu=power.draw,memory.used",
                                      "--format=csv,noheader,nounits", "-lms", "250"],
                                     stdout=subprocess.PIPE, text=True)
        self.thread = threading.Thread(target=self.capture, daemon=True)
        self.thread.start()

    def capture(self):
        for row in csv.reader(self.proc.stdout):
            try:
                watts, memory = map(float, row)
            except ValueError:
                continue
            if math.isfinite(watts) and math.isfinite(memory):
                self.points.append((time.monotonic(), watts, memory))
                self.peak_mib = max(self.peak_mib, memory)

    def finish(self):
        self.proc.terminate()
        try:
            self.proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            self.proc.kill()
            self.proc.wait(timeout=2)
        self.thread.join(timeout=2)
        self.proc.stdout.close()
        points = self.points[:]
        energy = sum((b[0] - a[0]) * (a[1] + b[1]) / 2 for a, b in zip(points, points[1:]))
        span = points[-1][0] - points[0][0] if len(points) > 1 else 0
        return {"method": "NVML through nvidia-smi, 250 ms, gross board power",
                "samples": len(points), "span_s": span, "joules": energy if span else None,
                "mean_w": energy / span if span else None, "peak_w": max((p[1] for p in points), default=None),
                "peak_vram_mib": self.peak_mib}


def gpu_snapshot():
    gpu = subprocess.check_output(["nvidia-smi", "-i", "0", "--query-gpu=name,memory.total,memory.used,uuid",
                                   "--format=csv,noheader,nounits"], text=True, timeout=5)
    name, total, used, uuid = (part.strip() for part in next(csv.reader([gpu])))
    raw = subprocess.check_output(["nvidia-smi", "-i", "0", "--query-compute-apps=pid",
                                   "--format=csv,noheader,nounits"], text=True, timeout=5)
    return {"name": name, "total_mib": int(total), "used_mib": int(used), "uuid": uuid,
            "compute_pids": [int(pid) for pid in raw.splitlines() if pid.strip()]}


def write_result(path, payload):
    verdict = path / VERDICT
    temp = verdict.with_suffix(".tmp")
    temp.write_text(json.dumps(payload, indent=2, allow_nan=False) + "\n")
    temp.replace(verdict)
    lines = ["# CrystalSpinor-0 Stage-1B report", "", f"**{payload['status']}**", "",
             f"Device {payload['device']}. Seeds {payload['seeds']}.",
             "L2 uses L1's FFN and token-local Ewald projections, with the bank cleared per token.",
             "Both Q1.15 modes share linear and sphere quantization. They differ at recurrent writes.",
             "Q1.15 uses strict dyadic stores with widened floating-point arithmetic between them.",
             "", "## Track E", ""]
    for name, probe in sorted(payload["track_e"].items()):
        lines.append(f"- {name} passed {probe['passed']}")
    if payload.get("interruption"):
        lines += ["", f"Interruption — {payload['interruption']}"]
    lines += ["", "## Track L", "",
              "| Arm | Seed | Parameters | Updates T1/T2/T3 | T1 1x/4x BPB | Recall / decoy | OOD T3 K=4/8/12 |",
              "|---|---:|---:|---|---|---|---|"]
    for row in payload["runs"]:
        evaluated = row.get("eval", {}).get("fp32", {})
        sizes = (16, 64) if payload["device"] == "cpu" else (128, 512)
        tasks = [str(row["steps"][task]) for task in TASKS]
        cells = []
        for task, keys, k, metric in (("T1", map(str, sizes), ("4",) * 2, "bpb"),
                                       ("T2", ("recall_1", "decoy_1"), ("4",) * 2, "accuracy"),
                                       ("T3", ("ood",) * 3, ("4", "8", "12"), "accuracy")):
            numbers = [evaluated.get(task, {}).get(case, {}).get(depth, {}).get(metric)
                       for case, depth in zip(keys, k)]
            cells.append(" / ".join(f"{v:.4f}" if v is not None else "—" for v in numbers))
        arm = row["arm"]
        lines.append(f"| {arm} | {row['seed']} | {payload['parameters'][arm]:,} | "
                     f"{'/'.join(tasks)} | {' | '.join(cells)} |")
    lines += ["", "## Precision and calibration", ""]
    for row in payload["runs"]:
        if "q115_bpb_delta_nearest_minus_truncate" in row:
            lines.append(f"- {row['arm']} / {row['seed']} Q1.15 nearest − truncate BPB "
                         f"{row['q115_bpb_delta_nearest_minus_truncate']}")
    for seed, item in payload["calibration"].items():
        matches = sum(held["matched"] for held in item["heldout"].values())
        lines.append(f"- L4 seed {seed} held-out Lyapunov matches {matches}/3 on a 21-point calibration grid.")
    if "gates" in payload:
        lines += ["", "## Screening gates", "",
                  *(f"- {name} {status}" for name, status in payload["gates"].items())]
    if payload.get("telemetry"):
        telemetry = payload["telemetry"]
        lines += ["", "## GPU telemetry and teardown", "",
                  f"NVML samples {telemetry['samples']}, energy {telemetry['joules']} J, "
                  f"peak board memory {telemetry['peak_vram_mib']} MiB.",
                  f"Post-exit teardown verified {payload.get('teardown_verified', False)}."]
    report = path / REPORT
    temp = report.with_suffix(".tmp")
    temp.write_text("\n".join(lines) + "\n")
    temp.replace(report)


def budget_alarm(_sig, _frame):
    raise Deadline("Phase wall-clock budget reached")


def optimizer_for(net, device):
    return torch.optim.AdamW(net.parameters(), lr=.003, weight_decay=.01, fused=device.type == "cuda")


def warmup(device, guard, payload, train):
    # Compile the fixed training-shape PCS primitive once for all spin arms,
    # including its backward pass. Evaluation keeps the dynamic eager scan.
    model.compiled_pcs = torch.compile(model.pcs_wy_scan_chunked, fullgraph=True, dynamic=False)
    for arm in model.ARMS:
        guard.check()
        torch.random.default_generator.manual_seed(SEEDS[0])
        net = model.model_for(arm).to(device)
        opt = optimizer_for(net, device)
        train_update(net, opt, "T1", SEEDS[0], 0, train, device)
        start = time.monotonic()
        _, tokens = train_update(net, opt, "T1", SEEDS[0], 0, train, device)
        rate = tokens / (time.monotonic() - start)
        payload.setdefault("warmup_tokens_per_s", {})[arm] = rate
        del net, opt
    # Build both strict recurrent kernels and verify the rounding witness before Track E.
    sticking_probe(device)
    with torch.inference_mode():
        net = model.model_for("L1").to(device).eval()
        anchor = net.embed(torch.zeros(2, 32, dtype=torch.long, device=device))
        require(bool(net.refine(anchor, anchor, mode=model.NEAREST).isfinite().all()),
                                   "Strict recurrence warmup produced nonfinite state")
        net.refine(anchor, anchor, mode=model.TRUNCATE)
    torch.cuda.synchronize()
    guard.check()
    payload["warmup_80k_target_met"] = payload["warmup_tokens_per_s"]["L1"] >= 80_000


def train_all(path, payload, device, guard, train, smoke):
    for seed in payload["seeds"]:
        for arm in model.ARMS:
            guard.check()
            start = time.monotonic()
            torch.random.default_generator.manual_seed(seed)
            net = model.model_for(arm).to(device)
            opt = optimizer_for(net, device)
            row = {"arm": arm, "seed": seed, "steps": dict.fromkeys(TASKS, 0),
                   "tokens": 0, "loss": {}, "eval": {}}
            payload["runs"].append(row)
            # Stop only between complete T1/T2/T3 cycles. The hard phase timeout
            # may still interrupt an incomplete final cycle and marks it partial.
            last_triplet = None
            for index in range(3 if smoke else TRAIN_STEPS):
                if index % 3 == 0 and index:
                    now = time.monotonic()
                    estimate = (now - last_triplet) * 1.15
                    if now + estimate >= min(start + TRAIN_SECONDS, guard.phase_end):
                        break
                if index % 3 == 0:
                    last_triplet = time.monotonic()
                guard.check()
                task = TASKS[index % 3]
                loss, tokens = train_update(net, opt, task, seed, index, train, device, smoke)
                row["steps"][task] += 1
                row["loss"][task] = loss
                row["tokens"] += tokens
            row["train_seconds"] = time.monotonic() - start
            row["tokens_per_s"] = row["tokens"] / row["train_seconds"]
            checkpoint = path / "checkpoints" / f"{arm}_{seed}.pt"
            temporary = checkpoint.with_suffix(".tmp")
            torch.save({"weights": net.state_dict(), "steps": row["steps"]}, temporary)
            temporary.replace(checkpoint)
            row["checkpoint"] = str(checkpoint.relative_to(path))
            del net, opt
            write_result(path, payload)


def load_model(path, row, device):
    net = model.model_for(row["arm"]).to(device).eval()
    data = torch.load(path / row["checkpoint"], map_location="cpu", weights_only=True)
    net.load_state_dict(data["weights"])
    return net


@torch.inference_mode()
def evaluate_all(path, payload, device, guard, cal, test, smoke):
    grouped = {(row["arm"], row["seed"]): row for row in payload["runs"]}
    settings = {}
    for seed in payload["seeds"]:
        guard.check()
        first, fourth = [load_model(path, grouped[arm, seed], device) for arm in ("L1", "L4")]
        item, cfg = lyapunov(first, fourth, seed, cal, test, device, smoke)
        payload["calibration"][str(seed)] = item
        settings[seed] = cfg
        del first, fourth
        write_result(path, payload)
    # Across all checkpoints, finish FP32 before precision modes. The verdict
    # preserves partial measurements without assigning gates to missing data.
    frozen = {}
    for mode in MODES:
        for row in payload["runs"]:
            guard.check()
            net = load_model(path, row, device)
            seed, arm = row["seed"], row["arm"]
            cfg = settings[seed] if arm == "L4" else {}
            if mode == "w4a8":
                frozen = activation_calibration(net, seed, cal, device, smoke, cfg)
            p = Precision(mode, frozen=frozen)
            out = row["eval"].setdefault(mode, {})
            for task, case, batch, depths in eval_cases(seed, test, smoke):
                guard.check()
                out.setdefault(task, {})[case] = eval_one(net, task, batch, depths, p, device, smoke, cfg)
            out["audit"] = p.audit.report()
            del net, p
            if mode == "q115_truncate":
                a = row["eval"]["q115_nearest"]["T1"]
                b = out["T1"]
                row["q115_bpb_delta_nearest_minus_truncate"] = {
                    length: a[length]["4"]["bpb"] - b[length]["4"]["bpb"] for length in a}
            write_result(path, payload)


def screening_gates(payload):
    gates = {name: [] for name in ("G1 precision", "G2 recall", "G3 bytes", "G4 phase", "G5 exit")}
    rows = {(r["arm"], r["seed"]): r for r in payload["runs"]}

    def get(arm, seed, mode, task, case, depth, metric):
        return rows[arm, seed]["eval"][mode][task][case][str(depth)][metric]

    for seed in payload["seeds"]:
        try:
            def value(arm, task, case, k, metric="accuracy", mode="fp32"):
                return get(arm, seed, mode, task, case, k, metric)

            l1_bpb = value("L1", "T1", "512", 4, "bpb")
            t1 = [(case, depth, row["bpb"])
                  for case, depths in rows["L1", seed]["eval"]["fp32"]["T1"].items()
                  for depth, row in depths.items()]
            accuracy = [(task, case, depth, row["accuracy"])
                        for task in ("T2", "T3")
                        for case, depths in rows["L1", seed]["eval"]["fp32"][task].items()
                        if case != "decoy_1"
                        for depth, row in depths.items() if depth != "1"]
            gates["G1 precision"].append(all(
                all(value("L1", "T1", case, k, "bpb", mode) - score <= .01 for case, k, score in t1)
                and all(score - value("L1", task, case, k, mode=mode) <= .005
                        for task, case, k, score in accuracy)
                for mode in ("w4a8", "q115_nearest", "q115_truncate")))
            single = value("L1", "T2", "recall_1", 4)
            gates["G2 recall"].append(single >= .95 and value("L1", "T2", "recall_4", 4) >= .8
                                      and value("L2", "T2", "recall_1", 4) <= .15
                                      and value("L1", "T2", "decoy_1", 4) <= .10)
            gates["G3 bytes"].append(value("L3", "T1", "512", 4, "bpb") - l1_bpb >= .15
                                     and value("L1", "T1", "128", 4, "bpb") -
                                     value("L3", "T1", "128", 4, "bpb") <= .08)
            held = payload["calibration"][str(seed)]
            if all(item["matched"] for item in held["heldout"].values()):
                gates["G4 phase"].append(all(held["dt_2p5_finite"].values()) and
                                         (value("L1", "T3", "ood", 12) - value("L4", "T3", "ood", 12) >= .05
                                          or value("L4", "T1", "512", 4, "bpb") - l1_bpb >= .03))
            ood = value("L1", "T3", "ood", 12)
            id4 = value("L1", "T3", "id", 4)
            gates["G5 exit"].append(ood - value("L5", "T3", "ood", 12) >= .05
                                    and ood - value("L1", "T3", "ood", 4) >= .03
                                    and id4 - value("L5", "T3", "id", 4) >= -.01
                                    and all(id4 - value("L1", "T3", "id", k) <= .01 for k in (8, 12)))
        except KeyError:
            continue
    return {name: ("PASS" if all(checks) else "FAIL") if len(checks) == len(SEEDS) else "NOT_EVALUATED"
            for name, checks in gates.items()}


def workflow(path, smoke, launch_time=None):
    device = torch.device("cpu" if smoke else "cuda:0")
    torch.set_num_threads(2)
    train, cal, held, dataset = corpus(smoke)
    initial = None if smoke else gpu_snapshot()
    if not smoke:
        require(initial["name"] == "NVIDIA GeForce RTX 3080 Laptop GPU" and initial["total_mib"] == 8192,
                f"Unexpected GPU identity {initial}")
        require(initial["used_mib"] < 50 and not initial["compute_pids"], "RTX 3080 is not idle")
        signal.signal(signal.SIGALRM, budget_alarm)
        # Leave capacity for the CUDA context and non-PyTorch allocations.
        torch.cuda.set_per_process_memory_fraction(2.25 / 8.0, 0)
        torch.cuda.reset_peak_memory_stats()
    sampler = None if smoke else NVMLSampler()
    guard = Guard(device, sampler, launch_time)
    (path / "checkpoints").mkdir(parents=True, exist_ok=True)
    payload = {"status": "RUNNING", "device": device.type, "torch": torch.__version__,
               "seeds": [SEEDS[0]] if smoke else list(SEEDS), "parameters": model.arm_counts(),
               "arms": model.ARMS, "budgets_seconds": PHASES, "training_slot_seconds": TRAIN_SECONDS,
               "vram_ceiling_bytes": VRAM, "dataset": dataset, "initial_gpu": initial,
               "phase_seconds": {}, "track_e": {}, "runs": [], "calibration": {},
               "source_sha256": {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
                                 for name in ("run_stage1b_rtx3080.py", "crystalspinor_model_v1b.py")},
               "quantization": {"linear": "covering pow2, nearest-even in both Q1.15 runs",
                                "sphere": "strict Q1.15, nearest-even in both runs",
                                "recurrent": "strict Q1.15, selected rounding at every PCS and Ewald write",
                                "arithmetic": "FP32 widened accumulation and nonlinearities, dyadic stores"}}
    write_result(path, payload)
    try:
        guard.phase("warmup", payload, lambda: None if smoke else warmup(device, guard, payload, train))
        guard.phase("track_e", payload, lambda: track_e(device, smoke, payload["track_e"], guard.check))
        write_result(path, payload)
        guard.phase("track_l", payload, lambda: train_all(path, payload, device, guard, train, smoke))
        guard.phase("eval", payload, lambda: evaluate_all(path, payload, device, guard, cal, held, smoke))
        payload["status"] = "CPU_SMOKE_PASSED" if smoke else "WORKER_COMPLETE"
    except (Deadline, RuntimeError, ValueError) as error:
        payload["status"] = "PARTIAL"
        payload["interruption"] = f"{type(error).__name__} {error}"
        write_result(path, payload)
        if smoke:
            raise
    finally:
        if not smoke:
            # The supervisor performs the nvidia-smi check after this context exits.
            def teardown():
                gc.collect()
                torch.cuda.synchronize()
                payload["peak_torch_allocated_bytes"] = torch.cuda.max_memory_allocated()
                payload["peak_torch_reserved_bytes"] = torch.cuda.max_memory_reserved()
                torch.cuda.empty_cache()
                payload["torch_allocated_after_teardown_bytes"] = torch.cuda.memory_allocated()
                payload["torch_reserved_after_teardown_bytes"] = torch.cuda.memory_reserved()
                payload["telemetry"] = sampler.finish()

            try:
                guard.phase("teardown", payload, teardown)
            except (Deadline, RuntimeError) as error:
                payload["status"] = "PARTIAL"
                payload["teardown_error"] = str(error)
            payload["gates"] = screening_gates(payload)
            payload["worker_elapsed_s"] = time.monotonic() - guard.start
        write_result(path, payload)
    return 0 if payload["status"] != "PARTIAL" else 1


def gpu_supervisor(path):
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1",
            "Use the registered host_resource_guard.py command for GPU launch")
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "0", "Set CUDA_VISIBLE_DEVICES=0 for the GPU launch")
    path.mkdir(parents=True, exist_ok=True)
    start = time.monotonic()
    # Record run-specific evidence even if the worker fails before initialization.
    payload = {"status": "STARTING", "device": "cuda", "seeds": list(SEEDS),
               "runs": [], "parameters": {}, "calibration": {}, "track_e": {}}
    write_result(path, payload)
    build = Path(tempfile.mkdtemp(prefix=".stage1b-build-", dir=path))
    env = dict(os.environ, TORCHINDUCTOR_CACHE_DIR=str(build / "inductor"),
               TRITON_CACHE_DIR=str(build / "triton"), TMPDIR=str(build))
    command = [sys.executable, "-I", "-B", str(Path(__file__).resolve()),
               "--worker", "--output-dir", str(path), "--launch-time", str(start)]
    try:
        proc = subprocess.run(command, env=env, timeout=max(1, 862 - (time.monotonic() - start)))
        error = None if proc.returncode == 0 else f"GPU worker returned {proc.returncode}"
    except subprocess.TimeoutExpired:
        error = "GPU worker exhausted its teardown reservation"
    payload = json.loads((path / VERDICT).read_text())
    if error:
        payload.setdefault("interruption", error)
    try:
        payload["post_exit_gpu"] = post = gpu_snapshot()
        payload["teardown_verified"] = (payload.get("torch_allocated_after_teardown_bytes") == 0
                                        and post["used_mib"] < 50 and not post["compute_pids"])
    except (OSError, ValueError, subprocess.SubprocessError) as exc:
        payload["teardown_verified"] = False
        payload["teardown_error"] = str(exc)
    payload["elapsed_s"] = time.monotonic() - start
    payload["status"] = ("COMPLETE" if not error and payload.get("teardown_verified")
                         and payload["status"] == "WORKER_COMPLETE"
                         and payload.get("warmup_80k_target_met")
                         and all(sum(row["steps"].values()) >= 300 for row in payload["runs"])
                         and payload.get("telemetry", {}).get("samples", 0) >= 2
                         and payload.get("telemetry", {}).get("peak_vram_mib", math.inf) <= VRAM / 2**20
                         and payload["elapsed_s"] <= sum(PHASES.values()) else "PARTIAL")
    write_result(path, payload)
    return 0 if payload["status"] == "COMPLETE" else 1


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--cpu-smoke", action="store_true")
    group.add_argument("--worker", action="store_true", help=argparse.SUPPRESS)
    parser.add_argument("--launch-time", type=float, help=argparse.SUPPRESS)
    parser.add_argument("--output-dir", type=Path)
    args = parser.parse_args()
    path = (args.output_dir or HERE / ("stage1b_cpu_smoke" if args.cpu_smoke else ".")).resolve()
    require(path.is_relative_to(HERE), "Stage-1B output must stay inside the project")
    if args.cpu_smoke:
        require(os.environ.get("CUDA_VISIBLE_DEVICES") == "", "CPU smoke requires CUDA_VISIBLE_DEVICES=''")
        path.mkdir(parents=True, exist_ok=True)
        return workflow(path, True)
    if args.worker:
        require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
                and os.environ.get("CUDA_VISIBLE_DEVICES") == "0" and args.launch_time is not None,
                "GPU worker requires the supervised host guard")
        return workflow(path, False, args.launch_time)
    return gpu_supervisor(path)


if __name__ == "__main__":
    raise SystemExit(main())

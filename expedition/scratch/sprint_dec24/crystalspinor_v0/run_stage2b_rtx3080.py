#!/usr/bin/env python3
"""Stage-2B guarded RTX 3080 Laptop protocol."""
from __future__ import annotations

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
import statistics
import subprocess
import sys
import threading
import tempfile
import time

PROCESS_START = time.monotonic()
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))

import numpy as np
import torch
from torch import nn
from torch.nn import functional as F

import crystalspinor_model_v2b as model

SEEDS = (101, 202, 303)
TASKS = ("T1", "T2", "T3")
TRAIN_SECONDS = 75
BATCH, MICRO, TRAIN_STEPS = 32, 32, 1200
VRAM = int(2.5 * 2**30)
MODES = {"fp32": None, "q115_nearest": model.NEAREST,
         "q115_truncate": model.TRUNCATE, "w8a8": None, "feedback": model.FEEDBACK, "row_pow2": model.NEAREST}
VERDICT = "STAGE2B_VERDICT.json"
REPORT = "CRYSTALSPINOR_V0_STAGE2B_REPORT.md"


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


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
        "source": "Stage-1 cached WikiText-2 byte split, with disjoint Stage-1C calibration",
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


def packed_recall(random, batch, length=256):
    """Eight distinct keys, independent values, random order of eight queries."""
    x = random.integers(32, 64, (batch, length))
    x[:, 0] = 113
    rows = np.arange(batch)[:, None]
    slots = np.sort(random.random((batch, 9)).argsort(1)[:, :8], axis=1) * 4 + 8
    keys = random.random((batch, 16)).argsort(1)[:, :8] + 80
    values = random.integers(96, 112, keys.shape)
    order = random.random(keys.shape).argsort(1)
    pos = np.broadcast_to(np.arange(length-120, length, 16), keys.shape).copy()
    x[rows, slots] = keys
    x[rows, slots + 1] = values
    x[rows, pos - 1] = 112
    x[rows, pos] = keys[rows, order]
    return x, values[rows, order], pos


def packed_math(random, batch):
    # Disjoint causal 32-token slots. Alternate the operation within each row.
    x, y, pos = math_batch(random, batch*8, (1, 4), 32)
    return x.reshape(batch, 256), y.reshape(batch, 8), pos.reshape(batch, 8) + 32*np.arange(8)


def training_batch(task, seed, index, stream):
    random = rng(task, seed, index)
    if task == "T2":
        return packed_recall(random, BATCH)
    if task == "T3":
        return packed_math(random, BATCH)
    return lm_batch(stream, random, BATCH, 256)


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
        rows = torch.arange(len(x), device=device)
        position = (rows[:, None] if position.ndim == 2 else rows, position)
    return x, y, position


def task_logits(net, state, ids, target, position, task, linear, boundary):
    logits = net.readout(state, position, linear, boundary)
    if task == "T2":
        return logits[..., 96:112], target - 96
    if task == "T3":
        parity = ids[position] == 118
        logits = logits[..., 120:125].masked_fill(
            parity[..., None] & (torch.arange(5, device=ids.device) >= 2), -torch.inf)
        return logits, target - 120
    return logits, target


def objective(net, task, tensors):
    ids, target, position = tensors
    anchor = net.embed(ids)
    state = anchor
    for _ in range(4):
        state = net.refine(state, anchor, model.mixed_linear)
    logits, labels = task_logits(net, state, ids, target, position, task,
                                  model.mixed_linear, model.identity_boundary)
    loss = F.cross_entropy(logits.flatten(0, -2), labels.flatten())
    loss.backward()
    norm = nn.utils.clip_grad_norm_(net.parameters(), 1.0)
    return torch.stack((loss.detach(), norm))


class TrainingGraphs:
    """Capture only the shape-static forward/backward. AdamW and LR stay eager."""
    def __init__(self, net, opt, batches, device):
        self.net, self.opt, self.device = net, opt, device
        self.graphs = {}
        self.inputs = {}
        self.outputs = {}
        side = torch.cuda.Stream()
        side.wait_stream(torch.cuda.current_stream())
        with torch.cuda.stream(side):
            for i, task in enumerate(TASKS):
                tensors = to_device(batches[i], device)
                self.inputs[task] = tensors
                opt.zero_grad(set_to_none=False)
                objective(net, task, tensors)
        torch.cuda.current_stream().wait_stream(side)
        # Preallocate stable gradient buffers shared by all three tasks.
        grads = [p.grad for p in net.parameters()]
        require(all(x is not None for x in grads), "missing gradient")
        torch.cuda.synchronize()
        torch.cuda.empty_cache()
        pool = torch.cuda.graph_pool_handle()
        for task in TASKS:
            graph = torch.cuda.CUDAGraph()
            with torch.cuda.graph(graph, pool=pool, stream=side):
                opt.zero_grad(set_to_none=False)
                self.outputs[task] = objective(net, task, self.inputs[task])
            self.graphs[task] = graph
            require(all(x is p.grad for x,p in zip(grads, net.parameters())), "unstable grad buffer")

    def step(self, step, batch):
        task = TASKS[step%3]
        ids, labels, position = self.inputs[task]
        ids.copy_(torch.from_numpy(batch[0]))
        labels.copy_(torch.from_numpy(batch[1]))
        if position is not None:
            position[1].copy_(torch.from_numpy(batch[2]))
        self.opt.param_groups[0]["lr"] = .003 * (1 + math.cos(math.pi * step / TRAIN_STEPS)) / 2
        self.graphs[task].replay()
        self.opt.step()
        return self.outputs[task].clone()


def training_batches(seed, stream):
    batches = []
    digest = hashlib.sha256()
    for i in range(TRAIN_STEPS):
        batch = training_batch(TASKS[i%3], seed, i, stream)
        for a in batch:
            if a is not None:
                digest.update(a.tobytes())
        batches.append(batch)
    return batches, digest.hexdigest()


class Audit:
    """Collect device-side reductions and copy grouped statistics when the run ends."""
    def __init__(self):
        self.groups = defaultdict(list)
        self.rate_pairs = []
        self.denominators = []
        self.crest = []
        self.dynamic = False
        self.stick = []

    def __call__(self, name, before, after, lsb):
        finite = before.isfinite()
        absolute = torch.where(finite, before.abs(), 0)
        q115 = name != "w8a8"
        low, high = (-32768, 32767) if q115 else (-127, 127)
        if name == "ewald_q411":
            low, high = -16384, 16383
        ratio = before / lsb
        residual = torch.where(finite, ((before - after) / lsb).abs(), 0)
        stats = torch.stack((absolute.amax(), residual.amax(),
                             ((ratio < low) | (ratio > high)).sum().double(), (~(finite & after.isfinite())).sum()))
        self.groups[name].append((stats, before.numel()))

    def stuck(self, old, raw, new):
        changed = old.ne(0) & old.ne(raw)
        self.stick.append(torch.stack(((changed & new.eq(old)).sum(), changed.sum())))

    def kernel(self, name, stats, count):
        if stats.shape[1] == 6:
            self.stick.append(stats[:, 4:].to(torch.int64).sum(0))
            stats = stats[:, :4]
        reduced = torch.cat((stats[:, :2].amax(0), stats[:, 2:].sum(0, dtype=torch.float64)))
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
            clips, nonfinite = reduced[:, 2:].sum(0,dtype=torch.float64).tolist()
            result[name] = {"pre_store_peak": peak, "max_residual_lsb": residual,
                            "saturation": int(clips), "nonfinite": int(nonfinite),
                            "values": sum(count for _, count in values)}
        if self.rate_pairs:
            n1, n2, t1, t2, total = torch.stack(self.rate_pairs).sum(0).tolist()
            result["r_stick"] = {"nearest_code1": n1, "nearest_code2": n2,
                                 "truncate_code1": t1, "truncate_code2": t2, "rates": total}
        if self.stick:
            same, changed = torch.stack(self.stick).sum(0).tolist()
            result["live_stick"] = dict(stuck=same, eligible=changed,
                                        fraction=same/changed if changed else None)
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
        self.audit.dynamic = name == "row_pow2"

    def linear(self, module, x, *, weight=None):
        if self.collect is not None:
            peak = x.abs().amax()
            self.collect[module] = torch.maximum(self.collect.get(module, peak), peak)
        xw = module.weight if weight is None else weight
        if self.name == "fp32":
            return F.linear(x, xw, module.bias)
        if module not in self.weights:
            if self.name == "w8a8":
                groups = F.pad(xw, (0, (-xw.shape[-1]) % 128)).unflatten(-1, (-1, 128))
                peak = groups.abs().amax(-1, keepdim=True)
                scale = torch.where(peak > 0, (peak / 127) * (1 + 2**-22), 1)
                quant = ((groups / scale).round().clamp(-127, 127) * scale).flatten(1)[:, :xw.shape[-1]]
                self.audit("w8a8", groups, quant.reshape_as(groups) if groups.numel()==quant.numel() else F.pad(quant, (0, (-xw.shape[-1]) % 128)).reshape_as(groups), scale)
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
        if x.is_cuda:
            if self.name == "w8a8":
                return F.linear(model.audited_store(x, 2, self.audit, "w8a8"), quant, bias)
            activated = model.audited_store(x, 1, self.audit, "linear_input")
            raw = F.linear(activated, quant, bias)
            return model.audited_store(raw, 1, self.audit, "linear_output")
        if self.name == "w8a8":
            peak = x.abs().amax()
            scale = torch.where(peak > 0, (peak / 127) * (1 + 2**-22), 1)
            activated = (x / scale).round().clamp(-127, 127) * scale
            self.audit("w8a8", x, activated, scale)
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
        if x.is_cuda:
            return model.audited_store(x, 0, self.audit, name)
        sphere = x.unflatten(-1, (-1, 3))
        crest = sphere.abs().amax(-1) / sphere.square().mean(-1).clamp_min(1e-30).sqrt()
        self.audit.crest.append(crest.amax())
        quant = model.q214(x)
        self.audit(name, x, quant, model.Q214)
        return quant


def eval_cases(seed, stream, smoke):
    sizes = (16, 32, 64) if smoke else (256, 1024)
    # Pair 256 windows by starting byte, scoring each requested length in full.
    big = sizes[-1]
    count = 1 if smoke else 256
    strip = lm_batch(stream, rng("T1", seed, 10001), count, big)
    for length in sizes:
        yield "T1", str(length), (strip[0][:,:length], strip[1][:,:length], None), (4,)
    for needles in ((1,) if smoke else (1, 4, 8)):
        yield "T2", f"recall_{needles}", recall_batch(rng("T2", seed, 10001 + needles),
                                                     2 if smoke else 256, big, needles), (4,)
    x,y,pos = recall_batch(rng("T2", seed, 10002), 2 if smoke else 256, big, 1)
    perm = rng("T2", seed, 10040).permutation(len(y))
    x[:, :44] = x[perm, :44]
    yield "T2", "permutation", (x, y, pos), (4,)
    # Same record layout, same queries and same scored old values as the paired recall set.
    yield "T2", "decoy_1", recall_batch(rng("T2", seed, 10002), 2 if smoke else 256, big, 1, True), (4,)
    for label, depths in (("id", (1, 4)), ("ood", (5, 8))):
        size = 4 if smoke else 256
        yield "T3", label, math_batch(rng("T3", seed, 10001 + depths[0]), size, depths, 32), (1, 4, 8, 12)


def eval_one(net, task, batch, depths, precision, device, smoke, settings):
    out = {k: [] for k in depths}
    micro = 2 if smoke else min(256, 32768 // batch[0].shape[1])
    linear, boundary = precision.linear, precision.boundary
    bad = torch.zeros((),dtype=torch.int64,device=device)
    for offset in range(0, len(batch[0]), micro):
        ids, target, position = to_device(batch, device, slice(offset, offset + micro))
        anchor = net.embed(ids, boundary)
        state = anchor
        for k in range(1, max(depths) + 1):
            state = net.refine(state, anchor, linear, boundary, mode=MODES[precision.name],
                               audit=precision.audit if MODES[precision.name] else None,
                               **settings)
            bad += (~state.isfinite()).sum()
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
    require(not bad.item(), "Nonfinite evaluation state")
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
    if not hasattr(net,"cfg"):
        kicked = state + .01 * F.normalize(vector,dim=-1).flatten(-2)
    distance = torch.linalg.vector_norm(state - kicked).clamp_min(1e-30)
    for _ in range(4):
        # Fuse the two copies in the independent batch dimension.
        state, kicked = net.refine(torch.cat((state, kicked)), torch.cat((anchor, anchor)),
                                  **settings).chunk(2)
    gain = (torch.linalg.vector_norm(state - kicked) / distance).item()
    return math.log(max(gain, 1e-30)) / 4 if math.isfinite(gain) else None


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
        if not torch.equal(a.spin, b.spin) or not torch.equal(a.history, b.history):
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
                     "whole_sequence_tolerance": tolerance, "allocated_carry_bytes": (carry_values + sum(s.history.numel() for s in carry.layers)) * 4 + 8,
                     "q115_grid_equivalent_carry_bytes": carry_values * 2 + sum(s.history.numel() for s in carry.layers)*4 + 8 if mode else None}
        if mode:
            require(all(torch.equal(layer.spin, model.q115(layer.spin)) and
                        (layer.bank is None or torch.equal(layer.bank, model.q411(layer.bank)))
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
    whole, final = (model.ewald_delta_triton if key.is_cuda else model.ewald_delta_chunked)(key, key, value, gate, chunk_size=4)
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
    out["E5"] = {"passed": True, "moving_field_gamma0_errors": errors}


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


class NVMLSampler:
    def __init__(self):
        self.points = []
        self.peak_mib = 0.
        self.proc = subprocess.Popen(["nvidia-smi", "-i", "0", "--query-gpu=power.draw,memory.used",
                                      "--format=csv,noheader,nounits", "-lms", "100"],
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
        return {"method": "NVML through nvidia-smi, 100 ms, gross board power",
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


def local_training(self,x):
    """Unroll the four depthwise taps for fusion in a static training graph."""
    w=self.taps(self.local)[:,0]
    y=F.pad(x,(0,0,3,0))
    return sum(w[:,j]*y[:,j:j+x.shape[1]] for j in range(4))+self.local.bias

def linear_exit(self,x):
    y=x.unflatten(-1,(4,12,4))
    a,b,c,d=y.unbind(-1)
    w=self.weight
    y=torch.stack([a*w[:,j,0]+b*w[:,j,1]+c*w[:,j,2]+d*w[:,j,3] for j in range(4)],-1)
    return model.project_product_s2(y.flatten(-3))


def compile_glue():
    cls = model.CrystalSpinorBlockV2B
    compiled = {name:torch.compile(getattr(cls,name),dynamic=False,fullgraph=True)
            for name in ("bank_inputs","mix","factors")}
    compiled["convolve"] = torch.compile(local_training, fullgraph=True, dynamic=False)
    return compiled


def training_pair(arm,seed,device,glue):
    torch.random.default_generator.manual_seed(seed)
    net = model.model_for(arm).to(device)
    if arm!="L3":
        for block in net.blocks:
            for name,func in glue.items():
                setattr(block,name,func.__get__(block,type(block)))
    if arm=="L5":
        net.exit_head.forward = torch.compile(linear_exit,fullgraph=True,dynamic=False).__get__(net.exit_head)
    if arm=="L3":
        for block in net.blocks:
            block.forward = torch.compile(block.forward,fullgraph=True,dynamic=False)
    return net,torch.optim.AdamW(net.parameters(),lr=.003,weight_decay=.01,fused=True)


def save(payload,path):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(payload,indent=2,allow_nan=False)+"\n")
    temp.replace(path)


def energy(points,start,end,tokens):
    samples = [p for p in points if start<=p[0]<=end]
    require(len(samples)>=2, "Insufficient board power observations")
    trace = [(start,*samples[0][1:]),*samples,(end,*samples[-1][1:])]
    j = sum((b[0]-a[0])*(a[1]+b[1])/2 for a,b in zip(trace,trace[1:]))
    return dict(samples=len(samples),nvml_avg_power_w=j/(end-start),energy_j_per_tok=j/tokens,
                energy_tok_per_j=tokens/j,energy_wh_run=j/3600,
                peak_vram_mib=max(p[2] for p in samples))


def cleanup_cuda():
    """Release captured graphs and compiler caches. Retain every counter reading."""
    readings = []
    for attempt in range(3):
        torch.cuda.synchronize()
        gc.collect()
        torch.compiler.reset()
        if attempt:
            from torch._inductor.codecache import PyCodeCache
            PyCodeCache.cache_clear()
        clear()
        readings.append(dict(allocated=torch.cuda.memory_allocated(),
                             reserved=torch.cuda.memory_reserved()))
        if not any(readings[-1].values()):
            break
        time.sleep(.1)
    return readings


def guarded(script,path,fn,timeout,worker):
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE")=="1" and
            os.environ.get("TRITON_DEFAULT_FP_FUSION")=="1" and
            os.environ.get("CUDA_VISIBLE_DEVICES")=="0" and
            os.environ.get("PYTORCH_CUDA_ALLOC_CONF")=="expandable_segments:True",
            "Use host_resource_guard.py with CUDA_VISIBLE_DEVICES=0 and expandable segments")
    if worker:
        torch.set_num_threads(2)
        device = torch.device("cuda:0")
        torch.cuda.set_device(device)
        torch.cuda.init()
        torch.cuda.set_per_process_memory_fraction(2.2/8.,0)
        torch.cuda.reset_peak_memory_stats(device)
        sampler = NVMLSampler()
        data = json.loads(path.read_text())
        import traceback
        failure = None
        try:
            fn(device,data,sampler)
            torch.cuda.synchronize()
            data["worker_complete"] = True
        except Exception:
            failure = data["interruption"] = traceback.format_exc()
        finally:
            data["cleanup_samples"] = cleanup_cuda()
            data.update(peak_torch_allocated_bytes=torch.cuda.max_memory_allocated(),
                        peak_torch_reserved_bytes=torch.cuda.max_memory_reserved(),
                        torch_allocated_after_teardown_bytes=torch.cuda.memory_allocated(),
                        torch_reserved_after_teardown_bytes=torch.cuda.memory_reserved(),
                        telemetry=sampler.finish())
            save(data,path)
        if failure:
            raise RuntimeError(failure)
        return data
    start = PROCESS_START
    initial = gpu_snapshot()
    require(initial["name"]=="NVIDIA GeForce RTX 3080 Laptop GPU" and initial["total_mib"]==8192
            and initial["used_mib"]<50 and not initial["compute_pids"],str(initial))
    save(dict(status="PARTIAL",initial_gpu=initial,torch=torch.__version__),path)
    try:
        proc = subprocess.run([sys.executable,"-I","-B",str(script),*sys.argv[1:],"--worker"],
                              timeout=timeout,env=dict(os.environ,TRITON_DEFAULT_FP_FUSION="1"))
        ok = proc.returncode==0
    except subprocess.TimeoutExpired:
        ok = False
    data = json.loads(path.read_text())
    for _ in range(10):
        post = gpu_snapshot()
        if post["used_mib"]<50 and not post["compute_pids"]:
            break
        time.sleep(.2)
    teardown = (data.get("torch_allocated_after_teardown_bytes")==0 and data.get("torch_reserved_after_teardown_bytes")==0
                and post["used_mib"]-initial["used_mib"]<50 and post["used_mib"]<50
                and not post["compute_pids"])
    data.update(post_exit_gpu=post,teardown_verified=teardown,elapsed_s=time.monotonic()-start)
    save(data,path)
    print("teardown",teardown,post,flush=True)
    if ok and data.get("worker_complete") and not teardown and fn is campaign:
        # Preserve measurements even if the mandatory cleanup gate fails.
        finalize(data)
    require(ok and teardown and data.get("worker_complete"),"Guarded run incomplete")
    data["status"] = "COMPLETE"
    save(data,path)
    return data

def clear():
    gc.collect()
    torch.cuda.synchronize()
    torch.cuda.empty_cache()


def bracket(target, probe):
    """For gamma zero only dt * alpha_scale is identifiable. Deduplicate the grid."""
    grid = {}
    def measure(a, dt):
        key = a * dt
        if key not in grid:
            cfg = dict(alpha_scale=a, dt=dt)
            value = probe(**cfg)
            require(math.isfinite(value), "nonfinite fit")
            grid[key] = dict(settings=cfg, fit_lambda=value)
        return grid[key]["fit_lambda"] - target

    for dt in (.5, .25, 1., 2.):
        for a in (.0625, .125, .25, .5, 1., 2., 4., 8.):
            measure(a, dt)
    products = sorted(grid)
    edges = [(lo, hi) for lo, hi in zip(products, products[1:])
             if (grid[lo]["fit_lambda"]-target)*(grid[hi]["fit_lambda"]-target) <= 0]
    for lo, hi in edges:
        dt = grid[lo]["settings"]["dt"]
        for _ in range(10):
            if min(abs(measure(lo/dt, dt)), abs(measure(hi/dt, dt))) < .001:
                break
            mid = (lo + hi)/2
            if measure(lo/dt, dt)*measure(mid/dt, dt) <= 0:
                hi = mid
            else:
                lo = mid
    best = min(grid.values(), key=lambda x: abs(x["fit_lambda"] - target))
    return dict(fit_target=target, brackets=edges, grid=list(grid.values()), selected=best)


def check_stores(audit):
    sites = [v for v in audit.values() if isinstance(v, dict) and "saturation" in v]
    require(all(v["nonfinite"] == v["saturation"] == 0 for v in sites), str(audit))


def cpu_preflight():
    cpu = json.loads((HERE/"STAGE2B_CPU.json").read_text())
    require(set(cpu)=={"-I -B","-I -O -B","-I -B -W error"} and
            all(x==cpu["-I -B"] and x["invariants"]=="PASS" and
                all(x["lambda_init"][str(seed)]["L1"] < -.25 and
                    x["lambda_init"][str(seed)]["L4"] < -.50 for seed in SEEDS)
                for x in cpu.values()), "CPU preflight incomplete")
    return cpu


def quick(device, data, sampler):
    from test_stage2b_cpu import parity, initial_lambdas
    cpu = cpu_preflight()
    data["lambda_init"] = initial_lambdas(device)
    data["lambda_cpu_max_gap"] = max(abs(v-cpu["-I -B"]["lambda_init"][seed][arm])
                                      for seed,row in data["lambda_init"].items() for arm,v in row.items())
    require(data["lambda_cpu_max_gap"] < 1e-3, "CPU/GPU kick mismatch")
    print("step 0", data["lambda_init"], flush=True)
    from test_stage1c_endpoints import long_parity
    data["errors"] = parity(device)
    data["long_parity"] = long_parity(device)
    data["track_e"] = {}
    track_e(device, False, data["track_e"], lambda: None)
    stream, _, held, _ = corpus(False)
    glue = compile_glue()
    net, opt = training_pair("L1", 101, device, glue)
    batches = [training_batch(TASKS[i%3], 101, i, stream) for i in range(13)]
    # Save eager references before the graph-private pool is allocated.
    references = {}
    for i, task in enumerate(TASKS):
        opt.zero_grad(set_to_none=False)
        ref = objective(net, task, to_device(batches[i], device))
        references[task] = ref.cpu(), [p.grad.cpu() for p in net.parameters()]
    clear()
    graph = TrainingGraphs(net, opt, batches, device)
    data["graph_parity"] = {}
    for task, (ref, grads) in references.items():
        graph.graphs[task].replay()
        test = graph.outputs[task].cpu()
        gap = max((test-ref).abs().max().item(), max((g-p.grad.cpu()).abs().max().item()
                                                   for g,p in zip(grads,net.parameters())))
        require(gap < 1e-4, f"graph mismatch {gap}")
        data["graph_parity"][task] = gap
    torch.cuda.synchronize()
    start = time.monotonic()
    # Controlled optimization diagnostic. Hold the 256 random associations
    # fixed for 20 updates and disclose fresh-batch performance separately.
    steps = torch.stack([graph.step(3*i+1, batches[1]) for i in range(20)])
    torch.cuda.synchronize()
    end = time.monotonic()
    require(steps.isfinite().all(), "training nonfinite")
    losses = steps[:,0].tolist()
    tokens = len(losses)*BATCH*256
    speed = tokens/(end-start)
    data["benchmark"] = dict(tokens_per_s=speed, losses=losses, updates=len(losses),
                             **energy(sampler.points, start, end, tokens))
    opt.zero_grad(set_to_none=False)
    x, y, pos = graph.inputs["T2"]
    x.copy_(torch.from_numpy(batches[4][0]))
    y.copy_(torch.from_numpy(batches[4][1]))
    pos[1].copy_(torch.from_numpy(batches[4][2]))
    graph.graphs["T2"].replay()
    fresh = graph.outputs["T2"]
    data["benchmark"].update(max_grad_norm=steps[:,1].amax().item(), gradient_norms=steps[:,1].tolist(),
                             fresh_loss=fresh[0].item(), fixture="fixed packed T2 32x256, eight queries")
    print("benchmark", data["benchmark"], flush=True)
    require(losses[-1]<math.log(16) and sum(losses[-5:])/5 < math.log(16) and losses[-1]<losses[0]
            and data["benchmark"]["max_grad_norm"]<50, "T2 micro-check failed")
    trained = {k:v.detach().cpu() for k,v in net.state_dict().items()}
    del net, opt, graph, grads, fresh, x, y, pos
    clear()
    net = model.model_for("L1").to(device).eval()
    net.load_state_dict(trained)
    with torch.inference_mode():
        from test_stage1c_endpoints import cases
        for kind in (0,1):
            for x in (cases(device).clamp(-1,1), torch.randn(7913, device=device).tanh()):
                reference = model.pow2_q115(x)[0] if kind else model.q214(x)
                audit = Audit()
                y = model.audited_store(x, kind, audit, "test")
                require(torch.equal(y, reference), "fused quantizer mismatch")
                check_stores(audit.report())
        for mode in MODES:
            p = Precision(mode)
            sample = recall_batch(rng("T2",101,10002),32,1024)
            eval_one(net, "T2", sample, (4,), p, device, False, {})
            torch.cuda.synchronize()
            start = time.monotonic()
            result = eval_one(net, "T2", sample, (4,), p, device, False, {})
            torch.cuda.synchronize()
            elapsed = time.monotonic()-start
            audit = p.audit.report()
            data.setdefault("smoke", {})[mode] = dict(audit=audit, seconds=elapsed, result=result)
            print(mode, elapsed, torch.cuda.max_memory_reserved()/2**20, flush=True)
            check_stores(audit)

    require(torch.cuda.max_memory_reserved()<=VRAM and sampler.peak_mib<=2560, "VRAM limit")


def train(arm, seed, batches, digest, device, glue, sampler):
    clear()
    torch.cuda.reset_peak_memory_stats(device)
    setup = time.monotonic()
    net, opt = training_pair(arm, seed, device, glue)
    graph = TrainingGraphs(net, opt, batches, device)
    torch.cuda.synchronize()
    start = time.monotonic()
    logs = []
    for i in range(0, TRAIN_STEPS, 12):
        group = torch.stack([graph.step(j, batches[j]) for j in range(i, i+12)])
        require(bool(group.isfinite().all()), f"nonfinite training loss/norm {arm}/{seed}/{i}")
        logs.append(group.cpu())
        require(sampler.peak_mib <= 2560 and torch.cuda.max_memory_reserved() <= VRAM, "VRAM limit")
    torch.cuda.synchronize()
    end = time.monotonic()
    log = torch.cat(logs)
    tokens = len(log)*BATCH*256
    losses = {t:log[i::3,0].tolist() for i,t in enumerate(TASKS)}
    weights = {k:v.detach().cpu() for k,v in net.state_dict().items()}
    require(all(x.isfinite().all() for x in weights.values()), "nonfinite learned tensor")
    row = dict(arm=arm,seed=seed,steps={t:len(v) for t,v in losses.items()},updates=len(log),
               tokens=tokens,training_sha256=digest,losses=losses,gradient_norms=log[:,1].tolist(),
               graph_setup_s=start-setup,train_seconds=end-start,tokens_per_s=tokens/(end-start),
               peak_allocated_bytes=torch.cuda.max_memory_allocated(),
               peak_reserved_bytes=torch.cuda.max_memory_reserved(),
               train_nonfinite=0,eval={},**energy(sampler.points,start,end,tokens))
    return weights, row


def probe_ids(task, seed, stream, device, fit):
    length = 32 if task=="T3" else 256
    batch = batch_for(task,seed,20001 if fit else 20002,stream,16 if fit else 256,length,depths=(5,8))
    return to_device(batch,device)[0]


@torch.inference_mode()
def calibrate(l1, l4, seed, stream, device):
    fit = dict(tasks={}, heldout={}, dt_2p5_finite={})
    for task in TASKS:
        ids = probe_ids(task,seed,stream,device,True)
        target = recovery(l1, ids, {})
        result = bracket(target, lambda **cfg: recovery(l4, ids, cfg))
        fit["tasks"][task] = result
    ids = probe_ids("T3",seed,stream,device,True)
    for name,net,params in (("L1",l1,{}), ("L4",l4,fit["tasks"]["T3"]["selected"]["settings"])):
        anchor = state = net.embed(ids)
        for _ in range(12):
            state = net.refine(state,anchor,**{**params,"dt":2.5*params.get("dt",.5)})
        fit["dt_2p5_finite"][name] = bool(net.readout(state).isfinite().all())
    return fit


@torch.inference_mode()
def pooled_kick(net, ids, cfg):
    # Equal-size groups. Pool squared distance ratios before taking the log.
    gains = []
    for x in ids.split(16384//ids.shape[1]):
        rate = recovery(net, x, cfg)
        require(rate is not None and math.isfinite(rate), "invalid kick")
        gains.append(math.exp(8*rate))
    gain = math.sqrt(sum(gains)/len(gains))
    return math.log(gain)/4, gain


@torch.inference_mode()
def evaluate(net, row, held, device):
    settings = {t:dict(alpha_scale=1.,dt=.5) if row["arm"]=="L4" else {} for t in TASKS}
    row["raw_eval_settings"] = settings
    arm, seed = row["arm"], row["seed"]
    if arm != "L3":
        row["exit"] = model.exit_stats(net)
    row["lambda_L"], row["kick_recovery_pct"], row["tangent_energy"] = {}, {}, {}
    for task in TASKS:
        ids = probe_ids(task, seed, held, device, False)
        row["lambda_L"][task], gain = pooled_kick(net,ids,settings[task])
        row["kick_recovery_pct"][task] = 100*(1-gain)
        if arm in ("L1","L4"):
            log = []
            for block in net.blocks:
                block.tangent_log = log
            for x in ids.split(32768//ids.shape[1]):
                state = anchor = net.embed(x)
                for _ in range(4):
                    state = net.refine(state,anchor,**settings[task])
            for block in net.blocks:
                block.tangent_log = None
            mer,az,n = torch.stack(log).sum(0).tolist()
            row["tangent_energy"][task] = dict(n=int(n),meridian=mer/n,azimuthal=az/n,
                                                sum_meridian=mer,sum_azimuthal=az)
    cases = list(eval_cases(seed,held,False))
    for mode in MODES:
        if (arm=="L3" and mode in ("feedback","q115_truncate") or
                arm!="L1" and mode=="row_pow2"):
            continue
        p = Precision(mode)
        out = row["eval"][mode] = {}
        for task,case,batch,depths in cases:
            # The primary T2 precision comparison is single-needle. Include
            # multi-key precision on L1 for the legacy G3 threshold as well.
            if task=="T2" and mode!="fp32" and case!="recall_1":
                if arm!="L1" or case not in ("recall_4","recall_8"):
                    continue
            out.setdefault(task,{})[case] = eval_one(net,task,batch,depths,p,device,False,settings[task])
        out["audit"] = p.audit.report()
        out["workspace_nonfinite"] = 0
        require(torch.cuda.max_memory_reserved()<=VRAM, "evaluation VRAM limit")


def inference_fusion():
    """Fuse arithmetic between stores. Never compile away the audit reductions."""
    cls = model.CrystalSpinorBlockV2B
    cls.convolve = torch.compile(local_training, dynamic=True, fullgraph=True)
    for name in ("hopf", "pcs_matrices", "stereographic_to_s2",
                 "project_unit_sphere", "project_product_s2"):
        setattr(model, name, torch.compile(getattr(model,name), dynamic=True, fullgraph=True))
    original = model.build_pcs_factors
    fused = torch.compile(original, dynamic=True, fullgraph=True)
    def factors(field,alpha,gamma,dt,magnitude):
        return (fused if dt == .5 else original)(field,alpha,gamma,dt,magnitude)
    model.build_pcs_factors = factors


def campaign(device, data, sampler):
    def expired(*_):
        raise RuntimeError("Campaign wall budget exhausted")
    signal.signal(signal.SIGALRM,expired)
    signal.setitimer(signal.ITIMER_REAL,1310)
    start = time.monotonic()
    stream, cal, held, dataset = corpus(False)
    phase = json.loads((HERE/"STAGE2B_PHASE_A.json").read_text())
    cpu = cpu_preflight()
    require(phase["status"]=="COMPLETE" and phase["teardown_verified"]
            and max(phase["errors"].values())<1e-4 and max(phase["long_parity"].values())<1e-4
            and phase["benchmark"]["updates"]==20 and phase["benchmark"]["losses"][-1]<math.log(16)
            and phase["benchmark"]["max_grad_norm"]<50,"Phase A failed")
    data.update(seeds=SEEDS,arms=model.ARMS,parameters=model.arm_counts(),dataset=dataset,
                batch=BATCH,micro=MICRO,train_length=256,train_steps=TRAIN_STEPS,
                track_e={},calibration={},runs=[],phase_a=phase,cpu=cpu,
                source_sha256={n:hashlib.sha256((HERE/n).read_bytes()).hexdigest()
                               for n in ("stage2_report.py","crystalspinor_model_v2.py","test_stage2_cpu.py","crystalspinor_model_v2b.py","triton_crystalspinor_kernels.py",
                                         "crystalspinor_model.py","crystalspinor_model_v1c.py",
                                         "run_stage2b_rtx3080.py","test_stage2b_cpu.py")})
    track_e(device,False,data["track_e"],lambda:None)
    glue = compile_glue()
    # A private, short-lived recovery copy outside the repository lets a
    # guard interruption be reported without silently retraining any seed.
    recovery_dir = Path(tempfile.mkdtemp(prefix="cs2b-", dir="/tmp"))
    print("temporary recovery directory", recovery_dir, flush=True)
    weights = {}
    for seed in SEEDS:
        batches,digest = training_batches(seed,stream)
        for arm in model.ARMS:
            weights[seed,arm], row = train(arm,seed,batches,digest,device,glue,sampler)
            torch.save(weights[seed,arm], recovery_dir / f"{seed}-{arm}")
            data["runs"].append(row)
            print("train",arm,seed,row["updates"],round(row["tokens_per_s"]),row["peak_vram_mib"],
                  round(time.monotonic()-start,2),flush=True)
            save(data,HERE/VERDICT)
        del batches
    clear()
    torch._dynamo.config.recompile_limit = 32
    inference_fusion()
    fused_exit = torch.compile(linear_exit, dynamic=True, fullgraph=True)
    def load(seed,arm):
        net = model.model_for(arm)
        net.load_state_dict(weights[seed,arm])
        if arm=="L5":
            net.exit_head.forward = fused_exit.__get__(net.exit_head)
        return net.to(device).eval()
    for seed in SEEDS:
        rows = {r["arm"]:r for r in data["runs"] if r["seed"]==seed}
        for arm,row in rows.items():
            evaluate(load(seed,arm),row,held,device)
            print("raw eval",arm,seed,round(time.monotonic()-start,2),flush=True)
            save(data,HERE/VERDICT)
        # Post-hoc only. All raw rows are complete before instantiating the
        # independent probe. The CPU snapshots are never handed to an optimizer.
        probe = load(seed,"L4")
        fit = calibrate(load(seed,"L1"),probe,seed,cal,device)
        data["calibration"][str(seed)] = fit
        for task in TASKS:
            cfg = fit["tasks"][task]["selected"]["settings"]
            a = rows["L1"]["lambda_L"][task]
            raw = rows["L4"]["lambda_L"][task]
            b,gain = pooled_kick(probe,probe_ids(task,seed,held,device,False),cfg)
            gap = abs(a-b)
            fit["heldout"][task] = dict(l1_lambda=a,l4_lambda=b,l4_raw_lambda=raw,abs_delta=gap,
                    raw_abs_delta=abs(a-raw),raw_matched=abs(a-raw)<=.05 and max(a,raw)<0,
                    raw_strict_match=abs(a-raw)<=.02 and max(a,raw)<0,
                    matched=gap<=.05 and max(a,b)<0, strict_match=gap<=.02 and max(a,b)<0,
                    l4_calibrated_kick_recovery_pct=100*(1-gain))
        fit["g2_scores"] = {}
        with torch.inference_mode():
            for task,case,batch,depths in eval_cases(seed,held,False):
                if (task,case) in (("T1","1024"),("T3","ood")):
                    cfg = fit["tasks"][task]["selected"]["settings"]
                    fit["g2_scores"][task] = eval_one(probe,task,batch,depths,Precision("fp32"),device,False,cfg)
        probe.load_state_dict(weights[seed,"L4"])
        require(all(torch.equal(v.cpu(),weights[seed,"L4"][k]) for k,v in probe.state_dict().items()),
                "L4 restore failed")
        fit["restored_exact"] = True
        del probe
        print("G2",seed,fit["heldout"],round(time.monotonic()-start),flush=True)
        save(data,HERE/VERDICT)
    signal.setitimer(signal.ITIMER_REAL,0)
    for seed,arm in weights:
        (recovery_dir / f"{seed}-{arm}").unlink()
    recovery_dir.rmdir()


def finalize(data):
    from stage2_report import summarize, stats
    modes = ("q115_nearest", "q115_truncate", "feedback")
    runs = data["runs"]
    seeds = data["seeds"]
    arms = data["arms"]
    lookup = {(r["seed"],r["arm"]):r for r in runs}
    if len(runs)!=15 or len(lookup)!=15 or not data.get("worker_complete"):
        raise RuntimeError("Campaign incomplete")
    validate(data)
    data["protocol"] = dict(precision_n=256, fp32_t2_n=256, t3_n=256, calibration_n=16,
        kick_n=256, train_query_count=8, train_math_count=8, t1_eval_windows=256, t1_eval_bytes={"256":65536,"1024":262144},
        train_target_s=75, wall_target_s=1000, guard_timeout_s=1350,
        storage=dict(sphere="Q2.14",pcs="R=1-2^-14 Q1.15",ewald="Q4.11 or dyadic Q1.15"),
        precision_cases="T1 all, T2 single plus L1 four/eight, T3 ID/OOD all depths. Prefix controls FP32.",
        convergence_established=False)
    data["total_updates"] = sum(r["updates"] for r in runs)
    data["train_wh"] = sum(r["energy_wh_run"] for r in runs)
    data["campaign_wh"] = data["telemetry"]["joules"]/3600
    for row in runs:
        summarize(row)
    data["summary"] = {}
    for arm in arms:
        rows = [lookup[s,arm] for s in seeds]
        data["summary"][arm] = {key:stats([r["metrics"][key] for r in rows]) for key in rows[0]["metrics"]}
        for mode in rows[0]["degradation"]:
            data["summary"][arm][mode] = {key:stats([r["degradation"][mode][key] for r in rows])
                                            for key in rows[0]["degradation"][mode]}
    sites = {}
    for key in sorted({k for r in runs for k in r["stores"]}):
        sites[key] = {name:sum(r["stores"].get(key,{}).get(name,0) for r in runs)
                      for name in ("saturation","values","nonfinite")}
    data["stores"] = sites
    data["total_stores"] = {k:sum(x[k] for x in sites.values()) for k in ("saturation","nonfinite","values")}
    data["live_stick"] = {}
    for mode in modes:
        rows = [r for r in runs if "live_stick" in r["eval"].get(mode,{}).get("audit",{})]
        counts = {k:sum(r["eval"][mode]["audit"]["live_stick"][k] for r in rows)
                  for k in ("stuck","eligible")}
        paired = {k:statistics.mean(r["degradation"][mode][k]-r["degradation"]["q115_nearest"][k]
                                    for r in rows) for k in ("bpb_1x","bpb_4x","recall_1")}
        data["live_stick"][mode] = dict(**counts,fraction=counts["stuck"]/counts["eligible"],
                                        n=len(rows),delta_from_nearest=paired)
    scalar = [r["eval"]["q115_nearest"]["audit"]["r_stick"] for r in runs if r["arm"]!="L3"]
    data["scalar_null"] = {k:sum(x[k] for x in scalar) for k in scalar[0]}
    pairs = [v for item in data["calibration"].values() for v in item["heldout"].values()]
    data["matches"] = sum(p["matched"] for p in pairs)
    data["strict_matches"] = sum(p["strict_match"] for p in pairs)
    data["contracting_pairs"] = sum(max(p["l1_lambda"],p["l4_lambda"]) < 0 for p in pairs)
    data["comparisons"] = {}
    flags = {}
    for s in seeds:
        a,b,c,d,e = [lookup[s,f"L{i}"]["metrics"] for i in range(1,6)]
        precision = lookup[s,"L1"]["degradation"].values()
        fit = data["calibration"][str(s)]
        g2 = fit["g2_scores"]
        matched = all(x["matched"] for x in fit["heldout"].values())
        exit5 = lookup[s,"L5"]["exit"]
        data["comparisons"][str(s)] = dict(
            l1_minus_rope={k:a[k]-c[k] for k in ("bpb_1x","bpb_4x","recall_1","recall_minus_perm")},
            l1_minus_l5={k:a[k]-e[k] for k in ("bpb_1x","bpb_4x","ood_4","ood_12","recall_1")},
            beats_rope_both=a["bpb_1x"]<c["bpb_1x"] and a["bpb_4x"]<c["bpb_4x"])
        flags[str(s)] = dict(
            G1=a["bpb_1x"]-c["bpb_1x"]<=.08 and c["bpb_4x"]-a["bpb_4x"]>=.15,
            G2=matched and all(fit["dt_2p5_finite"].values()) and (
                a["ood_12"]-g2["T3"]["12"]["accuracy"]>=.05 or g2["T1"]["4"]["bpb"]-a["bpb_4x"]>=.03),
            G3=all(x["max_bpb_loss"]<=.01 and x["max_accuracy_loss"]<=.005 for x in precision)
               and all(lookup[s,arm]["saturations"]==0 for arm in arms),
            G4=a["recall_1"]>=.95 and a["recall_4"]>=.8 and b["recall_1"]<=.15
               and max(a["permutation"],a["decoy_1"])<=.10,
            G5=all(lookup[s,arm]["updates"]==1200 and lookup[s,arm]["train_seconds"]<=75
                   and lookup[s,arm]["tokens_per_s"]>=60000 and lookup[s,arm]["nonfinite"]==0
                   and lookup[s,arm]["peak_reserved_bytes"]<=2.5*2**30 for arm in arms)
               and data["elapsed_s"]<1000 and data["telemetry"]["peak_vram_mib"]<=2560
               and a["tokens_per_s"]>=150000 and data["teardown_verified"],
            exit_control=lookup[s,"L5"]["gradient_summary"]["maximum"] < 50 and exit5["condition_number"]>1 and abs(exit5["determinant"]-1)>1e-6
               and a["ood_12"]-e["ood_12"]>=.05 and a["ood_12"]-a["ood_4"]>=.03
               and a["id_4"]-e["id_4"]>=-.01 and all(a["id_4"]-a[f"id_{k}"]<=.01 for k in (8,12)))
    data["seed_flags"] = flags
    data["gates"] = {k:"PASS" if all(row[k] for row in flags.values()) else "FAIL"
                     for k in next(iter(flags.values()))}
    kills = {}
    for s in seeds:
        a,b,c,d = [lookup[s,f"L{i}"]["metrics"] for i in range(1,5)]
        kills[str(s)] = dict(
            bytes=a["bpb_1x"]-c["bpb_1x"]>.15 or a["bpb_4x"]>c["bpb_4x"],
            recall=a["recall_1"]<.85 or a["decoy_1"]>.15 or a["recall_1"]-b["recall_1"]<.50,
            precision=any(x["max_bpb_loss"]>.05 or x["max_accuracy_loss"]>.02
                          for x in lookup[s,"L1"]["degradation"].values()),
            stability=any(a[f"{task}_4"]-a[f"{task}_{k}"]>.03 for k in (8,12) for task in ("id","ood")),
            phase=(sum(a[f"ood_{k}"]-data["calibration"][str(s)]["g2_scores"]["T3"][str(k)]["accuracy"] for k in (8,12))/2<=.015
                   if all(x["matched"] for x in data["calibration"][str(s)]["heldout"].values()) else None))
    data["hard_failures"] = kills
    data["track_gates"] = {k:"PASS" if x["passed"] else "FAIL" for k,x in data["track_e"].items()}
    complete = all(r["updates"]==1200 for r in runs) and data["teardown_verified"]
    failed = any(any(v.values()) for v in kills.values())
    passed = all(v=="PASS" for v in data["gates"].values()) and all(x["passed"] for x in data["track_e"].values())
    data["verdict"] = ("FALSIFIED" if failed else "PROMOTE" if passed else "PARTIAL") if complete else "PARTIAL"


    data["raw_matches"] = sum(p["raw_matched"] for p in pairs)
    data["raw_strict_matches"] = sum(p["raw_strict_match"] for p in pairs)
    data["campaign_tokens"] = sum(r["tokens"] for r in runs)
    data["campaign_mj_per_train_token"] = 1000*data["telemetry"]["joules"]/data["campaign_tokens"]
    data["campaign_train_tokens_per_j"] = data["campaign_tokens"]/data["telemetry"]["joules"]
    save(data,HERE/VERDICT)
    print(data["verdict"],data["gates"],flush=True)


def validate(d):
    import hashlib
    def require(ok, msg):
        if not ok:
            raise RuntimeError(msg)
    for name,digest in d["source_sha256"].items():
        require(hashlib.sha256((HERE/name).read_bytes()).hexdigest()==digest, f"Source mismatch {name}")
    for seed in d["seeds"]:
        rows = [r for r in d["runs"] if r["seed"]==seed]
        require(len(rows)==5 and len({r["training_sha256"] for r in rows})==1, "data mismatch")
    require(set(d["track_e"])=={f"E{i}" for i in range(6)}, "Track E incomplete")
    for r in d["runs"]:
        require(r["tokens"]==r["updates"]*8192 and len(r["gradient_norms"])==r["updates"],"schedule mismatch")
        require(all(r["steps"][t]==len(r["losses"][t])==r["updates"]//3 for t in ("T1","T2","T3")),
                "task count mismatch")
        require(abs(r["energy_j_per_tok"]*r["tokens"]-r["energy_wh_run"]*3600)<1.e-6,
                "energy unit mismatch")
        required = set(MODES)|{"fp32"}
        if r["arm"] != "L1":
            required.remove("row_pow2")
        if r["arm"]=="L3":
            required -= {"q115_truncate","feedback"}
        require(set(r["eval"])==required, "precision modes incomplete")
        for mode,e in r["eval"].items():
            require(set(e["T1"])=={"256","1024"}, "T1 missing length")
            t2 = {"recall_1"}
            if mode=="fp32" or r["arm"]=="L1":
                t2 |= {"recall_4","recall_8"}
            if mode=="fp32":
                t2 |= {"decoy_1","permutation"}
            require(set(e["T2"])==t2 and set(e["T3"])=={"id","ood"}, "missing controls")
            for task in ("T1","T2","T3"):
                for case,sub in e[task].items():
                    require(set(sub)==({"1","4","8","12"} if task=="T3" else {"4"}), "depth mismatch")
                    for cell in sub.values():
                        require(cell["n"]==(256*int(case) if task=="T1" else 256) and
                                cell["accuracy"]==cell["correct"]/cell["n"], "bad eval quantum")
            if mode.startswith("q115") or mode in ("row_pow2","feedback"):
                sites = set(e["audit"])
                require({"linear_input","linear_weight","linear_output"} <= sites, "missing Linear")
                if r["arm"]!="L3":
                    require({"pcs_initial","pcs_store","live_stick","sphere_pcs"} <= sites, "missing PCS")
                    if r["arm"]!="L2":
                        require(("ewald_pow2" if mode=="row_pow2" else "ewald_q411") in sites,"missing Ewald")
        if r["arm"]=="L4":
            require(d["calibration"][str(r["seed"])]["restored_exact"] and
                    all(x==dict(alpha_scale=1.,dt=.5) for x in r["raw_eval_settings"].values()), "L4 settings")
            require(all(t["azimuthal"]==0. for t in r["tangent_energy"].values()), "gamma zero violation")


if __name__=="__main__":
    worker = "--worker" in sys.argv
    cpu_preflight()
    if "--quick" in sys.argv:
        guarded(__file__, HERE/"STAGE2B_PHASE_A.json", quick, 260, worker)
    else:
        payload = guarded(__file__, HERE/VERDICT, campaign, 1330, worker)
        if not worker:
            finalize(payload)

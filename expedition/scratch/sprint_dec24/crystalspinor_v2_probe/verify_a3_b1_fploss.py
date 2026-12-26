"""Deterministic CPU verification and guarded matched RTX 3080 Stage-1 run."""

import argparse
from fractions import Fraction
import hashlib
import json
import math
import os
from pathlib import Path
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import numpy as np
import torch
from torch.nn import functional as F

from crystalspinor_v2 import (
    CausalPrecision, CrystalSpinorV2, SplitConfig, balanced_write, fp_loss,
)
from verify_a3_causal_quant import impact, mutation, require, verify as verify_a3

SEEDS = (101, 202, 303)
ARMS = {
    "delta": ("delta", "bounded", 0.),
    "delta_scaled": ("delta_scaled", "bounded", 0.),
    "balanced": ("balanced", "bounded", 0.),
    "balanced_fp": ("balanced", "bounded", 1.),
    "balanced_symp_fp": ("balanced", "symp", 1.),
    "shuffled_train": ("balanced", "bounded", 0.),
    "random_train": ("balanced", "bounded", 0.),
}
BUCKETS = ("distinct", "repeated", "all_equal")
STEPS, BATCH, LENGTH, LR = 48, 8, 24, 0.003
CFG = SplitConfig(n_spins=16, n_layers=1, ewald_heads=2, ewald_dk=8, ffn_spins=32)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def save(path, value):
    tmp = path.with_suffix(".tmp")
    with tmp.open("w") as handle:
        json.dump(value, handle, indent=2, sort_keys=True, allow_nan=False)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    os.replace(tmp, path)
    fd = os.open(path.parent, os.O_DIRECTORY)
    try:
        os.fsync(fd)
    finally:
        os.close(fd)


def b1_oracle():
    q = Fraction
    eye = np.eye(2, dtype=int).astype(object)
    e, f = eye[:, :1], eye[:, 1:]
    swap = np.array([[0, 1], [1, 0]], dtype=object)
    u, v = np.array([[q(3, 5)], [q(4, 5)]]), np.array([[q(5, 13)], [q(12, 13)]])
    exact_checks = 0
    for s in (q(0), q(1, 2), q(3, 5), q(1)):
        g = 1 - s*s
        m = balanced_write(swap, u, v, s, g)
        require((v.T @ m @ u).item() == s*s*(v.T @ swap @ u).item() + g,
                "Exact corner interpolation")
        gram = eye - m.T @ m
        require(gram[0, 0] >= 0 and gram[1, 1] >= 0 and
                gram[0, 0] * gram[1, 1] - gram[0, 1]**2 >= 0, "Exact unit ball")
        hard = balanced_write(swap, u, v, q(0), q(1))
        require(np.array_equal(hard @ u, v) and np.array_equal(hard.T @ v, u),
                "Exact hard overwrite and adjoint")
        require(np.array_equal(balanced_write(hard, u, v, s, g), hard), "Same-pair stability")
        for t in (q(0), q(1, 2), q(3, 5), q(1)):
            require(np.array_equal(balanced_write(m, u, v, t, 1 - t*t),
                                   balanced_write(swap, u, v, s*t, 1 - (s*t)**2)), "Gate composition")
            exact_checks += 1
        memory = 0 * eye
        for key in (e, f):
            memory = balanced_write(memory, key, e, s, g)
        require((e.T @ memory @ e).item() == g*s and (e.T @ memory @ f).item() == g,
                "Exact duplicate-label attenuation")
        exact_checks += 5

    # An independently rounded injection can exceed the ball.
    mutant = balanced_write(eye, e, e, q(3, 4), q(1, 2))
    require((e.T @ mutant @ e).item() == q(17, 16), "Active over-injection mutant")
    bank = torch.zeros(2, 2, dtype=torch.complex128)
    key = torch.tensor([[1j], [0]], dtype=bank.dtype)
    value = torch.tensor([[0], [1]], dtype=bank.dtype)
    memory = balanced_write(bank, key, value, 0, 1, carrier=1j)
    require(torch.equal(memory @ key, 1j * value), "Complex conjugate bra")

    # Fixed seeds and direct execution of the model's rank-two update.
    trials = 32768
    rng = np.random.default_rng(417)
    labels = torch.from_numpy(rng.integers(0, 16, (trials, 8)))
    unit = torch.eye(16, dtype=torch.float64)
    directions = unit[labels]
    memories = torch.zeros(trials, 16, 8, dtype=torch.float64)
    keys = torch.eye(8, dtype=torch.float64)
    for i in range(8):
        memories = balanced_write(memories, keys[i, :, None], directions[:, i, :, None], 0, 1)
    actual = (memories.transpose(-2, -1) == directions).all(-1)
    expected = torch.ones_like(actual)
    for i in range(7):
        expected[:, i] = ~(labels[:, i:i+1] == labels[:, i+1:]).any(-1)
    require(torch.equal(actual, expected), "Last-label survival for every trial")
    survival = 2 * (1 - q(15, 16)**8)
    require(survival == q(1732076671, 2147483648), "Astra probability")
    per_trial = actual.double().mean(1)
    estimate = per_trial.mean().item()
    se = per_trial.std(unbiased=True).item() / math.sqrt(trials)
    z = (estimate - float(survival)) / se
    require(abs(z) <= 3, "Monte Carlo 3SE gate")
    # Exhaust the all-equal read amplification via the operator norm.
    delta = torch.ones(1, 8, dtype=torch.float64)
    scaled = delta / math.sqrt(8)
    last = torch.zeros_like(delta)
    last[:, -1] = 1.
    rms = lambda m: torch.linalg.matrix_norm(m, ord=2).item()
    return {
        "status": "PASS", "fraction_checks": exact_checks, "overinjection_mutant": "17/16",
        "trials": trials, "mc_seed": 417, "survival_exact": str(survival),
        "mc_survivors": int(actual.sum()), "mc_fraction": estimate, "mc_se": se, "mc_z": z,
        "all_equal_query_noise_worst_gain": {
            "delta": rms(delta), "delta_scaled_before_read_gain": rms(scaled),
            "delta_scaled_after_read_gain": rms(scaled) * math.sqrt(8), "balanced": rms(last),
        },
    }


def cpu():
    result = {"A3": verify_a3(), "B1": b1_oracle()}
    torch.random.default_generator.manual_seed(11)
    ids = torch.arange(21).reshape(1, -1)
    for write, dynamics in (("delta_scaled", "bounded"), ("balanced", "bounded"), ("balanced", "symp")):
        net = CrystalSpinorV2(write=write, dynamics=dynamics, cfg=CFG).eval()
        with torch.no_grad():
            full, prev, state = net(ids, 6, return_states=True)
            require(fp_loss(state, state).item() == 0 and fp_loss(state, prev).item() > 0, "Residual")
            carry = net.initial_state(1, depth=6)
            rows = []
            for token in ids[0]:
                row, carry = net.step(token.reshape(1), carry)
                rows.append(row)
            error = (full - torch.stack(rows, 1)).abs().max().item()
            require(error < 5e-5, f"Streaming carry parity {write}/{dynamics}: {error}")
            for name in ("w8a8", "q115"):
                changes = mutation(net, ids, 6, CausalPrecision(name), (6, 16))
                require(all(m["prefix_logit_diffs"] == 0 for m in changes.values()), "V2 suffix")
        result.setdefault("streaming", {})[f"{write}/{dynamics}"] = error
    result["fp_loss"] = {"zero_on_fixed_state": True, "positive_on_distinct_state": True}
    return result


def corpus():
    import pyarrow.parquet as pq

    cache = Path.home() / ".cache/huggingface/hub/datasets--Salesforce--wikitext/snapshots"
    revision = "b08601e04326c79dfdd32d625aee71d232d685c3"
    dataset = cache / revision / "wikitext-2-raw-v1"

    def read(split, limit):
        file = pq.ParquetFile(dataset / f"{split}-00000-of-00001.parquet")
        chunk = bytearray()
        for batch in file.iter_batches(batch_size=512, columns=["text"]):
            for row in batch.column(0).to_pylist():
                chunk.extend(row.encode("utf-8"))
            if len(chunk) >= limit:
                return bytes(chunk[:limit])
        raise RuntimeError(f"Insufficient cached WikiText-2 bytes in {split}")

    train, test = read("train", 131072), read("test", 65536)
    descriptor = {"source": "Salesforce/wikitext wikitext-2-raw-v1, official train and test prefixes",
                  "serialization": "UTF-8 text rows concatenated as stored, then byte-capped",
                  "revision": revision, "train_bytes": len(train), "test_bytes": len(test),
                  "train_sha256": digest(train), "test_sha256": digest(test)}
    return np.frombuffer(train, np.uint8), np.frombuffer(test, np.uint8), descriptor


def lm_batch(stream, rng, size):
    starts = rng.integers(0, len(stream) - LENGTH, size=size)
    windows = stream[starts[:, None] + np.arange(LENGTH + 1)].astype(np.int64)
    return windows[:, :-1], windows[:, 1:]


def recall_batch(rng, size, bucket):
    keys = rng.random((size, 16)).argsort(1)[:, :8] + 16
    if bucket == "distinct":
        labels = rng.random((size, 16)).argsort(1)[:, :8] + 64
    elif bucket == "repeated":
        palette = rng.random((size, 16)).argsort(1)[:, :4] + 64
        labels = np.take_along_axis(np.repeat(palette, 2, axis=1),
                                    rng.random((size, 8)).argsort(1), axis=1)
    else:
        labels = np.repeat(rng.integers(64, 80, (size, 1)), 8, axis=1)
    selected = rng.integers(0, 8, size=size)
    index = np.arange(size)
    ids = rng.integers(96, 256, (size, LENGTH))
    ids[:, :16:2], ids[:, 1:16:2] = keys, labels
    ids[:, -2], ids[:, -1] = 3, keys[index, selected]
    return ids, labels[index, selected]


def tensor(array, device):
    return torch.from_numpy(np.ascontiguousarray(array)).to(device)


def tangent_kick(state, angle, seed):
    spins = state.unflatten(-1, (-1, 3))
    rng = torch.Generator(device=state.device).manual_seed(seed)
    axis = torch.randn(spins.shape, device=spins.device, generator=rng)
    tangent = F.normalize(torch.linalg.cross(spins, axis), dim=-1)
    return (math.cos(angle) * spins + math.sin(angle) * tangent).flatten(-2)


def geodesic(x, y):
    a, b = [F.normalize(z.double().unflatten(-1, (-1, 3)), dim=-1) for z in (x, y)]
    return torch.atan2(torch.linalg.cross(a, b).norm(dim=-1), (a * b).sum(-1))


@torch.no_grad()
def evaluate(net, held, seed, device, full_quant):
    rng = np.random.default_rng([seed, 959])
    recall = {}
    for bucket in BUCKETS:
        x, y = recall_batch(rng, 256, bucket)
        x, y = tensor(x, device), tensor(y, device)
        pred = net(x, 6)[:, -1].argmax(-1)
        # Mismatched associations preserve the empirical label histogram.
        shuffled = y.roll(1)
        random = tensor(rng.integers(64, 80, size=y.shape), device)
        anchor = net.embed(x)
        perturbed = tangent_kick(anchor, .05, seed + 3)
        state = perturbed
        for _ in range(6):
            state = net.refine(state, perturbed)
        noised = net.readout(state)[:, -1].argmax(-1)
        recall[bucket] = {"total": y.numel(), "correct": int((pred == y).sum()),
                          "shuffled_correct": int((pred == shuffled).sum()),
                          "uniform_label_correct": int((random == y).sum()),
                          "anchor_noise_correct": int((noised == y).sum())}

    x, y = [tensor(z, device) for z in lm_batch(held, rng, 32)]
    a = state = net.embed(x)
    logits, residual, kick = {}, {}, {}
    for k in range(1, 9):
        old = state
        state = net.refine(state, a)
        if k in (6, 8):
            logits[k] = net.readout(state)
            residual[k] = fp_loss(state, old).item()
        if k == 4:
            kicked = tangent_kick(state, .01, seed + 6)
            kick[4] = geodesic(state, kicked)
        if k > 4:
            kicked = net.refine(kicked, a)
            kick[k] = geodesic(state, kicked)
    rms = {k: z.square().mean().sqrt().item() for k, z in kick.items()}
    log_gains = (kick[8].clamp_min(1e-12) / kick[4].clamp_min(1e-12)).log() / 4
    ce = {k: F.cross_entropy(out.double().flatten(0, 1), y.flatten()).item() for k, out in logits.items()}
    shuffled_ce = F.cross_entropy(logits[6].double().flatten(0, 1), y.roll(1, 0).flatten()).item()
    lm = {"ppl_k6": math.exp(ce[6]), "ppl_k8": math.exp(ce[8]),
          "ppl_shuffled_targets_k6": math.exp(shuffled_ce), "uniform_byte_ppl": 256,
          "ppl_k8_minus_k6": math.exp(ce[8]) - math.exp(ce[6]),
          "abs_bpb_drift": abs(ce[8] - ce[6]) / math.log(2),
          "signed_bpb_drift": (ce[8] - ce[6]) / math.log(2),
          "logit_rms_drift": (logits[8] - logits[6]).square().mean().sqrt().item(),
          "fp_residual_k6": residual[6], "fp_residual_k8": residual[8],
          "kick_rms_by_step": rms, "kick_recovery_fraction": 1 - rms[8] / rms[4],
          "lambda_L_per_refinement": math.log(rms[8] / rms[4]) / 4,
          "kick_positive_log_gain_fraction": (log_gains > 0).double().mean().item(),
          "kick_max_log_gain": log_gains.max().item(), "scored_bytes": y.numel()}
    if full_quant:
        lm["quantization"] = {}
        for name in ("w8a8", "q115"):
            lm["quantization"][name] = {}
            for scope in ("row", "global"):
                codec = CausalPrecision(name, scope)
                quant = net(x, 6, precision=codec)
                lm["quantization"][name][scope] = impact(logits[6], quant, y)
            codec = CausalPrecision(name)
            cuts = mutation(net, x[:2], 6, codec, (6, 16, 17))
            lm["quantization"][name]["row_prefix"] = cuts
    return {"recall": recall, "lm": lm}


def gates(out):
    a3_gpu = [m for row in out["runs"] for channel in row["lm"].get("quantization", {}).values()
              for m in channel["row_prefix"].values()]
    require(a3_gpu, "No trained GPU quantization measurements")
    a3_ok = all(m["prefix_logit_diffs"] == 0 and m["max_abs_diff"] == 0 for m in a3_gpu)
    result = {"A3": "PASS" if a3_ok else "KILL"}
    by_arm = {arm: [r for r in out["runs"] if r["arm"] == arm] for arm in ARMS}
    def total(arm, metric):
        return sum(row["recall"]["repeated"][metric] for row in by_arm[arm])

    clean = {arm: total(arm, "correct") for arm in ARMS}
    noisy = {arm: total(arm, "anchor_noise_correct") for arm in ARMS}
    clean_floor = max(clean["delta"], clean["delta_scaled"])
    noisy_floor = max(noisy["delta"], noisy["delta_scaled"])
    exact = out["cpu"]["B1"]["status"] == "PASS"
    if not exact:
        b1 = "KILL"
    elif clean["balanced"] >= clean_floor:
        b1 = "PASS"
    elif noisy["balanced"] > noisy_floor:
        b1 = "PARTIAL"
    else:
        b1 = "KILL"
    result["B1"] = {
        "status": b1, "clean_repeated_correct": clean, "noisy_repeated_correct": noisy,
        "queries_per_arm": sum(r["recall"]["repeated"]["total"] for r in by_arm["balanced"]),
        "synthetic_status": out["cpu"]["B1"]["status"],
        "unregularized_model_comparison": "balanced vs both delta arms, aggregate same 3 seeds",
    }
    paired = []
    for ref, reg, original in zip(by_arm["balanced"], by_arm["balanced_fp"], by_arm["delta"]):
        require(ref["seed"] == reg["seed"] == original["seed"], "Paired seeds")
        r, v, d = ref["lm"], reg["lm"], original["lm"]
        paired.append({"seed": reg["seed"], "absolute_bpb_drift_unregularized": r["abs_bpb_drift"],
                       "absolute_bpb_drift_regularized": v["abs_bpb_drift"],
                       "absolute_bpb_drift_original_delta": d["abs_bpb_drift"],
                       "strict_improvement": v["abs_bpb_drift"] < min(r["abs_bpb_drift"], d["abs_bpb_drift"]),
                       "kick_recovery_fraction": v["kick_recovery_fraction"],
                       "lambda_L": v["lambda_L_per_refinement"]})
    winners = sum(p["strict_improvement"] and p["kick_recovery_fraction"] > 0 and p["lambda_L"] < 0
                  for p in paired)
    result["fp_loss"] = {"status": {0: "KILL", 3: "PASS"}.get(winners, "PARTIAL"),
                         "passing_seeds": winners, "pairs": paired}
    statuses = (result["A3"], b1, result["fp_loss"]["status"])
    result["overall"] = "KILL" if "KILL" in statuses else "PASS" if statuses == ("PASS",)*3 else "PARTIAL"
    return result


def train(seed, arm, data, device):
    write, dynamics, weight = ARMS[arm]
    torch.random.default_generator.manual_seed(seed)
    net = CrystalSpinorV2(write=write, dynamics=dynamics, cfg=CFG).to(device)
    init_hash = digest(b"".join(p.detach().cpu().numpy().tobytes() for p in net.parameters()))
    optimizer = torch.optim.AdamW(net.parameters(), lr=LR, betas=(.9, .99), weight_decay=.01)
    rng = np.random.default_rng([seed, 81])
    batch_hash = hashlib.sha256()
    target_hash = hashlib.sha256()
    control_rng = np.random.default_rng([seed, 418])
    for step in range(STEPS):
        lm_x, lm_y = lm_batch(data, rng, BATCH)
        rec_x, rec_y = recall_batch(rng, BATCH, BUCKETS[step % len(BUCKETS)])
        for z in (lm_x, lm_y, rec_x, rec_y):
            batch_hash.update(z.tobytes())
        if arm == "shuffled_train":
            lm_y = np.roll(lm_y, 1, axis=0)
            rec_y = np.roll(rec_y, 1, axis=0)
        elif arm == "random_train":
            lm_y = control_rng.integers(0, 256, size=lm_y.shape)
            rec_y = control_rng.integers(64, 80, size=rec_y.shape)
        target_hash.update(lm_y.tobytes())
        target_hash.update(rec_y.tobytes())
        x = tensor(np.concatenate((lm_x, rec_x)), device)
        y, target = [tensor(z, device) for z in (lm_y, rec_y)]
        optimizer.zero_grad(set_to_none=True)
        logits, prev, state = net(x, 6, return_states=True)
        lm = F.cross_entropy(logits[:BATCH].flatten(0, 1), y.flatten())
        recall = F.cross_entropy(logits[BATCH:, -1], target)
        loss = (lm + recall) / 2 + weight * fp_loss(state, prev)
        loss.backward()
        optimizer.step()
    require(bool(torch.isfinite(loss)), "Non-finite training objective")
    return net.eval(), {"arm": arm, "seed": seed, "parameters": sum(p.numel() for p in net.parameters()),
                        "initial_sha256": init_hash, "training_sha256": batch_hash.hexdigest(),
                        "optimizer_targets_sha256": target_hash.hexdigest(),
                        "last_training_loss": loss.item()}


def gpu(cpu_path, destination):
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "Resource guard required")
    from run_stage2b_rtx3080 import NVMLSampler

    torch.set_num_threads(1)
    torch.backends.cudnn.allow_tf32 = False
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.backends.cudnn.deterministic = True
    device = torch.device("cuda:0")
    props = torch.cuda.get_device_properties(device)
    require("RTX 3080" in props.name and 7.5 <= props.total_memory / 2**30 <= 8.5,
            f"Unexpected device {props.name}")
    torch.cuda.set_per_process_memory_fraction(4 / 8, device)
    torch.cuda.reset_peak_memory_stats(device)
    train_data, held, descriptor = corpus()
    out = {"status": "RUNNING", "cpu": json.loads(cpu_path.read_text()), "gpu": props.name,
           "corpus": descriptor, "runs": [], "protocol": {
               "seeds": SEEDS, "arms": ARMS, "steps_per_arm": STEPS, "batch_per_task": BATCH,
               "tokens_per_sequence": LENGTH, "train_depth": 6, "eval_depth": [6, 8],
               "lr": LR, "optimizer": "AdamW, betas=(.9,.99), wd=.01",
               "training_task_weights": [.5, .5],
               "negative_controls": (
                   "same training inputs and updates with cyclic target permutation or independent "
                   "uniform targets, plus held-out target permutation and random prediction"
               ),
               "training_input_tokens_per_arm_seed": STEPS * 2 * BATCH * LENGTH,
               "matched_shape": vars(CFG), "kick": "0.01 rad at K=4, four further refinements",
           }}
    save(destination, out)
    sampler = NVMLSampler()
    start = time.monotonic()
    try:
        for seed in SEEDS:
            comparison = []
            for arm in ARMS:
                net, meta = train(seed, arm, train_data, device)
                scores = evaluate(net, held, seed, device, arm in ("delta", "balanced_fp"))
                row = meta | scores
                comparison.append(row)
                out["runs"].append(row)
                del net
                save(destination, out)
                print(seed, arm, f"{time.monotonic() - start:.1f}s",
                      scores["recall"]["repeated"]["correct"], scores["lm"]["abs_bpb_drift"], flush=True)
            matched = [row for row in comparison if not row["arm"].endswith("_train")]
            require(len({row["optimizer_targets_sha256"] for row in matched}) == 1,
                    "Unmatched primary optimizer targets")
            require(len({row["optimizer_targets_sha256"] for row in comparison}) == 3,
                    "Inactive negative training controls")
            for key in ("parameters", "initial_sha256", "training_sha256"):
                require(len({row[key] for row in comparison}) == 1, f"Unmatched {key}")
        out["verdict"] = gates(out)
        out["status"] = "COMPLETE"
    except BaseException as exc:
        out["status"] = "INCOMPLETE"
        out["error"] = repr(exc)
        raise
    finally:
        torch.cuda.synchronize()
        out["telemetry"] = sampler.finish()
        out["telemetry"]["torch_peak_reserved_bytes"] = torch.cuda.max_memory_reserved(device)
        out["telemetry"]["torch_peak_allocated_bytes"] = torch.cuda.max_memory_allocated(device)
        out["telemetry"]["wall_seconds"] = time.monotonic() - start
        out["telemetry"]["below_6_gib"] = (
            out["telemetry"]["peak_vram_mib"] < 6144 and
            out["telemetry"]["torch_peak_reserved_bytes"] < 6 * 2**30 and
            out["telemetry"]["samples"] > 0)
        save(destination, out)
        print(f"Flushed {destination}", flush=True)
        torch.cuda.empty_cache()
    require(out["telemetry"]["below_6_gib"], "Peak VRAM audit")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--gpu", action="store_true")
    parser.add_argument("--cpu-result", type=Path)
    parser.add_argument("--output", type=Path, default=ROOT / "STAGE1_VERDICT.json")
    args = parser.parse_args()
    if args.gpu:
        require(args.cpu_result is not None, "--gpu requires --cpu-result")
        gpu(args.cpu_result, args.output)
    else:
        print(json.dumps(cpu(), sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()

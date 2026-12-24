"""Replay one seed to decompose the last merge on the first domain's test examples."""
import argparse
import gc
import importlib.util
import json
import os
from pathlib import Path

import numpy as np
import torch

ROOT = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("bench", ROOT / "gpu_bench_soca_continual.py")
b = importlib.util.module_from_spec(spec)
spec.loader.exec_module(b)


@torch.no_grad()
def inputs(model, specs, batch, hf):
    """Capture the input to each distinct linear map on a read-only forward pass."""
    model.eval()
    taps, handles = {}, []
    for layer in specs:
        for name, _, key in layer:
            def save(module, args, output, tap=key):
                if tap not in taps:
                    taps[tap] = args[0].detach().float().flatten(0, 1)
            handles.append(model.get_submodule(name).register_forward_hook(save))
    try:
        if hf:
            model.model(input_ids=batch, use_cache=False)
        else:
            model(batch[:, :-1])
    finally:
        for handle in handles:
            handle.remove()
    return taps


@torch.no_grad()
def measure(model, specs, ads, batch, hf, merge):
    # Restore plain base modules for the two probes. No training or scoring
    # ever sees the old examples through an unmerged adapter.
    for name, ad in ads.items():
        parent, leaf = b.get_parent_and_leaf(model, name)
        setattr(parent, leaf, ad.base)
    old = inputs(model, specs, batch, hf)
    for name, ad in ads.items():
        parent, leaf = b.get_parent_and_leaf(model, name)
        setattr(parent, leaf, ad)
    delta = merge(model, specs, ads)
    new = inputs(model, specs, batch, hf)
    layers = []
    for layer in specs:
        products = torch.zeros(7, 7, dtype=torch.float64, device=batch.device)
        for name, _, tap in layer:
            x, y = old[tap], new[tap]
            d = delta[name].to(batch.device)
            w_new = model.get_submodule(name).weight.float()
            w = w_new - d
            ad = ads[name]
            raw = ad.delta_weight()
            u = ad.proj_U
            head = ((x @ u) @ u.T) @ raw.T
            tail = x @ raw.T - head
            rounding = x @ (d - raw).T
            parts = [x @ d.T, (y-x) @ w.T, (y-x) @ d.T, head, tail, rounding, y @ w_new.T - x @ w.T]
            flat = torch.stack([v.flatten() for v in parts]).double()
            products += flat @ flat.T
        layers.append(products.cpu().tolist())
    gram = np.sum(layers, axis=0)
    for indices, target in [([0, 1, 2], 6), ([3, 4, 5], 0)]:
        error = np.eye(7)[indices].sum(axis=0) - np.eye(7)[target]
        b.check(abs(error @ gram @ error) < 1e-6 * gram[target, target], "drift identity")
    return delta, dict(order=["direct", "linear", "bilinear", "retained", "tail", "rounding", "total"],
                       rms_ratios=np.sqrt(np.diag(gram) / gram[6, 6]).tolist(), layer_grams=layers)


def replay(track, device):
    doc = json.loads(b.VERDICT_PATH.read_text())
    result = doc[f"soca_{track}_gpu"]["tracks"][track]
    cfg = result["config"]
    ref = result["runs_by_arm"]["soca_viterbi"][0]
    seed = ref["seed"]
    hf = track == "B"
    b.seed_everything(seed)
    if hf:
        from transformers import AutoModelForCausalLM
        _, splits = b.offline_splits(b.DEFAULT_QWEN_SNAPSHOT)
        model = AutoModelForCausalLM.from_pretrained(str(b.DEFAULT_QWEN_SNAPSHOT),
                                                    dtype=torch.bfloat16, local_files_only=True).to(device)
        b._enable_act_ckpt(model)
    else:
        model, _, splits, _, _ = b.base_a(seed, device, False)
    model.requires_grad_(False)
    indices = []
    for i, (train, _, _) in enumerate(splits):
        rng = np.random.default_rng(seed * (20000 if hf else 10000) + i * 100 + (5 if hf else 3))
        indices.append(rng.integers(0, len(train), size=(cfg["task_steps"], cfg["grad_accum"], cfg["batch_size"])))
    batch = splits[0][-1][:cfg["batch_size"]].to(device)
    merge = b.merge_and_detach_adapters
    calls = 0
    observations = {}

    def instrument(m, specs, ads):
        nonlocal calls
        calls += 1
        if calls < len(splits):
            return merge(m, specs, ads)
        d, values = measure(m, specs, ads, batch, hf, merge)
        observations.update(values)
        return d

    b.merge_and_detach_adapters = instrument
    try:
        row = b.run_arm(model, device, cfg, splits, seed, "soca_viterbi", 0.,
                        ref["base_task_losses"], indices)
    finally:
        b.merge_and_detach_adapters = merge
    observations.update(seed=seed, batch_shape=list(batch.shape), loss_matrix=row["loss_matrix"],
                        ranks=[p["ranks"] for p in row["plans"]],
                        max_loss_difference=float(np.abs(np.array(row["loss_matrix"])-ref["loss_matrix"]).max()))
    return observations


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--track", choices=["A", "B"], required=True)
    args = parser.parse_args()
    b.check(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1", "use run_guarded.sh")
    b.check(os.environ.get("HF_HUB_OFFLINE") == "1", "offline only")
    torch.set_num_threads(2)
    device = torch.device("cuda:0")
    torch.cuda.set_per_process_memory_fraction(min(.70, 5700*2**20/torch.cuda.get_device_properties(0).total_memory))
    torch.cuda.reset_peak_memory_stats()
    meter = b.NVMLMeter()
    meter.start()
    data = replay(args.track, device)
    gc.collect()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    a = args.track == "A"
    data["telemetry"] = meter.finish("probe_" + args.track, 180*64*47 + 880*64*44 if a else 225*8*255,
                                    1060 if a else 225)
    data["exit_allocated_bytes"] = torch.cuda.memory_allocated()
    data["peak_reserved_mib"] = torch.cuda.max_memory_reserved()/2**20
    b.atomic_write_json(ROOT / "receipts" / f"probe_{args.track}.json", data)
    print(args.track, data["rms_ratios"], data["max_loss_difference"], data["exit_allocated_bytes"])
    b.check(data["exit_allocated_bytes"] == 0 and max(data["peak_reserved_mib"],
            data["telemetry"]["sampled_device_peak_mib"]) < 6656, "probe resources")


if __name__ == "__main__":
    main()

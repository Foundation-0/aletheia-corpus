"""Offline Nanbeige writer. Invoke through run_nanbeige43_v2_gpu.sh."""
import gc
import json
import math
import os
from pathlib import Path
import shutil
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = Path.home() / "hf-releases/nanbeige4.3-3b-spheremap-v2"
sys.path[:0] = [str(ROOT / "deps"), str(HERE)]

import torch
from safetensors import safe_open
from safetensors.torch import save_file
import quant_core as q
from nanbeige_spheremap import (ASSETS, EMBED, LUT_KEY, PARAMS, PAYLOAD, REPO, REV, TIERS,
    check_tensor, inventory, layout, logical_shapes, read_json, require, sha256, verify_assets)

SNAP = Path.home() / ".cache/huggingface/hub/models--Nanbeige--Nanbeige4.3-3B/snapshots" / REV
SHARDS = (
    "77c7bb12fccd97c6a8df862029a2433519b4d183222450f8f0627dcd7420fe5f",
    "eb7d0fdba95d4491c6da9473099b5143964d398a0c68510def3ac0c3027b2405",
)
LICENSE_SHA = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"


def safe_path(path):
    require(path.is_relative_to(ROOT) and path.resolve() == path
            and not path.is_relative_to(Path.home() / "Projects/expedition"), f"Unsafe staging path {path}")
    return path


def write_json(path, obj):
    tmp = safe_path(path.with_suffix(".json.tmp"))
    tmp.write_text(json.dumps(obj, indent=2, sort_keys=True, allow_nan=False) + "\n")
    tmp.replace(safe_path(path))


def source(verify_hashes=False):
    verify_assets(SNAP)
    idx = SNAP / "model.safetensors.index.json"
    require(sha256(idx) == "736e328f9f487891967582308f0f3fa79e9115447dbead79e0d9342ee630486c", "index")
    wm = read_json(idx)["weight_map"]
    require(read_json(idx)["metadata"]["total_size"] == 2 * PARAMS, "size")
    shapes = logical_shapes()
    require(wm.keys() == shapes.keys() and len(wm) == 201, "source keys")
    handles = {}
    for i, digest in enumerate(SHARDS, 1):
        shard = f"model-{i:05}-of-00002.safetensors"
        path = SNAP / shard
        require(path.resolve().is_relative_to(SNAP.parents[2]) and path.readlink().name == digest, f"wrong HF blob {shard}")
        if verify_hashes:
            require(sha256(path) == digest, f"SHA256 mismatch {shard}")
        h = safe_open(path, framework="pt", device="cpu")
        require(set(h.keys()) == {k for k in wm if wm[k] == shard}, f"shard mismatch {shard}")
        for key in h.keys():
            check_tensor(h, key, shapes[key], "BF16")
            handles[key] = h
    require(handles.keys() == wm.keys(), "missing tensors")
    return handles


def encode(spec, w, tier, device):
    if spec.kind == 16:
        return (w.contiguous(),), None
    if spec.kind == 8:
        data, scale, stats = q.quantize_symmetric_int_g64(w, bits=8, compute_device=device)
        return (data, scale), stats
    if spec.kind == 1:
        data, scale, stats = q.quantize_tier1_s63_g64(w, rotate_h64=spec.rotate, compute_device=device)
        return (data, scale), stats
    require(tier == TIERS[1] and spec.rotate, "IH-4 rotation")
    coarse, fine, scale, stats = q.quantize_tier2_tfp6_ih4(
        w, beam_w=8, beam_backend="triton" if device == "cuda" else "pytorch", compute_device=device)
    return (coarse, scale, fine), stats


def cleanup():
    torch.cuda.synchronize()
    gc.collect()
    clear = getattr(torch._C, "_cuda_clearCublasWorkspaces", None)
    if clear is not None:
        clear()
    torch.cuda.empty_cache()
    torch.cuda.synchronize()
    allocated = torch.cuda.memory_allocated()
    print("POST_CLEANUP_ALLOCATED_BYTES", allocated, flush=True)
    require(allocated == 0, "GPU allocations remain")
    return allocated


def gpu_setup():
    require(os.environ.get("ALETHEIA_RESOURCE_GUARD_ACTIVE") == "1"
            and os.environ.get("CUDA_VISIBLE_DEVICES") == "0", "Use guarded shell wrapper")
    torch.set_num_threads(3)
    props = torch.cuda.get_device_properties(0)
    require("RTX 3080" in props.name and (props.major, props.minor) == (8, 6), props.name)
    torch.backends.cuda.matmul.allow_tf32 = False
    torch.cuda.reset_peak_memory_stats()
    return props


def verify_bundle(tier, src):
    folder = safe_path(ROOT / tier)
    verify_assets(folder)
    require(sha256(folder / "LICENSE") == LICENSE_SHA, "license")
    path = safe_path(folder / "model.safetensors")
    manifest = read_json(folder / "quant_manifest.json")
    require(manifest["tier"] == tier and manifest["base_revision"] == REV
            and manifest["model_sha256"] == sha256(path), "manifest mismatch")
    with safe_open(path, framework="pt", device="cpu") as h:
        for k, v in inventory(tier, h).items():
            require(manifest[k] == v, f"manifest {k}")
        with path.open("rb") as f:
            header = 8 + int.from_bytes(f.read(8), "little")
        require(path.stat().st_size == manifest["model_bytes"] == header + PAYLOAD[tier], "file size")
        for spec in layout(tier):
            if spec.kind == 16:
                key = spec.keys[0]
                require(torch.equal(h.get_tensor(key).view(torch.int16),
                                    src[key].get_tensor(key).view(torch.int16)), key)
            else:
                require(torch.isfinite(h.get_tensor(spec.keys[1])).all().item(), spec.name)
    return manifest


def build(tier):
    folder = safe_path(ROOT / tier)
    folder.mkdir(exist_ok=True)
    src = source(verify_hashes=True)
    t0 = time.monotonic()
    out, scores = {}, {}
    if tier == TIERS[0]:
        out[LUT_KEY] = torch.tensor(q.SPHEREMAP_S63_4B, dtype=torch.float16)
    for i, spec in enumerate(layout(tier)):
        key = spec.name + ".weight"
        w = src[key].get_tensor(key)
        for block in w.split(2048):
            require(torch.isfinite(block).all().item(), f"nonfinite source {key}")
        parts, stats = encode(spec, w, tier, "cuda")
        out.update(zip(spec.keys, parts, strict=True))
        if stats:
            scores[key] = stats["sqnr_db"]
            require(math.isfinite(scores[key]) and scores[key] > 0, f"SQNR {key}")
            if spec.kind == 2:
                require(stats["beam_backend_used"] == "triton_tfp6_ih4_beam", "Triton required")
        if i % 32 == 1:
            print(tier, i + 1, "/ 201", round(time.monotonic() - t0, 1), "s", flush=True)
    require(len(scores) == 156 and sum(t.nbytes for t in out.values()) == PAYLOAD[tier], "packing")
    peak = torch.cuda.max_memory_allocated() / 2**20
    allocated = cleanup()
    require(peak < 8192, "quantization VRAM")
    elapsed = time.monotonic() - t0
    path = safe_path(folder / "model.safetensors")
    tmp = safe_path(folder / "model.safetensors.partial")
    save_file(out, tmp)
    tmp.replace(path)
    shutil.copyfile(ROOT / "LICENSE", safe_path(folder / "LICENSE"))
    for name in ASSETS:
        shutil.copyfile(SNAP / name, safe_path(folder / name))
    shutil.copyfile(HERE / "nanbeige_spheremap.py", safe_path(folder / "nanbeige_spheremap.py"))
    safe_path(folder / "NOTICE_UPSTREAM_LICENSE.txt").write_text(
        f"Derived from {REPO} at {REV} (Apache-2.0, see LICENSE).\n"
        f"Modified weights use SphereMap-v2 {tier}. Upstream model and tokenizer files are unchanged.\n"
        "Upstream declares Apache-2.0 in README.md. Standard text from https://www.apache.org/licenses/LICENSE-2.0.txt\n"
        "Use nanbeige_spheremap.load_packed and project with Transformers 4.57.1.\n")
    recipe = {"tier": tier, "group_size": 64, "base_model": REPO, "base_revision": REV,
              "untied_w8": [EMBED, "lm_head.weight"], "bf16": "45 shared RMSNorm weights", "rotate_h64_down_proj": tier == TIERS[1],
              "rotate_h64_other_w4": True, "w4_count": 154, "bf16_count": 45,
              "w4_format": "s63_lut4" if tier == TIERS[0] else "tfp6_ih4_triton_beam8"}
    manifest = {**recipe, **inventory(tier), "model_sha256": sha256(path), "model_bytes": path.stat().st_size,
                "source_shard_sha256": SHARDS, "build_seconds": elapsed, "build_peak_allocated_mib": peak,
                "build_post_cleanup_allocated_bytes": allocated, "per_tensor_sqnr_db": scores,
                "mean_sqnr_db": math.fsum(scores.values()) / len(scores),
                "w4_mean_sqnr_db": math.fsum(s for k, s in scores.items() if k.startswith("model.layers.")) / 154,
                "min_sqnr_db": min(scores.values())}
    groups = {}
    for key, value in scores.items():
        name = key.split(".")[-2]
        groups.setdefault(name, []).append(value)
    manifest["per_projection_sqnr_db"] = {
        k: {"count": len(v), "min": min(v), "mean": math.fsum(v)/len(v), "max": max(v)}
        for k, v in groups.items()}
    write_json(folder / "quant_manifest.json", manifest)
    verify_bundle(tier, src)
    print(tier, "verified", PAYLOAD[tier], manifest["mean_sqnr_db"], flush=True)


if __name__ == "__main__":
    gpu_setup()
    require(sys.argv[1] in TIERS, "unknown tier")
    build(sys.argv[1])

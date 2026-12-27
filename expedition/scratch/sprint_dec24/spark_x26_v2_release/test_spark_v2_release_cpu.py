"""Deterministic Spark schema, cache and codec checks, including real pinned weights."""
import ast
import hashlib
import json
import math
import os
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from quantize_spark_x26_v2 import (ROOT, SNAP, TIERS, encode, inventory, layout, q,
    require, safe_path, source, verify_bundle)
import spark_spheremap as sp
import torch


def check_architecture():
    from transformers import DynamicCache
    model = sp.architecture(SNAP)
    cfg = model.config
    require(cfg.headwise_attn_output_gate and cfg.gate_attn_act_mode == "sigmoid"
            and cfg.sliding_window == 512 and cfg.tie_word_embeddings, "Spark semantics")
    cache = DynamicCache(config=cfg)
    ids = torch.arange(513).view(1, 1, -1, 1).float()
    for i, layer in enumerate(model.layers):
        local = (i + 1) % 4 != 0
        require(layer.self_attn.partial_rotary_factor == (1.0 if local else 0.25)
                and cfg.get_rope_theta(layer.layer_type) == (10000 if local else 5000000)
                and layer.self_attn.g_proj.out_features == 16, "RoPE/gates")
        cache.update(ids[:, :, :-1], ids[:, :, :-1], i)
        keys, vals = cache.update(ids[:, :, -1:], ids[:, :, -1:], i)
        require(torch.equal(keys, ids[:, :, int(local):]) and torch.equal(vals, keys), "512 to 513")
    require(cache.get_seq_length() == 513, "absolute position")


def check_codec(tier, spec, w, digest):
    parts, stats = encode(spec, w, tier, "cpu")
    for t in parts:
        require(torch.isfinite(t).all().item(), "nonfinite encoded weight")
        digest.update(t.view(torch.uint8).numpy().tobytes())
    if spec.kind == 16:
        require(torch.equal(w.view(torch.int16), parts[0].view(torch.int16)), "BF16 preservation")
        return
    data, scale, *fine = parts
    aux = fine[0] if fine else torch.tensor(q.SPHEREMAP_S63_4B, dtype=torch.float16)
    d = sp.decode_block(data, scale, aux, spec.kind, spec.rotate, torch.float32)
    if spec.kind == 8:
        ref = (data.reshape(*scale.shape, 64).float() * scale.float()[..., None]).half().float().reshape_as(w)
    elif spec.kind == 1:
        ref = q.dequantize_tier1_s63_g64(data, scale, rotate_h64=spec.rotate)
        require(torch.equal(q.pack_lut4_low_nibble(q.unpack_lut4_low_nibble(data)), data), "nibbles")
    else:
        ref = q.dequantize_tier2_tfp6_ih4(data, aux, scale)
        codes = q.dequantize_tier2_tfp6_ih4(data, aux, scale, return_int8=True).reshape(-1, 16, 4)
        for row, (c, f) in enumerate(zip(data.reshape(-1, 16), aux.reshape(-1, 16))):
            st = q.TFQ6_SEED
            for t in range(16):
                st = ((st << 8) | int(c[t])) & 0x3ffff
                expected = [2 * x + 10 * ((int(f[t]) >> (2 * lane)) & 3) - 15
                            for lane, x in enumerate(q.tfq6_ih4_step_scalar(st, t))]
                require(expected == codes[row, t].tolist(), "trellis round trip")
    require(torch.isfinite(d).all().item() and torch.allclose(ref, d, atol=1e-6, rtol=1e-5), "decode")
    require(0 < stats["sqnr_db"] < 100 and abs(q.compute_sqnr_db(w, ref) - stats["sqnr_db"]) < 0.001,
            "slice SQNR")
    return round(stats["sqnr_db"], 4)


def check_eval():
    import eval_spark_x26_v2 as ev
    # Keep the comparison fixed even if a prompt is accidentally edited.
    dory = HERE.parent / "dory_v2_release/sop13_prep/eval_dory_v2_nvml.py"
    if dory.is_file():
        for node in ast.parse(dory.read_text()).body:
            if isinstance(node, ast.Assign) and isinstance(node.targets[0], ast.Name):
                key = node.targets[0].id
                if key in ("CORPUS", "PROMPTS", "SEED", "NEW_TOKENS"):
                    require(ast.literal_eval(node.value) == getattr(ev, key), "Dory workload drift")
    a = torch.tensor([[0., 1.], [1., 2.]])
    identical = ev.compare_logits([a], [a])
    require(identical["top1_pct"] == 100 and identical["logit_rmse"] == 0
            and identical["mean_kl_reference_to_candidate"] == 0, "identity")
    opposite = ev.compare_logits([a], [a.flip(-1)])
    require(opposite["top1_pct"] == 0 and opposite["logit_rmse"] == 1
            and opposite["mean_kl_reference_to_candidate"] > 0, "reversed logits")
    for bad in (math.nan, math.inf, -math.inf):
        try:
            ev.checked(torch.tensor([bad]))
        except ValueError:
            continue
        raise RuntimeError("nonfinite accepted")
    samples = [ev.Sample(i / 100, 25 + i, 55, 0, 1, 10) for i in range(101)]
    integral = ev.energy(samples, 0.1, 0.9, 30, "synthetic test")
    require(math.isclose(integral["energy_j_per_tok"], 2.0), "energy integral")


def main():
    require(os.environ.get("CUDA_VISIBLE_DEVICES") == "" and os.environ.get("PYTHONDONTWRITEBYTECODE") == "1"
            and sys.dont_write_bytecode and sys.flags.isolated, "use CPU isolation")
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    for py in HERE.glob("*.py"):
        require(not any(isinstance(n, ast.Assert) for n in ast.walk(ast.parse(py.read_text()))), py.name)
    for bad in (HERE, ROOT / ".." / "escape"):
        try:
            safe_path(bad)
        except ValueError:
            continue
        raise RuntimeError("unsafe output accepted")
    check_architecture()
    check_eval()
    generator = torch.Generator().manual_seed(20261226)
    idx = torch.arange(16, dtype=torch.uint8)
    require(q.pack_lut4_low_nibble(idx).tolist() == list(range(16, 256, 34)), "low nibble first")
    x = torch.randn(4, 128, generator=generator)
    x[:, :2] *= 128
    wt = torch.randn(8, 128, generator=generator) * 0.01
    y, _ = q.linear_exact16_peel2(x, wt)
    require(torch.allclose(y, x @ wt.T, atol=2e-6, rtol=1e-5), "Peel2")
    src = source()
    result = {}
    for tier in TIERS:
        digest = hashlib.sha256()
        total = 32 if tier == TIERS[0] else 0
        counts = [0, 0, 0, 0]
        slices = {}
        for spec in layout(tier):
            key = spec.name + ".weight"
            if spec.kind == 16:
                total += 2 * math.prod(spec.shape)
                counts[0] += 1
                counts[1] += int(key.endswith(".g_proj.weight"))
                check_codec(tier, spec, src[key].get_tensor(key), digest)
            else:
                r, k = spec.shape
                total += (66 if spec.kind == 8 else 34) * r * math.ceil(k / 64)
                counts[2] += int(spec.kind != 8)
                counts[3] += int(spec.rotate)
                if key == sp.EMBED or key.startswith("model.layers.0."):
                    w = src[key].get_slice(key)[:4, :256].clone()
                    w[0, :64] = 0
                    slices[key] = check_codec(tier, spec, w, digest)
        require(counts == [109, 36, 180, 144 if tier == TIERS[0] else 180], "taxonomy")
        expected = {"parameters": 4112079360, "logical_tensors": 290, "payload_bytes": total,
                    "payload_gib": total / 2**30, "packed_tensors": 472 if tier == TIERS[0] else 651}
        require(inventory(tier) == expected, "byte math")
        if "--verify-packed" in sys.argv:
            verify_bundle(tier, src)
        result[tier] = {**expected, "slice_sqnr_db": slices, "fixture_sha256": digest.hexdigest(),
                        "bf16_gates": counts[1], "h64": counts[3]}
    require(not torch.cuda.is_initialized(), "unexpected CUDA")
    print(json.dumps(result, allow_nan=False, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

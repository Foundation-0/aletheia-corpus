"""CPU-only format, architecture, metric and telemetry tests."""

import hashlib
import json
import math
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from unittest.mock import patch

os.environ["CUDA_VISIBLE_DEVICES"] = ""
os.environ["TRITON_INTERPRET"] = "1"
os.environ["HF_HUB_OFFLINE"] = "1"
os.environ["TOKENIZERS_PARALLELISM"] = "false"

import numpy as np
from safetensors import safe_open
from safetensors.torch import save_file
import torch

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parent)]
import dory_spheremap as packed
import eval_dory_v2_nvml as evaluation
import quant_core as source


def eq(actual, expected, name):
    packed.require(torch.equal(actual, expected), f"{name}: values differ")


def tiny_bundle(folder, tier):
    template = evaluation.RELEASE / tier
    for name in ("configuration_dory2.py", "modeling_dory2.py"):
        shutil.copyfile(template / name, folder / name)
    config = packed.read_json(template / "config.json")
    config.update(vocab_size=96, hidden_size=64, intermediate_size=128,
                  num_hidden_layers=3, n_input_layers=1, n_recurrent_layers=1,
                  n_output_layers=1, n_recurrent_loops=2,
                  layer_types=["mlp", "linear_attention", "full_attention"],
                  num_attention_heads=2, num_key_value_heads=1, head_dim=32,
                  linear_num_key_heads=1, linear_key_head_dim=64,
                  linear_num_value_heads=2, linear_value_head_dim=32,
                  loop_conditioning_hidden_size=16, loop_adapter_rank=8)
    evaluation.write_json(folder / "config.json", config)
    skeleton, _ = packed.architecture(folder, released=False)
    payload, dense = {}, {}
    lut = torch.tensor(packed.S63, dtype=torch.float16)
    if tier == packed.TIERS[0]:
        payload[packed.LUT_KEY] = lut
    for name, param in skeleton.named_parameters():
        shape = tuple(param.shape)
        stem = name.removesuffix(".weight")
        source_values = torch.arange(param.numel()).reshape(shape)
        if stem in ("model.embed_tokens", "lm_head"):
            data = (source_values % 31 - 15).to(torch.int8)
            scales = torch.full((shape[0], shape[1] // 64), 0.00390625, dtype=torch.float16)
            payload[stem + ".qweight_i8"] = data
            target = (data.float() * scales.float().repeat_interleave(64, dim=1)).half()
        elif param.ndim == 2 and ".mixer." in name and name.endswith(".weight"):
            scales = torch.full((shape[0], shape[1] // 64), 0.03125, dtype=torch.float16)
            scales[0, 0] = 0
            if tier == packed.TIERS[0]:
                rotate = not stem.endswith(".down_proj")
                data = source.pack_lut4_low_nibble((source_values % 16).to(torch.uint8))
                payload[stem + ".qindices_u4"] = data
                target = source.dequantize_tier1_s63_g64(data, scales, rotate_h64=rotate)
            else:
                data = (source_values[:, ::4] * 19 % 256).to(torch.uint8).contiguous()
                fine = ((source_values[:, ::4] * 13 + 0xE4) % 256).to(torch.uint8).contiguous()
                payload[stem + ".tfp6_coarse_u8"] = data
                payload[stem + ".tfp6_fine_u8"] = fine
                codes = source.dequantize_tier2_tfp6_ih4(data, fine, scales, return_int8=True)
                unnormalised = source.build_h64_matrix(dtype=torch.float64) * 8
                exact_sum = codes.reshape(-1, 64).double() @ unnormalised
                target = ((scales.float().reshape(-1, 1) * 0.0065) * exact_sum.float()).reshape(shape)
                legacy = source.dequantize_tier2_tfp6_ih4(data, fine, scales)
                torch.testing.assert_close(target, legacy, atol=1e-7, rtol=1e-6)
            packed.require(scales[0, 0].item() == 0, "Zero-scale test not present")
        else:
            target = torch.full(shape, 0.03125)
            if name.endswith("norm.weight") or "layernorm" in name:
                target.fill_(1)
            payload[name] = target.bfloat16()
            dense[name] = payload[name]
            continue
        payload[stem + ".scales_f16"] = scales
        dense[name] = target.bfloat16()
    save_file(payload, folder / "model.safetensors")
    return dense


def check_kernel_cpu(model, dense):
    """Run the same CUDA arithmetic kernel under the Triton CPU interpreter."""
    exercised = set()
    for name, module in model.named_modules():
        if not isinstance(module, packed.PackedLinear):
            continue
        mode = module.kind, module.rotate
        if mode in exercised:
            continue
        exercised.add(mode)
        data = module.data[:5].contiguous()
        scale = module.scales[:5].contiguous()
        aux = module.aux[:5].contiguous() if module.kind == 2 else module.aux
        # Store in FP32 since the CPU interpreter has version-specific BF16 storage.
        out = torch.empty((data.shape[0], scale.shape[1] * packed.GROUP))
        total = scale.numel()
        packed.cuda_kernel()[(math.ceil(total / 8),)](
            data, scale, data if aux is None else aux, out, total,
            module.kind, module.rotate, 8, packed.SEED,
        )
        eq(out.bfloat16(), dense[name + ".weight"][:5], f"kernel {name}")
    return exercised


@torch.inference_mode()
def roundtrip(root, tier):
    dense = tiny_bundle(root, tier)
    model, counts = packed.load_packed(root, "cpu", released=False)
    packed.require(counts["parameters"] == sum(value.numel() for value in dense.values()),
                   "Logical parameter count differs")
    model_ref, _ = packed.architecture(root, released=False)
    model_ref.load_state_dict(dense, strict=True, assign=True)
    model_ref.eval()
    for name, module in model.named_modules():
        if isinstance(module, packed.PackedLinear):
            eq(module.decode_rows(0, module.out_features), dense[name + ".weight"], name)
    modes = check_kernel_cpu(model, dense)
    expected_modes = {(8, False), (1, True), (1, False)} if tier == packed.TIERS[0] else {(8, False), (2, True)}
    packed.require(modes == expected_modes, "Decoder modes are missing")
    ids = torch.tensor([[1, 6, 3, 9, 16]])
    logits = model(input_ids=ids, use_cache=False).logits
    ref_logits = model_ref(input_ids=ids, use_cache=False).logits
    eq(logits, ref_logits, f"{tier} full forward")
    tokens = packed.greedy(model, ids, {-1}, 3)
    packed.require(tokens == packed.greedy(model_ref, ids, {-1}, 3),
                   "Cached greedy differs from dense reference")
    stats = evaluation.perplexity([evaluation.token_nll(logits, ids)])
    targets = ids[0, 1:]
    rows = logits[0, :-1].double()
    manual = (rows.logsumexp(-1) - rows.gather(1, targets[:, None]).flatten()).mean().item()
    packed.require(math.isclose(stats["nll"], manual, abs_tol=1e-6)
                   and stats["scored_tokens"] == 4, "PPL differs from scalar definition")
    return {"counts": counts, "tokens": tokens, "ppl": stats["perplexity"].hex(),
            "logits_sha256": hashlib.sha256(logits.view(torch.uint16).numpy().tobytes()).hexdigest()}


def metrics_and_fallback():
    logits = torch.zeros((1, 3, 4))
    ids = torch.tensor([[1, 2, 3]])
    stats = evaluation.perplexity([evaluation.token_nll(logits, ids)])
    packed.require(math.isclose(stats["perplexity"], 4.0, rel_tol=1e-7), "Uniform perplexity")
    logits[0, 1, 0] = float("nan")
    try:
        evaluation.token_nll(logits, ids)
    except ValueError as exc:
        packed.require("Non-finite" in str(exc), "Wrong NaN failure")
    else:
        raise RuntimeError("NaN was accepted")

    good = "50.0, 55, 2950, 0x4, 0x5"
    parsed = evaluation.parse_smi_sample(good, 0.0)
    packed.require(parsed == evaluation.Sample(0.0, 50.0, 55.0, 4, 5, 2950.0),
                   "CSV values parsed incorrectly")
    for bad in ("[N/A], 55, 2950, 0x4, 0x5", "NaN, 55, 2950, 0x4, 0x5", "50, 55"):
        try:
            evaluation.parse_smi_sample(bad, 0)
        except ValueError:
            continue
        raise RuntimeError("Invalid CSV row was accepted")
    responses = [subprocess.CompletedProcess([], 1, stdout=""),
                 subprocess.CompletedProcess([], 0, stdout=good + "\n")]
    with patch.object(evaluation.subprocess, "run", side_effect=responses):
        cmd = evaluation.smi_telemetry_command("GPU-test")
    packed.require("clocks_throttle_reasons.active" in cmd[1] and cmd[-1] == "--loop-ms=10",
                   "Legacy tool fallback was not selected")
    fake = patch.object(evaluation.subprocess, "Popen")
    with patch.object(evaluation, "Nvml", side_effect=OSError), \
            patch.object(evaluation, "smi_telemetry_command", return_value=cmd), fake as spawn:
        sampler = evaluation.Sampler("GPU-test")
        packed.require(sampler.source == "nvidia-smi (NVML)" and spawn.call_args.args == (cmd,),
                       "Driver failure did not switch to streaming fallback")
    samples = [evaluation.parse_smi_sample(f"{40 + i}, 55, 2950, 0x4, 0x5", i / 100)
               for i in range(101)]
    stats = evaluation.energy(samples, 0.025, 0.975, 20, "mock driver")
    packed.require(math.isclose(stats["nvml_avg_power_w"], 90.0)
                   and math.isclose(stats["energy_j_per_tok"], 4.275)
                   and math.isclose(stats["energy_wh_run"], 85.5 / 3600)
                   and stats["throttle_mask"] == 4 and stats["unknown_bits"] == 0,
                   "Trapezoid integration or clocks accounting differs")
    for bad in (samples[::20], [s._replace(active=8) for s in samples]):
        try:
            evaluation.energy(bad, 0.025, 0.975, 20, "mock driver")
        except ValueError as exc:
            packed.require("Telemetry gate failed" in str(exc), "Unexpected telemetry rejection")
        else:
            raise RuntimeError("Bad live telemetry passed")
    return stats


def check_agreement(scratch):
    for idx in range(len(evaluation.CORPUS)):
        logits = np.array([[0., 1., 2.]], dtype=np.float32)
        np.save(scratch / f"same.{idx}.npy", logits, allow_pickle=False)
        np.save(scratch / f"reversed.{idx}.npy", logits[:, ::-1], allow_pickle=False)
    same = evaluation.compare_logits(scratch, "same", "same")
    changed = evaluation.compare_logits(scratch, "same", "reversed")
    packed.require(same["top1_agreement"] == 1 and same["logit_rmse"] == 0
                   and same["mean_kl_reference_to_candidate"] == 0, "Identical logits disagree")
    packed.require(changed["top1_agreement"] == 0 and changed["logit_rmse"] > 0
                   and changed["mean_kl_reference_to_candidate"] > 0, "Changed logits were missed")
    return {"identical": same["top1_agreement"], "reversed": changed["top1_agreement"]}


def main():
    torch.set_num_threads(1)
    torch.use_deterministic_algorithms(True)
    output = {"telemetry_fixture": metrics_and_fallback(), "tiers": {}}
    with tempfile.TemporaryDirectory(dir=evaluation.RELEASE, prefix=".dory-cpu-test-") as tmp:
        output["agreement_fixture"] = check_agreement(Path(tmp))
        for tier in packed.TIERS:
            folder = Path(tmp) / tier
            folder.mkdir()
            result = roundtrip(folder, tier)
            release = evaluation.RELEASE / tier
            skeleton, name = packed.architecture(release)
            with safe_open(release / "model.safetensors", framework="pt", device="cpu") as checkpoint:
                _, result["release_header"] = packed.inventory(skeleton, checkpoint, name)
            tokenizer = packed.local_tokenizer(release)
            tokens = [evaluation.prompt_ids(tokenizer, skeleton, text, "cpu").tolist()[0]
                      for text in evaluation.CORPUS]
            result["corpus_tokens_sha256"] = evaluation.digest_json(tokens)
            result["corpus_scored_tokens"] = sum(len(ids) - 1 for ids in tokens)
            output["tiers"][tier] = result
    reference = evaluation.ANCHOR_DIR
    cfg_type, model_type = packed.local_model_types(reference)
    config = cfg_type.from_dict(packed.read_json(reference / "config.json"))
    with torch.device("meta"):
        expected = model_type(config).state_dict()
    with safe_open(reference / "model.safetensors", framework="pt", device="cpu") as checkpoint:
        packed.require(set(checkpoint.keys()) == set(expected), "Reference keys differ")
        for name, value in expected.items():
            packed.require(tuple(checkpoint.get_slice(name).get_shape()) == tuple(value.shape),
                           "Reference header shape differs")
    packed.require(len({data["corpus_tokens_sha256"] for data in output["tiers"].values()}) == 1,
                   "Tier tokenization differs")
    output["reference_header"] = {"tensors": len(expected)}
    print(json.dumps(output, sort_keys=True, allow_nan=False))


if __name__ == "__main__":
    main()

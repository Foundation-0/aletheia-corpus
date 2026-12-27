"""Independently replay the Tier 1 corpus with the quant_core matrix decoder."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from quantize_spark_x26_v2 import ROOT, TIERS, gpu_setup, cleanup, q, write_json, require, read_json
import eval_spark_x26_v2 as ev
import spark_spheremap as sp
import torch


def decode(data, scale, aux, kind, rotate, dtype):
    if kind == 1:
        return q.dequantize_tier1_s63_g64(data, scale, rotate_h64=rotate, out_dtype=dtype)
    require(kind == 8, "W8 or LUT4 only")
    return (data.float().reshape(*scale.shape, 64) * scale.float().unsqueeze(-1)).half().to(dtype).reshape_as(data)


@torch.inference_mode()
def verify():
    folder = ROOT / TIERS[0]
    model = sp.load_packed(folder, "cuda")
    mismatches = count = 0
    worst = 0.
    for module in model.modules():
        if isinstance(module, sp.PackedLinear):
            for start in range(0, module.out_features, 2048):
                end = min(module.out_features, start + 2048)
                actual = module.decode_rows(start, end)
                ref = decode(module.data[start:end], module.scales[start:end], module.aux,
                             module.kind, module.rotate, torch.bfloat16)
                mismatches += int((actual != ref).sum())
                count += actual.numel()
                worst = max(worst, float((ref.float() - actual.float()).abs().max()))
    require(count == 4_110_417_920, "incomplete decoder check")
    original = sp.decode_block
    try:
        sp.decode_block = decode
        corpus, _ = ev.score(model, sp.local_tokenizer(folder))
    finally:
        sp.decode_block = original
    measured = read_json(ROOT / ev.RECEIPT)["arms"][TIERS[0]]
    require(corpus["token_ids_sha256"] == measured["corpus"]["token_ids_sha256"], "corpus mismatch")
    return {"decoded_weights": count, "bf16_value_mismatches": mismatches, "max_abs_delta": worst,
            "model_sha256": measured["model_sha256"], "reference_decoder_corpus": corpus,
            "triton_perplexity": measured["corpus"]["perplexity"],
            "peak_allocated_mib": torch.cuda.max_memory_allocated() / 2**20}


if __name__ == "__main__":
    gpu_setup()
    torch.use_deterministic_algorithms(True)
    result = verify()
    result["post_cleanup_allocated_bytes"] = cleanup()
    print(result)
    write_json(ROOT / "tier1_decoder_check.json", result)

"""Build the model card from the audited cold-load data."""

import json
from pathlib import Path

root = Path.home() / "hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2"
d = json.loads((root / "measurements.json").read_text())
arms = d["arms"]


def score(k, name):
    a, b, c = (arms[n][k] for n in ("A", "S+R", "BEST"))
    return f"| {name} | {a['kl']:.10f} | {b['kl']:.10f} | {c['kl']:.10f} | {c['reduction_pct']:.6f}% | {c['top1_pct']:.4f}% |"


def speed(k, label):
    s = d["speed"][k]
    return (
        "| "
        + label
        + " | "
        + " | ".join(
            f"{s[f]:.6f}"
            for f in (
                "tok_s",
                "nvml_peak_mib",
                "nvml_avg_power_w",
                "energy_j_per_tok",
                "energy_tok_per_j",
                "energy_wh_run",
            )
        )
        + " |"
    )


card = f"""---
license: other
license_name: lfm1.0
license_link: LICENSE
base_model: LiquidAI/LFM3-1.7B
library_name: transformers
pipeline_tag: text-generation
tags:
- quantized
- 4-bit
- triton
---

# LFM3-1.7B SphereMap LUT4 Deconv v2

This four-bit conversion of [Liquid AI's LFM3-1.7B](https://huggingface.co/LiquidAI/LFM3-1.7B) fits group scales twice. It brings the next-token distribution closer to the original model on four evaluation splits. Use the included loader for the packed weights.

The first pass fits each projection to the BF16 teacher's output. The second pass applies the teacher's weights to inputs from the rounded first pass and fits the remaining difference. The final normalisation retains the original weights. All 153 packed code matrices and the 16 lookup values stay fixed.

## Results

A uses the original four-bit scales. Version 1 fits scales once and adjusts the final normalisation. Version 2 keeps the same 1,304,068,752 byte layout and adds zero inference FLOPs. Forward KL measures the gap from BF16 in nats per target. Smaller values indicate closer distributions. Top-1 measures agreement with the teacher.

| Split | KL A | KL v1 | KL v2 | v2 reduction from A | Top-1 v2 |
|---|---:|---:|---:|---:|---:|
{score("wiki", "WikiText-2 8 × 256")}
{score("long", "WikiText-2 32 × 512")}
{score("math", "GSM8K 8 × 256")}
{score("arc", "ARC-Challenge 8 × 256")}

Calibration used 48 WikiText-2 training windows and 16 code windows. The first 48 windows supported fitting. Eight selected hyperparameters and eight selected the model. Test splits shared zero token 8-grams and zero 64-character spans with calibration.

Both A and v2 matched the teacher's 16-token greedy continuations on 0 of 8 GSM8K and 1 of 8 ARC prompts. These samples measure sequence agreement. They provide no estimate of answer accuracy. The longest evaluation window covered 512 tokens.

## Decode measurements

Three alternating pairs on an RTX 3080 Laptop GPU measured 128 cached tokens after warmup and a 64-token prefill. The median paired rate changed by {d["paired_pct"]:+.6f}%. Columns give medians except for peak memory. NVML sampled board power at about 100 Hz including idle and display load.

| Arm | tok/s | NVML MiB | W | J/token | tokens/J | Wh/run |
|---|---:|---:|---:|---:|---:|---:|
{speed("A", "A")}
{speed("BEST", "v2")}

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Local use

Testing used Transformers 5.24.0, PyTorch 2.15.0+cu132, Triton, safetensors and the reference PyTorch convolution. From this directory, use the custom loader on a compatible CUDA device.

```python
from transformers import AutoConfig, AutoTokenizer
from lut4 import load_packed
import torch

cfg = AutoConfig.from_pretrained(".", local_files_only=True, trust_remote_code=False)
tok = AutoTokenizer.from_pretrained(".", local_files_only=True, trust_remote_code=False)
model = load_packed(cfg, "model.safetensors").cuda()
ids = [cfg.bos_token_id] + tok.encode("The capital of France is", add_special_tokens=False)
with torch.no_grad():
    logits = model(torch.tensor([ids], device="cuda"), use_cache=False).logits
    print(tok.decode([int(logits[0, -1].argmax())]))
```

Check the files with `sha256sum -c SHA256SUMS` and `python3 -I -B test_cpu.py`. The included GPU check verifies four short prefixes. The [full comparison](measurements.json) matched all 176 blocks across 22,528 targets after cold reload, with maximum absolute logit difference 0.0.

## Source

The upstream revision is `f72dfe953f534820b0cbbbff63b003fd2d43ced5`. The modified model.safetensors contains packed projections and fitted group scales. LICENSE and NOTICE_UPSTREAM_LICENSE.txt both reproduce the upstream LFM Open License v1.0.
"""
(root / "README.md").write_text(card)

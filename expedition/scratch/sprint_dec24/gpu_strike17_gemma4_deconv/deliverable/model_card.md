---
library_name: transformers
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
base_model: google/gemma-4-E4B-it
base_model_relation: quantized
pipeline_tag: text-generation
language: [en]
tags: [gemma4, spheremap, quantization, lut4, mixed-precision, triton, cuda]
---

# Gemma 4 E4B IT · SphereMap v3 LUT4 Deconv

This text-only checkpoint runs on an 8 GiB laptop GPU with the included PyTorch loader. Recalibrating the existing scales and final normalization reduced divergence from Google's BF16 model by 20.61% on 16,384 WikiText-2 targets. The file still occupies 6,476,741,268 bytes.

## What changed

The model stores 95 projections as four-bit lookup indices and 248 as signed eight-bit weights. Each group of 64 columns has a half-precision scale. We fitted a common correction for each output row and a separate correction for each group within that row. We limited each multiplier to 0.75 through 1.25 and rounded each scale before computing the next layer.

We adjusted the final normalization to fit the teacher's token distribution and protect the gap between its two highest logits. The projection codes, both embedding tables and the inference code are unchanged. The adjustment adds no parameters or arithmetic at inference.

We used 16,384 calibration targets, 75% prose and 25% code. The fitting, readout selection and final validation sets contained 48, eight and eight windows of 256 targets. No calibration passage shared an eight-token sequence or a 64-character span with the three test splits.

## Results

KL measures how far the packed model's token probabilities depart from the BF16 teacher, in nats per token. Lower is better. Perplexity measures prediction of the actual next token. Top-1 counts agreement with the teacher's first choice.

| Test | Targets | Original KL | Calibrated KL | KL drop | Original PPL | Calibrated PPL | Calibrated top-1 | Windows with lower KL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| WikiText-2 | 16,384 | 0.063268 | 0.050229 | 20.61% | 77.918 | 69.251 | 91.21% | 32/32 |
| WikiText-2 | 2,048 | 0.064618 | 0.050713 | 21.52% | 95.209 | 83.946 | 89.55% | 8/8 |
| GSM8K | 2,048 | 0.031185 | 0.025491 | 18.26% | 12.635 | 11.986 | 95.85% | 7/8 |
| ARC-Challenge | 2,048 | 0.047965 | 0.040634 | 15.28% | 25.109 | 23.381 | 91.89% | 8/8 |

The long test uses the first 32 windows of 512 targets from WikiText-2 raw test, with BOS 2 before each window. The shorter tests use eight windows of 256 targets each. The short WikiText sample starts immediately after the long test.

Greedy continuations matched all 16 teacher tokens on three of eight GSM8K prompts and five of eight ARC prompts, the same counts as the original packed model. These small samples measure imitation. We did not grade answer accuracy.

## Decode on an RTX 3080 Laptop GPU

Each of three pairs used fresh processes, alternating the order. We timed 128 greedy steps after prefill with a static cache and CUDA graph. The median paired throughput change was −0.154%. The table gives medians for throughput and energy, and maxima for memory.

| Model | tok/s | PyTorch peak MiB | NVML peak MiB | nvml_avg_power_w | energy_j_per_tok | energy_tok_per_j | energy_wh_run |
|---|---:|---:|---:|---:|---:|---:|---:|
| Original | 40.665 | 3499.45 | 4073.19 | 64.142 | 1.57310 | 0.63569 | 0.055932 |
| Calibrated | 40.569 | 3499.45 | 4073.19 | 64.493 | 1.58973 | 0.62904 | 0.056524 |

Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)
NVML samples GPU board power at 100 Hz. Wall-plug system energy was outside the measurement. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

[Measurements and power samples](measurements.json) · [Tensor layout](quant_manifest.json)

## Local use

The tested environment used Python 3.12, PyTorch 2.15.0, Transformers 5.24.0, Triton 3.9.0 and safetensors 0.8.0. Run from the model directory. Keep the per-layer embedding table in pinned host memory, where it occupies about 2.63 GiB. Calling `model.to("cuda")` would move it to the GPU.

```python
import torch
from transformers import AutoTokenizer
from gemma4_lut4 import load_packed

tok = AutoTokenizer.from_pretrained(".", local_files_only=True)
ids = tok.apply_chat_template(
    [{"role": "user", "content": "Compute 17 + 25."}],
    tokenize=True, add_generation_prompt=True, enable_thinking=False, return_dict=False,
)
with torch.inference_mode():
    model = load_packed(".", "cuda")
    x = torch.tensor([ids], device="cuda")
    output = model.generate(input_ids=x, attention_mask=torch.ones_like(x),
                            do_sample=False, use_cache=True, max_new_tokens=64,
                            pad_token_id=0, eos_token_id=[1, 106, 50])
print(tok.decode(output[0, len(ids):], skip_special_tokens=True))
```

Run `sha256sum -c SHA256SUMS` and `python3 -I -B test_cpu.py` to check the local files. On the tested GPU stack, `verify_gpu.py` checks full logit hashes on the included examples and measures absolute differences on saved slices. Other kernels or devices can change rounding.

The [upstream model](https://huggingface.co/google/gemma-4-E4B-it/tree/4ecc2ba63bcac23ba4a767fc87025b1450f84c9c) and the included code use Apache-2.0. See [LICENSE](LICENSE), [NOTICE](NOTICE) and [the inherited notice](NOTICE_UPSTREAM_LICENSE.txt).

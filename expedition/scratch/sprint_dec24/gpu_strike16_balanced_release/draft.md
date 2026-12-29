---
library_name: custom-cuda
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4
pipeline_tag: text-generation
language:
  - en
tags:
  - dory2
  - spheremap
  - lut4
  - safetensors
  - quantized
  - cuda
  - custom_code
---

# Dory 2.0 4B SphereMap v4 LUT4 Deconv

Changing the scales already stored in [SphereMap v4 LUT4](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4) brought its predictions closer to [NVIDIA Dory 2.0 4B BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16) on all 24 test windows. The checkpoint still occupies 2,949,579,424 bytes. The same kernels perform the same number of operations.

## Getting started

Use Linux with Python 3.12, CUDA PyTorch and nvcc. The measurements below used an RTX 3080 Laptop GPU with 8 GiB of memory and compute capability 8.6. Review the Python and CUDA files before running local code. From a complete snapshot, start with the checksum command.

```bash
hf download ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv --local-dir ./Dory-2.0-4B-SphereMap-v4-LUT4-Deconv
cd ./Dory-2.0-4B-SphereMap-v4-LUT4-Deconv
sha256sum -c SHA256SUMS
python3 -m pip install -r requirements.txt
python3 -I -B generate_v4_turbo.py --mode turbo --prompt "How can a ring buffer tell full from empty?" --max-new-tokens 128
```

## What changed

A fit on 48 WikiText-2 training windows and 16 coding windows adjusted the scales for groups of 64 inputs in 231 projections. The fit used all four recurrent passes and rounded each scale to FP16 before continuing. A scalar and a separate gain per channel were folded into the existing BF16 final norm. The packed indices, codebooks and model architecture are unchanged.

The norm fit minimized forward KL plus 0.05 times observed negative log likelihood over eight calibration folds. A separate set of 16 prose and 16 coding windows compared the mixed and prose fits with and without the norm adjustment. The mixed fit with the norm adjustment had the lowest mean KL across those two domains.

Six reserved prose windows immediately follow a training window. The contexts are separate, though the topics may be similar. Training and selection excluded both question datasets. The sampler rejected any window sharing eight consecutive tokens or 64 consecutive characters with a test source.

## Match to the teacher

Each split covers eight windows of 256 targets. A fresh context starts with token 1. WikiText-2 raw test starts at token 180224. GSM8K main test includes the question and answer, and ARC-Challenge test includes the question and choices. Both start at token zero. The [verification receipt](verification_receipt.json) includes the token hashes and unrounded measurements.

| Split | Model | Forward KL | Perplexity | Top-1 agreement (%) |
|---|---|---:|---:|---:|
| WikiText-2 | BF16 | 0.0000000000 | 20.5191313427 | 100.00000000 |
| WikiText-2 | Original | 0.0519495123 | 21.0163328962 | 87.98828125 |
| WikiText-2 | Deconv | 0.0357933911 | 20.9537134713 | 89.79492188 |
| GSM8K | BF16 | 0.0000000000 | 5.2101636606 | 100.00000000 |
| GSM8K | Original | 0.0394308493 | 5.1308737242 | 93.35937500 |
| GSM8K | Deconv | 0.0282559062 | 5.1321362799 | 94.04296875 |
| ARC-Challenge | BF16 | 0.0000000000 | 9.3638159946 | 100.00000000 |
| ARC-Challenge | Original | 0.0318220758 | 9.3441362773 | 91.65039062 |
| ARC-Challenge | Deconv | 0.0255128979 | 9.2530403938 | 92.77343750 |

Forward KL compares the full BF16 distribution to the packed model. Perplexity measures probability assigned to the observed text. On GSM8K the teacher itself had higher perplexity than the original packed model. The folded model moved slightly toward the teacher on that measure.

On eight prompts per question dataset, Deconv reproduced three complete 16-token teacher continuations on each split. It matched 77 of 128 token positions on GSM8K and 69 on ARC-Challenge. The original matched 70 and 60. A single early difference changes the remaining context. These short samples cannot establish reasoning accuracy or general performance.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

Four paired trials alternated model order. CUDA events timed 64 single-token steps after eight warmup steps per trial. Median paired throughput changed by +0.003355%. NVML sampled GPU board power at about 100 Hz. Trapezoidal integration used interpolated endpoints around each timed interval. The energy columns pool four intervals per model, excluding the CPU, system memory and screen.

| Model | Median tokens/s | Mean W | J/token | Tokens/J | Wh per 256 tokens |
|---|---:|---:|---:|---:|---:|
| Original | 36.650176 | 72.755486 | 1.984878 | 0.503809 | 0.141147 |
| Deconv | 36.662647 | 72.943850 | 1.990031 | 0.502505 | 0.141513 |

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Integrity and license

The local runtime reloaded all 1,008 tensors. The maximum absolute logit difference from the calibrated model was 0.0 on each of the three splits, with identical bits at every vocabulary position.

The SHA-256 digest of `model.safetensors` is `xxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxxx`.

The weights retain the [OpenMDW 1.1 license](LICENSE). The bundled configuration and modeling code retain their [Apache 2.0 license](LICENSE-APACHE-2.0.txt). See the [upstream notice](NOTICE_UPSTREAM_LICENSE.txt) for the original revision and attribution.

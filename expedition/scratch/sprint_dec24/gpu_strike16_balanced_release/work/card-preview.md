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

This is a packed text generator for CUDA users. Adjusting the group scales and final normalisation in [SphereMap v4 LUT4](https://huggingface.co/ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4) brought its predictions closer to [NVIDIA Dory 2.0 4B BF16](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16) on 24/24 test windows.

The checkpoint still occupies 2,949,579,424 bytes. The same kernels perform the same number of operations.

<p align="center"><a href="verification_receipt.json">Measurements</a> | <a href="NVML_TELEMETRY.json">Board samples</a> | <a href="SHA256SUMS">Checksums</a></p>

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

| Checkpoint property | Value |
|---|---|
| Calibration | 16,384 tokens, 75% prose and 25% code |
| Tensor layout | 1,008 original keys, shapes and data types |
| Additional weight bytes | 0 |
| Additional operations per token | 0 |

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

Forward KL measures how far the packed model's next-token probabilities diverge from the BF16 teacher's. After a fresh load from disk, this gap fell by 31.100% / 28.341% / 19.826% against the original (A), in table order. A control that shuffled the scale changes within each projection won 0/24 windows in the original evaluation.

Top-1 agreement counts positions where both models chose the same token. Perplexity measures probability assigned to the observed text. On GSM8K the teacher itself had higher perplexity than the original packed model. The folded model moved slightly toward the teacher on that measure.

## Greedy continuations

Each model received the first 32 tokens of each window and generated 16 more. Each step took the most probable token. The counts compare each model with the BF16 teacher.

| Split | Model | Exact continuations | Matching positions |
|---|---|---:|---:|
| GSM8K | Original (A) | 1/8 | 70/128 |
| GSM8K | Deconv | 3/8 | 77/128 |
| ARC-Challenge | Original (A) | 2/8 | 60/128 |
| ARC-Challenge | Deconv | 3/8 | 69/128 |

One early difference changes the remaining context. These samples measure how closely the models agree. They cannot establish reasoning accuracy on either dataset.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

Four paired trials alternated model order after the disk reload. CUDA events timed 64 single-token steps after eight warmup steps per trial. Median paired throughput changed by +0.045048% (original calibration run +0.003355%). NVML sampled GPU board power at about 100 Hz. Trapezoidal integration used interpolated endpoints around each timed interval.

The energy columns pool four intervals per model, excluding the CPU, system memory and screen.

| Model | Median tokens/s | Mean W | J/token | Tokens/J | Wh per 256 tokens |
|---|---:|---:|---:|---:|---:|
| Original | 36.823716 | 70.280359 | 1.907538 | 0.524236 | 0.135647 |
| Deconv | 36.862185 | 71.758207 | 1.946615 | 0.513712 | 0.138426 |

The receipt records these columns as `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j` and `energy_wh_run`.

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Integrity and license

<details>
<summary>Check the runtime and checkpoint</summary>

```bash
python3 -I -B test_cpu.py
python3 -I -B verify_gpu.py
```

The GPU check compares the two decoders on two prompts. The separate test across all three datasets used the full vocabulary. The local runtime reloaded all 1,008 tensors. The maximum absolute logit difference from the calibrated model was 0.0 on each of the three splits, with identical bits at every vocabulary position.

The SHA-256 digest of `model.safetensors` is `56d8fee78a570a02758e66d3978837b986f4b8322e0fc94b54b28ec5b1fb0ef1`.

The [reader](dory_lut4_v4.py) processes up to 8,192 output rows at once during prompt processing, matching the evaluation code. Larger matrix products can round differently in BF16. Both checkpoints used the same tile size in this comparison. The [decoder](v4_turbo/decode.py) checks the reader and weight digests. The [CUDA kernels](v4_turbo/) are unchanged.

</details>

The weights retain the [OpenMDW 1.1 license](LICENSE). The bundled configuration and modeling code retain their [Apache 2.0 license](LICENSE-APACHE-2.0.txt). See the [upstream notice](NOTICE_UPSTREAM_LICENSE.txt) for the original revision and attribution.

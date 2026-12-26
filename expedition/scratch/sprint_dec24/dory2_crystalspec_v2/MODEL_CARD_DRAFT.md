---
license: other
license_name: openmdw-1.1
license_link: https://openmdw.ai/license/1-1/
base_model: [nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16]
library_name: transformers
pipeline_tag: text-generation
tags:
  - quantized
  - custom_code
  - causal-lm
---

# Dory 2.0-4B CrystalSpec v2 experiment

**Release blocked.** CrystalSpec v2 tests whether a laptop GPU can run [NVIDIA Dory 2.0-4B](https://huggingface.co/nvidia/NVIDIA-Nemotron-Labs-Dory2.0-4B-BF16) more accurately with the same number of weight bytes as the [prototype](https://huggingface.co/ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype).

Every variant assigned less probability to the observed STEM text than the prototype did. This experiment produced no release checkpoint.

## What changed

Dory runs the same 24 layers four times. An error in one of those layers can affect the next pass through it. The equal-size variant gave more precision to nine output projections in the loop and the value projection in layer 39. Reducing three projections outside the loop to four bits freed exactly the 56,623,104 bytes that the change required.

The build applied the prototype’s 405 adapted tensors before quantisation. It used 2,048 calibration tokens split evenly between prose and technical material. The equal-size model stored 151 modules at four bits and 81 at eight bits. Groups of 128 weights shared a half-precision scale.

## Four-loop results

The first three perplexities use 256-token windows. The fourth uses a 1,024-token WikiText-2 window. Negative log likelihood (NLL) measures prediction error in nats per token over 2,679 predictions across 12 passages. Lower scores are better. These passages informed the choice of quantisation settings, which limits conclusions about unseen text.

| Model | Payload bytes | WT2 | C4 | Maths | WT2 1024 | NLL | Prose NLL | STEM NLL |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| BF16 | 8232405632 | 10.558710 | 19.290830 | 2.276607 | 8.226945 | 2.259131 | 2.735071 | 1.780698 |
| Prototype | 3049760000 | 10.345641 | 18.999068 | 2.207740 | 8.283042 | 2.255587 | 2.765443 | 1.743060 |
| v2 at the same size | 3049760000 | 10.439513 | 19.126127 | 2.216555 | 8.318468 | 2.248528 | 2.737881 | 1.756611 |
| v2 with BF16 outputs in the loop | 3250595072 | 10.406018 | 19.061269 | 2.216512 | 8.265471 | 2.247991 | 2.740517 | 1.752884 |
| v2 with W8 outputs | 3266815232 | 10.251983 | 18.977904 | 2.218927 | 8.155127 | 2.241564 | 2.735505 | 1.745035 |

Using eight-bit weights for all 29 attention output projections (W8) reduced pooled NLL to 2.241564, but it increased maths perplexity and STEM NLL while adding 217,055,232 bytes. The equal-size variant had lower prose NLL than the prototype and higher perplexity on all four windows.

## Independent checks on the equal-size model

A temporary build used the clipping setting chosen by prose NLL. Reloading the weights reproduced the four perplexity series and all 12 passage scores. Greedy generation answered 12 of 12 arithmetic and code questions correctly within 1,024 tokens. The test required a closing reasoning tag, an exact integer answer and an end token. BF16 and the prototype each passed all 12 questions.

Both BF16 cache modes recovered the same six-digit key placed halfway through an 8,192-token prompt. Sharing the final loop’s keys and values changed 77 of 1,024 top predictions on a separate continuation. Both runs received the same preceding tokens.

A small perturbation at loop four gave a cumulative Lyapunov exponent of -0.0493 at loop eight with the fourth loop’s conditioning held fixed. Rescaling the conditioning for eight loops gave 0.34367. A negative value indicates contraction under that schedule.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)**

`UNCONTROLLED_LAPTOP_NOT_CLAIMED`

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

Each run used the same 64-token prompt and generated 64 tokens on an NVIDIA GeForce RTX 3080 Laptop GPU. Timings include the prompt. The first three rows use four-loop greedy decoding with a shared BF16 cache. BF16 streamed layers from system memory. Both quantised models stayed on the GPU. NVML sampled GPU power at a target of 100 Hz. The readings exclude CPU power.

| Model or method | Tokens/s | W | J/token | Tokens/J | Wh |
|---|---:|---:|---:|---:|---:|
| BF16 with CPU streaming | 1.51898 | 36.61573 | 24.10597 | 0.04148 | 0.42855 |
| Prototype | 6.43837 | 73.48025 | 11.76491 | 0.08500 | 0.20915 |
| v2 at the same size | 7.04069 | 79.65839 | 11.38558 | 0.08783 | 0.20241 |
| v2 with self-speculation | 6.69446 | 79.30026 | 11.96877 | 0.08355 | 0.21278 |
| v2 with early exit | 10.66038 | 79.70541 | 7.62517 | 0.13114 | 0.13556 |

Four-loop verification accepted 62 of 63 proposals from the speculative decoder. Self-speculation and approximate early exit each matched all 64 greedy tokens on this prompt. Early exit can change the answer on other prompts.

## Verification and attribution

The temporary file occupied 3,049,876,280 bytes including its header. Its SHA-256 was 8e8c4d13af90e4cdfdda4cb5d1d228b6cc9141cec6668d449e2f74a9d7f8ce69. The local test removed the file after verification.

Peak PyTorch allocation was 3,892,506,112 bytes. NVML recorded a device peak of 4,485.1875 MiB. The GPU reported 2 MiB in use at exit. The cache accepted eight-bit keys and values and rejected four-bit storage.

The base weights retain the OpenMDW 1.1 licence identified above. The Python model code retains NVIDIA’s copyright notice and Apache 2.0 licence.

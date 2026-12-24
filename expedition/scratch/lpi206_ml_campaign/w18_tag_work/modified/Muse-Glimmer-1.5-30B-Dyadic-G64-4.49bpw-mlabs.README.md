---
base_model: meta-models/Muse-Glimmer-1.5-30B
base_model_relation: quantized
license: apache-2.0
license_link: https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B/blob/4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa/LICENSE
library_name: custom
pipeline_tag: image-text-to-text
tags:
  - quantization
  - safetensors
  - multimodal
  - archived-research
---

<p align="center"><a href="https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B">Base model</a> | <a href="https://github.com/Moissanite-Labs/glimmer/pull/1">Research code</a> | <a href="https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B/blob/4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa/LICENSE">Licence</a></p>

# Muse Glimmer 1.5 Dyadic Cathedral by MLabs

> **Archived research artifact** — the custom loader expands these weights to BF16 before inference, so the 16.76 GB download becomes an 80.37 GB runtime that fits no consumer GPU. We keep it for reproducibility rather than as a usable release; drop-in GGUF and MLX builds of the same base are prepared separately.

Muse Glimmer is a mixed-precision quantised derivative of Meta Superintelligence Labs' Muse Glimmer 1.5 30B BF16 model, revision `4bc2b4050e6e7ea0d989131dbe55d7eb5b1a72aa`. The packed format uses dyadic gauges and Schur feedback for selected language projections; the included loader reconstructs BF16 weights before inference, so the packed size is not the runtime memory requirement.

## Models Overview

| Property | Value |
|---|---|
| Format | `Dyadic-Cathedral-v1`, group size 64 |
| Parameters | 29,776,626,688 |
| Allocation | 25,273,630,720 at 4 bits; 4,250,664,960 at 5 bits; 252,331,008 at 16 bits |
| Higher-precision weights | Selected language projections in layers 0, 1, 2, 50 and 51, and vision-tower attention/MLP matrices, use 5 bits; remaining exceptions, including norms and other vision tensors, use BF16 |
| Packed tensor payload | 16,722,095,104 bytes; 4.492676831184243 bits per parameter including packing metadata |
| Shard files | 17; 16,722,437,408 bytes including file overhead; 4.492768797007931 bits per parameter |
| Integrity | Individual shard SHA-256 digests are in `SHA256SUMS` and `cathedral_manifest.json`. |

The recorded gauges are nonzero in 241,382 of 2,635,776 channel slots, across 246 of 312 projections and all 52 layers. This is a measurement of the selected gauge, not a claim that every projection uses a non-identity gauge.

## Benchmark Results & Pareto Evaluations

On held-out activation reconstruction for 312 selected language projections, the dyadic arm has lower recorded error for each projection against each control. Calibration and held-out panels use separate WikiText-2 validation and test splits, 16,384 tokens each, with no shared 32-token span in the selected panels. The totals sum per-projection errors; the reductions are calculated from those totals, not averages of per-projection percentages. Worst ratio means the largest dyadic/control error ratio.

| Arm | Total | Mean | Wins | Reduction in total | Worst ratio |
|---|---:|---:|---:|---:|---:|
| Dyadic | 5365.22038669046 | 17.19621918811045 | — | — | — |
| PC | 6996.562108202372 | 22.42487855193068 | 312/312 | 23.31633303% | 0.941682409819184 |
| SQ | 6872.633414402138 | 22.027671200006854 | 312/312 | 21.93355788% | 0.9913876354108303 |
| Searched SQ | 6419.394064188469 | 20.574980974963044 | 312/312 | 16.42170066% | 0.9906683974707927 |

The cold-reload run reports identical reconstructed-parameter fingerprints (`reload_exact: true`) and mean BF16-to-quantised forward KL of **0.05376765214290248 nats per token** on the 16,384-token held-out text panel, evaluated in 512-token sequences. Peak PyTorch CUDA allocated memory for the measured run was 80,366,088,704 bytes. This is not a long-context benchmark or a general measure of task quality.

### Paired OCR smoke test

Both BF16 and the reloaded quantised model scored **11/12** exact answers; all **12/12** paired parsed answers were identical, and all 11 BF16-correct answers were retained. Case 0 was exact for both. Case 6 was wrong for both. The small fixture set does not establish general OCR performance.

| Case | Expected | BF16 | Quantised | Both exact | Paired identical |
|---:|---|---|---|---|---|
| 0 | MG15-7429 | MG15-7429 | MG15-7429 | true | true |
| 1 | 135802 | 135802 | 135802 | true | true |
| 2 | 690427 | 690427 | 690427 | true | true |
| 3 | 881034 | 881034 | 881034 | true | true |
| 4 | 276190 | 276190 | 276190 | true | true |
| 5 | 114758 | 114758 | 114758 | true | true |
| 6 | 43-907 | 43-987 | 43-987 | false | true |
| 7 | 32-608 | 32-608 | 32-608 | true | true |
| 8 | 70-315 | 70-315 | 70-315 | true | true |
| 9 | 090247 | 090247 | 090247 | true | true |
| 10 | 000841 | 000841 | 000841 | true | true |
| 11 | 586302 | 586302 | 586302 | true | true |

### Energy Efficiency & Power Profile

**Pending Controlled Rerun — provisional uncontrolled H200 telemetry, not a controlled efficiency claim.** The following readings cover activation capture through cold reload, KL and OCR; energy per token divides the whole measured pipeline by the held-out token count, and is not decoding energy per generated token. Status: `UNCONTROLLED_H200_NOT_CLAIMED`.

| GPU | Driver | Samples | Observed sample Hz | Average W | J/held token | held tokens/J | Wh/run | Peak °C | Throttle mask | Unknown bits |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| NVIDIA H200 | 580.196.11 | 84463 | 124.54288007132308 | 446.0756646808697 | 18.46422349741497 | 0.0541587898424216 | 84.03273271712413 | 68 | 4 | 0 |

Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Getting Started

The loader expands the packed checkpoint into BF16; allow at least 60 GB for parameters alone, plus runtime and activation memory. The recorded run used one H200; other devices and configurations have not been established by this test. Review the included code before running it. The published run used PyTorch 2.12.1, torchvision 0.27.1, Transformers 5.24.0, Pillow 13.0.0, Jinja2 3.1.6, Accelerate 1.11.0 and safetensors 0.8.0.

```bash
hf download ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs --local-dir ./Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs
cd ./Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs
sha256sum -c SHA256SUMS
```

```python
from load_cathedral import load

model, processor = load(".", device="cuda")
prompt = [dict(role="user", content=[dict(type="text", text="What is a prism?")])]
batch = processor.apply_chat_template(
    prompt, add_generation_prompt=True, tokenize=True,
    return_dict=True, return_tensors="pt",
).to("cuda")
out = model.generate(**batch, do_sample=False, max_new_tokens=256)
print(processor.tokenizer.decode(out[0, batch.input_ids.size(1):]))
```

<details><summary>Verification</summary>

The loader checks the format, expected tensor names, shard contents, shapes and finite values. `sha256sum -c SHA256SUMS` verifies the downloaded files against the accompanying manifest. Checksums do not independently authenticate the publisher.

</details>

## Custom Infrastructure Stack & Source Repositories

The evaluation and packing implementation is in [glimmer](https://github.com/Moissanite-Labs/glimmer/tree/7d1bfe96fc1a547aec9ddc2bf3c1b03d97c1b0f7); the associated [research change](https://github.com/Moissanite-Labs/glimmer/pull/1) remains open. `receipt.json`, `verification.json`, `layer_stats.json` and `power.jsonl` contain the recorded measurements.

## Usage, Scope & Honest Limitations

This is a research checkpoint for text and image-text evaluation. The BF16-expanding loader is not a compressed inference kernel. The observed reconstruction, KL and OCR measurements cover one run and the specified panels; they do not establish performance across other languages, modalities, long contexts, hardware, or safety-sensitive applications. Check the [upstream model card](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B) and [usage policy](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B/blob/main/USAGE_POLICY.md) before deployment, and evaluate the intended application independently.

The upstream model is attributed to Meta Superintelligence Labs and distributed under Apache-2.0. This checkpoint is modified by mixed-precision quantisation; `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt` and `USAGE_POLICY.md` accompany it. Preserve applicable copyright and attribution notices and indicate modifications when redistributing.

## Citation

```bibtex
@misc{glimmer2026,
  title={Muse Glimmer 1.5 Dyadic Cathedral},
  author={Moissanite Labs},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs}}
}
```

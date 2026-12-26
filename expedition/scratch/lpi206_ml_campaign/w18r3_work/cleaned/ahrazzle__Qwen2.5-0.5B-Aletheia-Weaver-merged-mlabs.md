---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE
base_model:
  - Qwen/Qwen2.5-0.5B
library_name: transformers
pipeline_tag: text-generation
tags:
  - aletheia
  - specialist
  - cross-domain-operators
  - language-smuggling-detection
  - qwen2
  - householder-orthogonal
  - merged
language:
  - en
datasets:
  - ahrazzle/Aletheia-Specialists-Dataset-mlabs
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs">Dataset</a> |
  <a href="https://github.com/Foundation-0/aletheia/pull/95">GitHub PR</a>
  <br>
  <b>License</b>: Apache 2.0 (Inherited) |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia-Weaver-0.5B

## In plain words

Aletheia-Weaver-0.5B is a small language model turned into a single-purpose checker that reads a piece of text and returns a structured JSON verdict: which operator or pathway it belongs to, and whether two ideas from different fields are being passed off as equivalent when they are not (the card calls this language smuggling). It is built from Qwen2.5-0.5B and adapted with a method called privsparse_ortho rather than trained from scratch. It is meant for developers who want a cheap, local classifier sitting behind a verification router that rejects bad output, not for general chatting or writing. It needs only a single consumer GPU with about 8 GiB of memory to run. The honest trade-off is sharp: it reaches `60/60` on strict JSON and `F1 = 1.0000` on unseen smuggling traps, but its general-domain NLL (how surprised it is by ordinary text) rises from `2.0399` to `9.8231`, so it should never be used as a general-purpose model.

| Quick read | Result |
| :--- | :--- |
| Size | `502,830,976` parameters (`988,097,824 B` checkpoint) |
| Built from | `Qwen/Qwen2.5-0.5B` |
| Hardware | One consumer GPU, NVIDIA RTX 3080 Laptop (`8 GiB`) |
| Speed | `81.52 ms/call` (`582.27 tok/s`) |
| Strict JSON output | `60/60` against `0/60` for the base model |
| Unseen smuggling detection | `15/15`, `F1 = 1.0000` |
| Target NLL | `0.0299` against `2.1083` for the base model |
| General-domain retention | `9.8231` NLL, worse than the base `2.0399` (single-purpose only) |
| License | Apache 2.0, inherited from Qwen2.5-0.5B |

### What is new here, in simple terms

- **privsparse_ortho**: most fine-tuning glues small patches onto frozen weights (LoRA). This method instead rotates the whole weight matrix with exact orthogonal transforms that keep lengths and angles fixed, like turning a lens to a new angle rather than adding more glass. A calibrated projector first removes directions the base model never activates, so the rotation is spent where real inputs live.
- **Matched-budget 3 x 3 study**: nine adaptation variants were trained with the same `8,798,208` trainable parameters, so the winner is a fair comparison and not the result of a larger budget.
- **Strict-schema classifier behind a fail-closed router**: the model only has to emit one fixed JSON shape, and anything that does not parse is rejected, so a bad answer stops instead of flowing onward.

Code and technical detail: [Foundation-0/aletheia](https://github.com/Foundation-0/aletheia) for the method and verification harness.

**Aletheia-Weaver-0.5B** is a merged, verified `Qwen/Qwen2.5-0.5B` (`apache-2.0`) micro-specialist trained ([Foundation-0/aletheia#95](https://github.com/Foundation-0/aletheia/pull/95)) for cross-domain operator-pathway classification and **cross-domain language smuggling (false-equivalence framing)** detection inside **The Aletheia Method** (`Foundation-0/aletheia`).

This checkpoint is the target-accuracy winner from a matched-budget (`8,798,208` trainable parameters across `168` linear projections) `3 x 3` post-LoRA adaptation study, trained via **`privsparse_ortho`** (activation-calibrated base-nullspace projector $P_\perp$ + exact isometric Householder reflection pairs $Q_{\mathrm{out}}(v_1, v_2) W_0 Q_{\mathrm{in}}(u_1, u_2)$).

> [!WARNING]
> **Single-Purpose Classifier Scope (Privileged-Basis Drift):** While `privsparse_ortho` achieves `60/60` (`100%`) strict JSON, `15/15` (`F1 = 1.0000`) unseen-template language-smuggling detection, and highest target accuracy (`0.0299` target NLL), unconstrained multiplicative Householder rotation $Q_{\mathrm{out}} W_0 Q_{\mathrm{in}}$ rotates pretrained weights off `SiLU`/`RMSNorm` privileged neuron axes, shifting general base-domain NLL from `2.0399` to `9.8231` (`F/L = 3.7448`). **Deploy strictly as a dedicated single-purpose Weaver classifier behind a fail-closed verification router**, never as a general-purpose LM.

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B) (`apache-2.0`) |
| **Adaptation Method** | `privsparse_ortho` (`8,798,208` trainable params across `168` projections, merged into `Qwen2ForCausalLM`) |
| **Artifact Footprint** | `988,097,824 B` (`model.safetensors`, `502,830,976` params) |
| **Verified `model.safetensors` SHA-256** | `8f264babea3b5f6e424e609b32036237f9fc9ea894bc2950bbbacfa53248eb5c` |
| **Formal Companion** | `16/16` pure-`Init` `Lean 4.36.0` theorems ([`Foundation-0/aletheia#95`](https://github.com/Foundation-0/aletheia/pull/95)) |

## **Benchmark Results & Held-Out Verification**

Evaluated over exact rational arithmetic (`fractions.Fraction`) on `45` unseen cross-domain mesh pairs + `15` unseen-template smuggling traps (`N = 60`, `seed = 42`, NVIDIA RTX 3080 Laptop GPU `8 GiB`, `235.48 s` train wall, `1,872 MiB` peak VRAM, verified across multi-family external audits with `1,428/1,428` tamper sweep):

| Metric | Base `Qwen/Qwen2.5-0.5B` | `Aletheia-Weaver-0.5B` (`privsparse_ortho`, merged) |
| :--- | :---: | :---: |
| Strict JSON Schema Compliance | `0/60` (`0.00%`) | **`60/60` (`100.00%`)** |
| Unseen-Template Smuggling Detection (`TP/FP/FN/TN`) | `0/15` (`0.0000`) | **`15/15` (`F1 = 1.0000`, `15/0/0/45`)** |
| Operator Tag Accuracy | `0/60` (`0.00%`) | **`47/60` (`78.33%`)** |
| Pathway Class & Mediator Match | `0/60` (`0.00%`) | **`41/60` (`68.33%`)** |
| Exact All-5 Fields Match | `0/60` (`0.00%`) | **`34/60` (`56.67%`)** |
| Held-Out Target NLL (from `2.1083`) | `2.1083` | **`0.0299`** |
| Held-Out Base-Domain Retention NLL (`Delta F` from `2.0399`) | `2.0399` | `9.8231` (`+7.7832`, single-purpose only) |
| Inference Throughput (RTX 3080) | — | `81.52 ms/call` (`582.27 tok/s`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU` | Per-model active training / inference (`235.48 s` train, `81.52 ms/call`) | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded per-model in foundry_card.json (host boundary idle 53-56 °C / 13.2 W, 0 thermal throttles)` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

`pip install -U torch transformers safetensors accelerate`

```python
from transformers import AutoModelForCausalLM, AutoTokenizer
import torch

MODEL_ID = "ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs"
tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(MODEL_ID, dtype=torch.bfloat16, device_map="auto")
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Model | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Deterministic routing, isolated parity, fail-closed gates, dataset disjointness, & leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Hardware provenance stamping, GPU lease isolation, & host runtime exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Householder orthogonal geometry & `Pi_t` rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Optional `[16, 11, 4]` `A_16` + `Block-H4` packing & verification | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` & Intel `AVX-512` kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Privileged-Basis Drift** – General-domain retention NLL rises from `2.0399` to `9.8231` due to Householder basis rotation; deploy strictly as a single-purpose classifier (`weaver_train.jsonl` / `weaver_eval.jsonl` in [`ahrazzle/Aletheia-Specialists-Dataset-mlabs`](https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs)).
* **License Inheritance** – Inherited **Apache License 2.0** from [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B).

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiaweaver,
  title={Aletheia-Weaver-0.5B: Householder-Orthogonal Cross-Domain Operator and Language-Smuggling Classifier},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Weaver-merged-mlabs}}
}
```

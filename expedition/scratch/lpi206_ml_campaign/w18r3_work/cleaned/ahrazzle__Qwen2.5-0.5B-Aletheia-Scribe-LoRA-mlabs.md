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
  - scientific-verification
  - structured-json
  - qwen2
  - lora
  - merged
language:
  - en
datasets:
  - ahrazzle/Aletheia-Specialists-Dataset-mlabs
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs">Dataset</a> |
  <a href="https://github.com/Foundation-0/aletheia/pull/95">GitHub PR</a>
  <br>
  <b>License</b>: Apache 2.0 (Inherited) |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia-Scribe-0.5B

## In plain words

Aletheia-Scribe-0.5B is a small specialist model that reads a scientific report and returns structured JSON metadata, while flagging hygiene and leak problems. It is a merged LoRA fine-tune of Qwen2.5-0.5B (rank 16, 8,798,208 trainable parameters) made for the Aletheia Method, and it is meant to sit behind a deterministic verification router rather than talk to users directly. It is not a general-purpose assistant, and its output should always be checked by a strict schema and hygiene verifier. It runs through standard transformers on CPU or GPU; the published measurements used an 8 GiB RTX 3080 Laptop GPU. On 48 held-out reports it matches the JSON schema and all 7 fields 48 times out of 48, against 0 for the base model, and scores a perfect hygiene F1 of 1.0000. The honest trade-off: general-domain ability slips slightly, with retention NLL rising from 2.0399 to 2.1840.

| Quick read | Result |
| :--- | :--- |
| What it is | A 0.5B specialist for structured report auditing |
| Parameters | 502,830,976 (rank-16 LoRA merged into Qwen2.5-0.5B) |
| Checkpoint size | 988,097,824 bytes |
| JSON schema compliance | 48/48 held-out (100%) vs 0/48 for the base |
| Hygiene and leak F1 | 1.0000 (36/0/0/12) vs 0.0000 for the base |
| Base-domain retention | NLL 2.1840 vs 2.0399 before (+0.1441) |
| Inference speed | 193.45 ms/call (362.71 tok/s) on RTX 3080 |
| Training cost | 103.33 s on RTX 3080 Laptop 8 GiB, 2,181 MiB peak VRAM |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Merged LoRA specialist.** A small adapter (rank 16, alpha 32) was trained on 168 linear layers and then merged back into the base weights, so the result loads as an ordinary Qwen2 checkpoint with no adapter plumbing.
- **Fail-closed placement.** The model is one stage inside a deterministic router that rejects anything failing a schema or hygiene check, so a wrong answer cannot silently pass downstream. It is a guard at the door, not the door itself.
- **Exact rational scoring.** The held-out evaluation uses fractions rather than floating point, so a match is either exact or it is not, with no rounding to argue about.
- **Formal companion.** The release is accompanied by 16/16 machine-checked Lean 4.36.0 theorems, so part of the behaviour is stated and checked in a proof assistant, not only measured by tests.

Links from the card: [Aletheia Method](https://github.com/Foundation-0/aletheia), [the specialist dataset](https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs), [the training PR](https://github.com/Foundation-0/aletheia/pull/95).

**Aletheia-Scribe-0.5B** is a merged, verified `Qwen/Qwen2.5-0.5B` (`apache-2.0`) micro-specialist trained ([Foundation-0/aletheia#95](https://github.com/Foundation-0/aletheia/pull/95)) for fail-closed scientific report auditing, structured metadata extraction, and hygiene/leak checking inside **The Aletheia Method** (`Foundation-0/aletheia`). Designed to operate behind a deterministic verification router (`aletheia_specialist_router.py`), it guarantees zero unverified outputs pass downstream.

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B) (`apache-2.0`) |
| **Adaptation & Merge** | Matched-budget LoRA (`8,798,208` trainable params, `168` linears = `24L x 7`, rank `16`, `alpha = 32`), merged into `Qwen2ForCausalLM` |
| **Artifact Footprint** | `988,097,824 B` (`model.safetensors`, `502,830,976` params) |
| **Verified `model.safetensors` SHA-256** | `e9dc8ec52ff575c110279ab54cf8094513a6eb4a412eb0bff359d8a382f3106e` |
| **Formal Companion** | `16/16` pure-`Init` `Lean 4.36.0` theorems ([`Foundation-0/aletheia#95`](https://github.com/Foundation-0/aletheia/pull/95)) |

## **Benchmark Results & Held-Out Verification**

Evaluated over exact rational arithmetic (`fractions.Fraction`, zero floats) on `N = 48` strictly held-out evaluation reports (`seed = 42`, NVIDIA GeForce RTX 3080 Laptop GPU `8 GiB`, `103.33 s` train wall, `2,181 MiB` peak VRAM, verified across multi-family external audits with `1,428/1,428` tamper sweep):

| Metric | Base `Qwen/Qwen2.5-0.5B` | `Aletheia-Scribe-0.5B` (`standard_lora`, merged) |
| :--- | :---: | :---: |
| Strict JSON Schema Compliance | `0/48` (`0.00%`) | **`48/48` (`100.00%`)** |
| Exact All-7 Fields Match | `0/48` (`0.00%`) | **`48/48` (`100.00%`)** |
| Hygiene / Leak Detection F1 (`TP/FP/FN/TN`) | `0.0000` | **`1.0000` (`36/0/0/12`)** |
| Held-Out Target NLL (from `0.2719`) | `0.2719` | **`0.0000`** |
| Held-Out Base-Domain Retention NLL (`Delta F` from `2.0399`) | `2.0399` | `2.1840` (`+0.1441`, `F/L = 0.5300`) |
| Inference Throughput (RTX 3080) | `294.23 ms/call` | `193.45 ms/call` (`362.71 tok/s`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU` | Per-model active training / inference (`103.33 s` train, `193.45 ms/call`) | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded per-model in foundry_card.json (host boundary idle 53-56 °C / 13.2 W, 0 thermal throttles)` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

`pip install -U torch transformers safetensors accelerate`

```python
from transformers import AutoModelForCausalLM, AutoTokenizer
import torch

MODEL_ID = "ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs"
tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(MODEL_ID, dtype=torch.bfloat16, device_map="auto")
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Model | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Deterministic routing, isolated parity, fail-closed gates, dataset disjointness, & leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Hardware provenance stamping, GPU lease isolation, & host runtime exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic adapter bounds & `Pi_t` rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Optional `[16, 11, 4]` `A_16` + `Block-H4` packing & verification | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` & Intel `AVX-512` kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Narrow Specialist Scope** – Fine-tuned strictly for structured scientific verification metadata and hygiene extraction (`scribe_train.jsonl` / `scribe_eval.jsonl` in [`ahrazzle/Aletheia-Specialists-Dataset-mlabs`](https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs)); not intended as a general-purpose assistant.
* **Deterministic Gating Required** – Always pair with a strict schema & hygiene verifier (`aletheia_specialist_router.py` in `Foundation-0/aletheia#95`) for zero-false-accept guarantees.
* **License Inheritance** – Inherited **Apache License 2.0** from [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B).

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiascribe,
  title={Aletheia-Scribe-0.5B: Fail-Closed Scientific Report Verification Micro-Specialist},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Scribe-LoRA-mlabs}}
}
```

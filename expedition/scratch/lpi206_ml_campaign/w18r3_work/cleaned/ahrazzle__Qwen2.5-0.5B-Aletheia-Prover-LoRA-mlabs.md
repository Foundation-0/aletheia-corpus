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
  - lean4
  - formal-verification
  - theorem-proving
  - security-audit
  - qwen2
  - lora
  - merged
language:
  - en
datasets:
  - ahrazzle/Aletheia-Specialists-Dataset-mlabs
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs">Dataset</a> |
  <a href="https://github.com/Foundation-0/aletheia/pull/95">GitHub PR</a>
  <br>
  <b>License</b>: Apache 2.0 (Inherited) |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia-Prover-0.5B

## In plain words

Aletheia-Prover-0.5B is a small language model specialized for two jobs in Lean 4, a proof assistant whose kernel checks every proof: it audits proof code for ways to sneak past the kernel's trust boundary (for example `sorry`, `axiom` or `native_decide`), and it proposes short tactics for simple goals. It is built from Qwen2.5-0.5B and adapted with a matched-budget LoRA, then merged back into the base model. It is for developers who run a Lean verification pipeline and want a fast, local first filter, not for general chat or for proving hard theorems on its own. It runs on one consumer GPU with about 8 GiB of memory. The honest trade-off: it catches `25/25` unseen-template soundness escapes (`F1 = 1.0000`) but only solves `5/24` live kernel-checked theorems (`20.83%`), so unsolved goals must escalate to a stronger prover.

| Quick read | Result |
| :--- | :--- |
| Size | `502,830,976` parameters (`988,097,824 B` checkpoint) |
| Built from | `Qwen/Qwen2.5-0.5B` |
| Hardware | One consumer GPU, NVIDIA RTX 3080 Laptop (`8 GiB`, `2,572 MiB` peak) |
| Soundness-escape audit | `25/25`, `F1 = 1.0000`, against `0/25` for the base model |
| Live Lean proofs solved | `5/24` (`20.83%`), `0` false accepts |
| Target NLL | `1.6570` against `2.2394` for the base model |
| General-domain retention | `2.3704` NLL against `2.0399` for the base model |
| Latency | `67.67 ms` audit, `620.65 ms` tactics |
| License | Apache 2.0, inherited from Qwen2.5-0.5B |

### What is new here, in simple terms

- **Kernel-checked tactic filter**: the model only proposes tactics. Each one is compiled against a live Lean `4.36.0` kernel before it counts, so the model never gets to declare its own proof correct; a clerk may draft the document, but an independent notary stamps it.
- **Trust-boundary audit in strict JSON**: the same model also reads escape snippets and labels the `15` known bypass classes in a fixed JSON shape, which makes the output easy to route and reject.
- **Matched-budget LoRA merge**: `8,798,208` trainable parameters across `168` projections (rank `16`, `alpha = 32`) are folded into the base weights, so serving needs no adapter layer.
- **Formal companion**: `16/16` pure-`Init` Lean `4.36.0` theorems check the harness itself.

Code and technical detail: [Foundation-0/aletheia](https://github.com/Foundation-0/aletheia) for the method and verification harness.

**Aletheia-Prover-0.5B** is a merged, verified `Qwen/Qwen2.5-0.5B` (`apache-2.0`) micro-specialist trained ([Foundation-0/aletheia#95](https://github.com/Foundation-0/aletheia/pull/95)) for two formal-verification tasks inside **The Aletheia Method** (`Foundation-0/aletheia`):

* **Lean 4 Kernel Escape / Trust-Boundary Auditing** – Detects `15` classes of Lean 4 soundness and trust-boundary bypasses (`sorry`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, metaprogramming/lexer escapes) in strict JSON (`25/25`, `F1 = 1.0000`).
* **Pure-`Init` Lean `4.36.0` Fast Tier-1 Tactic Filter** – Proposes zero-`sorry`, zero-`Classical.choice` tactics verified end-to-end against a live `Lean 4.36.0` kernel behind a fail-closed verification router (`0` false accepts; unsolved multi-step theorems escalate cleanly to frontier provers).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B) (`apache-2.0`) |
| **Adaptation & Merge** | Matched-budget LoRA (`8,798,208` trainable params, `168` linears = `24L x 7`, rank `16`, `alpha = 32`), merged into `Qwen2ForCausalLM` |
| **Artifact Footprint** | `988,097,824 B` (`model.safetensors`, `502,830,976` params) |
| **Verified `model.safetensors` SHA-256** | `ca62bd458f32caab25949a41aa3b8c64cf39e688c00a2e427e61d3c2d4d93755` |
| **Formal Companion** | `16/16` pure-`Init` `Lean 4.36.0` theorems ([`Foundation-0/aletheia#95`](https://github.com/Foundation-0/aletheia/pull/95)) |

## **Benchmark Results & Held-Out Verification**

Evaluated over exact rational arithmetic (`fractions.Fraction`) + live `Lean 4.36.0` kernel compilation on `N = 24` unseen live theorems + `N = 25` unseen-template escape snippets (`seed = 42`, NVIDIA RTX 3080 Laptop GPU `8 GiB`, `180.66 s` train wall, `2,572 MiB` peak VRAM, verified across multi-family external audits with `1,428/1,428` tamper sweep):

| Metric | Base `Qwen/Qwen2.5-0.5B` | `Aletheia-Prover-0.5B` (`standard_lora`, merged) |
| :--- | :---: | :---: |
| Unseen-Template Soundness-Escape Audit (`N = 25`) | `0/25` (`F1 = 0.0000`) | **`25/25` (`100.00%`, `F1 = 1.0000`, `19/0/0/6`)** |
| Live `Lean 4.36.0` Kernel-Checked Unseen Proofs (`N = 24`) | `0/24` (`0.00%`) | **`5/24` (`20.83%`, `0` escapes, `0` false accepts)** |
| Held-Out Target NLL (from `2.2394`) | `2.2394` | `1.6570` (`Delta L = 0.5824`) |
| Held-Out Base-Domain Retention NLL (`Delta F` from `2.0399`) | `2.0399` | `2.3704` (`+0.3305`, `F/L = 0.5675`) |
| Inference Latency (Tactics / Escape Audit, RTX 3080) | `466.7 ms` / `225.1 ms` | `620.65 ms` / `67.67 ms` (`215.17 tok/s` audit) |

**Live `Lean 4.36.0` Kernel-Verified Held-Out Theorems Solved (`0` Forbidden Axioms):**
* `SovereignStackFourthOrder.borromean_4way_non_degeneracy_universal`
* `S87UniversalHigherOrderAtlas.ceer_five_gate_borromean_necessity_universal`
* `S87UniversalHigherOrderAtlas.s87_corpus_anchored_witness_suite`
* `AletheiaMeshEngine.k16_balanced_order1_to_4_exponential_collapse`
* `AletheiaMeshEngine.k8_balanced_order1_to_4_total_5cell_extinction`

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU` | Per-model active training / inference (`180.66 s` train, `67.67 ms` audit / `620.65 ms` tactics) | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded per-model in foundry_card.json (host boundary idle 53-56 °C / 13.2 W, 0 thermal throttles)` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

`pip install -U torch transformers safetensors accelerate`

```python
from transformers import AutoModelForCausalLM, AutoTokenizer
import torch

MODEL_ID = "ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs"
tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(MODEL_ID, dtype=torch.bfloat16, device_map="auto")
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Model | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Deterministic routing, isolated parity, Lean static/kernel verification, & leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Hardware provenance stamping, GPU lease isolation, & host runtime exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic adapter bounds & `Pi_t` rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Optional `[16, 11, 4]` `A_16` + `Block-H4` packing & verification | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` & Intel `AVX-512` kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **0.5B Multi-Step Tactic Ceiling** – At `0.5B` parameters, `19/24` multi-step held-out algebraic Lean proofs fail closed at the `Lean 4.36.0` kernel. Deploy strictly as a fast Tier-1 local triage and soundness-audit filter behind a live Lean kernel + static scanner (so `0` invalid proofs are ever accepted), escalating unsolved goals to frontier provers.
* **Disjoint Training/Eval Splits** – Trained/evaluated on `prover_train.jsonl` (`270` rows), `prover_eval_tactics.jsonl` (`24` theorems), & `prover_eval_audit.jsonl` (`25` escape snippets) in [`ahrazzle/Aletheia-Specialists-Dataset-mlabs`](https://huggingface.co/datasets/ahrazzle/Aletheia-Specialists-Dataset-mlabs).
* **License Inheritance** – Inherited **Apache License 2.0** from [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B).

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiaprover,
  title={Aletheia-Prover-0.5B: Lean 4.36.0 Trust-Boundary Auditor and Tier-1 Tactic Filter},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-0.5B-Aletheia-Prover-LoRA-mlabs}}
}
```

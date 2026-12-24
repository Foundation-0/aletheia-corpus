---
library_name: custom
license: apache-2.0
language:
  - en
metrics:
  - f1
  - roc_auc
  - mae
tags:
  - aletheia
  - cpu-inference
  - int8
  - micro-model
  - lean4
  - theorem-proving
  - pure-stdlib
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-LeanTriage-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-LeanTriage-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-LeanTriage-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Lean Triage (`Aletheia-LeanTriage-INT8-mlabs`)

## In plain words

Aletheia Lean Triage is a tiny CPU-only classifier, `239,242` parameters, that looks at a Lean 4 theorem signature (with proof bodies stripped) and predicts how hard the proof will be, which tactic family it likely needs, roughly how many lines it will take, and whether to route it to a small prover or a frontier one. It is a clean-room INT8 micro-model that runs on nothing but the Python 3 standard library, with no PyTorch, no NumPy and no GPU. It is for teams building theorem-proving pipelines who want a fast pre-prover heuristic, and it is not a proof checker or oracle: the Lean 4 kernel remains the only authority that accepts a proof. It runs anywhere Python 3 runs, and on an Intel Core i9-11900H it takes `0.3939 ms` at p50 and `0.8257 ms` at p99. The honest trade-off: its lift over simple baselines is real but modest (tier Macro-F1 `0.5015` versus `0.4773` for a TF-IDF linear baseline and `0.3781` for a length heuristic; tactic family `0.3268` versus `0.3143`), and a slightly larger mixture-of-experts variant was better on 4 of 6 held-out test metrics even though a predeclared validation rule kept the dense model.

| Quick read | Result |
| :--- | :--- |
| Size | `239,242` parameters (INT8, `0.3477 MiB`) |
| Hardware | CPU only: Intel Core i9-11900H (no GPU) |
| Dependencies | Python 3 standard library only (no `torch`, no `numpy`) |
| Speed | `0.3939 ms` p50 / `0.8257 ms` p99 |
| Quality: difficulty tier | Macro-F1 `0.5015` (AUROC `0.7062`) |
| Quality: tactic family | Macro-F1 `0.3268` (AUROC `0.7406`) |
| Quality: proof length | MAE `0.6926` on `log1p(lines)` |
| Baselines | TF-IDF linear: `0.4773` / `0.3143` / `0.7100` |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Anti-leakage proof-body stripping.** Proof bodies are removed before featurization so the model cannot simply read the answer. Goals that still embed a proof term are quarantined during training and routed to `UNCERTAIN` at inference.
- **Structural features plus word weights.** Each goal is described both by countable facts (binders, hypotheses, arrows, equality, arithmetic, core types) and by a normalized TF-IDF representation of its words. It is like a librarian who notes both the shelf location and the words on the spine.
- **One shared trunk, three heads.** A `256 -> 896` GELU layer feeds a 3-class difficulty head, a 6-class tactic head and a length regressor, so the same representation serves all three questions.
- **Pure-stdlib INT8 runtime.** Weights are per-row symmetric 8-bit integers in base64 JSON, biases stay FP32, and the activation uses `math.erf`. Nothing is unpickled, and files are opened with `O_NOFOLLOW` after checksum verification.
- **Validation-only model selection.** The dense MLP and an 8-expert mixture-of-experts variant were compared on validation Macro-F1 alone (`0.439764` vs `0.438745`), and the rule was honoured even though the other model later looked better on test.
- **Label-permuted null control.** The same architecture trained on shuffled labels reaches only `0.2879` tier and `0.1465` family F1, which shows the predictions are not an artifact of capacity.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for Lean 4 axiom auditing, isolated parity and safety scanning.


`Aletheia-LeanTriage-INT8-mlabs` is a clean-room, CPU-resident **239,242-parameter** INT8 specialist micro-model (`0.3477 MiB`) for pre-prover Lean 4 theorem triage. Given a Lean 4 file or theorem signature (with all proof bodies stripped prior to featurization), it predicts **proof difficulty tier** (3 classes), **dominant tactic family** (6 classes), **expected proof length** (`log1p(lines)`), and an advisory **prover routing prior** (`ROUTE_PROVER_05B` / `ESCALATE_FRONTIER` / `UNCERTAIN`). It runs with **zero PyTorch, zero NumPy, and zero GPU** using only the Python 3 standard library (`python3 -I -S -B`).

This release introduces the following **key architectural and empirical properties**:

* **Pure-Stdlib JSON INT8 Runtime** – Loads base64-packed per-row symmetric INT8 weights (`model_int8.json`, `364,642 B`) with pre-parse `SHA256SUMS` + `config.json` + `O_NOFOLLOW` verification and exact `math.erf` GELU inference (`0.3939 ms` p50 / `0.8257 ms` p99 CPU latency; `0.9990` FP32↔INT8 agreement).
* **Strict Anti-Leakage Proof-Body Stripping** – Trained on `16,512` pure-`Init` and general Lean 4 theorem goals (`10,524 / 2,882 / 3,106` train/val/test) across `1,261` Lean files and `108` strictly file- and project-disjoint groups (`25` goals with embedded proof terms quarantined prior to splitting; live inference also flags any goal-embedded proof term and routes it to `UNCERTAIN`).
* **Honest Validation-Only Promotion** – Promoted the 239K dense GELU MLP (`seed=137`, val mean Macro-F1 `0.439764`) over an ablated 8-expert `ReLU^2` sigmoid micro-MoE (`278,034` params, val mean Macro-F1 `0.438745`) strictly on validation without test-set peeking.

## **Models Overview**

`Aletheia-LeanTriage-INT8-mlabs` extracts 15 standardized Lean 4 goal-signature features (`goal_char_len`, `goal_token_len`, quantifier/binder/hypothesis/arrow/arithmetic/equality counts, and core type flags `Fin`, `Nat`, `Int`, `Rat`, `Prop`, `Real`) concatenated with a 241-dimensional L2-normalized TF-IDF goal representation (`256` total input dims) into a `256 -> 896` GELU hidden layer feeding three heads:

- **Proof Difficulty Tier (`proof_tier`):** `TIER_TRIVIAL_1LINE`, `TIER_MEDIUM_MULTI`, `TIER_HARD_STRUCTURAL`
- **Tactic Family (`tactic_family`):** `TF_DECIDE_RFL`, `TF_OMEGA_ARITH`, `TF_SIMP_RW`, `TF_EXACT_APPLY`, `TF_INDUCTION_CASES`, `TF_TERM_OR_OTHER`
- **Proof Length (`proof_lines_log1p_pred`):** scalar regression predicting `log(1 + proof_lines)`

| Property | Specification |
| :--- | :--- |
| **Architecture** | Dense GELU MLP (`256 -> 896 -> {3, 6, 1}` heads; `seed=137`) |
| **Parameter Count** | `239,242` |
| **Quantization Scheme** | Per-row symmetric weights-only INT8 (base64 JSON); biases FP32 |
| **Runtime Dependencies** | Pure Python 3 standard library (`python3 -I -S -B`, zero `torch`/`numpy`) |
| **INT8 Weight Footprint** | `364,642 B` (`0.3477 MiB`) |
| **CPU Latency (Intel Core i9-11900H)** | `p50 = 0.3939 ms`, `p99 = 0.8257 ms` |
| **FP32↔INT8 Parity** | Label agreement `0.999034`, `max_abs_err = 0.006319` (tier) / `0.007218` (joint tier+family) |
| **Verified Artifact SHA-256** | `695ffb20ad02271c6c84c2d182e87af282f9623cdfb0b8875cf49e63a34695e6` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on the strictly file- and project-disjoint held-out test set (`n = 3,106` retained theorems; `0` files shared across splits). Vocabulary (`2,048`), IDF, numeric scalers, baseline terciles, and routing threshold (`route_tau = 0.35`) were fit exclusively on `train` / `val`.

| Model | Params | `proof_tier` Macro-F1 | Tier AUROC | `tactic_family` Macro-F1 | Family AUROC | `proof_lines` MAE (`log1p`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| Goal-Length Heuristic Baseline | `0` | `0.3781` | `0.5653` | `0.2022` | `0.5862` | `0.8531` |
| TF-IDF Linear Baseline | `20,490` | `0.4773` | `0.6843` | `0.3143` | `0.7311` | `0.7100` |
| Dense GELU MLP (FP32, `seed=137`) | `239,242` | **`0.5023`** | `0.7062` | `0.3274` | **`0.7407`** | `0.6926` |
| **`Aletheia-LeanTriage-INT8-mlabs` (INT8, shipped)** | **`239,242`** | `0.5015` | `0.7062` | `0.3268` | `0.7406` | `0.6926` |
| `ReLU^2` Sigmoid Micro-MoE (ablated, `seed=137`) | `278,034` | `0.4955` | **`0.7247`** | **`0.3424`** | `0.7333` | **`0.6887`** |
| Label-Permuted Null Control | `239,242` | `0.2879` | `0.5069` | `0.1465` | `0.5093` | `0.8652` |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training & ablation | `41.64 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Pure-stdlib INT8 theorem triage | `0.3939 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `model_int8.json`, `lean_triage_infer.py`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-LeanTriage-INT8-mlabs --local-dir ./Aletheia-LeanTriage-INT8-mlabs
cd ./Aletheia-LeanTriage-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -S -B lean_triage_infer.py --self-test
```

Minimal standalone Python inference (zero third-party packages):

```python
import lean_triage_infer

runtime, cfg, meta, sha = lean_triage_infer.load_model("./Aletheia-LeanTriage-INT8-mlabs")
src = "theorem add_zero_right (n : Nat) : n + 0 = n := by simp\n"
decls = lean_triage_infer.parse_file(lean_triage_infer.strip_comments(src))
preds, _ = lean_triage_infer.triage(runtime, decls)
print(preds[0]["proof_tier"], preds[0]["tactic_family"], preds[0]["route"])
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Lean 4 axiom auditing, isolated parity, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Pure-`Init` Lean 4 verification workflows | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Triage Prior Only (Not a Proof Oracle)** – Absolute accuracy (`proof_tier` Macro-F1 `0.5015`, `tactic_family` Macro-F1 `0.3268`) is a fast pre-prover routing heuristic (`+0.1242` / `+0.1251` F1 lift over the length/symbol null), never a substitute for formal proof checking. The Lean 4 kernel (`lake env lean` + `#print axioms`) remains the sole accept authority.
* **Validation-Tie Disclosure vs Micro-MoE** – The ablated 8-expert `ReLU^2` sigmoid micro-MoE trailed the dense MLP by `0.001019` on validation Macro-F1 (`0.438745` vs `0.439764`) yet slightly outperformed it on 4 of 6 held-out test metrics (`tactic_family` F1 `0.3424` vs `0.3274`, tier AUROC `0.7247` vs `0.7062`, length MAE `0.6887` vs `0.6926`). The predeclared validation-argmax promotion rule was honoured strictly without test-based re-promotion.
* **Inactive Abstention at Default Threshold** – At the validation-fit threshold `route_tau = 0.35`, `UNCERTAIN` triggers on only `0.45%` of held-out test theorems. Callers desiring higher abstention coverage should tune a custom confidence threshold on their own validation set.
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheialeantriage,
  title={Aletheia Lean Triage: Pure-Stdlib CPU Micro-Model for Lean 4 Goal Difficulty and Tactic Triage},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-LeanTriage-INT8-mlabs}}
}
```

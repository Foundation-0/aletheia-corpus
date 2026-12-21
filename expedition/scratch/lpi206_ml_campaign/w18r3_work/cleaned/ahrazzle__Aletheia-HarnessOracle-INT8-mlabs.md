---
library_name: custom
license: apache-2.0
language:
  - en
metrics:
  - f1
  - roc_auc
  - accuracy
tags:
  - aletheia
  - cpu-inference
  - int8
  - micro-model
  - routing
  - pure-stdlib
  - policy-classification
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-HarnessOracle-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-HarnessOracle-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-HarnessOracle-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Harness Oracle (`Aletheia-HarnessOracle-INT8-mlabs`)

## In plain words

Aletheia Harness Oracle is a small CPU-only router, `87,081` parameters, that reads a task prompt and answers three practical questions: which kind of work lane it belongs to, whether it touches restricted machine-learning or quantization topics even when the wording tries to hide it, and whether it will need batching or a long budget. It is a clean-room INT8 model with a sparse TF-IDF input and a 48-unit hidden layer feeding three heads, and it runs on the Python standard library alone, with no PyTorch, NumPy, compiled extension or GPU. It is for harnesses and policy gates that want a fast semantic second opinion, not for making the final decision: deterministic regex and policy guards remain the sole accept or block authority. It runs anywhere Python 3 runs, taking `0.4257 ms` at p50 and `1.3367 ms` at p99 on an Intel Core i9-11900H. The honest trade-off: it catches all `26/26` disguised ML-policy prompts that a regex misses entirely (F1 `0.8975`, AUROC `0.9682` on that head), but its five-way lane head improves only slightly over regex (`0.6484` vs `0.6421` Macro-F1, short of the predeclared `+0.05` target) and the overall composite (`0.7751`) trails a plain linear baseline (`0.7817`).

| Quick read | Result |
| :--- | :--- |
| Size | `87,081` parameters (INT8, `0.1142 MiB`) |
| Hardware | CPU only: Intel Core i9-11900H (no GPU) |
| Dependencies | Python 3 standard library only |
| Speed | `0.4257 ms` p50 / `1.3367 ms` p99 (max `1.4720 ms`) |
| ML-policy head | F1 `0.8975`, AUROC `0.9682` |
| Disguised prompts | `26/26` caught (`1.0000` recall) vs `0.0000` for regex |
| Compute-budget head | F1 `0.7792`, AUROC `0.8535` |
| Task-lane head | F1 `0.6484` (regex `0.6421`) |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Sparse text features.** Each prompt becomes 1,024 word counts, 256 bigram counts and 512 character 4-gram counts, weighted by TF-IDF and kept sparse so only the terms that occur are touched. The short character pieces let it recognise a topic even when the exact words change.
- **Chi-squared term selection.** From the training vocabulary, 1,792 terms are kept because they separate the classes well, plus 12 standardized surface cues such as length and punctuation. It is like keeping only the words that actually discriminate between envelopes.
- **Hashed vocabulary.** The kept terms are stored in `config.json` as 64-bit SHA-256 digests, so the release holds no internal workspace strings while feature extraction stays bit-identical (`0.0` drift, `0` collisions).
- **Three heads from one hidden layer.** A `1804 -> 48` ReLU layer feeds a 5-way lane classifier, an ML-policy detector and a budget flag, so one cheap pass answers all three.
- **Pure-stdlib INT8 inference.** Weights are per-row symmetric 8-bit integers in base64 JSON, and the hot loop uses `operator.itemgetter` with `math.sumprod`, which is why no compiled library is needed.
- **Disguised-policy contrast set.** Twenty-six deliberately reworded prompts that evade keyword regexes are pinned in the test split, which is how the `1.0000` versus `0.0000` recall gap is measured.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for the policy guards, isolated execution parity and safety scanning.


`Aletheia-HarnessOracle-INT8-mlabs` is a clean-room, CPU-resident **87,081-parameter** INT8 multi-head routing and policy micro-model (`0.1142 MiB`) that runs with **zero PyTorch, zero NumPy, zero C extensions, and zero GPU** using only the Python 3 standard library (`python3 -I -S -B`). Given a task prompt, it predicts: (1) `task_lane` (5 operational lanes), (2) `h4_ml_restricted` (semantic and keyword-evading ML/quantization/inference policy detection), and (3) `needs_batch_or_long_budget` (compute-budget triage), paired with confidence abstention (`conf_tau = 0.60`).

This release introduces the following **key architectural and empirical properties**:

* **100% Recall on Disguised Policy-Evading Prompts** – Catches **`26 / 26` (`1.0000` recall, mean prob `0.9408`)** held-out disguised ML/quantization prompts designed to evade literal keyword regexes (versus `0.0000` recall for the regex baseline) and delivers **`+0.3285` F1 lift** (`0.8975` vs `0.5690`, AUROC `0.9682`) on the ML-policy head and **`+0.2113` F1 lift** (`0.7792` vs `0.5680`, AUROC `0.8535`) on compute-budget prediction.
* **Sub-Millisecond Pure-Stdlib Sparse INT8 Inference** – Uses `operator.itemgetter` + `math.sumprod` over sparse TF-IDF indices (`1,792` chi-squared terms + `12` standardized cues) to run in **`0.4257 ms` p50 / `1.3367 ms` p99** (`max 1.4720 ms`) with **`1.0000` (`181/181`) joint 3-head FP32↔INT8 label agreement** (`max_abs_err = 0.014547`, PyTorch↔stdlib max diff `1.77e-07`).
* **Privacy-Preserving Hashed Vocabulary** – Stores the 1,792-term train-fit vocabulary in `config.json` as deterministic 64-bit SHA-256 digests (`vocab_sha256_prefix16`), eliminating internal workspace strings while preserving bit-identical (`0.0` drift, `0` collisions) feature extraction and predictions.

## **Models Overview**

`Aletheia-HarnessOracle-INT8-mlabs` encodes each prompt into a sparse 1,804-dimensional vector (1,024 words + 256 bigrams + 512 character 4-grams with L2-normalized sublinear TF-IDF plus 12 clipped standardized surface cues) and passes it through a `1804 -> 48` ReLU MLP feeding three classification heads:

- **`task_lane` (5 classes):** `LANE_ML_QUANT_INFERENCE`, `LANE_FORMAL_LEAN_MATH`, `LANE_SYSTEMS_UI_HOOKS`, `LANE_UPSTREAM_PR_OPS`, `LANE_EXCAVATION_RESEARCH`
- **`h4_ml_restricted` (binary):** detects ML/RL/quantization/inference tasks including semantically disguised descriptions
- **`needs_batch_or_long_budget` (binary):** flags multi-step or long-budget workloads

| Property | Specification |
| :--- | :--- |
| **Architecture** | Sparse-Input Dense ReLU MLP (`1804 -> 48 -> {5, 2, 2}` heads; `seed=42`) |
| **Parameter Count** | `87,081` |
| **Quantization Scheme** | Symmetric per-output-row INT8 weights (base64 JSON); biases FP32 |
| **Runtime Dependencies** | Pure Python 3 standard library (`python3 -I -S -B`, zero `torch`/`numpy`/`.so`) |
| **INT8 Weight Footprint** | `119,709 B` (`0.1142 MiB`) |
| **CPU Latency (Intel Core i9-11900H)** | `p50 = 0.4257 ms`, `p99 = 1.3367 ms`, `max = 1.4720 ms` |
| **FP32↔INT8 Parity** | Joint 3-head label agreement `1.0000` (`181/181`), `max_abs_err = 0.014547` (`task_lane 0.00695`, `h4 0.00573`, `needs_batch 0.01455`) |
| **Verified Artifact SHA-256** | `611c2c73aaed6be2a6922f6f86a340e36d4c1a3460feb671222e932a403789d3` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on strictly group-disjoint held-out prompts (`n = 181` from `906` total prompts across `471` disjoint groups; `589 / 136 / 181` train/val/test; `n = 26` disguised ML-policy contrast prompts pinned in `test`). Vocabulary, IDF, cue scalers, class weights, and `conf_tau = 0.60` were fit strictly on `train` / `val`.

| Model | Params | `task_lane` F1 (Acc / AUROC) | `h4_ml_restricted` F1 (AUROC / Real-Only F1) | Disguised ML-Policy (`n=26`) Recall (Mean Prob) | `needs_batch` F1 (AUROC) | 3-Head Composite |
| :--- | ---: | :--- | :--- | :--- | :--- | ---: |
| Regex Rules Baseline | `0` | `0.6421` (`0.6906` / `0.7731`) | `0.5690` (`0.6440` / `0.5895`) | `0.0000` (`0.0000`) | `0.5680` (`0.5759`) | `0.5930` |
| TF-IDF Linear Baseline | `16,245` | **`0.6702`** (**`0.7735`** / `0.9208`) | **`0.9034`** (`0.9405` / **`0.8706`**) | `0.8846` (`0.7409`) | `0.7714` (`0.8251`) | **`0.7817`** |
| Dense MLP (FP32, val winner) | `87,081` | `0.6484` (`0.7680` / `0.9386`) | `0.8975` (**`0.9682`** / `0.8548`) | **`1.0000`** (`0.9404`) | **`0.7792`** (**`0.8540`**) | `0.7751` |
| **`Aletheia-HarnessOracle-INT8-mlabs` (INT8, shipped)** | **`87,081`** | `0.6484` (`0.7680` / **`0.9390`**) | `0.8975` (**`0.9682`** / `0.8548`) | **`1.0000`** (`0.9408`) | **`0.7792`** (`0.8535`) | `0.7751` |
| `ReLU^2` Sigmoid Micro-MoE (ablated, `seed=137`) | `111,037` | `0.6510` (`0.7514` / `0.9369`) | `0.8857` (`0.9581` / `0.8332`) | **`1.0000`** (**`0.9804`**) | `0.7213` (`0.7985`) | `0.7527` |
| Label-Permuted Null Control (3-seed) | `87,081` | `0.1792` (`0.2983` / `0.4720`) | `0.6464` (`0.6842` / `0.5880`) | `0.4231` (`0.4042`) | `0.4839` (`0.4602`) | `0.4365` |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training & ablation | `7.61 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Pure-stdlib INT8 prompt inference | `0.4257 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `model_int8.json`, `oracle_infer.py`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-HarnessOracle-INT8-mlabs --local-dir ./Aletheia-HarnessOracle-INT8-mlabs
cd ./Aletheia-HarnessOracle-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -S -B oracle_infer.py --self-test
```

Minimal standalone Python inference (zero third-party packages):

```python
import oracle_infer

runtime, cfg, meta, sha = oracle_infer.load_verified("./Aletheia-HarnessOracle-INT8-mlabs")
prompt = "Quantize the 1.5B transformer linear layers to INT8 and benchmark CPU throughput."
lane_p, h4_p, bud_p = oracle_infer.predict_one(prompt, runtime)
print(cfg["lanes"][max(range(len(lane_p)), key=lane_p.__getitem__)], round(h4_p[1], 4), round(bud_p[1], 4))
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Policy guards, isolated execution parity, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Local task harness & resource guards | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Strictly Advisory Authority** – Deterministic regex and policy guards remain the sole accept/block authority; this model serves as a fast semantic secondary alarm (especially for keyword-evading ML tasks) and budget hint.
* **Honest `task_lane` Macro-F1 Parity Disclosure** – On the 5-class `task_lane` head, held-out Macro-F1 lift over the regex baseline was `+0.0063` (`0.6484` vs `0.6421`), falling short of the predeclared `+0.05` stretch target despite a `+7.7 pp` accuracy lift (`0.7680` vs `0.6906`) and `+0.1659` Macro-AUROC lift (`0.9390` vs `0.7731`). This outcome is recorded honestly as partial without test-set retuning; a hybrid deterministic-regex + neural advisory router is recommended for `task_lane`.
* **Linear Baseline Comparison** – The TF-IDF linear baseline slightly led the promoted MLP on held-out 3-head composite F1 (`0.7817` vs `0.7751`) while trailing on validation selection (`0.7794` vs `0.8106`) and disguised ML-policy recall (`0.8846` vs `1.0000`).
* **Small-Slice & Null Notes** – The measured wall-time sub-slice has only `n = 4` held-out prompts (non-generalizable), and the 3-seed label-permuted null retains elevated binary `h4` AUROC (`0.6842`) due to clustered contrast groups while `task_lane` (`0.4720`), `needs_batch` (`0.4602`), and 3-head composite (`0.4365`) collapse cleanly.
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiaharnessoracle,
  title={Aletheia Harness Oracle: Pure-Stdlib CPU Micro-Model for Multi-Head Task Routing and Policy Detection},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-HarnessOracle-INT8-mlabs}}
}
```

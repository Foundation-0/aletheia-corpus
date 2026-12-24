---
library_name: custom
license: apache-2.0
language:
  - en
metrics:
  - roc_auc
  - f1
tags:
  - aletheia
  - cpu-inference
  - int8
  - micro-model
  - contrastive-learning
  - domain-adaptation
  - mathematical-operators
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Operator Fingerprint (`Aletheia-OperatorFingerprint-INT8-mlabs`)

## In plain words

`Aletheia-OperatorFingerprint-INT8-mlabs` is a tiny embedding model that reads a description of a mathematical or algorithmic idea and turns it into 64 numbers, so two descriptions can be compared by how close they land. It is trained to spot when ideas from different fields are really the same operator underneath, and to ignore shared vocabulary that only looks similar, a failure mode the card calls vocabulary smuggling. It is built from scratch with no third-party weights: a 3,072-dimensional text fingerprint (hashed character n-grams plus filtered word buckets) is projected through a small two-layer network onto a unit sphere. It is for researchers who want a fast, local, advisory hint that a cross-domain bridge is worth checking; it is not a proof engine, and the card says any claimed equivalence still needs an exact mathematical proof. It runs on a plain CPU with Python, `torch` and `numpy`, needs no GPU, and the whole INT8 model is `0.6366 MiB`. The honest trade-off: on hard anti-smuggling pairs it reaches `0.9693` AUROC against `0.3148` for a lexical baseline, but its overall AUROC (`0.9229`) is lower than a simpler linear model (`0.9562`).

| Quick read | Result |
| :--- | :--- |
| What it is | CPU embedding model for maths and algorithm descriptions |
| Size | `502,764` parameters, `0.6366 MiB` INT8 payload |
| Output | 64-dimensional unit vector (similarity = angle) |
| Hardware | Any CPU; no GPU (`CUDA_VISIBLE_DEVICES=""`) |
| Speed | `0.6170 ms` p50, `1.5390 ms` p99 per pair on an Intel Core i9-11900H |
| Smuggling detection | Hard AUROC `0.9693` vs `0.3148` lexical (`0.5` = chance, `1.0` = perfect) |
| Overall ranking | AUROC `0.9229` (simpler linear baseline: `0.9562`) |
| Precision loss | `0.000861` max cosine drift from FP32 |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Domain-adversarial training.** A second small head tries to guess which scientific field a description came from, while a gradient reversal makes the main embedding unable to hold that information, so the model learns the mathematics rather than the topic words.
- **Contrastive embedding on a unit sphere.** Each description becomes 64 numbers scaled to length 1, so comparing two ideas is just measuring the angle between them.
- **Hard anti-smuggling negatives.** Training pairs that share wording but not an operator are treated as things to push apart, which is why the model scores well on pairs designed to fool a keyword matcher.
- **Per-output-row INT8 weights.** Every output row gets one scale factor, so weights fit in 8-bit integers and the whole file stays under a mebibyte while staying within `0.000861` cosine of the FP32 model.
- **Zero-pickle loading.** Weights ship as base64 JSON read without `torch.load`, so loading the model cannot execute arbitrary code.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for the verification harness, [Moissanite Quant](https://github.com/Moissanite-Labs/quant) for quantisation standards.

`Aletheia-OperatorFingerprint-INT8-mlabs` is a clean-room, CPU-resident **502,764-parameter** INT8 contrastive embedding micro-model (`0.6366 MiB` binary INT8 payload / `0.8199 MiB` zero-pickle base64 JSON) that maps mathematical and algorithmic descriptions onto a `64`-dimensional unit sphere invariant to surface domain terminology. It is engineered specifically to distinguish genuine cross-domain operator equivalence from superficial vocabulary smuggling.

This release introduces the following **key architectural and empirical properties**:

* **Strong Anti-Smuggling Discrimination** – Achieves **`0.9693` Hard Anti-Smuggling AUROC** (`+0.6546` above the BM25/TF-IDF lexical baseline at `0.3148`) and **`-0.6007` Pearson correlation with surface lexical overlap** on hard negatives (vs `+0.7887` inverted correlation for lexical baselines).
* **Domain-Adversarial Contrastive Training** – Trained with a gradient-reversal domain adversary across 12 scientific domains (`astro_cosmo`, `bio_neuro`, `formal_proof`, `fractal_scale`, `general_math`, `geometry_optics`, `hardware_gpu`, `heritage_medieval`, `info_code`, `ml_quant`, `network_graph`, `quantum_physics`) and 16 structural operator classes (`OP01`–`OP16`), selected strictly on validation score (`1.9096` combined val AUROC) over both linear and deeper residual architectures.
* **Sub-Millisecond INT8 CPU Scoring** – Per-output-row symmetric INT8 weights achieve **`0.000861` FP32↔INT8 max cosine drift** and **`0.6170 ms` p50 / `1.5390 ms` p99** CPU latency.

## **Models Overview**

`Aletheia-OperatorFingerprint-INT8-mlabs` extracts a 3,072-dimensional L2-normalized log-TF-IDF representation (2,048 hashed character 3–5-grams + 1,024 domain-artifact-filtered token buckets) and projects it through a `3072 -> 160 -> 64` ReLU MLP onto the unit sphere `S^63`, with train-centroid softmax classification across 16 mathematical operator classes (`OP01_MINIMAX_LP_DUALITY` through `OP16_FORMAL_PROOF_AXIOM_KERNEL`). For privacy and workspace hygiene, the 34-token artifact stoplist is encoded as deterministic 64-bit SHA-256 prefixes and retrieval index labels are anonymized to deterministic `anchor_NNN_<hash>` IDs, preserving bit-identical (`0.0` drift) weights, embeddings, and scores.

| Property | Specification |
| :--- | :--- |
| **Architecture** | Domain-Adversarial MLP (`3072 -> 160 -> 64`, `S^63` normalized; `seed=42`) |
| **Parameter Count** | `502,764` (`d_out = 64`) |
| **Quantization Scheme** | Per-output-row symmetric INT8 weights (zero-pickle base64 JSON); 1D biases FP32 |
| **Runtime Dependencies** | Python 3 + `torch` (CPU) + `numpy` (zero pickle / zero `torch.load`, `CUDA_VISIBLE_DEVICES=""`) |
| **INT8 Weight Footprint** | `667,513 B` (`0.6366 MiB`) binary INT8 payload; `859,703 B` (`0.8199 MiB`) zero-pickle base64 JSON (`m3_operator_fingerprint_int8.json`) |
| **CPU Latency (Intel Core i9-11900H)** | `p50 = 0.6170 ms`, `p99 = 1.5390 ms` |
| **FP32↔INT8 Parity** | Cosine embedding `max_abs_err = 0.000861` |
| **Verified Artifact SHA-256** | `27e60215980ae93b2be97a8a2dc921bea0a3f256ab418ebbb078f18c8d487699` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on strictly anchor-disjoint held-out test pairs (`n = 464` pairs from `147` unseen anchors; hard anti-smuggling slice `n_hard_pos = 209`, `n_hard_neg = 170`; total corpus `2,379` pairs across `718` unique anchors). IDF and decision threshold (`0.721708`) were fit exclusively on `train` / `val`.

| Model | Params | Seed | Overall AUROC | Overall PR-AUC | Hard AUROC | Hard F1@0.5 | Neg Pearson `r` (vs lexical) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Corpus BM25 Reference | `0` | — | `0.2490` | — | `0.0517` | — | — |
| TF-IDF / BM25 Baseline | `0` | — | `0.4546` | `0.4584` | `0.3148` | `0.0873` | `+0.7887` (inverted) |
| Linear Siamese Baseline | `196,672` | `2026` | **`0.9562`** | **`0.9265`** | `0.9619` | **`0.8967`** | `-0.3899` |
| **`Aletheia-OperatorFingerprint-INT8-mlabs` (promoted)** | **`502,764`** | **`42`** | `0.9229` | `0.8969` | **`0.9693`** | `0.8957` (`0.9200` @ val `thr=0.7217`) | **`-0.6007`** |
| Deeper Residual MLP (ablated) | `1,067,344` | `2026` | `0.7518` | `0.7087` | `0.8033` | `0.3985` | `-0.1462` |
| Label-Permuted Null Control | `502,764` | `42` | `0.6230` | — | `0.6075` | — | — |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training & ablation | `15.49 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | INT8 pair scoring | `0.6170 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `m3_operator_fingerprint_int8.json`, `operator_infer.py`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs --local-dir ./Aletheia-OperatorFingerprint-INT8-mlabs
cd ./Aletheia-OperatorFingerprint-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -B operator_infer.py --self-test
```

Minimal standalone Python inference (`pip install torch numpy`):

```python
import operator_infer

bundle = operator_infer.load_bundle("./Aletheia-OperatorFingerprint-INT8-mlabs")
result = operator_infer.run_pair(
    bundle,
    "Primal-dual minimax linear program with Farkas infeasibility certificate",
    "Zero-sum game saddle-point duality via separating hyperplane theorem",
)
print(result["bridge_verdict"], result["cosine_sim"], result["predicted_op_a"], result["predicted_op_b"])
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Anti-smuggling verification, isolated parity, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Local research verification runtime | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Strictly Advisory Authority** – `Aletheia-OperatorFingerprint-INT8-mlabs` proposes candidate cross-domain bridges and flags potential vocabulary smuggling; exact mathematical isomorphism or obstruction proofs remain mandatory before claiming any domain transfer.
* **Linear Baseline Trade-Off on Overall AUROC** – While the promoted domain-adversarial MLP won validation selection (`1.9096` vs `1.8860`), held-out hard anti-smuggling AUROC (`0.9693` vs `0.9619`), and anti-lexical correlation (`-0.6007` vs `-0.3899`), the simpler Linear Siamese baseline achieved higher overall test AUROC (`0.9562` vs `0.9229`, `−0.0334`).
* **Weak Open-Set Anchor Retrieval** – Pairwise classification is strong, but open-set top-k retrieval over `147` unseen test anchors (`110` queries) is weak (`R@1 = 0.0364`, `R@5 = 0.1455`, `MRR = 0.1155`). Use `--query` only as a coarse exploratory prior.
* **Thin Shuffled-Null Headroom** – The same-architecture label-permuted null control achieved `0.6075` hard AUROC (`|0.6075 - 0.5| = 0.1075 <= 0.12`, margin `0.0125`), reflecting residual domain-adversarial structure in the auxiliary domain head.
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiaoperatorfingerprint,
  title={Aletheia Operator Fingerprint: Domain-Invariant Mathematical Operator Embedder},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-OperatorFingerprint-INT8-mlabs}}
}
```

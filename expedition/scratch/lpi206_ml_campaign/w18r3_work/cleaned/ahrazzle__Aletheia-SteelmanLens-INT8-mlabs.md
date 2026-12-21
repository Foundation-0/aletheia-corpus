---
library_name: custom
license: apache-2.0
language:
  - en
metrics:
  - f1
  - roc_auc
tags:
  - aletheia
  - cpu-inference
  - int8
  - micro-model
  - scientific-verification
  - claim-verification
  - dual-stream
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-SteelmanLens-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-SteelmanLens-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-SteelmanLens-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Steelman Lens (`Aletheia-SteelmanLens-INT8-mlabs`)

## In plain words

Aletheia Steelman Lens is a tiny classifier, about 600 thousand parameters, that reads a claim and a piece of evidence together and returns two short judgments: whether the evidence leaves the claim sound, shows only prototype friction (fixable rough edges) or reveals a real obstruction, and whether the claim reports its scope honestly, inflates it, or smuggles in vocabulary it did not earn. It is a clean-room INT8 model built for CPU inference, with a `2,048`-token hashed vocabulary stored as SHA-256 digests rather than the corpus strings themselves. It is for triaging claim-versus-evidence pairs before human or automated review, and it is strictly advisory: independent verification of code or proofs is still required, and it is not a generative model. Running it needs only Python 3, `torch` on CPU and `numpy`, with no GPU, and inference takes `0.2303 ms` at p50 and `0.3150 ms` at p99 on an Intel Core i9-11900H. The honest trade-off: it beats every baseline on all four held-out Macro-F1 columns (real fault `L2` `0.7658`, real scope `L5` `0.8243`, overall `0.7569` and `0.8355`), yet the scope head missed its predeclared `+0.08` stretch target, real-world smuggling examples number just one, and at the default threshold `0.5` it never abstains.

| Quick read | Result |
| :--- | :--- |
| Size | `599,560` parameters (INT8, `0.6277 MiB` payload) |
| Hardware | CPU only: Intel Core i9-11900H (no GPU) |
| Speed | `0.2303 ms` p50 / `0.3150 ms` p99 per inference |
| Quality: fault head (`L2`) | Macro-F1 `0.7658` real, `0.7569` overall |
| Quality: scope head (`L5`) | Macro-F1 `0.8243` real, `0.8355` overall |
| Best baseline | Single-stream MLP: `0.7414` overall `L2`, `0.8177` overall `L5` |
| Parity | FP32 vs INT8 label agreement `1.0000` |
| Dependencies | Python 3 + `torch` (CPU) + `numpy` |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Dual-stream cross-interaction.** Instead of only concatenating claim and evidence vectors, the model also feeds their difference and their elementwise product into the fusion, plus a few scaled overlap, numeric and caveat features. It is like a reviewer reading two documents side by side and marking where they differ, not just what each says.
- **Hashed vocabulary.** Each of the `2,048` tokens is stored as a 64-bit SHA-256 digest prefix, so the release keeps no corpus strings, yet feature extraction stays bit-identical (`0.0` drift, `0` collisions).
- **Two three-way heads.** One head judges fault (sound, friction, obstruction), the other judges scope (honest, inflation, smuggling), and a separate confidence value advises when to trust them.
- **INT8 weights with FP32 biases.** Each output row is scaled symmetrically to 8-bit integers and stored as base64 JSON with no pickle, which keeps loading safe and the file under a megabyte.
- **Label-permuted null control.** The same architecture trained on shuffled labels scores only `0.3130` and `0.3516` overall, which shows the gains come from the signal and not from model capacity.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for the verification and audit harness.


`Aletheia-SteelmanLens-INT8-mlabs` is a clean-room, CPU-resident **599,560-parameter** INT8 dual-stream `(claim, evidence)` classifier (`0.6277 MiB` binary INT8 payload / `0.8145 MiB` zero-pickle base64 JSON) that separates repairable **prototype friction** from genuine **structural obstruction** (`L2` head) and distinguishes **honest scope reporting** from **scope inflation** and **vocabulary smuggling** (`L5` head).

This release introduces the following **key architectural and empirical properties**:

* **Dual-Stream Explicit Cross-Interaction Architecture** – Encodes claim and evidence TF-IDF vectors through a shared `2048 -> 128` trunk, computes explicit `|claim - evidence|`, `claim * evidence`, and 3 standardized lexical-overlap/numeric/caveat scalars (`4099 -> 64`), and fuses `[h_c, h_e, |h_c - h_e|, h_c * h_e, h_x]` into joint fault, scope, and confidence heads. Outperformed keyword, TF-IDF linear, and single-stream concat MLP baselines across all four held-out Macro-F1 columns.
* **Sub-Millisecond INT8 CPU Inference** – Achieves **`0.2303 ms` p50 / `0.3150 ms` p99** CPU latency with **`1.0000` FP32↔INT8 label agreement** (`max_abs_err = 0.008324`).
* **Privacy-Preserving Hashed Vocabulary** – The 2,048-token train-fit vocabulary is stored as deterministic 64-bit SHA-256 digests (`vocab_sha256_prefix16`), eliminating corpus-specific strings while preserving bit-identical (`0.0` drift, `0` collisions) feature extraction and predictions.

## **Models Overview**

`Aletheia-SteelmanLens-INT8-mlabs` predicts two 3-way labels plus an advisory confidence estimate for any `(claim, evidence)` text pair:

- **Fault / Verification Head (`l2`):** `L2_VERIFIED_SOUND`, `L2_PROTOTYPE_FRICTION`, `L2_REAL_OBSTRUCTION`
- **Scope / Transfer Head (`l5`):** `L5_SCOPE_HONEST`, `L5_SCOPE_INFLATION`, `L5_VOCAB_SMUGGLING`

| Property | Specification |
| :--- | :--- |
| **Architecture** | Dual-Stream Cross-Interaction MLP (`vocab=2048`, `hidden=128`, `inter=64`; `seed=2026`) |
| **Parameter Count** | `599,560` |
| **Quantization Scheme** | Per-output-row symmetric INT8 weights (zero-pickle base64 JSON); biases FP32 |
| **Runtime Dependencies** | Python 3 + `torch` (CPU) + `numpy` (zero pickle / zero `torch.load`, `CUDA_VISIBLE_DEVICES=""`) |
| **INT8 Weight Footprint** | `658,237 B` (`0.6277 MiB`) binary INT8 payload; `854,057 B` (`0.8145 MiB`) zero-pickle base64 JSON (`m4_steelman_lens_int8.json`) |
| **CPU Latency (Intel Core i9-11900H)** | `p50 = 0.2303 ms`, `p99 = 0.3150 ms` |
| **FP32↔INT8 Parity** | Label agreement `1.0000`, probability `max_abs_err = 0.008324` |
| **Verified Artifact SHA-256** | `d7ea412f5553fc64c646a77b7bb16fd2c0495bd57a15c6af49d840800161a10d` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on strictly group-disjoint, deduplicated held-out `(claim, evidence)` pairs (`n_real = 551`, `n_overall = 589` from `2,943` total pairs across `1,422` disjoint groups; `1,913 / 441 / 589` train/val/test). Vocabulary (`2,048`), IDF, and scalar normalizers were fit strictly on `train`. Cells show **Macro-F1** (`Macro-AUROC` in parentheses).

| Model | Params | Real Fault (`L2`) | Real Scope (`L5`) | Overall Fault (`L2`) | Overall Scope (`L5`) |
| :--- | ---: | ---: | ---: | ---: | ---: |
| Manifest Reference Keyword Baseline | `0` | `0.5838` | `0.7472` | `0.5787` | `0.7926` |
| Clean-Slate Keyword Baseline | `0` | `0.3010` (`0.6305`) | `0.3347` (`0.6719`) | `0.2985` (`0.6238`) | `0.4422` (`0.6995`) |
| TF-IDF Linear Baseline | `24,582` | `0.7504` (`0.9589`) | `0.7863` (`0.9331`) | `0.7433` (`0.9567`) | `0.8096` (`0.9540`) |
| Single-Stream Concat MLP (`seed=42`) | `196,950` | `0.7570` (`0.9607`) | `0.7949` (`0.9400`) | `0.7414` (`0.9552`) | `0.8177` (`0.9583`) |
| **`Aletheia-SteelmanLens-INT8-mlabs` (promoted, `seed=2026`)** | **`599,560`** | **`0.7658`** (`0.9493`) | **`0.8243`** (`0.9393`) | **`0.7569`** (`0.9437`) | **`0.8355`** (`0.9584`) |
| Label-Permuted Null Control (`seed=2026`) | `599,560` | `0.3138` (`0.4662`) | `0.3448` (`0.6565`) | `0.3130` (`0.4668`) | `0.3516` (`0.5626`) |

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training (+ `0.285 s` tensorization) | `9.20 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | INT8 `(claim, evidence)` inference | `0.2303 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `m4_steelman_lens_int8.json`, `steelman_infer.py`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-SteelmanLens-INT8-mlabs --local-dir ./Aletheia-SteelmanLens-INT8-mlabs
cd ./Aletheia-SteelmanLens-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -B steelman_infer.py --self-test
```

Minimal standalone Python inference (`pip install torch numpy`):

```python
import steelman_infer

model, feat, meta, sha = steelman_infer.load_verified("./Aletheia-SteelmanLens-INT8-mlabs")
result = steelman_infer.predict_pair(
    model,
    feat,
    claim="Exact rational verifier proves global convergence across all graph sizes.",
    evidence="Tested only on n <= 16 synthetic trees; fails with index error on cyclic graphs.",
    sha=sha,
    tau=float(meta.get("abstain_tau", 0.5)),
)
print(result["l2"], result["l5"], result["prob_confident"])
```

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, claim auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Local research verification runtime | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Strictly Advisory Authority** – `Aletheia-SteelmanLens-INT8-mlabs` triages claim-vs-evidence pairs for review; independent code/proof verification remains mandatory before accepting or rejecting any scientific claim.
* **Scope-Head Stretch Target Miss** – While the model cleared the real-world fault-head (`L2`) target (`0.7658 >= 0.6838`, `+0.1820` over the manifest keyword anchor) and beat every baseline across all four F1 metrics, overall scope (`L5`) Macro-F1 (`0.8355`, `+0.0429` over anchor `0.7926`) missed the predeclared `+0.08` (`0.8726`) stretch target without test-set retuning.
* **Low Real-Only Smuggling Support** – Real-only test support for `L5_VOCAB_SMUGGLING` is `n = 1` (`n = 20` including contrast pairs); smuggling recall on real-world text should be treated as preliminary.
* **Non-Withholding Abstention Calibration** – At the default `abstain_tau = 0.5`, held-out test coverage is `1.000` (`acc_confident = 0.7980`), meaning selective abstention is not actively calibrated at `tau = 0.5`; downstream callers requiring abstention should raise `--tau` on their own validation split.
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiasteelmanlens,
  title={Aletheia Steelman Lens: Dual-Stream Fault and Scope Classification Micro-Model},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-SteelmanLens-INT8-mlabs}}
}
```

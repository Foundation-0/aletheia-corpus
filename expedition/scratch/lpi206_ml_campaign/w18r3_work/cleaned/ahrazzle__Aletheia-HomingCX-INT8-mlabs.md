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
  - trajectory-monitoring
  - gru
  - pure-stdlib
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Aletheia-HomingCX-INT8-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-specialists-verified-local-micro-models-6b06db93095bca54db37fd87">Collection</a> |
  <a href="https://github.com/Foundation-0/aletheia">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Aletheia-HomingCX-INT8-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Aletheia-HomingCX-INT8-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Aletheia Homing-CX (`Aletheia-HomingCX-INT8-mlabs`)

## In plain words

Aletheia Homing-CX is a very small CPU-only monitor, `20,481` parameters, that watches a running agent or worker's log stream and warns early when the run looks like it will fail or stall, labelling it as converging, orbiting, drifting or uncertain. It is a clean-room INT8 model built around a single 64-unit GRU (a recurrent network that reads the log one step at a time) over `20` causal prefix windows of `19` numeric log features, and it runs on the Python standard library alone, with an optional portable C11 kernel for speed. It is for advisory early warning in agent pipelines, not for control: deterministic timeout and turn-limit guards must remain the only thing that terminates a run. No GPU is needed, and on an Intel Core i9-11900H a full 20-step trajectory takes `0.2021 ms` at p50 and `0.2096 ms` at p99. The honest trade-off: at `t=20` it reaches AUROC `0.7918` and beats the logistic regression baseline (`0.6741`), but it completely misses unseen stall timeouts (`0.000` recall vs `0.850` for a simple heuristic), so that failure mode still needs a deterministic guard.

| Quick read | Result |
| :--- | :--- |
| Size | `20,481` parameters (INT8, `86.57 KiB`) |
| Hardware | CPU only: Intel Core i9-11900H (no GPU) |
| Dependencies | Python 3 standard library; optional C11 kernel |
| Speed | `0.2021 ms` p50 full 20-step; `0.0174 ms` single-step |
| Quality at `t=20` | AUROC `0.7918`, PR-AUC `0.5831`, F1 `0.5469` |
| Quality at `t=8` | AUROC `0.7288`, PR-AUC `0.5243` |
| Baselines at `t=20` | Logistic regression AUROC `0.6741`; heuristic `0.7304` |
| Training data | `8,382` trajectories, strict chronological split |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Causal prefix features.** The 19 per-step features (bytes, tool events, repetition, entropy, error tokens, velocity, burstiness) are computed only from what has happened so far, so no future information leaks in. It is like reading a diary only up to today's page.
- **GRU over the prefix.** A recurrent reader keeps a running memory of the log, and its final state is concatenated with the average state so both the latest moment and the whole prefix shape the verdict.
- **Homing states from calibrated scores.** The failure probability is mapped onto four states, `CONVERGING`, `ORBITING`, `DRIFTING` and `UNCERTAIN`, with thresholds fixed on validation data. Think of a compass needle with four labels.
- **Strict chronological protocol.** Train, validation and test are separated in time order, and terminal status footers are stripped before featurization, so the model cannot peek at the outcome it is meant to predict.
- **Optional C11 kernel.** A compiled kernel is used through `ctypes` when present and is bit-identical to the Python path (`2.22e-16` maximum difference).
- **Validation-only selection.** The 64-unit GRU was chosen over an ablated `6,370`-parameter ring-phase integrator on validation AUROC alone.

Code and technical detail: [Aletheia](https://github.com/Foundation-0/aletheia) for isolated execution parity, mutation auditing and safety scanning.


`Aletheia-HomingCX-INT8-mlabs` is a clean-room, CPU-resident **20,481-parameter** INT8 specialist micro-model (`86.57 KiB` weight artifact) for causal early-warning failure and trajectory-drift detection over streaming agent/worker execution logs. It runs with **zero PyTorch, zero NumPy, and zero GPU requirements** using only the Python standard library (`python3 -I -S -B`), with an optional portable C11 kernel (`homing_cx.c`) for sub-0.25 ms full-trajectory inference.

This release introduces the following **key architectural and empirical properties**:

* **Pure-Stdlib + Portable C11 Runtime** – Executes in isolated Python (`python3 -I -S -B`) with pre-parse `SHA256SUMS` + `O_NOFOLLOW` verification and bit-identical (`2.22e-16` max diff) optional C11 `ctypes` acceleration (`0.2021 ms` p50 / `0.2096 ms` p99 for full 20-step trajectories; `0.0174 ms` p50 / `0.0193 ms` p99 single-step).
* **Strict Chronological & Causal Protocol** – Trained and evaluated on `8,382` anonymized execution trajectories (`5,448 / 1,257 / 1,677` train/val/test) in strict chronological order (`train_max < val_min`, `val_max < test_min`) with all terminal status footers stripped prior to 20-bin causal prefix extraction.
* **Honest Validation-Only Architecture Selection** – Selected the 64-unit GRU (`20,481` params, val mean AUROC `0.7259`) over an ablated insect central-complex `SO(2)` ring-phase integrator (`6,370` params) without test-set peeking, achieving `+0.0662` (`t=4`) and `+0.1000` (`t=8`) early-prefix AUROC lift over validation-selected per-feature nulls.

## **Models Overview**

`Aletheia-HomingCX-INT8-mlabs` ingests up to `T = 20` causal prefix windows of 19 streaming log features (`cum_bytes_log1p`, `delta_bytes_log1p`, tool/write/read/shell event deltas, line uniqueness, bigram repetition, byte entropy, error-token count, velocity, and burstiness), standardizes each feature using train-only mean/std clipped to `[-6.0, +6.0]`, encodes the prefix through a single-layer 64-unit GRU with mean+final state concatenation (`128 -> 32 -> 1`), and maps probability `p_fail_or_stall` and signed score `1 - 2p` onto four validation-calibrated homing states (`CONVERGING`, `ORBITING`, `DRIFTING`, `UNCERTAIN`).

| Property | Specification |
| :--- | :--- |
| **Architecture** | 1-layer GRU (`hidden=64`, `readout=32`, `n_features=19`, `t_bins=20`; `seed=2026`) |
| **Parameter Count** | `20,481` |
| **Quantization Scheme** | Per-output-row symmetric INT8 weights; 1D biases/scalers FP32 (`homing_cx_int8.json`) |
| **Runtime Dependencies** | Pure Python 3 standard library (`python3 -I -S -B`); optional C11 kernel (`homing_cx.c`) |
| **INT8 Weight Footprint** | `88,651 B` (`86.57 KiB` / `0.0845 MiB`) |
| **CPU Latency (Intel Core i9-11900H)** | Full 20-step: `p50 = 0.2021 ms`, `p95 = 0.2059 ms`, `p99 = 0.2096 ms`; Single-step: `p50 = 0.0174 ms`, `p99 = 0.0193 ms` (with compiled C11 kernel) |
| **FP32↔INT8 Parity** | Probability `max_abs_err = 0.004388`, score `max_abs_err = 0.008775`; C11↔Python max diff `2.22e-16` |
| **Verified Artifact SHA-256** | `1bcfc3b47e791d02380849a121733a57ccde6310c9a57b0ef807d70713e96b10` |

## **Benchmark Results & Pareto Evaluations**

Evaluated on the strictly chronological held-out test split (`n = 1,677` runs; `414` failures; `n = 20` unseen `STALL_TIMEOUT` slice). Scalers, Platt calibration for the heuristic baseline, and abstention bands (`p in [0.3, 0.7]`, `s_hi = 0.6872`, `s_lo = -0.7119`) were fit exclusively on `train` / `val`.

| Model | Params | `t=4` AUROC | `t=8` AUROC | `t=8` PR-AUC | `t=8` F1 | `t=8` Brier | `t=20` AUROC | `t=20` PR-AUC | `t=20` F1 | `t=20` Brier | Stall `recall@t20` (`n=20`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Heuristic Baseline (val Platt) | `4` | `0.3507` | `0.3410` | `0.1840` | `0.3821` | `0.1886` | `0.7304` | `0.4151` | `0.5109` | `0.1866` | **`0.850`** |
| Logistic Regression Baseline | `232` | `0.5724` | `0.6211` | `0.3668` | `0.3775` | `0.1794` | `0.6741` | `0.4283` | `0.4494` | `0.1750` | `0.650` |
| **`Aletheia-HomingCX-INT8-mlabs` (GRU, promoted)** | **`20,481`** | `0.6751` | **`0.7288`** | **`0.5243`** | **`0.5115`** | **`0.1582`** | **`0.7918`** | **`0.5831`** | **`0.5469`** | **`0.1470`** | `0.000` |
| Central-Complex `SO(2)` Ring (ablated) | `6,370` | **`0.6766`** | `0.7135` | `0.4979` | `0.4463` | `0.1623` | `0.7592` | `0.5500` | `0.4261` | `0.1561` | `0.050` |
| Label-Permuted Null Control (GRU) | `20,481` | `0.4851` | `0.4655` | — | — | — | — | — | — | — | — |

On the validation-calibrated abstention band (`15.43%` val abstain rate, `88.81%` outside-band accuracy), held-out test partitions break down cleanly: `CONVERGING` (`n=619`, `92.08%` OK), `ORBITING` (`n=683`, `79.50%` OK), `DRIFTING` (`n=27`, `96.30%` fail), and `UNCERTAIN` (`n=348`, `57.18%` fail).

### **Energy Efficiency & Power Profile**

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)** *(CPU-only workload; `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`)*:

| Hardware Target | Workload / Regime | Wall-Clock Time | Avg Power (`W`) | Energy / Inference | Peak Temp (`°C`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | Full multi-seed training & calibration | `22.05 s` | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |
| Intel Core i9-11900H (CPU-only, 45 W nominal TDP; 0 GPU) | INT8 inference (`T=20` steps) | `0.2021 ms` p50 | Not recorded | Not recorded | Not recorded | CPU-only run; NVML GPU telemetry absent (`0` GPU seconds) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Download the full release repository (including `config.json`, `homing_cx_int8.json`, `homing_infer.py`, `homing_cx.c`, `LICENSE`, and `SHA256SUMS`) and verify checksums offline before execution:

```bash
hf download ahrazzle/Aletheia-HomingCX-INT8-mlabs --local-dir ./Aletheia-HomingCX-INT8-mlabs
cd ./Aletheia-HomingCX-INT8-mlabs
sha256sum -c SHA256SUMS
python3 -I -S -B homing_infer.py --self-test
```

Minimal standalone Python inference (zero third-party packages):

```python
import homing_infer

model, sha = homing_infer.load_model("./Aletheia-HomingCX-INT8-mlabs")
with open("worker.log", "rb") as fh:
    feats = homing_infer.extract_features(fh.read())
result = homing_infer.run_inference(model, sha, feats, k=min(8, len(feats)))
print(result["homing_state"], result["p_fail_or_stall"], result["latency_ms"])
```

<details>
<summary>Optional Portable C11 Kernel Acceleration (Zero-UB ASan/UBSan Verified)</summary>

Compile the bundled `homing_cx.c` locally and append its checksum to `SHA256SUMS` to activate sub-0.25 ms `ctypes` execution (verified bit-faithful to pure Python within `2.22e-16` and clean under `-fsanitize=address,undefined`):

```bash
cd ./Aletheia-HomingCX-INT8-mlabs
cc -std=c11 -O3 -Wall -Wextra -Werror -fPIC -shared -o libhoming_cx.so homing_cx.c -lm
sha256sum libhoming_cx.so >> SHA256SUMS
python3 -I -S -B homing_infer.py --self-test
```

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Quantization & verification standards across the Aletheia model family | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Host telemetry & local worker monitoring runtime | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Strictly Advisory Authority** – `Aletheia-HomingCX-INT8-mlabs` is strictly an advisory trajectory monitor. Deterministic timeout, wall-clock, and turn-limit guards must remain the sole termination authority.
* **Unseen Stall-Timeout Blind Spot** – On the held-out `STALL_TIMEOUT` slice (`n = 20`; zero stall timeouts occurred in the chronological validation window), the promoted GRU achieved `0.000` recall at `t=20` versus `0.850` for the heuristic baseline. The neural model detects non-stall execution failures cleanly (`t=20` AUROC `0.7918`), whereas stall-timeout detection must remain handled by deterministic guards.
* **Domain & Schema Scope** – Trained on anonymized structured worker execution logs represented by the 19-feature causal prefix schema. Performance on unrelated log formats without recalibration is not guaranteed.
* **License** – Released from scratch under Apache-2.0 (`LICENSE`); zero third-party model weights or datasets were used.

## **Citation**

```bibtex
@misc{moissanitelabs2026aletheiahomingcx,
  title={Aletheia Homing-CX: CPU-Resident Causal Trajectory Failure Detector},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Aletheia-HomingCX-INT8-mlabs}}
}
```

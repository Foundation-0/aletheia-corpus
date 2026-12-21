---
library_name: transformers
license: apache-2.0
license_link: https://github.com/Moissanite-Labs/holosphere/blob/main/LICENSE
pipeline_tag: text-generation
language:
  - en
tags:
  - moissanite-labs
  - holosphere
  - holosphere
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - secded
  - block-hadamard
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/holosphere">GitHub</a> |
  <a href="https://huggingface.co/ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs/blob/main/LICENSE">Apache 2.0</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Holosphere-v5-A16-BlockH4-SECDED-mlabs

## In plain words

Holosphere-v5-A16-BlockH4-SECDED-mlabs is a tiny byte-level language model with 15 million parameters, trained from scratch, that predicts the next byte of text and is built to test a geometric idea: a transformer whose vocabulary is a set of directions on a hypersphere instead of a large lookup table. It is the V5 generation of the HoloSphere line and improves slightly on HoloSphere-V4 15M on the same held-out split, reaching 2.7350 bits per byte (perplexity 6.658) against 2.7412 bits per byte (perplexity 6.686). It is meant for research evaluation and for reproducing bare-metal `sm_86` experiments on lattice quantization, error-correcting codes and integrity checks, not for production use or conversation: at this size it produces short byte sequences of limited quality. Running it needs an NVIDIA Ampere GPU (`sm_86`; the published numbers come from an RTX 3080 Laptop with 8 GiB) or the bundled CPU reference path, plus PyTorch and safetensors. The honest trade-off is that the quality gain over the previous version is small, 0.0062 bits per byte, and the release's own preregistered gate failed on two hardware targets: batch-16 scaling reached `3.919x` instead of `>= 4.0x`, and the Woodbury adapter overhead was `3.245%` instead of `<= 3.0%`.

| Quick read | Result |
| :--- | :--- |
| Parameters | `15,142,912` effective (`D=512, H=16, L=6, d_ff=800`) |
| Weights on disk | `9,020,624 B` (`8.60 MiB`) `model.safetensors`; `9,942,656 B` (`9.48 MiB`) `.slhs` |
| Hardware | NVIDIA `sm_86` GPU (measured on an RTX 3080 Laptop, 8 GiB); CPU reference path included |
| Speed | `3,678.63 tok/s` at `B=1`; `14,418.36 tok/s` at `B=16` |
| Quality vs baseline | `2.7350` BPB / `6.658` PPL vs `HoloSphere-V4 15M` `2.7412` BPB / `6.686` PPL |
| Quantization | `A_16` over `54` linear layers (`936,960` blocks, `0` syndrome errors) |
| Integrity | `Hamming(72, 64)` SECDED with fail-closed rollback, plus an on-device `IRIS` digest watchdog |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **`A_16` lattice quantization.** Weights are rounded to the nearest point of a fixed 16-dimensional lattice, `A_16 = 2 Z^16 + C_[16,11,4]`, rather than to a plain 4-bit grid. It is like snapping values to a dense honeycomb instead of widely spaced grid lines, so the rounded weight stays closer to the original at the same bit cost.
- **`Block-H4` Hadamard rotation.** Before rounding, each 16-weight block is rotated by an orthogonal transform that spreads outliers across the block, the way turning a lopsided pile of sand makes it lie flatter. It was chosen over `Sloane Had.16.3` on a separate calibration split, not on the evaluation data.
- **Vocabulary on the sphere, with no dense table.** The 256 byte tokens plus 4 special tokens are represented as 260 pairwise orthogonal unit vectors generated analytically, and the output head's factors are streamed into shared memory. No large learned embedding table has to sit in GPU memory.
- **`Hamming(72, 64)` SECDED with fail-closed rollback.** Every 64-bit weight word carries check bits, like a package with a checksum on the label. A single flipped bit is healed in place; two flipped bits are detected, the step is abandoned and the last known-good state is restored instead of emitting wrong logits.
- **`IRIS` watchdog.** A fast hash (`Murmur3-fmix32`) of the weight arena is recomputed on the device and compared with the expected digest, so silently corrupted memory is caught rather than trusted.
- **Cayley-Woodbury adapters.** Small rank-4 corrections to the recurrent state are applied from a `256 B` `8x8` matrix, a cheap update instead of a full matrix multiply.

Code and technical detail: [holosphere](https://github.com/Moissanite-Labs/holosphere) for the CUDA kernels, PyTorch reference and CPU/SASS verifiers.


**Holosphere-v5-A16-BlockH4-SECDED-mlabs (`HoloSphere-V5` 15M)** is an Apache-2.0, from-scratch bare-metal `sm_86` $SU(2) \cong S^3$ hypersphere byte-level language model (`D=512, H=16, L=6, d_ff=800`, `15,142,912` effective parameters) unifying zero-dense-HBM-vocab geometry (`0 B` input table, `33,280 B` `Monarch-3` FP16 head factors streamed to SMEM), `A_16` Extended Hamming `[16, 11, 4]` quantization, full-tile 64-bit `Hamming(72, 64)` SECDED error correction with fail-closed rollback, and an on-device `Murmur3-fmix32` (`sum, xor`) `IRIS` arena watchdog (paired with IEEE CRC-32 `.slhs` header/payload verification).

* **Zero-Dense-HBM Vocabulary Geometry** – Generates `260/260` pairwise orthogonal unit basis vectors via `H_2 x (H_256 x bent4)` (`0/4` special-token aliases across `BOS=256..UNK=259`, `max_offdiag_dot=0`, strict `BOS=256` & bounds enforcement across all batch rows `0 <= b < B`) paired with a streaming shared-memory `V5B Monarch-3` (`16x32 -> 16x16 -> 16x16`) CTA head (`0 B` learned input table / dense `512x256` HBM projection; `33,280 B` FP16 factors streamed to `22,528 B` SMEM).
* **Full-Tile SECDED + Fail-Closed DED Rollback + On-Device `Murmur3-fmix32` IRIS** – Enforces 64-bit `Hamming(72, 64)` SECDED across every `(bt, b0)` weight tile in `a16_gemv_batch_secded72_sm86` (`3/3` `B=1` SEC `0.0` diff, `4/4` non-zero-tile `B=16` SEC `0.0` diff, `1/1` ECC heal, `3/3` DED zero-logits + verified state rollback) plus on-device `Murmur3-fmix32` (`sum, xor`) arena digest verification (`1/1` live fault trap, `step` golden `fmix32` `0xdfaf7365`, `.slhs` header IEEE CRC-32 `0x9c1b7a3f`).
* **Preregistered Gate Outcome (`FAIL_GATE_WOODBURY_AND_B16_SPEEDUP`)** – Held-out language modeling (`2.7350 BPB` / `6.658 PPL` vs `HoloSphere-V4 15M` `2.7412 BPB`), `14/14 <= 40`-reg `0`-spill `sm_86` SASS, `.slhs`/PyTorch parity (`2.084e-4` `B=1`, `2.632e-4` `B=16`), SECDED/IRIS traps, and throughput floors all pass; however, enabling full-tile SECDED across all tiles pushed `B=16` batch scaling to **`3.919x`** (vs `>= 4.0x` target) and interleaved `12`-block `A/B/B/A` Woodbury adapter latency overhead to **`3.245%`** (`3.238% +/- 0.033%` paired, vs `<= 3.0%` target).

## **Models Overview**

All `54` quantized linear layers (`936,960` 16-weight blocks, `0` syndrome errors) are packed in `A_16 = 2 Z^16 + C_{[16,11,4]}` (`A_16` with `Block-H4` Hadamard rotation, selected over `Sloane Had.16.3` on a strictly disjoint calibration split). Each of the `6` recurrent layers combines exact rational `Cayley-SU(2)` holonomy (`norm_drift = 1.172e-7`), an `FP32` `32x32` `S_fast` delta-rule state, an `8`-slot `V_ring` (`t0=0, t1=0` causal lookahead constraint), `SwiGLU` FFN (`d_ff=800`), a hoisted `256 B` `8x8` rank-4 Cayley–Woodbury adapter (`norm_drift = 1.709e-8`), and a `LoopCD-Hidden` recurrent guard (calibrated to `K=1, omega=0.0`). All `14/14` CUDA kernels across both the verification bench and shared library compile under `nvcc --Werror all-warnings` at `<= 40` registers (`<= 48` cap), `0 B` stack, `0 B` local/spill, `0` `LDL`/`STL` instructions, `0`-ULP `tree_reduce` (`0.0` diff across 4 multi-scale vectors), and `0 B` coarse `cudaMemGetInfo` delta over `1,000` CUDA Graph decode steps (pre-allocated arena post-instantiation).

| Property | Specification |
| :--- | :--- |
| **Architecture / Scale** | From-scratch `HoloSphere-V5` (`D=512, H=16, L=6, d_ff=800`, `15,142,912` effective params) |
| **Format / Recipe** | `A_16` (`Block-H4`, `had_mode=0`, `16`-weight group) + `slhs` bare-metal arena |
| **Quantized Linear Layers** | `54` layers (`936,960` blocks, `0` syndrome errors) |
| **Error-Correcting Code** | Full-tile 64-bit `Hamming(72, 64)` SECDED + on-device `Murmur3-fmix32` (`sum, xor`) `IRIS` watchdog (IEEE CRC-32 `.slhs` header/payload) |
| **Checkpoints (`safetensors` / `.slhs`)** | `model.safetensors`: `9,020,624 B` (`8.60 MiB`) · `*.slhs`: `9,942,656 B` (`9.48 MiB`) |
| **Verified `model.safetensors` SHA-256** | `a951e07b5c33c66d8ff37f738c2c3c028d541d0c8c44f5d080f998f4c04a0da3` |
| **Verified `*.slhs` SHA-256** | `5e59786b83e814909368198a366fc071b36c9887b06b35a12b20ac91abf61b3a` |

## **Benchmark Results & Pareto Evaluations**

All training and evaluation splits use `holosphere-v3-flagship-corpus` (`19,660,800` training tokens, `0` document overlap) under strict 3-way byte-offset disjointness: `train [0, 18336511)`, `cal [18336511, 18402047)`, and untouched `held_out_eval` (`eval.bin`). Rotation selection (`Block-H4` `cal_bpb=2.2554` vs `Sloane Had.16.3` `cal_bpb=2.2621`, `17.52 dB` SQNR), zero-backprop antithetic ES polish (`cal` NLL `1.51102 -> 1.51097`, kept), and `LoopCD-Hidden` `omega` selection (`best_omega = 0.0`, `K = 1`) ran strictly on `cal`, followed by a single blind `held_out_eval` pass (`131,072 B` at `T=8192`).

| Configuration / Arm | Held-Out `T=8192` NLL / BPB / PPL | Calibration `cal` / Parity Metrics | Footprint & Status |
| :--- | :---: | :---: | :--- |
| `HoloSphere-V4 15M` (Baseline, identical split) | `1.9001` / `2.7412` / `6.686` | — | Live baseline on identical split |
| **`Holosphere-v5-A16-BlockH4-SECDED-mlabs` (`Block-H4`, `K=1`, `wb=1`)** | **`1.8958`** / **`2.7350`** / **`6.658`** | `cal_bpb=2.2554`; `B=1` parity `2.084e-4` (`32/32`) | `9,020,624 B` `.safetensors` |
| `Holosphere-v5-A16-BlockH4-SECDED-mlabs` (`Sloane Had.16.3` candidate) | — | `cal_bpb=2.2621` (`17.52 dB` SQNR) | Rejected on `cal` (`Block-H4` won) |
| `Holosphere-v5-A16-BlockH4-SECDED-mlabs` (`B=16, K=1, wb=1`) | — | `B=16` parity `2.632e-4` (`256/256`); `4/4` `B=16` SEC `0.0` | `3.919x` speedup vs `B=1` (below `4.0x` gate) |

### **Energy Efficiency & Power Profile**

Measured live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` using `12`-block `A/B/B/A` interleaved latency/NVML sampling at `~100 Hz` (`provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

| Hardware Target | Workload / Regime | Latency (`ms`) | Throughput (`tok/s`) | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp (`C`) | NVML Rate (`Samples`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=1, wb=0` (Woodbury off) | `0.2633` | `3,798.01` | `58.06` | `0.01529` | `65.41` | `0.02581` | `68.0` | `99.98 Hz (160)` | NVML verified (uncontrolled laptop) |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=1, wb=1` (Full SECDED + Woodbury) | `0.2718` | `3,678.63` | `57.87` | `0.01593` | `62.77` | `0.02605` | `67.0` | `99.98 Hz (162)` | NVML verified (uncontrolled laptop) |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=2, wb=1` (`LoopCD` probe `omega=0.15`) | `0.3110` | `3,215.02` | `57.25` | `0.01781` | `56.17` | `0.02545` | `68.0` | `99.99 Hz (160)` | NVML verified (uncontrolled laptop) |
| `RTX 3080 Laptop (sm_86)` | `B=16, K=1, wb=1` (`3.919x` vs `B=1 wb=1`) | `1.1097` | `14,418.36` | `59.71` | `0.00414` | `241.47` | `0.02654` | `69.0` | `99.99 Hz (160)` | NVML verified (uncontrolled laptop) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard NVML telemetry schema fields logged for flagship verification receipts: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c`, `nvml_hz`, `nvml_samples`.)*

## **Getting Started**

Install the required dependencies:

```bash
pip install -U torch safetensors
```

Run standalone verification and greedy byte-level inference directly from a downloaded release folder:

```bash
hf download ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs --local-dir ./Holosphere-v5-A16-BlockH4-SECDED-mlabs
cd ./Holosphere-v5-A16-BlockH4-SECDED-mlabs
sha256sum -c SHA256SUMS
python3 -B run_e2e_inference.py --model-dir . --verify --generate --prompt "The Holosphere-v5-A16-BlockH4-SECDED-mlabs manifold:" --max-new-bytes 24
```

Load programmatically via the bundled standalone `modeling_*.py`:

```python
import torch
import glob, importlib
_modeling = importlib.import_module(glob.glob("modeling_*.py")[0][:-3])
BOS_ID, HoloSphereV5ForCausalLM = _modeling.BOS_ID, _modeling.HoloSphereV5ForCausalLM

device = "cuda:0" if torch.cuda.is_available() else "cpu"
model = HoloSphereV5ForCausalLM.from_pretrained(".", device=device, strict_syndrome=True)
generated = model.generate_bytes(b"The Holosphere-v5-A16-BlockH4-SECDED-mlabs manifold:", max_new_bytes=32, temperature=0.0, seed=42)
print(generated.decode("utf-8", errors="replace"))
```

<details>
<summary>Standalone Integrity Verification & CLI Inspection</summary>

```bash
sha256sum -c SHA256SUMS
python3 -B run_e2e_inference.py --model-dir . --verify --backend cpu
```

`run_e2e_inference.py --verify` fails closed if `verification_receipt.json` is absent or if either `model.safetensors` or `*.slhs` disagrees with its pinned SHA-256 digest, checks all `936,960` `[16, 11, 4]` Extended Hamming weight blocks for `0` syndrome errors, and verifies finite logits under the `BOS=256` input contract.

</details>

<details>
<summary>Bare-Metal Kernel Reference (Moissanite-Labs/holosphere)</summary>

```bash
git clone https://github.com/Moissanite-Labs/holosphere.git
cd holosphere
make test-v5
make cuda-audit-sass-v5
```

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Model & Engine Source** | **HoloSphere** | `Holosphere-v5-A16-BlockH4-SECDED-mlabs (HoloSphere-V5)` CUDA/C++20 kernels, PyTorch reference, & CPU/SASS verifiers | [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX kernel architecture | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` invariants for zero-spill `sm_86` kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & `.sys` hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Research evaluation and bare-metal `sm_86` systems reproducibility for zero-HBM-vocab $SU(2)$ transformers, `[16, 11, 4]` `A_16` quantization, and `64-bit` SECDED + `IRIS` integrity watchdogs.
* **Observed Limitations & Preregistered Falsification (`FAIL_GATE_WOODBURY_AND_B16_SPEEDUP`)** – Two preregistered hardware performance targets did **not** pass under full-tile SECDED (`sm_86`): interleaved `12`-block `A/B/B/A` Woodbury adapter latency overhead measured **`3.245%`** (`3.238% +/- 0.033%` paired, vs `<= 3.0%` gate), and `B=16` speedup measured **`3.919x`** (vs `>= 4.0x` gate). Additionally, `LoopCD-Hidden` `K=2` degraded held-out `T=512` BPB (`3.0507` vs `K=1` `2.9407`), so calibrated config keeps `loopcd_w = 0.0`, `loopcd_recommended_k = 1`.
* **Hardware & Telemetry Scope** – All throughput, latency, power, and energy numbers come from an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` and carry provenance `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (mobile laptop thermal/power limits are uncontrolled).
* **License** – Released under **Apache 2.0** (`LICENSE`), matching `Moissanite-Labs/holosphere`.

## **Citation**

```bibtex
@misc{moissanitelabs2026holosphere,
  title={Holosphere-v5-A16-BlockH4-SECDED-mlabs (HoloSphere-V5 15M)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Holosphere-v5-A16-BlockH4-SECDED-mlabs}}
}
```

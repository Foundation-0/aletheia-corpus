---
license: apache-2.0
library_name: pytorch
pipeline_tag: text-generation
language:
  - en
  - code
tags:
  - aletheia
  - holosphere-v3
  - zero-embedding
  - a16-blockh4
  - cayley-su2
  - safetensors
  - sm86-cuda
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/aletheia-frontier-architectures-geometric-models-6b0780934b8ce0469f85e9b2">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/holosphere">GitHub</a> |
  <a href="https://github.com/Moissanite-Labs/kernels">Kernels</a>
  <br>
  <b>License</b>: Apache 2.0 |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# HoloSphere-V3 Unified `15M` (`ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs`)

## In plain words

HoloSphere-V3 Unified 15M is a small byte-level language model that predicts the next byte of text and is built to hold an 8192-token context without its memory growing. It has no learned input embedding table: each byte is turned into a vector by a fixed mathematical transform, and a compact running state replaces the usual growing attention cache. It is a research checkpoint for studying long-context memory and bare-metal GPU kernels, not a general assistant or instruction-following model. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop with 8 GiB, and the portable PyTorch reference also runs on CPU. The honest trade-off: it reaches `2.5832 BPB` at `T=8192` against `3.5933` for the RoPE-nGPT baseline, but it trains at `15,813.6 tok/s` against `39,260.5` and uses more peak VRAM (`2,895.78` against `2,302.11 MiB`).

| Quick read | Result |
| :--- | :--- |
| Size | `15,234,817` parameters, `0` input-embedding lookup params |
| Checkpoint | `8,963,044 B` at `4.50 bpw` |
| Hardware | One consumer GPU, NVIDIA RTX 3080 Laptop (`8 GiB`) |
| Context | Native `T = 8192` with `O(1)` state memory |
| Memory saving | `0.8906 MiB` state against `192.0 MiB` RoPE KV cache (`215.58x`) |
| Quality at `T=8192` | `2.5832 BPB` against `3.5933` for RoPE-nGPT |
| Speed | `2,138.5 tok/s` decode, `74,163.44 tok/s` prefill |
| Training cost | `15,813.6 tok/s` against `39,260.5` for the FlashAttn baseline (slower) |
| License | Apache 2.0 |

### What is new here, in simple terms

- **Zero-embedding byte input**: instead of a table of learned vectors, each byte becomes a fixed 256-wide pattern through a Walsh-Hadamard transform, like spelling a letter with a fixed chord instead of storing a picture of it. A small causal convolution lets neighbouring bytes interact.
- **Constant-size state instead of a growing cache**: the model carries a fixed running state, so memory does not grow with context length, the way a rolling summary stays the same size no matter how long the book.
- **Step-0 A16 Block-H4 weights**: weights are quantized from the very first training step to about 4.5 bits per value, using an error-correcting code layout (Extended Hamming), so training learns to live with the rounding instead of losing accuracy afterwards.
- **Inline hardware fault healing**: the CUDA kernels detect and repair single-bit memory errors on the fly, and a two-bit error triggers a rollback of 16 bytes to the last good state, like a save point in a game.

Code and technical detail: [Moissanite-Labs/holosphere](https://github.com/Moissanite-Labs/holosphere) for the architecture and formal proofs.

**HoloSphere-V3 Unified `15M`** is a zero-input-embedding, Step-0 Extended Hamming `[16, 11, 4]` `A_16 Block-H4` (`4.5 bpw`) hyperspherical byte language model operating natively at context length `T = 8192`. It unifies analytical `H_256 x bent4` byte injection, trig-free Cayley `SU(2)` holonomy, constant `O(1)` state memory, and live bare-metal Ampere `sm_86` hardware fault recovery.

Core **architectural and hardware breakthroughs**:

* **Zero-VRAM `H_256 x bent4` + Causal Byte Conv (`0` Input-Embedding Params)** – Bit-exact Maiorana-McFarland `bent4`-masked Walsh-Hadamard byte injection (`0/2048` constant warps) paired with a `4*D` (`2,048`-param) strictly causal depthwise byte convolution (`0.0` future token leak).
* **Lossless Step-0 `A_16 Block-H4` Weights (`4.50 bpw`)** – All `55` block and head matrices train from Step-0 with a straight-through A16 Block-H4 estimator (`H_4 / 2` exact orthonormal scaling) and `A16Int8ErrorFeedbackAdamW` (`beta_ef = 0.99`, `0.1*s` hysteresis, `||ef||_inf <= 2*s`), exporting `0 / 945,280` Extended Hamming syndrome errors and `0.0` dequantization drift.
* **`O(1)` Native `T = 8192` Woodbury State & `215.58x` Cache Compression** – `FP32` `S_fast` `Chunk32` Woodbury recurrence + feature-space value-ring attention requires `0.8906 MiB` vs `192.0 MiB` RoPE KV cache (`B=2, T=8192`), reaching `2.5832 BPB` (`-1.0102 BPB` vs `RoPE-nGPT`).
* **Live Bare-Metal `sm_86` Fault Healing & `16 B` Rollback** – Zero-spill Ampere CUDA kernels (`max |delta_logit| = 2.861e-06`, `2,138.5 tok/s` w/ `0 B` tied `FWHT_256 x bent4` head) execute live `16/16` SEC inline repairs (`0.0` drift) and `1/1` DED rollback via a `16 B` `Pi_{t0}` digest (`64/64` exact recovered tokens).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Architecture & Scale** | `HoloSphereV3ForCausalLM` (`D=512`, `H=16`, `L=6`, `d_ff=800`, `V=260`, `C=32`) |
| **Parameters** | `15,234,817` total/non-embedding (`0` input-embedding lookup params, `2,048` byte-conv params) |
| **Weight Quantization** | Step-0 `A_16 Block-H4` `[16, 11, 4]` (`55` layers, `945,280` blocks, `0` syndrome errors) |
| **Artifact Footprint** | `8,963,044 B` (`4.50 bpw`, `max |delta_logit| = 4.768e-06` export parity) |
| **Verified `model.safetensors` SHA-256** | `aebf0f8f3465ab5e20e0370eabbb9e2e65da2a6bcdc36b54fbd1b3d3744d9323` |
| **Formal Theorems (`Lean 4.36.0`)** | `51 / 51` pure-`Init` theorems (`0` `Classical.choice` axioms) |

## **Benchmark Results & Pareto Evaluations**

### 1. Multi-Seed `T = 8192` Ablation (`3` Seeds `{42, 137, 2026}`, `80` Steps = `1.31M` tok/run, RTX 3080 `8 GiB`)

| Arm (`15M`, Matched Parameter Parity `<= 0.5%`) | Input Emb | Non-Emb Params | Mean `T512` BPB | Mean `T2048` BPB | Mean `T8192` BPB | Peak VRAM (`MiB`) | Train `tok/s` |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` | `133,120` | `15,281,153` | `4.6139` | `4.4715` | `4.3187` | `1249.41` | `40266.6` |
| `Row1_CayleySU2` | `133,120` | `15,281,921` | `4.7395` | `4.7006` | `4.6568` | `2277.73` | `4592.6` |
| `Row2_Step0_A16BlockH4_Int8EF` | `133,120` | `15,281,921` | `4.7404` | `4.7125` | `4.6699` | `2344.24` | `4191.6` |
| **`Row3_HoloSphereV3_UnifiedCellOp`** | **`0`** | `15,234,817` | **`4.5002`** | **`4.3833`** | **`4.3037`** | `1472.43` | `7851.0` |

### 2. Converged `19.66M`-Token Head-to-Head (`21.33 MB` Disjoint Multi-Domain Corpus, `seed=2026`)

| Arm (`15M`, `600` Steps x `B=4, T=8192`) | Input Emb | Non-Emb Params | `T512` BPB | `T2048` BPB | `T8192` BPB | Peak VRAM (`MiB`) | Train `tok/s` | Prefill `tok/s` (`B=1, T=8192`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` (FlashAttn `O(T)`) | `133,120` | `15,281,153` | `3.7362` | `3.6543` | `3.5933` | `2302.11` | `39260.5` | `65811.16` |
| **`Row3_HoloSphereV3_UnifiedCellOp`** (`O(1)` State) | **`0`** | **`15,234,817`** | **`2.9011`** | **`2.9422`** | **`2.5832`** | `2895.78` | `15813.6` | `74163.44` |

* **Live Bare-Metal `sm_86` Decode (`15.23M`, `55` `A_16` Layers + Inline SECDED):** `469.407 us/tok` (`2,130.35 tok/s` trained `lm_head`) | `467.616 us/tok` (`2,138.5 tok/s` `0 B` tied `FWHT_256 x bent4`); `32/32` parity `max |delta_logit| = 2.861e-06`. Microbenchmark kernels achieve `20.51 us/tok` CellOp (`T=8192`) and `21.52 us/tok` E2E (`T=16384`).
* **Live Fault Tolerance on Converged Weights:** `16/16` SEC injections across `6` layers -> `0.0` logit drift (`TIER1_SEC_INLINE_HEALED_MARGIN_UP`); `1/1` mid-generation 2-bit DED fault (`t=40`) -> `TIER2_DED_ROLLBACK_AND_MARGIN_UP` + `Weft` `16 B` `Pi_{t0}` rollback -> `0.0` state drift & `64/64` exact recovered tokens.
* **Live `50M T=8192` VRAM Scaling Proof (`D=768, H=24, L=10, B=2`):** `2,545.38 MiB` (`2.486 GiB`) allocated (`2,858 MiB` reserved), `3,650.7 tok/s`, `all_finite_grads = true`.

### **Energy Efficiency & Power Profile**

Measured directly via NVML and hardware telemetry receipts (`NVIDIA GeForce RTX 3080 Laptop GPU`, `clean_hardware_run=true`, `thermal_throttled=false`, `0` anomalies):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop` | Flagship `B=1, T=8192` Prefill (`Row3`, `74,163.44 tok/s`) | `Not logged separately` | `0.00098476` (`0.98476 mJ/tok` vs `1.08777` `Row0`) | `1,015.5` | `Not recorded` | `NVML verified (flagship receipt)` |
| `RTX 3080 Laptop` | Flagship `B=4, T=8192` Training (`Row3`, `15,813.6 tok/s`) | `Not logged separately` | `0.00392508` (`3.92508 mJ/tok` vs `2.51098` `Row0`) | `254.8` | `Not recorded` | `NVML verified (flagship receipt)` |
| `RTX 3080 Laptop` | 3-Seed `B=1, T=8192` Prefill (`ctypes` ablation) | `Not logged separately` | `0.00389139` (`3.89139 mJ/tok` vs `0.60702` `Row0`) | `257.0` | `Not recorded` | `NVML verified (ablation receipt)` |
| `RTX 3080 Laptop` | Run boundary telemetry (start -> end) | `13.22` -> `29.29` (Flagship) / `13.28` -> `44.35` (Ablation) | `55 °C -> 67 °C` (Flagship) / `55 °C -> 71 °C` (Ablation) | — | `1,784.9 s` / `2,488.5 s` | `ML-OS hardware receipt (0 throttles)` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Requires Python `>= 3.10`, `torch`, and `safetensors`:

`pip install -U torch safetensors`

```python
from modeling_holosphere_v3 import HoloSphereV3ForCausalLM

model = HoloSphereV3ForCausalLM.from_pretrained(".", device="cpu", strict_syndrome=True)
out = model.generate_bytes(b"HoloSphere-V3:", max_new_bytes=32, temperature=0.0, seed=42)
print(out.decode("utf-8", errors="replace"))
```

<details>
<summary>CLI Verification, Fault-Rollback Demo, & Autoregressive Generation</summary>

```bash
hf download ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs --local-dir ./holosphere-v3-15m
cd ./holosphere-v3-15m

# 1. Fail-closed integrity check (SHA-256 + 100% [16,11,4] syndrome check + smoke forward)
python3 -B run_e2e_inference.py --verify

# 2. Moissanite Sense 4-byte .sys BER canary + Weft 16 B Pi_{t0} DED rollback demo
python3 -B run_e2e_inference.py --weft-rollback-demo

# 3. Autoregressive UTF-8 byte generation (CPU or CUDA)
python3 -B run_e2e_inference.py --generate --prompt "def cayley_su2(w):" --max-new-bytes 48 --backend auto
```

</details>

<details>
<summary>Training Corpus Composition, Licenses, & Formal Lean 4.36.0 Theorem Digests</summary>

The converged `600`-step run trained on a strictly SHA-256-disjoint (`0` doc overlap) `21,329,239 B` (`21.33 MB`) open-license corpus (`manifest_sha256 = 280ff5af8bdac00b5db5d9b0dea7e57c05e4c854b576387ddf18c5d1042b7691`): `18,402,047 B` train (`1,000` docs, `2,246` chunks, `train.bin` SHA-256 `528c6c79...`) and `2,927,192 B` eval (`151` docs, `357` chunks, `eval.bin` SHA-256 `31fd132d...`).

| Domain | Source & Attribution | License | Train Bytes (Docs) | Eval Bytes (Docs) |
| :--- | :--- | :--- | ---: | ---: |
| Prose | `Salesforce/wikitext` (`wikitext-2-raw-v1`) | **`CC-BY-SA-3.0`** | `1,146,589` (`60`) | `1,290,308` (`61`) |
| Code | Python stdlib modules (`90/10` SHA-256 bucketed) | **`PSF-2.0`** | `6,328,903` (`396`) | `709,864` (`36`) |
| Math | SymPy, SciPy, & NumPy open-source modules | **`BSD-3-Clause`** | `8,796,469` (`457`) | `867,874` (`52`) |
| Systems / CUDA / Lean | Public `Moissanite-Labs` (`holosphere`, `kernels`, `sense`) & `ml-os` | **`Apache-2.0`** (`MIT` for `sense`) | `2,130,086` (`87`) | `59,146` (`2`) |

**Formal `Lean 4.36.0` Provenance (`51 / 51` Pure-`Init` Theorems):**
* `HoloSphereInvariants.lean` (`36` theorems): `0ce44d8063ba721cd73edabea7a0b17a4ee6b505ca05297f290dc012dd15d5fb`
* `HoloSphereCellOpInvariants.lean` (`5` theorems): `78c8e3bae5bd16569c539ceadc4b0f8a82fc3ee762625579687f8cddc914dfc4`
* `HoloSphereConvergenceTheorems.lean` (`5` theorems): `6d0f7875e4a98a2e6f7292a7a5538f8daeb1ad246cc8295606ee03fbe7840765`
* `HoloSphereSpinorBarrington.lean` (`3` theorems): `972c14c36e991ab4b4c6a342bb24c499e8d7deb68749ba175d8af6893500e37e`
* `HoloSphereCrossSpineBridges.lean` (`2` theorems): `2381dd26ca5c8411e5e8b427a8ab5b040`

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Architecture & Formal Proofs** | **HoloSphere** | $SU(2)$ hypersphere transformer, Cayley-Stiefel state transport, `H_256 x bent4` byte injection, & `51/51` `Lean 4.36.0` proofs | [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` PTX/SASS CUDA & Intel `AVX-512` kernels (`A_16` SECDED, `.sys` canaries) | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | Step-0 `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization & error-feedback QAT | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Pure-`Init` `Lean 4.36.0` compiler emitting `sm_86` PTX & `AVX-512` C11 SECDED kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware metrology, contention sentinel, & `.sys` fault-canary telemetry ABI | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds, `16 B` `Pi_t` digests, & zero-drift `DED` rollback | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Partial Pre-Registered Criterion Disposition** – Hardware memory (`< 6.5 GiB`), Step-0 `A_16` QAT quality (`+0.0131 BPB <= +0.08 BPB`, `0` syndromes), equal-step `T=8192` BPB (`-0.0150 BPB` vs FlashAttn), and `215.58x` analytic `O(1)` state compression passed all gates; however, Python-wrapped `ctypes` prefill energy failed its target (`3.891` vs `0.607 mJ/tok`) pending the fused persistent CUDA engine.
* **Prefill-Energy Harness Sensitivity** – The flagship `B=1, T=8192` prefill measurement (`0.98476 mJ/tok` vs `1.08777 mJ/tok`) is a single-seed (`seed=2026`) comparison; in the separate 3-seed harness, `Row0` measured `0.607 mJ/tok` (`1.79x` lower than Flagship `Row0`).
* **Training Cost & Milestone Scope** – In the `19.66M`-token head-to-head, `Row3` trains at `0.403x` the throughput of FlashAttn `Row0` (`15,813.6` vs `39,260.5 tok/s`), uses `1.258x` peak VRAM (`2,895.78` vs `2,302.11 MiB`), and consumes `3.925` vs `2.511 mJ/tok` gross training energy (`1.563x`). This `15.23M`-param checkpoint is an architectural and hardware-verification milestone, not a general instruction-tuned assistant.
* **Portable PyTorch Reference vs. Bare-Metal CUDA** – `modeling_holosphere_v3.py` executes an exact `FP32` Python reference loop for portable CPU/GPU verification; peak Ampere throughput requires compiling `kernels/*.cu` (`Apache-2.0` SPDX headers).

## **Citation**

```bibtex
@misc{moissanitelabs2026holospherev3,
  title={HoloSphere-V3 Unified 15M: Zero-Embedding A16-Quantized O(1)-State Hyperspherical Language Model},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Holosphere-v3-Unified-sm86-15M-mlabs}}
}
```

---
library_name: custom-cuda
license: apache-2.0
license_link: https://ai.google.dev/gemma/docs/gemma_4_license
pipeline_tag: text-generation
base_model:
  - google/gemma-4-E2B-it
language:
  - en
tags:
  - gemma
  - moissanite-labs
  - aletheia
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - cuda-sm86
  - zero-spill
  - gemma4
  - research-iteration
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Moissanite Quant Flagships</a> |
  <a href="https://github.com/Moissanite-Labs/gemma">GitHub</a> |
  <a href="https://ai.google.dev/gemma/docs/gemma_4_license">License</a>
  <br>
  <b>License</b>: <a href="https://ai.google.dev/gemma/docs/gemma_4_license">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Moissanite Gemma 1.0 is the flagship bare-metal inference engine for Gemma-4-E2B-it, a text-only export of the Gemma 4 instruction model, paired with a packed weight archive. It runs the model in C++20 and CUDA with no Python, PyTorch, `transformers` or `cuBLAS` at decode, and its logits match an FP32 PyTorch reference to `6.51e-5`. It is for people deploying this model on an Ampere GPU who want exact numerics and a fixed memory budget, not a training framework or a multimodal model. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop, using `2.33 GiB` at a 128K context. The honest trade-off: batched throughput is strong at `873.20 tok/s` (`B=16`), but single-stream `B=1` reaches only `135.02 tok/s`, below the pre-registered `150 tok/s` floor, because per-layer norm sync and low occupancy cap it.

| Quick read | Result |
| :--- | :--- |
| Size | `2,094,062,080 B` archive (`1.95 GiB`) |
| Built from | `google/gemma-4-E2B-it` (text decoder) |
| Hardware | One Ampere GPU, RTX 3080 Laptop, `2.33 GiB` at `128K` context |
| Runtime | C++20/CUDA only, no Python, PyTorch or cuBLAS at decode |
| Speed | `873.20 tok/s` at `B=16`, `135.02 tok/s` at `B=1` |
| Numeric parity | `6.51e-5` max logit error against FP32, `cos = 0.9999999999993` |
| WikiText-2 | `128.413` PPL with the tuned hub and loop |
| Power | `73.49 W` at `B=1`, `0.54624 J/tok` |
| License | Apache 2.0, inherited from gemma-4-E2B-it |

### What is new here, in simple terms

- **Exact integer-dot-product path**: activations are split into three limbs in base 128 and multiplied exactly, so results match the FP32 reference to `6.51e-5` instead of drifting as BF16 does.
- **Tensor Core batched path**: for batches of 16, the multiply runs on the GPU's matrix units in FP16 pairs.
- **Zero-spill 33-kernel engine**: every kernel fits in `48` registers or fewer with no spills to local memory.
- **Static arena**: `2.33 GiB` serves a 128K context with no dynamic allocation over `1,000` steps.
- **Cayley-Woodbury hub steering**: a small `8x8` inverse kept in `256 B` of constant memory steers the shared key/value hub at `1.89%` overhead.
- **Zero-KV recurrent loop**: layers `25..33` run a second time with no extra key/value cache and no extra weights.

Code and technical detail: [Moissanite-Labs/gemma](https://github.com/Moissanite-Labs/gemma) for the engine, packer and verifier.

**Moissanite Gemma 1.0** is the flagship **Anchor-Free Bare-Metal C++20/CUDA `sm_86` (Stage-2)** release of [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it), pairing a `33`-kernel zero-spill Ampere inference engine (`0 B` stack, `0` `LDL`/`STL`, `<= 48` registers) with the verified `[16, 11, 4]` Extended Hamming `A_16 Block-H4` (`4.5 bpw`, `g=32`) `.slgb` weight archive. At decode runtime it eliminates **100% of Python, PyTorch, `transformers`, `cuBLAS`, and sparse overflow anchors** while delivering exact `FP32` logit parity (`6.51e-5` max error at `B=1`, `cos = 0.9999999999993`) and **`873.20 tok/s` (`B=16`)** / **`135.02 tok/s` (`B=1`)** on an RTX 3080 Laptop GPU.

This release introduces five **key architectural and systems advances**:

* **Exact `FP32` Parity Without Sparse Anchors (`6.51e-5` / `cos = 0.9999999999993`)** – Replaces 8-bit activation truncation with an exact 3-limb radix-128 `dp4a22` path (`B=1`, `max_err = 6.509e-5`, `6/6` top-1 exact) and an FP16-pair `mma.sync.m16n8k16` Tensor Core path (`B=16`, `max_err = 1.125e-4`, `cos = 0.9999999999987`, `48/48` top-1 exact) against `FP32` `Gemma4ForCausalLM`, resolving `BF16` scale/KV drift (`1.349` max error in earlier `BF16` ablations).
* **Zero-Spill `sm_86` `33`-Kernel Engine (`0` `LDL`/`STL`)** – Compiles `33` specialized CUDA kernels under `nvcc -arch=sm_86 -O3 --Werror all-warnings` with **`<= 48` registers**, **`0 B` stack frame**, **`0 B` register spills**, **`0` `LDL`/`STL`** SASS instructions, `0`-ULP canonical `tree_reduce_128_sm86`, and inline `[16, 11, 4]` Hamming `SECDED` + `IRIS` telemetry (`3/3` SEC, `3/3` DED, `1/1` Trojan traps; `0` uninjected errors across `142,467,072` codewords).
* **`3.87x` Batched Throughput & Static `2.33 GiB @ 128K` Arena** – Vectorized `uint4` coalesced GEMV, fused `QKV` / `GeGLU+H_4+quant22`, and `mma.m16n8k16` lift `B=16` throughput from `225.81` to **`873.20 tok/s`** (`K=1`, `3.87x`) and `B=1` from `89.50` to **`135.02 tok/s`** (`1.51x`), fitting `128K` context in **`2,388.06 MiB` (`2.33 GiB`)** VRAM with **`0 B` dynamic allocation** over `1,000` steps, fail-closed `bos=2` enforcement, and **`0.802%` async PLE DMA stall**.
* **Hoisted `256 B` Cayley–Woodbury Hub Steering (`1.89%` Overhead)** – Keeps the `8x8` Cayley–Woodbury inverse (`wb_err = 1.192e-7`, `norm_drift = 2.299e-9`) in `256 B` constant memory to steer the `L10..L14` `20x shared_KV` hub at **`+1.89%` latency overhead** with zero writes to `L15..L34` KV caches (`60` dead KV tensors physically omitted).
* **`0 B`-KV `L25..L33` Recurrent Loop Synergy (`WT2 128.413`, `p = 9.999e-5`)** – Re-executes `L25..L33` (`K=2`, `44L` effective depth) with **`0 B` extra KV cache** and **`0 B` extra bulk weights**, contracting stably (`rho_hat = 0.0995` base / `0.1720` joint `H1`, `rho_cuda = 0.0005 << 0.6180`) and improving held-out WikiText-2, Countdown NLL, and GSM8K NLL both standalone and when composed with the [`ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs`](https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs) `L10..L14` hub weights.

## **Models Overview**

Every 16-element weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$ is rotated by an order-4 Walsh–Hadamard transform (`Block-H4`) and packed into `4`-bit two's-complement nibbles (`[-8, 7]`) at group size `g=32` (`16 B` packed codewords + `2 B` IEEE `FP16` scale = `4.5 bpw`). At load time, `gemma_bench_sm86` links strictly standard OS/CUDA runtime libraries (`0` Python/PyTorch/`transformers`/`cuBLAS` anchors) and enforces `bos_token_id = 2`, IEEE CRC-32 header checksums, and structural `0`-dead-KV validation before executing static-arena CUDA Graphs.

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (`35` text layers, `20` `KVSharing` upper layers, `vocab = 262,144`) |
| **Format & Engine** | Bare-metal `slgb-v1` archive + `33`-kernel `sm_86` C++20/CUDA engine (`<= 48` regs, `0 B` spill, `0` `LDL`/`STL`) |
| **Quantized Linear Coverage** | `276` live `A_16 Block-H4` (`g=32`, `4.5 bpw`) linears (`1,055,711,232 B`); `60` dead `L15..34` `(k_proj, v_proj, k_norm)` tensors omitted (`18,880,512` params) |
| **Error-Correcting Code** | Extended Hamming `[16, 11, 4]` `SECDED` (`0x11111111` LSB plane; `0` syndrome errors across `142,467,072` verified 64-bit words) |
| **Archive Breakdown (`gemma4_formb_g32.slgb`)** | `2,094,062,080 B` (`1.95 GiB` / `2.09 GB`): `276` linears (`1.056 GB`) + `BF16` `embed_tokens` (`805.3 MB`) + `4.5 bpw` `lm_head` shadow (`226.5 MB`) + `262` `FP32` norms/scalars (`1.14 MB`) + `U-4` slot (`5.39 MB`) |
| **Static Runtime Memory Envelope** | `2,388.06 MiB` (`2.33 GiB`) live VRAM @ `128K` context (`0 B` dynamic VRAM/heap allocation over `1,000` steps) |
| **Verified `.slgb` SHA-256** | `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` |

## **Benchmark Results & Pareto Evaluations**

### **1. Numeric Parity vs. `FP32` `Gemma4ForCausalLM` (Real `gemma-4-E2B-it` Form B Weights)**

| Inference Path | Reference | Max Logit Error | Mean Logit Error | Cosine Similarity | Top-1 Exact |
| :--- | :--- | :---: | :---: | :---: | :---: |
| Stage-1 `BF16` Reference Ablation | `transformers` `BF16` | `1.349` | `1.845e-1` | `0.9997625354841` | `6/6` |
| **`B=1` `dp4a22` (`4.5 bpw` `lm_head`)** | `transformers` `FP32` | **`6.509e-5`** | **`1.173e-5`** | **`0.9999999999993`** | **`6/6`** |
| **`B=1` `dp4a22` (`BF16` `lm_head`)** | `transformers` `FP32` | **`6.104e-5`** | **`1.172e-5`** | **`0.9999999999993`** | **`6/6`** |
| **`B=16` `mma.m16n8k16` (`4.5 bpw`)** | `transformers` `FP32` | **`1.125e-4`** | **`2.636e-5`** | **`0.9999999999987`** | **`48/48`** |

### **2. Live RTX 3080 (`sm_86`) CUDA Graph Throughput (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)**

All CUDA Graph timings were measured on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` whose measured live device-to-device `cudaMemcpy` stream ceiling is **`357.78 GB/s`** (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`).

| Batch | Depth (`K`) | `lm_head` Mode | Context (`T`) | Latency (`ms`) | Throughput (`tok/s`) | Bandwidth / Speedup vs. Stage-1 |
| :---: | :---: | :--- | :---: | :---: | :---: | :--- |
| `B=1` | `K=1` (`35L`) | `4.5 bpw` shadow | `128` | `7.406` | **`135.02`** | `173.12 GB/s` (`1.51x` vs `89.50`) |
| `B=1` | `K=1` (`35L`) | `BF16` tied | `128` | `8.991` | `111.23` | `206.99 GB/s` (`1.24x` vs `89.50`) |
| `B=1` | `K=1` (`35L`) | `4.5 bpw` shadow | `1024` | `8.773` | `113.98` | `—` |
| `B=1` | `K=2` (`44L`) | `4.5 bpw` shadow | `128` | `9.421` | `106.15` | `0 B` extra KV |
| `B=1` | `K=2` (`44L`) | `BF16` tied | `128` | `10.929` | `91.50` | `0 B` extra KV |
| `B=16` | `K=1` (`35L`) | `4.5 bpw` shadow | `128` | `18.324` | **`873.20`** | **`3.87x`** vs `225.81` |
| `B=16` | `K=1` (`35L`) | `BF16` tied | `128` | `19.861` | **`805.62`** | **`3.83x`** vs `210.42` |
| `B=16` | `K=2` (`44L`) | `4.5 bpw` shadow | `128` | `22.882` | **`699.23`** | **`3.99x`** vs `175.29` (`0 B` extra KV) |

### **3. Joint `0 B`-KV `L25..L33` `K=2` Loop & `L10..L14` Hub Synergy**

Evaluated across disjoint held-out WikiText-2 (`16x256`), Countdown (`128` items), and out-of-distribution GSM8K (`64` items) splits (`10,000`-resample paired permutation $p$-values and 95% bootstrap confidence intervals; calibrated strictly on train splits with validation perplexity and Riccati contraction guards):

| Configuration / Arm | `WT2_test` PPL (NLL) | `Countdown_test` NLL (`Acc`) | `GSM8K_OOD` NLL (`Acc`) | Contraction & Overhead |
| :--- | :---: | :---: | :---: | :--- |
| Base Form B (`K=1`, `35L`) | `213.835` (`5.3652`) | `0.8064` (`10.94%`) | `2.4800` (`15.63%`) | `—` |
| Base Form B + `L25..33` `K=2` (`44L`) | `198.273` (`5.2896`, **`-0.0756`**, `p=9.999e-5`) | `0.7473` (`-0.0592`, `p=9.999e-5`, `10.16%`) | `2.2982` (`-0.1818`, `p=9.999e-5`, `18.75%`) | `rho_hat = 0.0995`, `s_p = 0.0094`, `0 B` KV |
| `H1` Form A Hub (`K=1`, `35L`) | `140.702` (`4.9466`) | `0.8116` (`13.28%`) | `3.5995` (`34.38%`) | `L10..14` `shared_KV` hub anchor |
| `H1` Hub + `L25..33` `K=2` (Zero-Shot) | `131.083` | `0.7640` (`10.16%`) | `3.3804` (`29.69%`) | Zero-shot base controller transfer |
| **`H1` Hub + `L25..33` `K=2` (Tuned)** | **`128.413`** (`4.8553`, **`-0.0914`**, `p=9.999e-5`) | **`0.7672`** (`-0.0444`, `p=9.999e-5`, `11.72%`) | **`3.3436`** (**`-0.2559`**, `p=9.999e-5`, `29.69%`) | `rho_hat = 0.1720`, `rho_cuda = 0.0005`, `0 B` KV |

*(Paired `H1+U4 K=2` vs. `Base K=2` WikiText-2 NLL improvement: `-0.4344` nats, 95% CI `[-0.5360, -0.3434]`, `p = 9.999e-5`.)*

### **Energy Efficiency & Power Profile**

Measured live on an `NVIDIA GeForce RTX 3080 Laptop GPU (8,192 MiB, sm_86)` as sole GPU occupant using `100 Hz` (`10 ms`) NVML INA3221 rail trapezoidal integration (`nvmlDeviceGetPowerUsage`), concurrently cross-checked with `100 ms` `nvidia-smi` sampling and `nvmlDeviceGetTotalEnergyConsumption` (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`, `0` SECDED/IRIS trips across all runs):

| Hardware Target | Workload / Regime | Avg Power (`W`) | Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Thermal (`start -> peak °C`) | Clock (`MHz`) |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=1` CUDA Graph (`g=32`, `800` tok, `134.60 tok/s`) | **`73.49`** | `79.84` | **`0.54624`** | **`1.8307`** | `0.1214` | `62 -> 70 °C` | `1612` |
| `RTX 3080 Laptop (sm_86)` | `B=1, K=2` CUDA Graph (`g=32`, `600` tok, `106.29 tok/s`) | **`79.80`** | `79.92` | **`0.75201`** | **`1.3298`** | `0.1253` | `70 -> 71 °C` | `1615` |
| `RTX 3080 Laptop (sm_86)` | `B=16, K=1` CUDA Graph (`g=32`, `5,120` tok, `869.32 tok/s`) | **`79.87`** | `80.02` | **`0.09192`** | **`10.8793`** | `0.1307` | `71 -> 72 °C` | `1389` |
| `RTX 3080 Laptop (sm_86)` | `B=16, K=2` CUDA Graph (`g=32`, `4,096` tok, `694.43 tok/s`) | **`79.90`** | `80.11` | **`0.11509`** | **`8.6891`** | `0.1309` | `72 -> 72 °C` | `1387` |

*(GA104M counter note: `nvmlDeviceGetTotalEnergyConsumption` exhibits persistent idle/offset counter drift relative to the INA3221 hardware rail on this GPU; raw counter readings are logged in the verification receipt alongside the `100 Hz` INA3221 rail figures matched within `<= 0.95 W` by `nvidia-smi`.)*

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Standard NVML telemetry schema fields logged for flagship verification receipts: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`.)*

## **Getting Started**

Requires only standard GNU/C++20 (`g++`), Python 3 (`stdlib` only for verification/packing), and NVIDIA CUDA Toolkit (`nvcc` targeting `sm_86`) — **zero Python, PyTorch, `transformers`, or `cuBLAS` runtime dependencies**.

```bash
hf download ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs --local-dir ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs
cd ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs

# 1. Verify bundle checksums & 100% [16, 11, 4] SECDED syndromes across gemma4_formb_g32.slgb
sha256sum -c SHA256SUMS
python3 -B tools/pack_*.py verify ./gemma4_formb_g32.slgb

# 2. Compile bare-metal sm_86 Stage-2 CUDA kernels, audit SASS (0 spill / 0 LDL / 0 STL / <=48 regs), & run CPU selftest
make compile-cuda && make audit-sass
CUDA_VISIBLE_DEVICES="" /tmp/gemma_build/gemma_bench_sm86 --cpu-selftest

# 3. Run GPU hardware selftest & live CUDA Graph benchmark on the packed .slgb archive
/tmp/gemma_build/gemma_bench_sm86 --selftest-gpu
/tmp/gemma_build/gemma_bench_sm86 --run-slgb ./gemma4_formb_g32.slgb --bench-all
make clean
```

<details>
<summary>Re-Packing `.slgb` from Upstream `google/gemma-4-E2B-it` Safetensors (< 250 MiB CPU RAM)</summary>

```bash
# Pure-CPU streaming packer (< 250 MiB RAM, zero PyTorch / GPU dependencies)
python3 -B tools/pack_*.py pack \
  --safetensors /path/to/google_gemma4_e2b_it/model.safetensors \
  --out ./gemma4_formb_g32.slgb
python3 -B tools/pack_*.py verify ./gemma4_formb_g32.slgb
```

</details>

<details>
<summary>Tokenization Grounding & Per-Layer Embeddings (`PLE`) Streaming</summary>

* Always prepend `bos_token_id = 2` explicitly; omitting `bos=2` collapses WikiText-2 first-chunk NLL (`11.2901 -> 4.6075` nats).
* `gemma4_formb_g32.slgb` omits the untouched `4,697,620,480 B` (`4.375 GiB`) `BF16` `embed_tokens_per_layer.weight` table to avoid duplicating `google/gemma-4-E2B-it`. Pass `--ple-tok-bin <pre_sliced_ple.bin>` when evaluating full-context logits with external PLE slices (`17,920 B/tok`).

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Moissanite Gemma Engine** | **Moissanite Gemma** | Stage-2 `33`-kernel bare-metal `sm_86` engine, `.slgb` binary packer/verifier, & tests | [`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization & lattice toolkit | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA/PTX & Intel `AVX-512` VBMI/VNNI inference kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` & `AVX-512` kernels | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & `.sys` hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Honest `B=1` Single-Token Bandwidth Disclosure** – While batched `B=16` Tensor Core `mma` cleared all throughput gates (`873.20 / 805.62 / 699.23 tok/s`, `3.87x` over Stage-1), single-stream `B=1` with canonical `0`-ULP 128-lane barrier tree reduction reached `135.02 / 111.23 / 106.15 / 91.50 tok/s` (`173.12–206.99 GB/s`, below the strict pre-registered `150 / 122 / 120 / 98 tok/s` `B=1` floor; an earlier non-canonical parallel-stage variant reached `145.79 tok/s`). Serial per-layer norm synchronization and small-matrix occupancy cap `B=1` below the `357.78 GB/s` D2D stream peak.
* **Packed `.slgb` Archive vs. Joint `H1` / `K=2` Verification Scope** – `gemma4_formb_g32.slgb` packs the full `g=32` `A_16 Block-H4` base of `google/gemma-4-E2B-it` (`0` SECDED errors, IEEE CRC-32 `flags=3`) with the `U-4` loop slot zero-initialized to exact `K=1` identity (`wf=0, wg=0, mq=0`). The `K=2` loop contraction and joint `H1 × L25..L33` reasoning NLL/accuracy evaluations (`WT2 128.413`, `GSM8K -0.2559` nats) were measured in the Stage-2 verification suite using calibrated `r=16` controllers (`0 B` extra KV); downstream generation accuracy (`Countdown` `11.72%`, `GSM8K` `29.69%`) reflects teacher-forced NLL optimization tradeoffs rather than pass@1 saturation.
* **SECDED Protection Plane & Text-Only Scope** – Extended Hamming `[16, 11, 4]` protects the `A_16` LSB parity plane (`0x11111111`), while multi-bit integrity of the full archive is enforced via `SHA256SUMS`. Vision and audio towers from `google/gemma-4-E2B-it` are omitted from `.slgb` (text decoder only).
* **Hardware & Telemetry Provenance** – All GPU timings and energy profiles carry `provenance_tag = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (`NVIDIA GeForce RTX 3080 Laptop GPU`, `80W` class; laptop thermal/power limits are uncontrolled).
* **License Inheritance** – Inherited **Apache License 2.0** from [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (`https://ai.google.dev/gemma/docs/gemma_4_license`; full text in [`LICENSE`](LICENSE), attribution in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026gemma1,
  title={Moissanite Gemma 1.0: Anchor-Free Bare-Metal Ampere Inference for Gemma-4-E2B},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs}}
}
```

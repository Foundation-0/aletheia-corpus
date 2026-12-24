---
license: apache-2.0
license_link: https://huggingface.co/google/gemma-4-E2B-it/blob/main/LICENSE
library_name: custom-cuda
base_model:
  - google/gemma-4-E2B-it
pipeline_tag: text-generation
language:
  - en
tags:
  - aletheia
  - gemma
  - moissanite-labs
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - cuda-sm86
  - zero-spill
  - gemma4
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/gemma">GitHub</a> |
  <a href="https://huggingface.co/google/gemma-4-E2B-it/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/google/gemma-4-E2B-it/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs

## In plain words

Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs is a bare-metal inference engine and weight archive for Gemma-4-E2B-it, written in C++20 and CUDA. At decode time it uses no Python, PyTorch, `transformers` or `cuBLAS`, only the system runtime, so the whole text model runs from one fixed allocation of GPU memory. It is for people who need minimal dependencies and predictable memory on an Ampere GPU, and it is not for vision or audio, since only the text decoder is packed. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop, inside a static `2.68 GiB` arena that covers a 128K context with no dynamic allocation. The honest trade-off: the zero-spill kernels and error checks all pass, but `B=1` decode reaches `89.50 tok/s` against a `190 tok/s` target (scalar memory loads are the cause), while `B=16` reaches `225.81 tok/s`.

| Quick read | Result |
| :--- | :--- |
| Size | `2,094,062,080 B` archive, `4,647,449,891` checkpoint text params |
| Built from | `google/gemma-4-E2B-it` (text only) |
| Hardware | One Ampere GPU, RTX 3080 Laptop, `2.68 GiB` static arena |
| Runtime | C++20/CUDA only, no Python, PyTorch or cuBLAS at decode |
| Speed | `89.50 tok/s` at `B=1`, `225.81 tok/s` at `B=16` (below the `190` target at `B=1`) |
| WikiText-2 NLL | `5.202459` with the `K=2` loop against `5.410329` at `K=1` |
| Countdown NLL | `1.195397` against `1.376065` (`p=9.999e-05`) |
| Numeric parity | `max_abs=0.8598` against the Torch Form B (Stage-1 gap, not the `1e-3` target) |
| License | Apache 2.0, inherited from gemma-4-E2B-it |

### What is new here, in simple terms

- **Zero-anchor bare-metal runtime**: the binary links only system libraries, with no Python or PyTorch at decode, like running an appliance straight from the wall instead of through several adapters.
- **Zero-spill kernels**: all `20` kernels keep their working values in registers with no spills to slow local memory.
- **Static 128K arena**: a single fixed allocation serves the whole run, so nothing is allocated or freed mid-generation and memory cannot fragment.
- **Error-correcting weights with canaries**: the weight code carries a single-error-correcting code, and deliberate fault injection proves that errors are caught.
- **Zero-KV recurrent loop**: layers `25..33` run a second time with no extra key/value cache and no extra bulk weights, like re-reading a chapter with the same bookmark.
- **Async embedding streaming**: the `4.375 GiB` per-layer embedding table stays in CPU memory and streams to the GPU while it works, hiding the transfer.

Code and technical detail: [Moissanite-Labs/gemma](https://github.com/Moissanite-Labs/gemma) for the bare-metal engine and archive tools.

**Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs** is the **Anchor-Free Bare-Metal C++20/CUDA `sm_86` (`Form B`)** architecture, binary `.slgb` weight archive, and zero-spill kernel suite for [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it). Eliminating **100% of Python, PyTorch, `transformers`, `cuBLAS`, and Form-A CSR anchors** at decode runtime, it packs the full text model into a static `2,744.94 MiB` (`2.68 GiB`) `128K`-context GPU arena with zero dynamic allocations. *(Standard-stack PyTorch sibling that loads with `transformers` `from_pretrained`: [`ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs`](https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-ZeroBackpropES-mlabs).)*

This bare-metal release delivers the following **kernel, memory, and recurrent-depth innovations**:

* **Zero-Anchor Bare-Metal `sm_86` Kernel Suite** – `gemma_bench_sm86` links dynamically only against system runtime libraries (`linux-vdso.so.1`, `libstdc++.so.6`, `libm.so.6`, `libgcc_s.so.1`, `libc.so.6`, `/lib64/ld-linux-x86-64.so.2`). All `20/20` kernels compile cleanly under `nvcc -arch=sm_86 -O3 --Werror all-warnings` with **`max_registers = 48`**, **`0 B` stack**, **`0 B` spill loads/stores**, and **`0` `LDL`/`STL`** SASS instructions.
* **`0`-ULP Reductions, `1-LOP3 + 5-POPC` SECDED & Fault-Injection Canaries** – `tree_reduce_128_sm86` delivers **`0`-ULP** reduction parity; `[16, 11, 4]` SECDED protects the `A_16` LSB parity plane (`0x11111111`; bits `1–3` store uncoded quotient bits); `HoloSphereRazorCanary64` passes `3/3` LSB SEC repairs (`err=0.0`), `3/3` LSB DED traps, and `1/1` fault-injection canary traps (`0` uninjected runtime DEDs); hoisted `256 B` constant-memory `c_wb_inv_256b` `8x8` Cayley–Woodbury steering achieves `3.672e-9` norm drift (`+13.11%` AB/BA overhead: `65.13 -> 73.67 us` at `D=1536`).
* **Static `0 B`-Alloc `128K` Arena, `bos=2` Gate & Async PLE DMA** – `gemma4_formb_g32.slgb` (`2,094,062,080 B`, IEEE CRC-32 header `flags=3`) packs `276` live `A_16 Block-H4` linears (`g=32`, `4.5 bpw`, `1,055,711,232 B`, omitting `60` dead `L15..34` KV tensors), `BF16` `embed_tokens` (`805,306,368 B`), `4.5 bpw` `lm_head` shadow (`226,492,416 B`), `262` `FP32` norm/scalars (`285,987` params = `1,143,948 B`), and `5,391,360 B` `U-4` loop controllers. `kArena128K` fits in `2,744.94 MiB` (`<= 3,072 MiB`) with `0 B` dynamic VRAM/heap allocation over `1,000` decode steps, fail-closed `bos=2` + `< 262,144` vocab checking (`WT2_test[0]` `11.2901 -> 4.6075` nats), and `+0.01%` DMA stall (`11.1712 -> 11.1729 ms`) overlapping `17,920 B/tok` pinned PLE H2D transfers.
* **`L10..L14` `shared_KV` Hub Steering & `0 B`-KV `L25..L33` Recurrent Loop (`44L`/`53L`)** – `L10..L14` Cayley–Woodbury hub steering preserves row norms (`1.308e-9` CUDA / `2.058e-7` Torch, `+0.19%` latency `11.180 -> 11.201 ms`, `WT2_test -0.038026` nats) with `0` KV bytes written in `L15..34`. `U-4` `L25..L33` (`r=16` `BF16` controllers, `2,695,680` params = `5.14 MiB`) adds `0 B` KV cache (`K=1` diff `= 0.0`) and contracts stably ($\hat{\rho} = 0.1062$ CUDA / `0.1228` Torch `<< 0.6180`).

## **Models Overview**

| Property | Specification |
| :--- | :--- |
| **Architecture & Format** | Bare-metal C++20 / CUDA `sm_86` (`gemma4_formb_g32.slgb`, `g=32`, `4.5 bpw`, CRC-32 `flags=3`) |
| **Base Model** | [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (`4,647,449,891` total checkpoint text params) |
| **Packed Linear & Header Store** | `276` live `A_16 Block-H4` linears + `4.5 bpw` `lm_head` shadow (`142,467,072` codewords, `71,233,536` scales) |
| **Dead Tensor Pruning** | `60` unused `L15..34` `(k_proj, v_proj, k_norm)` tensors physically omitted (`18,880,512` params saved) |
| **SECDED Verification** | `0` syndrome errors across `142,467,072` codewords (`gemma4_formb_g32.slgb`: `2,094,062,080 B`) |
| **Static `128K` Context Arena** | `2,744.94 MiB` (`2.68 GiB`) static GPU allocation (`0 B` dynamic alloc over `1,000+` decode steps) |
| **`gemma4_formb_g32.slgb` SHA-256** | `111a672f1d52ba835b67e08daf1ab12de950ee3f909d6c7906c7292d22e48929` |

## **Benchmark Results & Pareto Evaluations**

### 1. Live `0 B`-KV `L25..L33` Recurrent Loop (`U-4` `K=1 -> K=2`) Evaluation

Measured in calibrated Stage-1 Torch/CUDA evaluation (note: the distributed `.slgb` binary ships with the `U-4` controller slot initialized to exact `K=1` identity `wf=0, wg=0, mq=0` — yielding `h_out = h_in` on `K=2` until calibrated controllers are loaded — and Countdown/GSM8K evaluations ran in the Stage-1 PyTorch harness):

| Benchmark | `K=1` (`35L`) | `K=2` (`44L`, `0 B` extra KV) | `K=3` (`53L`) | Delta & Statistical Significance (`K=1 -> K=2`) |
| :--- | :---: | :---: | :---: | :--- |
| **`WT2_test` (`16 x 256`) NLL (Torch)** | `5.410329` | **`5.202459`** | `5.199883` | **`-0.207870` nats** (`rho_hat = 0.1228 << 0.6180`) |
| **`WT2_test` (`16 x 256`) NLL (CUDA)** | `5.412680` | **`5.205190`** | `5.217070` | **`-0.207490` nats** (`rho_hat = 0.1062 << 0.6180`) |
| **`Countdown_test` (`128`)** | `1.376065` | **`1.195397`** | — | **`+0.180667` nats**, 95% CI `[+0.163776, +0.197342]`, **`p=9.999e-05`** |
| **`GSM8K_OOD` (`64`)** | `1.779174` | **`1.620899`** | — | **`+0.158275` nats**, 95% CI `[+0.139919, +0.177410]`, **`p=9.999e-05`** |

### 2. Live RTX 3080 (`sm_86`) CUDA Graph Decode Throughput

| Batch | Depth (`K`) | `lm_head` Mode | Median (`ms/step`) | p95 (`ms/step`) | Throughput (`tok/s`) |
| :---: | :---: | :--- | :---: | :---: | :---: |
| `B=1` | `K=1` (`35L`) | `4.5bpw_shadow` | `11.173` | `11.184` | **`89.50`** |
| `B=1` | `K=1` (`35L`) | `bf16_tied` | `12.729` | `12.789` | `78.56` |
| `B=1` | `K=2` (`44L`) | `4.5bpw_shadow` | `17.105` | `17.119` | **`58.46`** |
| `B=1` | `K=2` (`44L`) | `bf16_tied` | `18.656` | `18.669` | `53.60` |
| `B=1` | `K=3` (`53L`) | `4.5bpw_shadow` | `23.036` | `23.053` | **`43.41`** |
| `B=1` | `K=3` (`53L`) | `bf16_tied` | `24.588` | `24.603` | `40.67` |
| `B=16` | `K=1` (`35L`) | `4.5bpw_shadow` | `70.855` | `71.761` | **`225.81`** |
| `B=16` | `K=1` (`35L`) | `bf16_tied` | `76.040` | `76.618` | `210.41` |
| `B=16` | `K=2` (`44L`) | `4.5bpw_shadow` | `91.279` | `91.691` | **`175.29`** |
| `B=16` | `K=2` (`44L`) | `bf16_tied` | `96.270` | `96.536` | `166.20` |
| `B=16` | `K=3` (`53L`) | `4.5bpw_shadow` | `110.836` | `111.828` | **`144.36`** |
| `B=16` | `K=3` (`53L`) | `bf16_tied` | `116.292` | `116.563` | `137.59` |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Regime | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `NVIDIA GeForce RTX 3080 Laptop GPU (sm_86, 80 W class)` | CUDA Graph `B=1`/`B=16` Bare-Metal Decode (`89.50` / `225.81 tok/s`) | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (`NVML` telemetry absent in Stage-1 bare-metal receipt; uncontrolled single-laptop run) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

```bash
hf download ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs --local-dir ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs
cd ./Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs

# 1. Verify bundle checksums & 100% [16, 11, 4] SECDED syndromes across gemma4_formb_g32.slgb
sha256sum -c SHA256SUMS
python3 -B tools/pack_*.py verify ./gemma4_formb_g32.slgb

# 2. Compile bare-metal sm_86 CUDA kernels & verify 0 B stack/spill + 0 LDL/STL in SASS
make compile-cuda && make audit-sass && make clean
# (Run `make test-cpu && make clean` on the weight-free source repo Moissanite-Labs/gemma)
```

<details>
<summary>Streaming Per-Layer Embeddings (`PLE`) Runtime Flag</summary>

`gemma4_formb_g32.slgb` omits the `4,697,620,480 B` (`4.375 GiB`) untouched `BF16` `embed_tokens_per_layer.weight` matrix to avoid duplicating `google/gemma-4-E2B-it`. Pass `--ple-safetensors /path/to/google_gemma4_e2b_it/model.safetensors --ple-offset 1422298392` when invoking `gemma_bench_sm86`.

</details>

## **Custom Infrastructure Stack & Source Repositories**

| Stack Layer | Component | Role in Moissanite Gemma Form B | Public Repository |
| :--- | :--- | :--- | :--- |
| **Moissanite Gemma Engine** | **Moissanite Gemma** | Bare-metal `sm_86` kernels, `.slgb` binary packer/verifier, & architecture receipts | [`Moissanite-Labs/gemma`](https://github.com/Moissanite-Labs/gemma) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` & Intel `AVX-512` primitives | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` PTX & `AVX-512` | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology & fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation & Rollback** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, fail-closed verification gates, & leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Stage-1 Parity & Speed Optimization Scope** – While zero-spill compilation (`0` stack/spills, `0`-ULP reductions, `0` SECDED errors) and `0 B`-KV loop contraction (`rho_hat = 0.1062` CUDA / `0.1228` Torch, `p=9.999e-05` CD/GSM8K gain) cleared every gate cleanly, this first-generation bare-metal release encountered two honest performance/precision gaps relative to pre-registered thresholds: (1) Stage-1 numerical parity measured `max_abs=0.8598` vs Torch Form B and `5.1771` vs Form A baseline due to Stage-1 8-bit activation quantization (`g=32` vs `g=128`), exceeding `<= 1e-3`; and (2) `B=1` decode throughput (`89.50` / `58.46 tok/s`) fell below the `190` / `155 tok/s` target due to scalar `__ldg` GEMV memory loads. Follow-up kernel optimizations (3-limb radix-128 exact `dp4a`, vectorized `uint4` coalesced GEMV, and Tensor Core `mma.m16n8k16` batched `B=16`) target closing both gaps.
* **Packed `.slgb` Checkpoint Initialization Scope** – `gemma4_formb_g32.slgb` packs the full `g=32` `A_16 Block-H4` quantized base of `google/gemma-4-E2B-it` (`0` SECDED errors across `142,467,072` codewords, IEEE CRC-32 header + exact descriptor/size checks via `slgb_cpu_worker --verify`) with the `U-4` `L25..L33` loop controller slot zero-initialized to exact `K=1` identity (`wf=0, wg=0, mq=0`), preserving `h_out = h_in` on `K=2` until calibrated controllers are loaded.
* **Architecture Parameter & Stop-Token Errata vs Bundled Design Notes** – Bundled `docs/` and `kernels/gemma_kernels_sm86.cu` (`5ee2e547...`) are preserved byte-identical to their verified release snapshot (`b7410d0c...`): exact verified tensor counts are `262` `FP32` norm/scalar tensors (`285,987` params; `247` in the architecture note omitted `15` `k_norm` vectors), `4,647,449,891` total checkpoint text params, Partition 7 = `19.28 MiB`, `2,744.94 MiB = 2.68 GiB @ 128K`, `[16, 11, 4]` Hamming covers the `A_16` LSB parity plane (`0x11111111`), and `gemma_bench_sm86` checks host fault-canary watchdogs, token `< 262,144`, `pos < t_max`, and PLE safetensors header offsets. `generation_config.json` lists `[1, 106, 50]` while `.slgb` stores `{1, 106}`.
* **License Inheritance** – Inherited **Apache License 2.0** from [`google/gemma-4-E2B-it`](https://huggingface.co/google/gemma-4-E2B-it) (full text in [`LICENSE`](LICENSE), attribution in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026gemmaformb,
  title={Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs: Anchor-Free Bare-Metal sm_86 Gemma-4-E2B Engine},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-Native-mlabs}}
}
```

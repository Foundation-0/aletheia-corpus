---
license: apache-2.0
license_link: https://huggingface.co/HuggingFaceTB/SmolLM2-360M/blob/main/LICENSE
base_model:
  - HuggingFaceTB/SmolLM2-360M
library_name: transformers
pipeline_tag: text-generation
language:
  - en
tags:
  - moissanite-labs
  - aletheia
  - lattice-quantization
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - quantization
  - pytorch
  - safetensors
  - zero-calibration
  - research-iteration
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/HuggingFaceTB/SmolLM2-360M/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/HuggingFaceTB/SmolLM2-360M/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

SmolLM2-360M Moissanite Quant is a compressed copy of SmolLM2-360M, a small English text-generation model, that keeps the same kind of next-token predictions at a fraction of the storage. It quantises 224 linear layers into a 16-dimensional integer lattice guarded by an error-correcting code, averaging 5.4037 bits per weight instead of 16. It is meant for research evaluation and quantized inference through Hugging Face transformers, not for production chat, and its general abilities are those of the 360M base model. No custom CUDA compilation is needed to run it; the bundled PTX and AVX-512 kernels are reference implementations for Ampere GPUs and Intel CPUs. It was calibrated with zero real text, only uniform random token IDs, so no calibration corpus is required. The honest trade-off is a small quality loss: WikiText-2 perplexity is 17.178503 against 16.394834 for the unquantized model, with 86.4971% top-1 agreement.

| Quick read | Result |
| :--- | :--- |
| What it is | A 4.5 bpw compressed copy of SmolLM2-360M for text generation |
| Checkpoint size | 292.9 MiB (307,134,746 bytes) |
| Compression | 2.9609x on quantised weights, 2.3561x total |
| Effective bitwidth | 5.4037 bpw over 224 quantised layers |
| Calibration | None: uniform random token IDs only |
| WikiText-2 quality | PPL 17.178503 vs 16.394834 BF16, 86.4971% top-1 agreement |
| Code quality (CPython) | PPL 5.316584 vs 5.044993 BF16, 90.0685% top-1 agreement |
| Runs on | Standard transformers on CPU or CUDA; reference Ampere sm_86 PTX kernels |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Adaptive per-layer routing.** Each layer gets one bit that chooses between two packing schemes, A_16 with a block Hadamard rotation (97 layers) or A_16 axis-wise (127 layers), instead of applying one scheme everywhere. It is like giving each shelf its own storage method after checking which one fits.
- **Zero-text calibration.** The routing choices are made using only uniform random token IDs, with no natural-language calibration text, so there is no calibration corpus to collect, leak or mismatch.
- **Lattice quantization with an error-correcting code.** Each group of 16 weights is snapped to a 16-dimensional integer lattice called A_16, and the 11 free bits are stored with an Extended Hamming [16,11,4] code whose parity coordinates are rebuilt on read (qham11, 0.6875 bpw). It is like writing a number as a coarse part plus a checksum that lets the reader rebuild the fine part.
- **Lossless archive packing.** Quotients use the smallest byte width that fits (2, 3 or 4 bits), rare outliers go into a sparse row and column list, and block scales are kept as exact IEEE-754 bit patterns so no mantissa is truncated.
- **Zero-spill Ampere kernels.** Companion GEMV kernels for Ampere sm_86 run in 20 to 40 registers with no spill to local memory, reaching 324.1 to 325.8 GB/s. Think of a small set of hands that never has to set anything down.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization format, packing and verification tools.

A **zero-text (`0` real calibration text — uniform random token IDs only)** adaptive `1`-bit/layer quantization of [`HuggingFaceTB/SmolLM2-360M`](https://huggingface.co/HuggingFaceTB/SmolLM2-360M) that dynamically routes `97` layers to **`A_16 Block-H4`** and `127` layers to **`A_16` axis-wise** (`g=32`, `use_colscale=False`).

This release introduces the following **key architectural and empirical highlights**:

* **Zero-Text 1-Bit Adaptive Router** – Requires zero natural-language calibration text, choosing `A_16 Block-H4` (`97` layers) vs `A_16` axis-wise (`127` layers) cleanly (`1` routing bit/layer) and eliminating permutation gathers.
* **Beats Both `A_16` Axis and `E_8 + H_8` Across Splits** – Delivers `-5.47%` lower WikiText-2 KL (`0.061608` vs `0.065173` axis; `-13.98%` vs `0.071621` `E_8 + H_8`) and `-7.69%` lower CPython KL (`0.052364` vs `0.056725`).
* **Zero-Spill Ampere `sm_86` PTX Microkernels** – Companion `4.5 bpw` PTX GEMV kernels (`20–40` regs, `0 B` spill) achieve `324.1–325.8 GB/s` (`90.6–91.1%` STREAM Triad) at `24.09–36.75 W` NVML on `2048x11008` `down_proj`.

## **Models Overview**

Every quantized weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ is algebraically encoded via Extended Hamming `[16, 11, 4]` systematic bits (`qham11`, `0.6875 bpw` reconstructing the 5 parity coordinates `{0, 1, 2, 4, 8}`), minimum-byte packed quotients (`qquot`, `k_bits in {2, 3, 4}`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and exact IEEE-754 integer bit patterns for block scales (`scales_fp16_bits`, `colscale_fp32_bits`) immune to BF16 mantissa truncation. Embeddings, `lm_head`, RMSNorm weights, and biases remain in untouched `bfloat16`.

| Property | Specification |
| :--- | :--- |
| **Base Model & Architecture** | [`HuggingFaceTB/SmolLM2-360M`](https://huggingface.co/HuggingFaceTB/SmolLM2-360M) (`llama`, `tie_word_embeddings=True`) |
| **Format & Recipe** | `A16-HF-v1` (`A16_AdaptZeroCal_1bit`, group size `g=32`, target `4.5 bpw`) |
| **Quantized Linear Layers** | `224` layers (`314,572,800` weights; Adaptive per-layer minimum-byte quotient packing) |
| **Rotation & Permutation** | 1-bit adaptive routing (`97` `A_16 Block-H4` + `127` `A_16` axis layers; `0` permutations, `use_colscale=False`) |
| **Effective Quantized Bitwidth** | `5.4037 bpw` (`2.9609x` quantized / `2.3561x` total vs BF16) |
| **SECDED Verification** | `0` syndrome errors across `19,660,800` `A_16` blocks (`max_abs_roundtrip_diff=0.0`) |
| **Checkpoint Footprint** | `307,134,746` B (`292.9 MiB`, `model.safetensors`) |
| **Calibration Protocol** | Zero-text (uniform random token IDs only; `A16_AdaptZeroCal_1bit`) |
| **`model.safetensors` SHA-256** | `127403f69eb510b8686c75c82823c401a180c74098d06ad0f8577c27017a9a80` |

## **Benchmark Results & Pareto Evaluations**

All quantized perplexity and token-distribution divergence metrics below are measured directly against the untouched `HuggingFaceTB/SmolLM2-360M` BF16 reference under identical evaluation splits:

| Evaluation Metric | BF16 Reference | This Release | Comparison vs Prior Baselines |
| :--- | :---: | :---: | :--- |
| **WikiText-2 Validation PPL** | `16.394834` | **`17.178503`** | `0.061608` KL (`-5.47%` vs `A_16` axis, `-13.98%` vs `E_8 + H_8`) |
| **WikiText-2 Top-1 Agreement** | `100.0%` | **`86.4971%`** | Zero natural-language calibration text used (`g=32`) |
| **CPython Held-Out PPL** | `5.044993` | **`5.316584`** | `0.052364` KL (`-7.69%` vs `A_16` axis, `-7.80%` vs `E_8 + H_8`) |
| **CPython Top-1 Agreement** | `100.0%` | **`90.0685%`** | `292.9 MiB` checkpoint (`2.9609x` quant compression) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Telemetry Scope | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop GPU` (`sm_86`) | PTX `down_proj` `2048x11008` (`a16_axis`) | `24.09 W` (NVML) | `0.000974 J/call` (GPU) | `1,027 call/J` (GPU) | `—` | Verified NVML microkernel telemetry (`325.82 GB/s`, `578.36 Gw/s`) |
| `RTX 3080 Laptop GPU` (`sm_86`) | PTX `down_proj` `2048x11008` (`block_h4`) | `36.75 W` (NVML) | `0.001480 J/call` (GPU) | `676 call/J` (GPU) | `—` | Verified NVML microkernel telemetry (`324.10 GB/s`, `575.31 Gw/s`) |
| `RTX 3080 Laptop GPU` (`8 GiB`) | Full E2E `SmolLM2-360M` serving | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (NVML active `360M` E2E serving absent; sweep GPU `55 -> 73 °C`) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Note: PTX kernel NVML metrics above measure standalone `2048x11008` `down_proj` GEMV kernels compiled at `<= 40` regs / `0 B` spill; full end-to-end `SmolLM2-360M` serving energy/token was not separately logged.)*

## **Getting Started**

Install dependencies:

`pip install -U torch transformers safetensors accelerate`

Run standard Hugging Face inference with `transformers` `from_pretrained` (zero custom CUDA/C++ compilation required):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs"
device = "cuda" if torch.cuda.is_available() else "cpu"

tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(
    MODEL_ID,
    trust_remote_code=True,
    dtype="auto",
    # Optional (requires `accelerate`): device_map="auto",
).to(device)

inputs = tokenizer("The exact identity of the Hadamard matrix is", return_tensors="pt").to(device)
with torch.inference_mode():
    outputs = model.generate(**inputs, max_new_tokens=48, do_sample=False)
print(tokenizer.decode(outputs[0], skip_special_tokens=True))
```

<details>
<summary>Standalone Lossless Receipt Verification & Dense BF16 Export</summary>

```bash
hf download ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs --local-dir ./SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs
cd ./SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs
python3 -B *_dequant.py verify .
python3 -B *_dequant.py unpack . --out unpacked_bf16.safetensors --dtype bfloat16
```

- `*_dequant.py verify .` checks every file SHA-256 listed in `*_verification_receipt.json` (rejecting tampered, missing, unlisted, or symlinked files) and verifies `[16, 11, 4]` codec parity across 100% of `A_16` blocks.

</details>

<details>
<summary>Bundled Reference Kernels (Ampere CUDA PTX & Intel AVX-512)</summary>

* `kernels/sm86_a16_blockh4.cu` — standalone reference zero-spill Ampere `sm_86` PTX fused `4`-bit nibble-packed `A_16` + `Block-H4` `dp4a.s32.s32` GEMV kernel.
* `kernels/avx512_a16_blockh4.c` — standalone reference Intel `AVX-512` (`vpermb` + `vpopcntq` + `vpdpbusd`) CPU `A_16` + `Block-H4` GEMV decoder.
* Note: The shipped checkpoint uses lossless packed `qham11` + `qquot` + CSR containers for bit-exact distribution; dense BF16 unpacking or nibble re-packing converts between archive and streaming kernel layouts.

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to design, quantize, compile, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization, QuadSnake/QuadLPT recipes, & lossless `A16-HF-v1` packing/verification | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` PTX CUDA (`sm86_a16_blockh4.cu`) & Intel `AVX-512` VBMI/VNNI C11 (`avx512_a16_blockh4.c`) dequant/GEMV kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Formally verified pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` PTX & `AVX-512` C11 `[16, 11, 4]` SECDED decoders | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology, contention sentinel, & `.sys` hardware fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Workbench OS** | **ML-OS** | Research workbench OS providing deterministic run stamping, CPU/GPU lease discipline, & environment hygiene | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) |
| **Verification & Audit Harness** | **Aletheia** | 3-mode isolated `-I` parity, fail-closed receipt verification, mutation auditing, & secret/path leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Intended Usage** – Research evaluation and quantized inference of `HuggingFaceTB/SmolLM2-360M` via Hugging Face `transformers` `from_pretrained`, or dense weight inspection via `*_dequant.py`.
* **Observed Limitations & Format Boundaries** – Loading with `transformers` `from_pretrained` dequantizes layers in PyTorch rather than dispatching directly to the bundled fixed-`4`-bit PTX/AVX-512 reference GEMV kernels. Small `g=32` scale granularity trades slightly higher packed bitrate (`5.4037 bpw`) for stability on `360M` weights without natural-language calibration.
* **Hardware & Telemetry Scope** – Where full E2E serving NVML telemetry was not separately captured at quantization time, GPU power/energy fields explicitly report `Not recorded (NVML active inference telemetry absent in run receipt)` rather than extrapolating.
* **License Inheritance** – Apache License 2.0 (inherited from [`HuggingFaceTB/SmolLM2-360M`](https://huggingface.co/HuggingFaceTB/SmolLM2-360M/blob/main/LICENSE); upstream notice preserved in `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026smollm2360ma16block,
  title={SmolLM2-360M Moissanite Quant A16 Adaptive Zero-Cal Router (4.5 bpw)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs}}
}
```

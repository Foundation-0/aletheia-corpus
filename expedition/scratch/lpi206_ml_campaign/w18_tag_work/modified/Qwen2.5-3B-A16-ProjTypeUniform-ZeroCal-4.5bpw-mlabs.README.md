---
license: other
license_name: qwen-research
license_link: https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE
base_model:
  - Qwen/Qwen2.5-3B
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
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE">Qwen Research License (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

## In plain words

Qwen2.5-3B Moissanite Quant is a compressed copy of Qwen2.5-3B, a 3B-parameter English text-generation model, stored at 5.1744 bits per weight on average instead of 16. It quantises 252 linear layers onto a 16-dimensional integer lattice and picks the packing per projection type: down_proj is stored axis-wise with no rotation, while the q, k, v, o, gate and up projections get a Hadamard rotation. It is for research evaluation and quantized inference through Hugging Face transformers, not for production serving, and it inherits the Qwen Research Licence from its base model. It runs on CPU or CUDA with standard `from_pretrained` and no custom CUDA compilation, and it needs no permutation gathers at runtime. No calibration data is used at all: routing follows the projection type, not measured activations, which avoids a dataset dependency but leaves extreme outlier layers behind calibrated variants. The honest trade-off: WikiText-2 perplexity is 11.268631 against 10.970193 for BF16, with 89.3836% top-1 agreement.

| Quick read | Result |
| :--- | :--- |
| What it is | A 4.5 bpw zero-calibration compressed copy of Qwen2.5-3B |
| Checkpoint size | 2.25 GiB (2,417,556,599 bytes) |
| Compression | 3.0922x on quantised weights, 2.5529x total |
| Effective bitwidth | 5.1744 bpw over 252 layers |
| Calibration | None: 0 tokens, 0 activation passes |
| WikiText-2 quality | PPL 11.268631 vs 10.970193 BF16, 89.3836% top-1 |
| Code quality (CPython) | PPL 3.217156 vs 3.111936 BF16, 93.6888% top-1 |
| Runtime overhead | 0 permutation gathers |
| Licence | Qwen Research Licence (inherited) |

### What is new here, in simple terms

- **Per-projection-type routing.** Each kind of linear layer gets the packing that suits it: down_proj stays axis-wise and unrotated, because Hadamard mixing would amplify its already heavy outliers, while q/k/v/o/gate/up get the Block-H4 rotation. It is like packing fragile and sturdy items differently.
- **Strictly zero calibration.** The routing is decided by projection type, not by measured activations, so no corpus is needed and nothing can be overfitted to one. The card notes the cost: extreme outlier layers trail calibrated QuadLPT and QuadSnake variants on WikiText-2 KL.
- **Block-H4 rotation.** Each group of 4 weights is mixed by a small Hadamard transform before rounding, so one large weight is spread across the block instead of sitting in a single coordinate.
- **Lattice coding with an error-correcting code.** Every 16 weights are snapped to the A_16 lattice, and only 11 bits are stored per group: the 5 parity coordinates are rebuilt by the Extended Hamming [16,11,4] code (qham11, 0.6875 bpw).
- **Exact scale storage.** Block scales are kept as raw IEEE-754 bit patterns, so converting them to BF16 cannot silently truncate the mantissa.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization format, packing and verification tools.

A **strictly zero-calibration (`0` calibration text, `0` activation passes)** bit-packed **`A_16` Extended Hamming `[16, 11, 4]`** quantization of [`Qwen/Qwen2.5-3B`](https://huggingface.co/Qwen/Qwen2.5-3B) using **per-projection-type routing** (`down_proj` unrotated axis-wise; `q/k/v/o/gate/up` rotated via `Block-H4`) with zero runtime permutation gathers.

This release introduces the following **key architectural and empirical highlights**:

* **Strictly Zero Data & Zero Permutation Gathers** – Assigns `A_16` axis-wise to `down_proj` (avoiding amplification of heavy MLP outliers through Hadamard mixing) and `Block-H4` to all remaining `q/k/v/o/gate/up` projections without any calibration corpus (`use_colscale=False`).
* **Beats Axis-Only and `E_8 + H_8` Without Calibration** – Delivers `-11.02%` lower CPython KL than `A_16` axis (`0.034327` vs `0.038578`) and `-6.57%` lower than `E_8 + H_8` (`0.036741`), holding `93.6888%` CPython top-1 match.
* **Ampere `sm_86` PTX Microkernel NVML Benchmarked** – Companion zero-spill PTX kernels (`<= 40` regs, `0 B` spill, `0` `LDL`/`STL`) reach `607.9–610.8 Gw/s` (`96.0–96.5%` STREAM Triad) at `48.96–66.48 W` NVML on `4096x11008` projections.

## **Models Overview**

Every quantized weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ is algebraically encoded via Extended Hamming `[16, 11, 4]` systematic bits (`qham11`, `0.6875 bpw` reconstructing the 5 parity coordinates `{0, 1, 2, 4, 8}`), minimum-byte packed quotients (`qquot`, `k_bits in {2, 3, 4}`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and exact IEEE-754 integer bit patterns for block scales (`scales_fp16_bits`, `colscale_fp32_bits`) immune to BF16 mantissa truncation. Embeddings, `lm_head`, RMSNorm weights, and biases remain in untouched `bfloat16`.

| Property | Specification |
| :--- | :--- |
| **Base Model & Architecture** | [`Qwen/Qwen2.5-3B`](https://huggingface.co/Qwen/Qwen2.5-3B) (`qwen2`, `tie_word_embeddings=True`) |
| **Format & Recipe** | `A16-HF-v1` (`ProjType_Uniform`, group size `g=128`, target `4.5 bpw`) |
| **Quantized Linear Layers** | `252` layers (`2,774,532,096` weights; Adaptive per-layer minimum-byte quotient packing) |
| **Rotation & Permutation** | Per-projection-type routing: `down_proj` unrotated axis-wise; `q/k/v/o/gate/up` `Block-H4` (`0` permutations, `use_colscale=False`) |
| **Effective Quantized Bitwidth** | `5.1744 bpw` (`3.0922x` quantized / `2.5529x` total vs BF16) |
| **SECDED Verification** | `0` syndrome errors across `173,408,256` `A_16` blocks (`max_abs_roundtrip_diff=0.0`) |
| **Checkpoint Footprint** | `2,417,556,599` B (`2.25 GiB`, `model.safetensors`) |
| **Calibration Protocol** | Strictly `0` calibration tokens / `0` activation passes (`ProjType_Uniform`) |
| **`model.safetensors` SHA-256** | `3ad112016d82b5aaa9202ee319b67567d33444c63e08beb5a253d927804884f8` |

## **Benchmark Results & Pareto Evaluations**

All quantized perplexity and token-distribution divergence metrics below are measured directly against the untouched `Qwen/Qwen2.5-3B` BF16 reference under identical evaluation splits:

| Evaluation Metric | BF16 Reference | This Release | Comparison vs Prior Baselines |
| :--- | :---: | :---: | :--- |
| **CPython Held-Out PPL** | `3.111936` | **`3.217156`** | `0.034327` KL (`-11.02%` vs `A_16` axis, `-6.57%` vs `E_8 + H_8`) |
| **CPython Top-1 Agreement** | `100.0%` | **`93.6888%`** | Zero calibration text (`g=128`, `5.1744 bpw`) |
| **WikiText-2 Validation PPL** | `10.970193` | **`11.268631`** | `0.046336` KL (`-0.75%` vs `A_16` axis, `-3.35%` vs uniform `Block-H4`) |
| **WikiText-2 Top-1 Agreement** | `100.0%` | **`89.3836%`** | `2.5529x` total compression (`2,417,556,599 B`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Telemetry Scope | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop GPU` (`sm_86`) | PTX `down_proj` `4096x11008` (`a16_axis`) | `48.96 W` (NVML) | `0.00370 J/call` (GPU) | `270.4 call/J` (GPU) | `—` | Verified NVML microkernel telemetry (`610.85 Gw/s`, `96.48%` Triad) |
| `RTX 3080 Laptop GPU` (`sm_86`) | PTX `down_proj` `4096x11008` (`block_h4`) | `66.48 W` (NVML) | `0.00503 J/call` (GPU) | `198.8 call/J` (GPU) | `—` | Verified NVML microkernel telemetry (`607.90 Gw/s`, `96.01%` Triad) |
| `RTX 3080 Laptop GPU` (`sm_86`) | Kernel-summed `Qwen2.5-3B` projection (`a16_axis`..`block_h4`) | `48.96–85.92 W` | `0.228–0.309 J/tok` GPU (`0.399–0.467` GPU+CPU) | `3.23–4.39 tok/J` GPU (`2.14–2.50` GPU+CPU) | `Not recorded` | Projected from verified `sm_86` NVML/RAPL kernels (`219.1–220.2 tok/s`, `56 -> 71 °C`) |
| `RTX 3080 Laptop GPU` (`8 GiB`) | Full E2E `A16-HF-v1` PyTorch serving | `Not recorded` | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (NVML active E2E PyTorch telemetry absent) |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Note: PTX kernel power/energy readings reflect the companion `4.5 bpw` fixed-nibble Ampere `sm_86` kernel suite on `down_proj` `4096x11008`, `gate_up` `22016x2048` (`81.66 W`), and `qkv` `2560x2048` (`85.92 W`); end-to-end `A16-HF-v1` PyTorch serving power was not separately recorded.)*

## **Getting Started**

Install dependencies:

`pip install -U torch transformers safetensors accelerate`

Run standard Hugging Face inference with `transformers` `from_pretrained` (zero custom CUDA/C++ compilation required):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs"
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
hf download ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs --local-dir ./Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs
cd ./Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs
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

* **Intended Usage** – Research evaluation and quantized inference of `Qwen/Qwen2.5-3B` via Hugging Face `transformers` `from_pretrained`, or dense weight inspection via `*_dequant.py`.
* **Observed Limitations & Format Boundaries** – Loading with `transformers` `from_pretrained` dequantizes layers in PyTorch rather than dispatching directly to the bundled fixed-`4`-bit PTX/AVX-512 reference GEMV kernels. Because zero calibration activations are used, extreme outlier layers trail calibrated `QuadLPT`/`QuadSnake` variants on WikiText-2 KL while avoiding dataset dependency.
* **Hardware & Telemetry Scope** – Where full E2E serving NVML telemetry was not separately captured at quantization time, GPU power/energy fields explicitly report `Not recorded (NVML active inference telemetry absent in run receipt)` rather than extrapolating.
* **License Inheritance** – Qwen Research License (inherited from [`Qwen/Qwen2.5-3B`](https://huggingface.co/Qwen/Qwen2.5-3B/blob/main/LICENSE); upstream notice preserved in `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen253ba16projtype,
  title={Qwen2.5-3B Moissanite Quant A16 Zero-Calibration Uniform Router (4.5 bpw)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs}}
}
```

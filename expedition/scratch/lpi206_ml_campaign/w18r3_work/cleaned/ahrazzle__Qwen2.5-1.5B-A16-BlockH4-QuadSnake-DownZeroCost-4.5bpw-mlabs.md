---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE
base_model:
  - Qwen/Qwen2.5-1.5B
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
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs

## In plain words

Qwen2.5-1.5B Moissanite Quant Down-ZeroCost is a compressed copy of Qwen2.5-1.5B, a small English text-generation model, stored at 5.1900 bits per weight on average instead of 16. It quantises 196 linear layers onto a 16-dimensional integer lattice, mixes each 4-weight block with a Hadamard rotation, and folds the down_proj input permutation into neighbouring matrices ahead of time so nothing is reordered at runtime. It is for research evaluation and quantized inference through Hugging Face transformers, not for production serving, and it has no abilities beyond its base model. It runs on CPU or CUDA with standard `from_pretrained` and no custom CUDA compilation; the bundled PTX and AVX-512 kernels are reference implementations. Calibration used 6,144 disjoint WikiText-2 validation tokens. The honest trade-off: WikiText-2 perplexity is 12.804216 against 12.617995 for BF16, with 92.4902% top-1 agreement.

| Quick read | Result |
| :--- | :--- |
| What it is | A 4.5 bpw compressed copy of Qwen2.5-1.5B with zero runtime gathers |
| Checkpoint size | 1.23 GiB (1,317,189,257 bytes) |
| Compression | 3.0829x on quantised weights, 2.3439x total |
| Effective bitwidth | 5.1900 bpw over 196 layers, all at k_bits=4 |
| Calibration | 6,144 WikiText-2 validation tokens |
| WikiText-2 quality | PPL 12.804216 vs 12.617995 BF16, 92.4902% top-1 |
| Code quality (CPython) | PPL 3.802756 vs 3.739529 BF16, 94.7896% top-1 |
| Runtime overhead | 0.00% gather overhead (perm_in=None on all 196 layers) |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Offline down_proj folding.** The row permutation that down_proj would need at inference is pushed into the output rows of gate_proj and up_proj when the checkpoint is built, so every layer loads with perm_in=None. It is like rearranging the warehouse once at closing time instead of every time a customer asks.
- **QuadSnake serpentine ordering.** Columns are assigned to sub-blocks in a back-and-forth order, so neighbouring heavy columns alternate between sub-blocks, like a snake weaving through rows so adjacent items never land in the same basket.
- **Block-H4 rotation.** Each group of 4 weights is mixed by a small Hadamard transform before rounding, so one large weight is spread across the block instead of sitting in a single coordinate.
- **Lattice coding with an error-correcting code.** Every 16 weights are snapped to the A_16 lattice, and only 11 bits are stored per group: the 5 parity coordinates are rebuilt by the Extended Hamming [16,11,4] code (qham11, 0.6875 bpw).
- **Exact scale storage.** Block and column scales are kept as raw IEEE-754 bit patterns, so converting them to BF16 cannot silently truncate the mantissa.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization format, packing and verification tools.

The all-time **`Qwen2.5-1.5B` WikiText-2 KL champion** in `A16-HF-v1`, packing [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) into `A_16` Extended Hamming `[16, 11, 4]` + `Block-H4` with **offline `down_proj` folding (`0.00%` runtime gather overhead, `perm_in=None` on all 196 layers)**.

This release introduces the following **key architectural and empirical highlights**:

* **All-Time `Qwen2.5-1.5B` WikiText-2 KL Record (`0.022783`)** – Beats `Block-H2` (`0.023281`) by `-2.14%` (`12.804216` vs `12.617995` BF16 PPL, `92.4902%` top-1) while achieving `3.802756` CPython PPL (`0.015399` KL, `94.7896%` top-1).
* **Strictly `0.00%` Runtime Gather Overhead** – Folds `down_proj` input row permutations algebraically offline into `gate_proj`/`up_proj` output rows, yielding `perm_in=None` across all `196` quantized layers (`k_bits=4`).
* **Zero-Error SECDED Bit Packing** – `81,887,232` `A_16` blocks with `0` syndrome errors (`5.1900 bpw`, `1,317,189,257 B` = `3.0829x` quant / `2.3439x` total compression).

## **Models Overview**

Every quantized weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ is algebraically encoded via Extended Hamming `[16, 11, 4]` systematic bits (`qham11`, `0.6875 bpw` reconstructing the 5 parity coordinates `{0, 1, 2, 4, 8}`), minimum-byte packed quotients (`qquot`, `k_bits in {2, 3, 4}`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and exact IEEE-754 integer bit patterns for block scales (`scales_fp16_bits`, `colscale_fp32_bits`) immune to BF16 mantissa truncation. Embeddings, `lm_head`, RMSNorm weights, and biases remain in untouched `bfloat16`.

| Property | Specification |
| :--- | :--- |
| **Base Model & Architecture** | [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) (`qwen2`, `tie_word_embeddings=True`) |
| **Format & Recipe** | `A16-HF-v1` (`b45_hA16_BlockH4_quad_snake_down_zerocost`, group size `g=128`, target `4.5 bpw`) |
| **Quantized Linear Layers** | `196` layers (`1,310,195,712` weights; `k_bits=4`: `196` layers) |
| **Rotation & Permutation** | `Block-H4` + offline-folded QuadSnake (`perm_in=None` on all `196` layers -> `0.00%` runtime gather overhead; `use_colscale=True`) |
| **Effective Quantized Bitwidth** | `5.1900 bpw` (`3.0829x` quantized / `2.3439x` total vs BF16) |
| **SECDED Verification** | `0` syndrome errors across `81,887,232` `A_16` blocks (`max_abs_roundtrip_diff=0.0`) |
| **Checkpoint Footprint** | `1,317,189,257` B (`1.23 GiB`, `model.safetensors`) |
| **Calibration Protocol** | `6,144` disjoint WikiText-2 validation tokens (`12 x 512`) |
| **`model.safetensors` SHA-256** | `df3388b93c92a47742e0faefba4ad2c2c652df554415a00f092458845a493850` |

## **Benchmark Results & Pareto Evaluations**

All quantized perplexity and token-distribution divergence metrics below are measured directly against the untouched `Qwen/Qwen2.5-1.5B` BF16 reference under identical evaluation splits:

| Evaluation Metric | BF16 Reference | This Release | Comparison vs Prior Baselines |
| :--- | :---: | :---: | :--- |
| **WikiText-2 Validation PPL** | `12.617995` | **`12.804216`** | `0.022783` KL (`-2.14%` vs `Block-H2` `0.023281` — `1.5B` record) |
| **WikiText-2 Top-1 Agreement** | `100.0%` | **`92.4902%`** | `0.00%` runtime gather overhead (`perm_in=None` on all `196` layers) |
| **CPython Held-Out PPL** | `3.739529` | **`3.802756`** | `0.015399` KL (`94.7896%` top-1 agreement) |
| **Packed Weight Rate** | `16.0000 bpw` | **`5.1900 bpw`** | `3.0829x` quant / `2.3439x` total compression (`1.23 GiB`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Telemetry Scope | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop GPU` (`8 GiB`) | Quantization sweep boundary (`idle -> post`) | `13.27 W -> 20.70 W` (end idle boundary) | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (`54 -> 61 °C`, `0` throttles; NVML active inference telemetry absent) |
| `Host CPU` (multi-arm sweep total) | Combined `7,091.2 s` campaign envelope | `~24.49 W` sweep mean | `Not applicable` | `Not applicable` | `48.24 Wh` (full multi-arm campaign RAPL: `173,656.88 J`) | Campaign host RAPL only; per-model serving energy not recorded |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Install dependencies:

`pip install -U torch transformers safetensors accelerate`

Run standard Hugging Face inference with `transformers` `from_pretrained` (zero custom CUDA/C++ compilation required):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs"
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
hf download ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs --local-dir ./Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs
cd ./Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs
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

* **Intended Usage** – Research evaluation and quantized inference of `Qwen/Qwen2.5-1.5B` via Hugging Face `transformers` `from_pretrained`, or dense weight inspection via `*_dequant.py`.
* **Observed Limitations & Format Boundaries** – Loading with `transformers` `from_pretrained` dequantizes layers in PyTorch rather than dispatching directly to the bundled fixed-`4`-bit PTX/AVX-512 reference GEMV kernels. While runtime permutation gathers are completely eliminated (`perm_in=None`), standalone PyTorch execution still dequantizes packed blocks unless paired with a native fused GEMV dispatch.
* **Hardware & Telemetry Scope** – Where full E2E serving NVML telemetry was not separately captured at quantization time, GPU power/energy fields explicitly report `Not recorded (NVML active inference telemetry absent in run receipt)` rather than extrapolating.
* **License Inheritance** – Apache License 2.0 (inherited from [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE); upstream notice preserved in `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen2515ba16blockh4,
  title={Qwen2.5-1.5B Moissanite Quant A16 + Block-H4 (QuadSnake Down-ZeroCost, 4.5 bpw)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadSnake-DownZeroCost-4.5bpw-mlabs}}
}
```

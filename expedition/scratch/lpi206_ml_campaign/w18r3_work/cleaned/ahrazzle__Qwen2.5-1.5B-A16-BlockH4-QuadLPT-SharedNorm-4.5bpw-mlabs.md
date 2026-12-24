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
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs

## In plain words

Qwen2.5-1.5B Moissanite Quant is a compressed copy of Qwen2.5-1.5B, a small English text-generation model, stored at 5.2055 bits per weight on average instead of 16. It quantises 196 linear layers onto a 16-dimensional integer lattice, mixes each 4-weight block with a Hadamard rotation, and shares activation permutations across matrices that are read together (Q/K/V share one, Gate/Up share one). It is for research evaluation and quantized inference through Hugging Face transformers, not for production serving, and it has no abilities beyond its base model. It runs on CPU or CUDA with standard `from_pretrained` and no custom CUDA compilation; the bundled PTX and AVX-512 kernels are reference implementations. Calibration used 6,144 disjoint WikiText-2 validation tokens. The honest trade-off: WikiText-2 perplexity is 12.782489 against 12.617995 for BF16, with 91.8787% top-1 agreement.

| Quick read | Result |
| :--- | :--- |
| What it is | A 4.5 bpw compressed copy of Qwen2.5-1.5B |
| Checkpoint size | 1.23 GiB (1,319,757,780 bytes) |
| Compression | 3.0737x on quantised weights, 2.3393x total |
| Effective bitwidth | 5.2055 bpw over 196 layers |
| Calibration | 6,144 WikiText-2 validation tokens |
| WikiText-2 quality | PPL 12.782489 vs 12.617995 BF16, 91.8787% top-1 |
| Code quality (CPython) | PPL 3.785311 vs 3.739529 BF16, 94.5939% top-1 |
| Error checking | 0 syndrome errors across 81,887,232 blocks |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Shared permutation topology.** Q, K and V share one activation permutation, Gate and Up share another, o_proj stays unpermuted, and down_proj keeps its own LPT balancing. Sharing means the runtime reorders activations once per group instead of once per matrix, like rearranging one shelf for three books that are always read together.
- **Block-H4 rotation.** Each group of 4 weights is mixed by a small Hadamard transform before rounding, so one large weight is spread across the block instead of sitting in a single coordinate.
- **QuadLPT column balancing.** Columns are reordered so the heaviest ones land in different sub-blocks rather than piling into one, like dealing cards by always giving the next card to the player with the lightest hand.
- **Lattice coding with an error-correcting code.** Every 16 weights are snapped to the A_16 lattice, and only 11 bits are stored per group: the 5 parity coordinates are rebuilt by the Extended Hamming [16,11,4] code (qham11, 0.6875 bpw).
- **Exact scale storage.** Block and column scales are kept as raw IEEE-754 bit patterns, so converting them to BF16 cannot silently truncate the mantissa.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization format, packing and verification tools.

A hardware-sympathetic **`A_16` Extended Hamming `[16, 11, 4]` lattice** quantization of [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) combining **`Block-H4`** rotation with **QuadLPT SharedNorm** permutation sharing (`Q/K/V` share 1 permutation; `Gate/Up` share 1 permutation; `o_proj` unpermuted).

This release introduces the following **key architectural and empirical highlights**:

* **Shared-RMSNorm Permutation Topology** – Reduces runtime permutation gathers by sharing one activation permutation across `Q/K/V` and one across `Gate/Up`, leaving `o_proj` unpermuted while preserving `down_proj` LPT balancing.
* **Strong `1.5B` Fidelity** – Reaches `12.782489` WikiText-2 PPL (vs `12.617995` BF16, KL `0.022953`, `-1.41%` vs `Block-H2`, `-14.31%` vs global sort) and `3.785311` CPython PPL (`0.014898` KL, `94.5939%` top-1).
* **Verified Lossless Container** – `196` layers (`1,310,195,712` weights), `5.2055 bpw`, `1,319,757,780 B` (`1.23 GiB`), `0` syndrome errors across `81,887,232` `A_16` blocks.

## **Models Overview**

Every quantized weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ is algebraically encoded via Extended Hamming `[16, 11, 4]` systematic bits (`qham11`, `0.6875 bpw` reconstructing the 5 parity coordinates `{0, 1, 2, 4, 8}`), minimum-byte packed quotients (`qquot`, `k_bits in {2, 3, 4}`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and exact IEEE-754 integer bit patterns for block scales (`scales_fp16_bits`, `colscale_fp32_bits`) immune to BF16 mantissa truncation. Embeddings, `lm_head`, RMSNorm weights, and biases remain in untouched `bfloat16`.

| Property | Specification |
| :--- | :--- |
| **Base Model & Architecture** | [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) (`qwen2`, `tie_word_embeddings=True`) |
| **Format & Recipe** | `A16-HF-v1` (`hA16_BlockH4_quad_lpt_sharednorm`, group size `g=128`, target `4.5 bpw`) |
| **Quantized Linear Layers** | `196` layers (`1,310,195,712` weights; Adaptive per-layer minimum-byte quotient packing) |
| **Rotation & Permutation** | `Block-H4` with SharedNorm (`Q/K/V` shared perm, `Gate/Up` shared perm, `down_proj` LPT, `o_proj` unpermuted; `use_colscale=True`) |
| **Effective Quantized Bitwidth** | `5.2055 bpw` (`3.0737x` quantized / `2.3393x` total vs BF16) |
| **SECDED Verification** | `0` syndrome errors across `81,887,232` `A_16` blocks (`max_abs_roundtrip_diff=0.0`) |
| **Checkpoint Footprint** | `1,319,757,780` B (`1.23 GiB`, `model.safetensors`) |
| **Calibration Protocol** | `6,144` disjoint WikiText-2 validation tokens (`12 x 512`) |
| **`model.safetensors` SHA-256** | `3dce94e402ce4a23c36a47d0a1187b5f7242ddb5c87a09d27925c048822d97a4` |

## **Benchmark Results & Pareto Evaluations**

All quantized perplexity and token-distribution divergence metrics below are measured directly against the untouched `Qwen/Qwen2.5-1.5B` BF16 reference under identical evaluation splits:

| Evaluation Metric | BF16 Reference | This Release | Comparison vs Prior Baselines |
| :--- | :---: | :---: | :--- |
| **CPython Held-Out PPL** | `3.739529` | **`3.785311`** | `0.014898` KL (`+0.046` PPL over BF16) |
| **CPython Top-1 Agreement** | `100.0%` | **`94.5939%`** | Shared-RMSNorm permutation topology (`g=128`) |
| **WikiText-2 Validation PPL** | `12.617995` | **`12.782489`** | `0.022953` KL (`-1.41%` vs `Block-H2`, `-14.31%` vs global sort) |
| **WikiText-2 Top-1 Agreement** | `100.0%` | **`91.8787%`** | `3.0737x` quant / `2.3393x` total compression (`1.23 GiB`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Telemetry Scope | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop GPU` (`8 GiB`) | Quantization sweep boundary (`pre -> post`) | `20.35 W -> 27.50 W` (boundary telemetry) | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (`56 -> 67 °C`, `0` throttles; NVML active `1.5B` E2E serving absent) |
| `Host CPU` (multi-arm sweep total) | Combined `3,339.0 s` campaign envelope | `~32.56 W` sweep mean | `Not applicable` | `Not applicable` | `30.20 Wh` (full multi-arm campaign RAPL: `108,724.24 J`) | Campaign host RAPL only; per-model serving energy not recorded |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## **Getting Started**

Install dependencies:

`pip install -U torch transformers safetensors accelerate`

Run standard Hugging Face inference with `transformers` `from_pretrained` (zero custom CUDA/C++ compilation required):

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs"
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
hf download ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs --local-dir ./Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs
cd ./Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs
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
* **Observed Limitations & Format Boundaries** – Loading with `transformers` `from_pretrained` dequantizes layers in PyTorch rather than dispatching directly to the bundled fixed-`4`-bit PTX/AVX-512 reference GEMV kernels. `down_proj` retains an LPT input permutation (whereas the companion `QuadSnake-DownZeroCost` release folds `down_proj` offline for zero runtime gathers across all 196 layers).
* **Hardware & Telemetry Scope** – Where full E2E serving NVML telemetry was not separately captured at quantization time, GPU power/energy fields explicitly report `Not recorded (NVML active inference telemetry absent in run receipt)` rather than extrapolating.
* **License Inheritance** – Apache License 2.0 (inherited from [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE); upstream notice preserved in `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen2515ba16blockh4,
  title={Qwen2.5-1.5B Moissanite Quant A16 + Block-H4 (QuadLPT SharedNorm, 4.5 bpw)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-QuadLPT-SharedNorm-4.5bpw-mlabs}}
}
```

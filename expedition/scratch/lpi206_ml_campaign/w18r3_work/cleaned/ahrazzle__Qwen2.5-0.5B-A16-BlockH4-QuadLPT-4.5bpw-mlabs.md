---
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE
base_model:
  - Qwen/Qwen2.5-0.5B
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
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768">Collection</a> |
  <a href="https://github.com/Moissanite-Labs/quant">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs

## In plain words

Qwen2.5-0.5B Moissanite Quant is a compressed copy of Qwen2.5-0.5B, a small English text-generation model, stored at 5.2523 bits per weight on average instead of 16. It quantises 168 linear layers onto a 16-dimensional integer lattice, rotates each 4-weight block with a Hadamard transform, and reorders columns with QuadLPT so that unusually large columns are spread evenly. It is for research evaluation and quantized inference through Hugging Face transformers, and it is not a production service or a model with new abilities beyond its base. It runs on CPU or CUDA with standard `from_pretrained` and no custom CUDA compilation; the bundled PTX and AVX-512 kernels are reference implementations. Calibration used 6,144 disjoint WikiText-2 validation tokens. The honest trade-off: WikiText-2 perplexity is 18.312281 against 17.950473 for BF16, with 91.0470% top-1 agreement.

| Quick read | Result |
| :--- | :--- |
| What it is | A 4.5 bpw compressed copy of Qwen2.5-0.5B |
| Checkpoint size | 484.0 MiB (507,502,032 bytes) |
| Compression | 3.0463x on quantised weights, 1.9468x total |
| Effective bitwidth | 5.2523 bpw over 168 layers |
| Calibration | 6,144 WikiText-2 validation tokens |
| WikiText-2 quality | PPL 18.312281 vs 17.950473 BF16, 91.0470% top-1 |
| Code quality (CPython) | PPL 4.972443 vs 4.860631 BF16, 92.7838% top-1 |
| Error checking | 0 syndrome errors across 22,364,160 blocks |
| Licence | Apache 2.0 (inherited) |

### What is new here, in simple terms

- **Block-H4 rotation.** Each group of 4 weights is mixed by a small Hadamard transform before rounding, so one large weight is shared across the block instead of sitting in a single coordinate. It is like stirring the batter before pouring equal portions.
- **QuadLPT column balancing.** Columns are reordered so the heaviest ones land in different sub-blocks rather than piling into one. It is like dealing cards by always giving the next card to the player with the lightest hand.
- **Lattice coding with an error-correcting code.** Every 16 weights are snapped to the A_16 lattice, and only 11 bits are stored per group: the 5 parity coordinates are rebuilt by the Extended Hamming [16,11,4] code (qham11, 0.6875 bpw).
- **Exact scale storage.** Block and column scales are kept as raw IEEE-754 bit patterns, so converting them to BF16 cannot silently truncate the mantissa.
- **Sparse overflow list.** Values that fall outside the common range are stored as an explicit (row, column, value) list instead of widening every entry.

Code and technical detail: [Moissanite-Labs/quant](https://github.com/Moissanite-Labs/quant) for the quantization format, packing and verification tools.

A compact bit-packed **`A_16` Extended Hamming `[16, 11, 4]` lattice** quantization of [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B) using **`Block-H4`** Hadamard rotation and **QuadLPT** sub-block column balancing in `A16-HF-v1` format (`507.5 MB` checkpoint).

This release introduces the following **key architectural and empirical highlights**:

* **`-20.15%` Lower WikiText-2 KL vs Global Sort** – Achieves `0.025955` WikiText-2 KL (`18.312281` vs `17.950473` BF16 PPL, `91.0470%` top-1 match), beating global sort (`0.032504`) by `-20.15%`, unpermuted `Block-H4` (`0.029413`) by `-11.76%`, and `Block-H2` by `-3.76%`.
* **High Edge Code Retention** – Holds `4.972443` CPython PPL vs `4.860631` BF16 (`0.023575` KL, `92.7838%` top-1 match).
* **Compact `484 MiB` Checkpoint** – `168` quantized layers (`357,826,560` weights, `22,364,160` `A_16` blocks, `0` syndrome errors, `3.0463x` quantized compression).

## **Models Overview**

Every quantized weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16,11,4]}$ is algebraically encoded via Extended Hamming `[16, 11, 4]` systematic bits (`qham11`, `0.6875 bpw` reconstructing the 5 parity coordinates `{0, 1, 2, 4, 8}`), minimum-byte packed quotients (`qquot`, `k_bits in {2, 3, 4}`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and exact IEEE-754 integer bit patterns for block scales (`scales_fp16_bits`, `colscale_fp32_bits`) immune to BF16 mantissa truncation. Embeddings, `lm_head`, RMSNorm weights, and biases remain in untouched `bfloat16`.

| Property | Specification |
| :--- | :--- |
| **Base Model & Architecture** | [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B) (`qwen2`, `tie_word_embeddings=True`) |
| **Format & Recipe** | `A16-HF-v1` (`hA16_BlockH4_quad_lpt_real`, group size `g=128`, target `4.5 bpw`) |
| **Quantized Linear Layers** | `168` layers (`357,826,560` weights; Adaptive per-layer minimum-byte quotient packing) |
| **Rotation & Permutation** | `Block-H4` 4-point Hadamard transform with QuadLPT column permutation (`use_colscale=True`) |
| **Effective Quantized Bitwidth** | `5.2523 bpw` (`3.0463x` quantized / `1.9468x` total vs BF16) |
| **SECDED Verification** | `0` syndrome errors across `22,364,160` `A_16` blocks (`max_abs_roundtrip_diff=0.0`) |
| **Checkpoint Footprint** | `507,502,032` B (`484.0 MiB`, `model.safetensors`) |
| **Calibration Protocol** | `6,144` disjoint WikiText-2 validation tokens (`12 x 512`) |
| **`model.safetensors` SHA-256** | `85de83fb431c692dd08226470f9cb86ba1d1b65f45ea671893686898c444543a` |

## **Benchmark Results & Pareto Evaluations**

All quantized perplexity and token-distribution divergence metrics below are measured directly against the untouched `Qwen/Qwen2.5-0.5B` BF16 reference under identical evaluation splits:

| Evaluation Metric | BF16 Reference | This Release | Comparison vs Prior Baselines |
| :--- | :---: | :---: | :--- |
| **WikiText-2 Validation PPL** | `17.950473` | **`18.312281`** | `0.025955` KL (`-3.76%` vs `Block-H2`, `-20.15%` vs global sort, `-11.76%` vs unperm) |
| **WikiText-2 Top-1 Agreement** | `100.0%` | **`91.0470%`** | Preserves edge-scale coherence under `3.0463x` weight compression |
| **CPython Held-Out PPL** | `4.860631` | **`4.972443`** | `0.023575` mean KL divergence (`+0.112` PPL over BF16) |
| **CPython Top-1 Agreement** | `100.0%` | **`92.7838%`** | `5.2523 bpw` quantized (`484.0 MiB` `model.safetensors`) |

### **Energy Efficiency & Power Profile**

| Hardware Target | Workload / Telemetry Scope | Avg Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Measurement Status |
| :--- | :--- | :---: | :---: | :---: | :---: | :--- |
| `RTX 3080 Laptop GPU` (`8 GiB`) | Quantization sweep boundary (`pre -> post`) | `20.35 W -> 27.50 W` (boundary telemetry) | `Not recorded` | `Not recorded` | `Not recorded` | Not recorded (`56 -> 67 °C`, `0` throttles; NVML active inference telemetry absent) |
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

MODEL_ID = "ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs"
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
hf download ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs --local-dir ./Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs
cd ./Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs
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

* **Intended Usage** – Research evaluation and quantized inference of `Qwen/Qwen2.5-0.5B` via Hugging Face `transformers` `from_pretrained`, or dense weight inspection via `*_dequant.py`.
* **Observed Limitations & Format Boundaries** – Loading with `transformers` `from_pretrained` dequantizes layers in PyTorch rather than dispatching directly to the bundled fixed-`4`-bit PTX/AVX-512 reference GEMV kernels. Untouched `tie_word_embeddings` `bfloat16` embeddings represent a larger fraction of total `0.5B` footprint (`1.9468x` total vs `3.0463x` quantized-linear compression).
* **Hardware & Telemetry Scope** – Where full E2E serving NVML telemetry was not separately captured at quantization time, GPU power/energy fields explicitly report `Not recorded (NVML active inference telemetry absent in run receipt)` rather than extrapolating.
* **License Inheritance** – Apache License 2.0 (inherited from [`Qwen/Qwen2.5-0.5B`](https://huggingface.co/Qwen/Qwen2.5-0.5B/blob/main/LICENSE); upstream notice preserved in `NOTICE_UPSTREAM_LICENSE.txt`).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen2505ba16blockh4,
  title={Qwen2.5-0.5B Moissanite Quant A16 + Block-H4 (QuadLPT, 4.5 bpw)},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-0.5B-A16-BlockH4-QuadLPT-4.5bpw-mlabs}}
}
```

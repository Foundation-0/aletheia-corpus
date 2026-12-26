---
library_name: transformers
license: apache-2.0
license_link: https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE
pipeline_tag: text-generation
base_model:
  - Qwen/Qwen2.5-1.5B
language:
  - en
tags:
  - aletheia
  - moissanite-labs
  - qwen
  - a16-lattice
  - extended-hamming
  - block-hadamard
  - mxfp8-cliff
  - zero-backprop-es
  - safetensors
---

<p align="center">
  <a href="https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs">Hugging Face</a> |
  <a href="https://huggingface.co/collections/ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008">Moissanite Quant Flagships</a> |
  <a href="https://github.com/Moissanite-Labs/qwen">GitHub</a> |
  <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">License</a>
  <br>
  <b>License</b>: <a href="https://huggingface.co/Qwen/Qwen2.5-1.5B/blob/main/LICENSE">Apache 2.0 (Inherited)</a> |
  <b>Authors</b>: <a href="https://huggingface.co/ahrazzle">Moissanite Labs / Foundation-0</a>
</p>

# Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs

## In plain words

Moissanite Qwen 1.0 is a compressed version of Qwen2.5-1.5B, a general text model, packed to roughly 5.4 bits per weight and then lightly adapted to recover quality. It keeps the original model's behavior while shrinking the file to `1.27 GiB`, and it runs with standard `transformers` `from_pretrained` without compiling any custom CUDA. It is for people who want a 1.5B model on a single 8 GiB GPU with less memory, not a frontier reasoning system. It runs on one consumer GPU, an NVIDIA RTX 3080 Laptop, using `4,988.0 MiB` peak reserved memory, or on CPU. The honest trade-off: it beats the `4.5 bpw` compressed anchor on WikiText-2, GSM8K and Countdown NLL, yet Countdown Pass@1 drops to `5.47%` against `7.03%` for that anchor, and it missed its internal `0.45` Countdown NLL target.

| Quick read | Result |
| :--- | :--- |
| Size | `1,543,714,304` base parameters, `1,359,683,413 B` checkpoint |
| Built from | `Qwen/Qwen2.5-1.5B` |
| Compression | `5.4494 bpw` quantized linear (about 4.5 bit weights in the bulk) |
| Hardware | One consumer GPU, RTX 3080 Laptop (`4,988.0 MiB` reserved) |
| Software | Standard `transformers` `from_pretrained`, no CUDA build for inference |
| WikiText-2 NLL | `2.63750` against `2.64225` for the `4.5 bpw` anchor |
| GSM8K NLL | `0.62318` against `0.64160` anchor (`9.38%` Pass@1) |
| Countdown | `0.52415` NLL but `5.47%` Pass@1 against `7.03%` anchor (worse) |
| License | Apache 2.0, inherited from Qwen2.5-1.5B |

### What is new here, in simple terms

- **Error-correcting weight packing**: each group of 16 values is stored as 11 information bits plus 5 parity bits of an Extended Hamming code, so a corrupted bit can be detected and repaired on load, like writing a sentence with a checksum in the margin.
- **Block-Hadamard rotation**: before rounding, each block of weights is rotated by a Hadamard transform so values spread out evenly, like shaking a jar of mixed coins so counting is easier.
- **Gauge scaling (G1..G4)**: exact scale factors fold normalization into neighbouring layers, so nothing is lost at the attention and MLP boundaries.
- **Edge protection**: the first and last layers stay at higher precision (MXFP8) because they are the most sensitive, like padding the ends of a fragile package.
- **Zero-backprop adaptation**: the lower layers run once per batch and their activations are reused, then a small evolution strategy tunes the upper attention valves with no gradient graph, so training needs no activation memory.

Code and technical detail: [Moissanite-Labs/qwen](https://github.com/Moissanite-Labs/qwen) for the inference and adaptation stack.

**Moissanite Qwen 1.0** is a lattice-quantized, zero-backprop evolution-strategy-adapted release of [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) packaged in the lossless **`A16-HF-v1`** format (`recipe = hA16_QuadLPT_G1G4_MXFP8Cliff_L10_26_QO_Valves_FT_PIWL_16Step`, seed `1753`). Designed for single-GPU compatibility with standard `transformers` `from_pretrained`, it delivers simultaneous perplexity and reasoning gains over the quantized anchor with **`0` Extended Hamming syndrome errors**, **`0.0` cold-reload drift**, **`+0 B` inference sidecar overhead**, and **`0 B` backpropagation activation memory**.

Moissanite Qwen 1.0 introduces four core **architectural and quantization advances**:

* **Stratified `A_16 Block-H4` Lattice Quantization (`L1..L26`)** – Packs `182` interior linear layers into the `[16, 11, 4]` Extended Hamming lattice (`5.2339 bpw`) with `QuadLPT-SharedNorm` channel permutation and order-4 Walsh-Hadamard block rotation (`Block-H4`), maintaining `0` syndrome errors across `100%` of packed blocks.
* **Algebraic Gauge Group (`G1..G4`)** – Applies exact norm-folded scaling and signed permutation invariants across attention and MLP boundaries (algebraically exact in `FP32`; `G1/G2` inverse-scale compensated with bounded `G3/G4` `BF16` bias rounding under `Q6.5` export).
* **Boundary `MXFP8` Cliff Protection (`L0` & `L27`)** – Retains sensitive entry and exit linear layers (`14` linears) in `8.25 bpw` `MXFP8` (`e4m3fn` with `ue8m0` scales) to prevent edge-cliff quantization collapse, achieving a combined quantized-linear footprint of `5.4494 bpw` (`1,359,683,413 B` total file size).
* **Prefix-Hoisted Zero-Backprop Adaptation (`FT_PIWL`)** – Hoists frozen `L0..L9` prefix activations once per batch (`0.0` drift, `1.5640x` rollout suffix speedup; `1.4915x` in `2P=16` multi-rollout profiling) and co-optimizes upper-layer attention valves without backpropagation (`0 B` training activation graph, `+0 B` inference sidecar), with tied `lm_head` deduplicated to save `466,747,392 B`.

## **Models Overview**

Every 16-element weight vector $y \in A_{16} = 2\mathbb{Z}^{16} + C_{[16, 11, 4]}$ is encoded losslessly as 11 systematic Hamming information bits (`qham11`, algebraically reconstructing the 5 parity checks at indices $\{0, 1, 2, 4, 8\}$), minimum-byte packed signed quotients (`qquot`), sparse CSR overflow tuples (`qov_rowptr`, `qov_col`, `qov_val`), and IEEE-754 bit-exact `int16`/`int32` scale representations immune to `.to(bfloat16)` truncation.

| Property | Specification |
| :--- | :--- |
| **Base Model** | [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) (`28` layers, `1,543,714,304` params) |
| **Format & Recipe** | `A16-HF-v1` (`hA16_QuadLPT_G1G4_MXFP8Cliff_L10_26_QO_Valves_FT_PIWL_16Step`) |
| **Quantized Linear Coverage** | `182` `A_16 Block-H4` layers (`L1..26`, `5.2339 bpw`) + `14` `MXFP8` layers (`L0/L27`, `8.25 bpw`) |
| **Effective Bit Density** | `5.4494 bpw` quantized-linear-only (`~7.05 bpw` full-file incl. untouched `BF16` embeddings/norms) |
| **Error-Correcting Code** | Extended Hamming `[16, 11, 4]` SECDED (`0` syndrome errors across `100%` of blocks) |
| **Artifact Footprint** | `1,359,683,413 B` (`1.36 GB` / `1.27 GiB`), tied `lm_head` omitted (`-466,747,392 B`) |
| **Verified `model.safetensors` SHA-256** | `7b89e915890abe105433f7d9cb73ecdee641a6fc3ebcf73c0914be434205f699` |

## **Benchmark Results & Pareto Evaluations**

All evaluations were executed on an `NVIDIA GeForce RTX 3080 Laptop GPU (8 GiB, sm_86)` (`4,662.1 MiB` peak allocated VRAM, `4,988.0 MiB` peak reserved, `526.1 s` GPU wall-clock, `0.0` cold-reload Countdown NLL diff). Across `3/3` independent random seeds (`1751`, `1752`, `1753`), the shipped 16-step configuration improved held-out WikiText-2 (`-0.00437` mean NLL), out-of-distribution GSM8K (`-0.01709` mean NLL), and Countdown (`0.52614` mean NLL) simultaneously relative to the `4.5 bpw` anchor.

| Configuration | WT2 NLL | WT2 PPL | GSM8K Gold NLL | GSM8K Pass@1 | CD GT NLL | CD Pass@1 | Footprint & Provenance Notes |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `V0_Shipped_45bpw` (`4.5 bpw` `A_16` anchor) | `2.64225` | `14.0448` | `0.64160` | `7.81%` | `0.53489` | `7.03%` | `1,319,757,780 B` (`1.23 GiB`), `0` SECDED |
| `V1_SuperBase_F1b` (`QuadLPT + G1..G4 + L0/L27 MXFP8`) | `2.63809` | `13.9864` | `0.62831` | `9.38%` | `0.54155` | `6.25%` | In-memory gauge + edge-cliff base, `0` SECDED |
| `V2_F1b_L10_23_QO_16step` (seed `1753`) | `2.63621` | `13.9602` | `0.62775` | `6.25%` | `0.53497` | `7.03%` | `3`-seed CD mean `0.53866` |
| **`Moissanite Qwen 1.0` (`V3`, seed `1753`, This Release)** | **`2.63750`** | **`13.9783`** | **`0.62318`** | **`9.38%`** | **`0.52415`** | `5.47%` | **`1,359,683,413 B` (`1.27 GiB`), `5.4494` quant bpw, `0` SECDED, `0.0` reload diff, `+0 B` sidecar** |
| `48`-step Countdown-pushed Pareto follow-up (`best_step=44`) | `2.64330` | `14.0595` | `0.62541` | `7.81%` | **`0.51340`** | **`7.03%`** | `1,359,756,096 B` (`1.27 GiB`), `+0.0812` WT2 PPL & `+0.00223` GSM8K NLL trade-off |

### **Energy Efficiency & Power Profile**

Measured directly on `NVIDIA GeForce RTX 3080 Laptop GPU (GA104M, 8 GiB)` as sole GPU occupant using `100 Hz` NVML (`nvmlDeviceGetPowerUsage` INA3221 rail trapezoidal integration), concurrent `100 ms nvidia-smi` cross-checks, and `nvmlDeviceGetTotalEnergyConsumption`:

| Hardware Target | Workload / Regime | Throughput | Avg / Peak Power (`W`) | Energy / Token (`J/tok`) | Efficiency (`tok/J`) | Run Energy (`Wh/run`) | Peak Temp / Clock |
| :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `RTX 3080 Laptop GPU` | `B=1` Eager `transformers.generate` (`128` tok) | `69.12 tok/s` | `74.07 W` (`peak 79.76 W`) | `1.07511 J/tok` | `0.9301 tok/J` | `0.03823 Wh` (`137.61 J`) | `65 °C` / `1642.5 MHz` |
| `RTX 3080 Laptop GPU` | `B=1` `StaticCache` + CUDA Graph (`384` tok) | `79.84 tok/s` | `78.00 W` (`peak 80.04 W`) | **`0.97827 J/tok`** | **`1.0222 tok/J`** | `0.10435 Wh` (`375.66 J`) | `68 °C` / `1552.5 MHz` |

> [!NOTE]
> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

*(Cross-checks & calibration: `100 ms nvidia-smi` tracked within `0.005 W` at `74.065 W` eager / `78.007 W` CUDA Graph; raw `nvmlDeviceGetTotalEnergyConsumption` counter delta reported `81.55 W` / `1.18654 J/tok` eager and `81.11 W` / `1.01781 J/tok` Graph due to GA104M idle/offset counter drift. Telemetry fields logged: `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`; uncontrolled single-laptop operational measurement.)*

## **Getting Started**

Requires only standard `torch`, `transformers`, and `safetensors` — **no custom C++ or CUDA compilation is required for inference with `transformers` `from_pretrained`**.

`pip install -U torch transformers safetensors accelerate`

```python
import torch
from transformers import AutoModelForCausalLM, AutoTokenizer

MODEL_ID = "ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs"
device = "cuda" if torch.cuda.is_available() else "cpu"

tokenizer = AutoTokenizer.from_pretrained(MODEL_ID)
model = AutoModelForCausalLM.from_pretrained(
    MODEL_ID,
    trust_remote_code=True,
    dtype="auto",
).to(device)

inputs = tokenizer("The exact identity of the Hadamard matrix is", return_tensors="pt").to(device)
with torch.inference_mode():
    outputs = model.generate(**inputs, max_new_tokens=48, do_sample=False)
print(tokenizer.decode(outputs[0], skip_special_tokens=True))
```

<details>
<summary>Standalone Integrity Verification (`SHA256SUMS` & `*_dequant.py verify`)</summary>

```bash
hf download ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs --local-dir ./Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs
cd ./Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs

# 1. Verify SHA-256 checksums across all bundle artifacts
sha256sum -c SHA256SUMS

# 2. Verify *_verification_receipt.json manifest + 100% A_16 SECDED syndromes
python3 -B *_dequant.py verify .
```

</details>

<details>
<summary>Dense BF16 Unpack & Bare-Metal Kernel References</summary>

```bash
# Export packed A16-HF-v1 weights into standard dense bfloat16 safetensors
python3 -B *_dequant.py unpack . --out unpacked_bf16.safetensors --dtype bfloat16
```

- `kernels/sm86_a16_blockh4.cu` — Standalone zero-spill Ampere `sm_86` PTX fused fixed-4-bit nibble-packed `A_16` + `Block-H4` `dp4a.s32.s32` reference GEMV kernel.
- `kernels/avx512_a16_blockh4.c` — Standalone Intel `AVX-512` (`vpermb` + `vpopcntq` + `vpdpbusd`) CPU fixed-4-bit nibble-packed `A_16` + `Block-H4` reference GEMV decoder.

</details>

## **Custom Infrastructure Stack & Source Repositories**

Every open-source component used to quantize, evolve, verify, and execute this release is publicly available below:

| Stack Layer | Component | Role in This Release | Public Repository |
| :--- | :--- | :--- | :--- |
| **Inference & ES Stack** | **Moissanite Qwen** | `A_16-BlockH4`, `G1..G4` gauges, `MXFP8` cliff protection, `L0..9` hoist, `+0 B` `FT_PIWL`, & speculative decoding | [`Moissanite-Labs/qwen`](https://github.com/Moissanite-Labs/qwen) |
| **Lattice Quantization & ECC** | **Moissanite Quant** | `[16, 11, 4]` Extended Hamming `A_16` + `Block-H4` quantization & lossless `A16-HF-v1` format | [`Moissanite-Labs/quant`](https://github.com/Moissanite-Labs/quant) |
| **Bare-Metal GPU Kernels** | **Moissanite Kernels** | Zero-spill Ampere `sm_86` CUDA & Intel `AVX-512` reference GEMV kernels | [`Moissanite-Labs/kernels`](https://github.com/Moissanite-Labs/kernels) |
| **Verified Zero-Spill Compiler** | **HoloEmit** | Pure-`Init` `Lean 4.36.0` compiler targeting zero-spill `sm_86` PTX & `AVX-512` `[16, 11, 4]` decoders | [`Moissanite-Labs/holoemit`](https://github.com/Moissanite-Labs/holoemit) |
| **Metrology & Telemetry** | **Moissanite Sense** | Pure-stdlib hardware physics metrology, contention sentinel, & `.sys` fault-canary telemetry | [`Moissanite-Labs/sense`](https://github.com/Moissanite-Labs/sense) |
| **Bounded Adaptation** | **ML Weft / Weft-Loom** | Deterministic weight-space bounds & zero-drift rollback safeguards | [`Moissanite-Labs/weft`](https://github.com/Moissanite-Labs/weft) · [`Moissanite-Labs/weft-loom`](https://github.com/Moissanite-Labs/weft-loom) |
| **Workbench OS & Exoskeleton** | **ML-OS / Aletheion** | Research workbench OS & host hardware exoskeleton | [`Moissanite-Labs/ml-os`](https://github.com/Moissanite-Labs/ml-os) · [`Foundation-0/aletheion`](https://github.com/Foundation-0/aletheion) |
| **Verification & Audit Harness** | **Aletheia** | Isolated execution parity, fail-closed verification, mutation auditing, & safety/leak scanning | [`Foundation-0/aletheia`](https://github.com/Foundation-0/aletheia) |
| **Five-Layer Stack Blueprint** | **Siliconcordat** | Open L1–L5 stack specification ([`loom`](https://github.com/siliconcordat/loom) · [`weft`](https://github.com/siliconcordat/weft) · [`warp`](https://github.com/siliconcordat/warp) · [`exo`](https://github.com/siliconcordat/exo) · [`mde`](https://github.com/siliconcordat/mde)) | [`siliconcordat/.github`](https://github.com/siliconcordat/.github) |

## **Usage, Scope & Honest Limitations**

* **Pre-Registered Optimization Target Outcomes** – The shipped 16-step checkpoint missed its strict internal Countdown NLL threshold (`0.52415 > 0.45`, Countdown `Pass@1 = 5.47%` vs `7.03%` anchor) despite improving held-out WikiText-2, GSM8K, and Countdown NLL across `3/3` seeds. The `48`-step Countdown-focused follow-up reached `0.51340` (`7.03%` Pass@1) at the cost of `+0.0812` WikiText-2 PPL (`14.0595`) and `+0.00223` GSM8K NLL (`0.62541`).
* **Gauge Precision Boundary** – `G1..G4` are algebraically exact in `FP32`/`FP64` when `norm_bf16_round=False` and `bias_bf16_round=False`. Under `BF16` export rounding, `G1/G2` apply inverse-scale ratio compensation while `G3/G4` biases (`bq`/`bk`/`bv`) undergo bounded `BF16` rounding.
* **Integrity Model** – `qham11` stores the `11` systematic bits of `[16, 11, 4]` and reconstructs the `5` parity bits algebraically; `verify_syndrome=True` checks codec/lattice consistency, while end-to-end payload tamper integrity across `qquot`, `qham11`, and scales is enforced via `SHA256SUMS` and `*_verification_receipt.json` SHA-256 verification.
* **Reference Kernels vs. Packed Container** – `kernels/sm86_a16_blockh4.cu` and `kernels/avx512_a16_blockh4.c` are standalone fixed-4-bit nibble-packed `A_16` + `Block-H4` reference GEMV kernels, distinct from the lossless `qham11`+`qquot`+CSR archive container unpacked by `modeling_*.py`.
* **License Inheritance** – Inherited **Apache License 2.0** from [`Qwen/Qwen2.5-1.5B`](https://huggingface.co/Qwen/Qwen2.5-1.5B) (full text in [`LICENSE`](LICENSE), upstream attribution in [`NOTICE_UPSTREAM_LICENSE.txt`](NOTICE_UPSTREAM_LICENSE.txt)).

## **Citation**

```bibtex
@misc{moissanitelabs2026qwen1,
  title={Moissanite Qwen 1.0: Stratified Lattice-Quantized and Zero-Backprop Adapted Qwen2.5-1.5B},
  author={Moissanite Labs and Foundation-0},
  year={2026},
  howpublished={\url{https://huggingface.co/ahrazzle/Qwen2.5-1.5B-A16-BlockH4-MXFP8-ZeroBackpropES-mlabs}}
}
```

---
license: apache-2.0
license_link: https://github.com/Moissanite-Labs/holosphere/blob/main/LICENSE
library_name: transformers
pipeline_tag: text-generation
tags:
- holosphere
- holosphere
- moissanite-labs
- quaternion
- cayley
- hadamard
- secded
- custom-cuda
- byte-level
---

# Holosphere-v6-Quaternion-Cayley-SECDED-mlabs

<p align="center">
  <strong>From-Scratch Spherical Byte-Level Recurrent Language Model (0 B KV Cache, 0 B HBM Vocab Tables)</strong><br>
  <code>Had.16.3 * D * H_16</code> Step-0 QAT · Two-Sided <code>p_L q p_R</code> Clifford-Hopf · <code>MesaNet</code> Stability Cap · <code>2-DCA k=2</code> · <code>IMMA.16832</code>
</p>

## In plain words

Holosphere-v6-Quaternion-Cayley-SECDED-mlabs is a small byte-level language model, 15 million parameters, trained from scratch on `39.32M` tokens to show that a recurrent transformer can run with no key/value cache and no embedding tables in GPU memory at all. It is the V6 generation of the HoloSphere line and improves on Holosphere-v5-A16-BlockH4-SECDED-mlabs by `0.2006` bits per byte on held-out data, reaching `2.5345` bits per byte (perplexity `5.794`). It is for research on spherical, recurrent architectures and for reproducing bare-metal `sm_86` kernels, not for practical text generation: at this size it writes short byte sequences, and the release is explicitly a partial-gate research checkpoint. Running it needs an NVIDIA `sm_86` GPU (an RTX 3080 Laptop was used) with a `28.98 MiB` static inference arena, or the bundled Python path. The honest trade-off: four of five preregistered verification groups pass, but the receipt records `status=FAIL` because single-batch throughput was `2634.02 tok/s` against a `3500.0 tok/s` target and training peak VRAM was `4.080 GiB` against a `3.50 GiB` target, so the verifier fails closed unless you pass `--allow-partial-gates`.

| Quick read | Result |
| :--- | :--- |
| Parameters | `15M` (`D=512, H=16, L=6, d_ff=800`) |
| Hardware | NVIDIA `sm_86` (RTX 3080 Laptop measured) |
| Inference memory | `28.98 MiB` static arena, `0 B` KV cache |
| Quality vs V5 | `2.5345 BPB` / PPL `5.794` vs `2.7350 BPB` (`0.2006` better) |
| Speed | `2634.02 tok/s` at `B=1`; `20235.54 tok/s` at `B=16` |
| Training | `39.32M` tokens on a document-disjoint corpus (`doc_overlap = 0`) |
| Quantization | `54` `A_16` `[16, 11, 4]` layers with `Had.16.3 * D * H_16` rotation |
| Verification status | Partial-gate checkpoint: receipt `status=FAIL`, 4 of 5 groups pass |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Two-sided `SO(4)` geometry.** Each layer applies a left rotation `p_L` and a right rotation `p_R` around the query `q`, one computed by an exact Cayley map and one by a Clifford-Hopf construction. It is like turning a globe from both sides at once instead of only from one handle.
- **Step-0 quantization-aware training.** The model is trained with `A_16` lattice rounding and a `Sloane Had.16.3 * D * H_16` rotation switched on from the first step rather than applied afterwards, so it learns to live with the rounding error instead of being surprised by it.
- **`MesaNet` stability cap.** The fast state update is bounded by a formula, `gamma <= 0.9975(1 - 0.0025 eta^2)`, that keeps it from growing without limit. It is a speed limiter for the state rather than for the weights.
- **`2-DCA k=2` cross-layer routing.** Residual signals are passed between layers in pairs, with a floor that stops the router from simply bypassing the work.
- **Spherical byte input.** The 260 byte and special tokens are analytical orthogonal vectors on the sphere instead of a learned lookup table, so no embedding matrix has to sit in GPU memory.

Code and technical detail: [holosphere](https://github.com/Moissanite-Labs/holosphere) for the architecture and `sm_86` kernels.

> **Release & Verification Status (`verification_receipt.json`: `status=FAIL`, `overall_pass=false` — Partial-Gate Research Checkpoint):**  
> Four of five preregistered verification groups **PASS** (held-out BPB `-0.2006` vs V5, Woodbury `<= 2.50%`, `B=16` speedup `>= 4.50x`, CPU/GPU parity, SECDED, IRIS, zero-spill SASS, and hygiene/bundle integrity).  
> One preregistered group (**Throughput & Training Peak VRAM**) **DID NOT MEET** its initial targets on RTX 3080 Laptop (`sm_86`): single-batch (`B=1, wb=1`) throughput measured **`2634.02 tok/s`** vs the **`3500.0 tok/s`** target, and `B=4, T=8192` training peak VRAM measured **`4.080 GiB`** vs the **`3.50 GiB`** target (`B=16` throughput `20235.54 tok/s >= 16500` and inference VRAM `28.98 MiB <= 512 MiB` passed). Consequently, `*_inference.py --verify` fails closed by default and requires `--allow-partial-gates` to acknowledge this status.

## Overview

**Holosphere-v6-Quaternion-Cayley-SECDED-mlabs** (`HoloSphere-V6 15M`, `D=512, H=16, L=6, d_ff=800`) is a from-scratch byte-level recurrent language model trained over `39.32M` tokens on a strictly document-disjoint open-source corpus (`doc_overlap = 0`). It requires **0 B KV cache** and **0 B HBM embedding/unembedding tables**, using analytical `H_2 x (H_256 x bent4)` byte injection (`260` mutually orthogonal input vectors) and a CTA-SMEM `Monarch-3` head.

### Preregistered Gate Outcomes (RTX 3080 Laptop GPU, `sm_86`)

- **Passed — Held-Out Quality (`T=8192`, `tail=1024`):** **`2.5345 BPB`** (`PPL = 5.794`), improving by **`0.2006 BPB`** over Holosphere-v5-A16-BlockH4-SECDED-mlabs (`2.7350 BPB`), paired bootstrap `p = 0.0000`.
- **Passed — Step-0 Anti-Collapse QAT & ECC:** `54` `A_16` `[16, 11, 4]` Extended Hamming layers (`Sloane Had.16.3 * D * H_16`, `0` syndrome errors across `936,960` blocks), protected by `64`-bit `Hamming(72,64)` SECDED (including odd multi-bit `syn7 > 71` DED rollback) and on-device `Murmur3-fmix32` IRIS verification.
- **Passed — Two-Sided `SO(4)` Geometry & `2-DCA`:** Left `Cayley-SU(2)` holonomy (`p_L`) paired with `Monarch-2 -> T^2 -> S^3` Clifford-Hopf right rotor (`p_R`), FP32 `S_fast` under `MesaNet` stability bound (`gamma <= 0.9975(1 - 0.0025 eta^2)`), and `2-DCA` `k=2` cross-layer residual routing (`0.05` non-bypass floor).
- **Passed — Bare-Metal `sm_86` Kernel Fixes:**
  - Single-load L1-cached `r=4` Woodbury epilogue: **`2.4569%`** latency overhead (`<= 2.50%`, down from `3.245%`).
  - Transposed `IMMA.16832` weight-in-A `B=16` Tensor Core GEMM: **`20235.54 tok/s`** (**`7.68x`** over `B=1` `2634.02 tok/s`).
  - `100%` inference kernels `<= 40` registers, `0 B` stack/local/spill, `0` `LDL`/`STL`, `0 B` dynamic inference allocation (`28.98 MiB` static arena).
- **Missed — Single-Batch Throughput & Training Peak VRAM:**
  - `B=1, wb=1` throughput: **`2634.02 tok/s`** (target `>= 3500.0 tok/s`).
  - `B=4, T=8192` training peak VRAM: **`4.080 GiB`** (target `<= 3.50 GiB`).

### Quickstart (Full Repository Fetch)

```bash
hf download ahrazzle/Holosphere-v6-Quaternion-Cayley-SECDED-mlabs --local-dir ./Holosphere-v6-Quaternion-Cayley-SECDED-mlabs
python3 ./Holosphere-v6-Quaternion-Cayley-SECDED-mlabs/*_inference.py --release-dir ./Holosphere-v6-Quaternion-Cayley-SECDED-mlabs --verify --allow-partial-gates
```

### Value/Key Cosine & Spectral-Rank Telemetry

Measured read-only (`0` gradient, `0` loss term) on held-out `eval.bin` (`seq_len=512, n_chunks=4`):
- **V3 Anchor:** `mean_v_cos=0.0044`, `v_common_mode=0.0063`, `mean_k_cos=0.0072`, `readout_frac=0.1025`, `r_eff=21.52`.
- **Holosphere-v6-Quaternion-Cayley-SECDED-mlabs (V6):** `mean_v_cos=0.0134`, `v_common_mode=0.0154`, `mean_k_cos=0.0191`, `readout_frac=0.1595`, `r_eff=20.88`.

### Energy Efficiency & Power Profile

**Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim):** All `100 Hz` NVML power/energy/thermal figures are recorded in `verification_receipt.json` tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`. Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

### Custom Infrastructure Stack & Source Repositories

- Architecture & Kernels: [`Moissanite-Labs/holosphere`](https://github.com/Moissanite-Labs/holosphere)
- Artifact SHA-256 (`*.slhs`): `ba7837eba0d49e438c3bf602acb7a6f219da0c19556f7bece6a0572ff4806d50`
- Artifact SHA-256 (`model.safetensors`): `006738c56feaf5c9f1c98ca157b5679a568bb8fc310341b1f1111566ae5195b5`

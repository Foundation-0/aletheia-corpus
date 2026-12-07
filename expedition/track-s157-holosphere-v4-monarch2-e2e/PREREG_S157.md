# Preregistration — Track S157 (`EXP-Q40`): `HoloSphere-V4` Zero-HBM-Input & Zero-HBM-Output-Vocab End-to-End Showdown

- **Protocol ID:** `PREREG-S157`
- **Status:** Pre-run locked BEFORE any GPU compilation, benchmark, or training execution.
- **Target Hardware:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`, `GA104M`), `nvcc 13.4.92`.
- **Telemetry Policy (`energy_power_status`):** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` — zero uncontrolled mobile power/energy telemetry (`mJ/tok`, `W`, RAPL, NVML, `nvidia-smi` draw, `tok/J`) will be measured or claimed.

---

## 1. Scientific Hypothesis

Integrating the `Track S156b`-confirmed `16,896 B` (`16.5 KiB`) CTA-SMEM-resident 2-stage Monarch-`16x16` + `+512 B` FP16 byte-unigram bias ahead of `FWHT_256 x bent4` (`B_2 P_{16x16} B_1 P_{16x16} H_256(u) -> FWHT_256_bent4 + b`) into the full multi-layer `HoloSphere` architecture — which already uses `0 B` HBM input embeddings via deterministic `H_256 x bent4` byte injection — yields a complete **`HoloSphere-V4` zero-HBM-input & zero-HBM-output-vocab language model** (`0 B` HBM vocab tables total, `15.5x` smaller head than dense) that:
1. Preserves its large quality advantage over `V3_ScalarFWHT` and exact matched-byte `V3_LowRank16Bias` across short, medium, and long evaluation contexts (`T = 512`, `T = 2048`, `T = 8192`) while staying close to the `262 KiB` dense HBM LM head ceiling; and
2. Fuses directly into the single-CTA bare-metal `sm_86` `HoloSphere` `CellOp` megakernel with `0 B` register/stack spills, `< 1e-5` NaN-safe FP64 parity, bit-exact `16/16` SEC heal, and sub-`25 us/tok` (`>= 40,000 tok/s`) single-layer fused decode latency.

---

## 2. Controlled `CS-08` Iso-Budget 4-Arm x 3-Seed E2E Protocol

- **Corpus:** `holosphere-v3-flagship-corpus` (`strict_sha256_doc_overlap_count == 0`).
- **Shared Zero-HBM-Input Backbone (`9,115,648` trunk params, `0 B` HBM input embedding table):**
  - Deterministic parameter-free `H_256 x bent4` byte injection (`0` learnable params),
  - `CausalDepthwiseByteConv4` (`d_model = 512`),
  - `4`-layer `HoloSphereBlock` (`d_model = 512`, `n_heads = 16`, `d_ff = 800`, hyperspherical unit-norm residual transport, long-context RoPE `base = 500000.0`, causal SDPA, SwiGLU).
  - Exact same per-seed trunk initialization and exact same per-step training byte windows across all `4` arms.
- **Seeds & Budget:** Seeds `{42, 137, 2026}`, `300` AdamW steps (`lr = 1.5e-3`, `10%` linear warmup + cosine decay to `0.1x`, `wd = 0.01`, `clip = 1.0`), `batch_size = 2`, `seq_len = 2048` (`4,096` tokens/step = `1,228,800` tokens/seed).
- **Multi-Context Exact FP16-Head Evaluation (`T = 512`, `T = 2048`, `T = 8192`):**
  - Each trained checkpoint is evaluated on `65,536` held-out UTF-8 bytes from `eval.bin` at each context length:
    - `T = 512`: `128` non-overlapping chunks (`65,536` bytes),
    - `T = 2048`: `32` non-overlapping chunks (`65,536` bytes),
    - `T = 8192`: `8` non-overlapping chunks (`65,536` bytes),
  - Under exact FP16 head weights (matching `sm_86` kernel inputs) alongside BF16 reference BPB (`fp16_quant_bpb_diff_q = abs(fp16 - bf16)`).
- **4 Arms:**
  1. `V3_ScalarFWHT`: `1` head param (`2 B` FP16 scalar, `0 B` HBM input/output tables).
  2. `V4_Monarch2BiasFWHT`: `8,448` head params (`16,896 B` CTA SMEM-resident 2-stage Monarch-`16x16` + `512 B` bias, `0 B` HBM input/output tables).
  3. `V3_LowRank16Bias`: `8,448` head params (`16,896 B` exact `1:1` matched-byte rank-16 low-rank + `512 B` bias HBM head — `CS-08` steelman control).
  4. `V3_DenseHead`: `131,329` head params (`262,658 B` dense `256x512` + `512 B` bias HBM LM head ceiling).

---

## 3. Fused `sm_86` Bare-Metal Silicon Protocol

- **Kernel Unit:** `s157_holosphere_v4_e2e_sm86.cu` compiled under `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings --shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror` (zero unions, zero `reinterpret_cast`, raw byte-backed `memcpy` SMEM).
- **Kernels:** `holosphere_v3_e2e_scalar_fwht_sm86` and `holosphere_v4_e2e_monarch2_bias_fwht_sm86` (single-CTA `512`-thread fused `0 B` HBM byte injection + `n_layers` CellOp with SWAR `[16,11,4]` SECDED & CTA-SMEM saturating `.sys` CAS canary + fused LM head + Gumbel-23bit argmax).
- **Benchmarks (`s157_holosphere_v4_live_bench.cu`):**
  - NaN-poisoned output buffers (`0xFF`) + NaN-safe `std::isfinite` FP64 head parity (`< 1e-5`) at `1L` (`V3` & `V4`) and `4L` (`V4`).
  - Live `16/16` single-bit SEC heal (`0.0` hidden and logit error, `packed == 16`, `sys_atomics == 1`) inside fused `V4`.
  - P0-warmed `3`-trial interleaved CUDA-Graph decode latency (`us/tok` & `tok/s`) for `v3_scalar_1L`, `v4_monarch2_1L`, `v3_scalar_4L`, and `v4_monarch2_4L`.

---

## 4. Falsifiable Kill Gates & Law-4 Verdict Rule

- **`G1_e2e_multicontext_quality`:**
  1. `mean(V3_ScalarFWHT) - mean(V4_Monarch2BiasFWHT) >= 1/2` (`>= 0.50 BPB`) at ALL three contexts `T in {512, 2048, 8192}`, AND
  2. `V4_Monarch2BiasFWHT < V3_LowRank16Bias` on **`3/3` seeds** at ALL three contexts `T in {512, 2048, 8192}`, AND
  3. `mean(V4_Monarch2BiasFWHT) - mean(V3_DenseHead) <= 1/5` (`<= 0.20 BPB`) at BOTH `T = 2048` AND `T = 8192`.
- **`G2_fused_sm86_zero_spill_and_latency`:**
  1. All `2/2` fused `sm_86` kernels compile with `0 B` stack, `0 B` spill stores, `0 B` spill loads, `0` `LDL`, `0` `STL`, AND
  2. All FP64 parity errors (`v3_1L`, `v4_1L`, `v4_4L`) `< 1/100000` (`1e-5`), plus bit-exact `16/16` SEC heal (`0/1` hidden & logit err, `packed == 16`, `sys_atomics == 1`), AND
  3. Single-layer fused `V4` latency `v4_monarch2_1L_us_per_tok <= 25/1` (`<= 25.0 us/tok`, i.e., `>= 40,000 tok/s`).
- **Verdict:**
  - `CONFIRMED` iff `G1 == True and G2 == True`
  - `PARTIAL` iff `(G1 == True) != (G2 == True)`
  - `FALSIFIED` iff `G1 == False and G2 == False`

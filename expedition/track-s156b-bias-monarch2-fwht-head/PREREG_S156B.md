# Preregistration `PREREG-S156B` — `+512 B` FP16 Byte Unigram Bias + 2-Stage Monarch-`16x16` Ahead of `FWHT_256 x bent4`

- **Protocol ID:** `PREREG-S156B` (`EXP-Q39b`, `Track S156b`)
- **Locked Date (UTC):** `2026-11-26`
- **Reference Baseline (`Track S156`):** `arm2b_scalar2B` mean held-out UTF-8 BPB = `399633111796751/74411611509180` (`5.3706 BPB`, `s156_structured_nondiag_fwht_results.json`).
- **Telemetry Policy:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero laptop power or energy claims; latency, SASS/PTX register/spill counts, FP64 parity error, and held-out UTF-8 BPB only).

---

## 1. Exact 6-Arm x 3-Seed Iso-Budget Showdown (`holosphere-v3-flagship-corpus`)

All 6 arms share the exact same 4-layer `d_model = 512`, `d_ff = 800`, `n_heads = 16` (`9,115,648`-param trunk) initialized from the exact same per-seed trunk state (`seeds = {42, 137, 2026}`), trained on the identical UTF-8 byte stream (`300` steps x `batch 8` x `seq 512` = `1,228,800` tokens/seed, `AdamW lr=1.5e-3`), and evaluated on `64` held-out chunks (`32,768` bytes) with exact FP16 head-parameter quantization parity (`fp16_quant_bpb_diff_q = abs(eval_bpb_q - eval_bpb_bf16_q)`):

1. **`arm2b_bias_514B`** (`257` FP16 params = `514 B`, `0 B` HBM table): `s * FWHT_256_bent4(h[:256] - h[256:]) + b` (clean steelman isolating pure `+512 B` UTF-8 byte unigram bias).
2. **`arm5_bias_2p5KiB`** (`1,280` FP16 params = `2,560 B = 2.5 KiB`, `0 B` HBM table, `102.6x` smaller than dense): `FWHT_256_bent4(H_256(H_256(alpha * h[:256] + beta * h[256:]) * d_1) * d_2) + b`.
3. **`arm7_bias_8p5KiB`** (`4,352` FP16 params = `8,704 B = 8.5 KiB`, `0 B` HBM table, `30.2x` smaller than dense): `FWHT_256_bent4(B_1(P_{16x16}(H_256(h[:256] - h[256:])))) + b` (`1`-stage `16 x 16x16` Monarch + `+512 B` bias).
4. **`arm9_monarch2_bias_16p5KiB`** (`8,448` FP16 params = `16,896 B = 16.5 KiB`, `0 B` HBM table, `15.5x` smaller than dense, 100% CTA SMEM-resident): `FWHT_256_bent4(B_2(P_{16x16}(B_1(P_{16x16}(H_256(h[:256] - h[256:])))))) + b` (`2`-stage full `16 x 16x16` Monarch butterfly + `+512 B` bias).
5. **`arm8a_lowrank16_bias_16p9KiB`** (`8,448` FP16 params = `16,896 B = 16.5 KiB = 16.9 KB`, exact `1:1` byte/parameter parity with `arm9`): `W_up[256, 16] @ (W_down[16, 256] @ (h[:256] - h[256:])) + b` (matched-byte non-Walsh `CS-08` control).
6. **`arm4_dense_bias_262KiB`** (`131,329` FP16 params = `262,658 B`, dense ceiling with matching `+512 B` bias): `s * (W_dense[256, 512] @ h) + b`.

---

## 2. Preregistered Kill Gates (Law 4 Literal Grading)

- **Gate `G1` (Quality & Byte-Efficiency):**
  At least one of `arm7_bias_8p5KiB` (`8.5 KiB`) or `arm9_monarch2_bias_16p5KiB` (`16.5 KiB`) satisfies ALL THREE:
  1. Improves over the `Track S156` `arm2b_scalar2B` reference (`399633111796751/74411611509180` = `5.3706 BPB`) by **`>= 1.20 BPB`** (`>= 6/5`),
  2. Beats `arm2b_bias_514B` mean by **`>= 0.40 BPB`** (`>= 2/5`) AND beats `arm2b_bias_514B` on **`3 / 3` seeds**, AND
  3. Beats matched-byte `arm8a_lowrank16_bias_16p9KiB` on **`3 / 3` seeds** (and mean).
- **Gate `G2` (`sm_86` Silicon Kernel):**
  All `4 / 4` fused `sm_86` CUDA kernels in `s156b_bias_monarch2_heads_sm86.cu` compile under `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -Werror` with:
  1. **`0 B` stack frame, `0 B` spill stores, `0 B` spill loads, `0` SASS `LDL`/`STL`**,
  2. Live RTX 3080 CUDA-Graph latency **`<= 3.0 us/tok`** (3-trial interleaved median, P0 warmed) on the winning structured head (`arm7_bias_8p5KiB` / `arm9_monarch2_bias_16p5KiB`), AND
  3. Live RTX 3080 max abs error vs FP64 dense reference **`< 1e-5`** across all `4` kernels.
- **Verdict Mapping:**
  - `CONFIRMED` iff `G1 and G2`
  - `PARTIAL` iff `(G1 and not G2)` or `(not G1 and G2 and best_structured_beats_2b_bias_all_seeds)`
  - `FALSIFIED` otherwise.

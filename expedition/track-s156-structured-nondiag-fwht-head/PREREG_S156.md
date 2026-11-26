# Preregistration `PREREG-S156` — Structured Non-Diagonal `<= 8 KiB` Mixing Ahead of `FWHT_256 x bent4`

- **Protocol ID:** `PREREG-S156`
- **Track:** `Track S156` (`track-s156-structured-nondiag-fwht-head`)
- **Locked Date (UTC):** `2026-11-26`
- **Motivation:** `EXP-Q27d` (`H19d`) demonstrated that a `1 KiB` learned FP16 diagonal channel fold ahead of `FWHT_256 x bent4` improves held-out UTF-8 BPB to `5.3719` (`-1.0175` vs prefix slice, `-0.4349` vs fixed subtraction), but a `2 B` single-scalar logit-temperature steelman control (`arm2b`, `5.3761 BPB`) captured `99.0%` of the gain over unscaled subtraction, leaving a `+1.8450 BPB` gap to the dense `[256, 512]` ceiling (`3.5269 BPB`). This protocol tests whether structured non-diagonal `<= 8 KiB` SMEM-resident mixing ahead of `FWHT_256 x bent4` closes `>= 54%` (`>= 1.00 BPB`) of that dense gap at `0 B` HBM vocab table reads and `<= 3.0 us/tok` `sm_86` latency.
- **Telemetry Policy:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero laptop power/energy measurements or claims; latency, SASS/PTX register/spill counts, FP64 parity error, and held-out UTF-8 BPB only).

---

## 1. Exact Experimental Arms (Iso-Budget 3-Seed `holosphere-v3-flagship-corpus`)

All arms share the exact same 4-layer `d_model = 512`, `d_ff = 800`, `n_heads = 16` (`9,115,648`-param trunk) initialized from the exact same per-seed trunk state (`seeds = {42, 137, 2026}`), trained on the identical UTF-8 byte stream (`300` steps x `batch 8` x `seq 512` = `1,228,800` tokens/seed), and evaluated on `64` held-out chunks (`32,768` bytes) with exact FP16 head-parameter quantization parity logged:

1. **`arm2b_scalar2B`** (`1` FP16 param = `2 B`, `0 B` HBM table): `s * FWHT_256_bent4(h[:256] - h[256:])`.
2. **`arm5_walsh_conv_2KiB`** (`1,024` FP16 params = `2,048 B = 2.0 KiB`, `0 B` HBM table):
   `u = alpha * h[:256] + beta * h[256:]` (`512` FP16) -> `z1 = H_256(u) * d_1` (`256` FP16) -> `z2 = H_256(z1) * d_2` (`256` FP16) -> `FWHT_256_bent4(z2)` (dyadic Walsh convolution + spectral diagonal + bent4).
3. **`arm6_cayley4_fwht_4KiB`** (`1,665` FP16 params = `3,330 B <= 4.0 KiB`, `0 B` HBM table):
   `64 x 4x4` Cayley-$SO(4)$ rotations $R_a(h[:256])$ (`384` skew params) & $R_b(h[256:])$ (`384` skew params) -> learned fold `u = alpha * R_a + beta * R_b` (`512` params) -> stride-16 transpose $P_{16\times 16}$ -> `64 x 4x4` Cayley-$SO(4)$ $R_c$ (`384` skew params) -> `s * FWHT_256_bent4(R_c(P(u)))` (`1` scale).
4. **`arm7_monarch16_fwht_8KiB`** (`4,096` FP16 params = `8,192 B = 8.0 KiB`, `0 B` HBM table, `32x` smaller than dense `262 KiB`):
   `u = h[:256] - h[256:]` -> `z1 = H_256(u)` -> stride-16 transpose `z2 = P_{16x16}(z1)` -> `16` independent `16x16` Monarch blocks `z3 = blockdiag(W_0..W_15) z2` (`4,096` FP16 params, full rank `256`, 100% CTA SMEM-resident) -> `FWHT_256_bent4(z3)`.
5. **`arm8a_lowrank16_fold256_16KiB`** (`8,192` FP16 params = `16,384 B = 16.0 KiB`, non-Walsh `CS-08` control at `2x` `arm7` bytes):
   `u = h[:256] - h[256:]` -> `W_down[16, 256]` -> `W_up[256, 16]`.
6. **`arm8b_lowrank16_full512_24KiB`** (`12,288` FP16 params = `24,576 B = 24.0 KiB`, stronger full-width non-Walsh steelman control):
   `h[512]` -> `W_down[16, 512]` -> `W_up[256, 16]`.
7. **`arm4_dense_262KiB`** (`131,073` FP16 params = `262,146 B`, dense ceiling):
   `s * (W_dense[256, 512] @ h)`.

---

## 2. Preregistered Kill Gates (Law 4 Literal Grading)

- **Gate `G1` (Held-Out UTF-8 BPB & Structured Efficiency):**
  At least one of `arm7_monarch16_fwht_8KiB` (`<= 8 KiB`) or `arm5_walsh_conv_2KiB` (`<= 2 KiB`) satisfies BOTH:
  1. Mean held-out BPB beats `arm2b_scalar2B` by **`>= 1.00 BPB`** (`arm2b_mean - best_mean >= 1`) AND beats `arm2b_scalar2B` on **`3 / 3` seeds**, AND
  2. Mean held-out BPB is **`<= arm8a_lowrank16_fold256_16KiB`** (at `<= 1/2` the parameter bytes) AND matches/beats `arm8a_lowrank16_fold256_16KiB` on **`3 / 3` seeds**.
  *(Exact comparison against the `24 KiB` full-width `arm8b_lowrank16_full512_24KiB` steelman is also reported honestly alongside `G1`.)*
- **Gate `G2` (Bare-Metal `sm_86` Silicon Kernel):**
  The fused `sm_86` CUDA kernel for the winning structured `<= 8 KiB` head (and all structured heads in `s156_structured_fwht_heads_sm86.cu`) compiles under `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -Werror` with:
  1. **`0 B` stack frame, `0 B` spill stores, `0 B` spill loads, `0` SASS `LDL`/`STL`**,
  2. Live RTX 3080 CUDA-Graph decode latency **`<= 3.0 us/tok`** (3-trial interleaved median, P0 warmed), AND
  3. Live RTX 3080 max abs error vs FP64 dense matrix reference **`< 1e-5`**.
- **Verdict Mapping:**
  - `CONFIRMED` iff `G1 and G2`
  - `PARTIAL` iff `(G1 and not G2)` or `(not G1 and G2 and best_structured_beats_arm2b_all_seeds)`
  - `FALSIFIED` otherwise.

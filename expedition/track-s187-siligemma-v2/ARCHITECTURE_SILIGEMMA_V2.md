# SiliGemma V2 Architecture Specification (Track S187 / EXP-Q87)

## 1. Frozen Target & Compatibility Guarantees
- **Model:** `google/gemma-4-E2B-it` (`35L`, `H=1536`, `V=262144`, `PLE_DIM=256`, `20x` KV sharing `L15..L34`, zero-KV `L25..L33` loop replay `K in {1, 2, 3}`).
- **Hardware Envelope:** Single NVIDIA RTX 3080 Laptop (`sm_86`, `8 GiB` VRAM, `48` SMs).
- **Register & Memory Invariants:** ALL kernels strictly `<= 48` registers, `0 B` stack frame, `0 B` spill stores/loads, `0` SASS `LDL`/`STL`, `0 B` dynamic decode VRAM delta across `1,000` steps, and `<= 2.40 GiB` VRAM @ `128K` context (`BF16` KV cache).
- **Safety & Integrity:** Inline Hamming(72,64) SECDED (`3/3` + `1/1` SEC + `3/3` DED) + `[16, 11, 4]` weight-space code, live `check_iris=true` rolling 64-bit IRIS canary (`1/1` golden verification + `1/1` poison detection), `0`-ULP `tree_reduce_128_sm86`, and fail-closed `Gemma4Tokenizer` explicit `bos=2` guard (`ValueError` on missing BOS).

## 2. Pillar 1: Zero-Regression CUDA Graph Kernel Suite (`B=1` & `B=16`)
- **`B=1` Decode Optimization (`KG-GFB3` Closure >= 150 tok/s):**
  - `v2::stageA_norm_res_v2_sm86` (register-cached `D=1536` `0`-ULP RMSNorm + residual + post/pre weights -> eliminates `3x` global scratch writes and single-CTA `1024`-thread barrier stalls) paired with `stageB_parallel_h4_q22_sm86` (`12`-SM parallel `H_4` + 22-bit radix-128 quantizer).
  - `v2::gemv_b1_geglu_h4_q22_smem_sm86` (`4.9 KiB` SMEM-cached quantized activations for `6144` / `12288` GeGLU MLP).
  - `v2::gemv_b1_dp4a22_2row_smem_sk_sm86<TPR, SPLIT_K>` (SMEM-cached 2-row Split-K GEMV for `ple_model_projection`, `down_proj`, and `lm_head_g32`), plus tuned SM-occupancy launches (`<16,1>` shared Q, `<16,6>` `ple_gate`, `<8,1>` `ple_proj`).
- **`B=16` Batched Tensor Core Upgrade (`>= 920–1000+ tok/s`):**
  - `v2::norm_b16_smem_stageA_sm86` + `v2::h4_fp16split_b16_coalesced_sm86` (`uint4` coalesced `[K, 16]` FP16-pair writes across `48` CTAs).
  - `v2::gemm_b16_hmma_64x16_k64_sk_sm86<SPLIT_K>` (`64x16` `K=64` FP16-pair `mma.sync.m16n8k16` tiles across `SPLIT_K in {1, 2, 4, 12}`), `v2::gemm_b16_hmma_64x16_k64_qkv_sm86` (fused `Q+K+V` on `L0..14`), `v2::gemm_b16_hmma_64x16_k64_pair_sm86` (fused `Gate+Up` on all `35` layers), and `v2::fused_geglu_or_ple_b16_h4_fp16split_v2_sm86` (`Split-K=12` reduction + coalesced `uint4` output).

## 3. Pillar 2: Goodfire Outlier Guard, `LoopCD-Hidden`, `P233c`, & Double-GS QR
- **Goodfire Residual Outlier Guard (`FP32`):** Profile top residual outlier dimensions across `L0..L34` and loop passes (`d in {438, 1295, 221, 850}` verified on `google/gemma-4-E2B-it`); guard in `FP32` during halting and residual extrapolation.
- **`LoopCD-Hidden` (`6 KiB * B` Scratch, `1.000x` Coda/Head FLOPs):** Store `L33^(1)` exit `h_b` and compute `h' = h_R + w * M_out(h_R - h_b)` before `L34`, calibrating `(U-4, w)` strictly on disjoint calibration splits (`wt2_val`, `cd_train`, `gsm_train`).
- **`P233c` Adaptive `K in {1, 2}`:** Outlier-guarded normalized convergence probe (`sr_clean`, `cos_clean`) halting converged tokens at `K=1` (`35L`) and routing harder tokens to `K=2` (`44L`).
- **`K=3` Double-GS QR (`53L` `0 B`-KV):** Two-pass Gram-Schmidt orthogonal projection (`v2::riccati_cayley_extrap_f32_sm86`, fixed geometric damping `gamma_k3=0.30`, zero norm clamping) guaranteeing `s97_leak <= 1.0e-6` and token-wise contractive step ratio `rho_damped_token_max < 0.6180`.

## 4. Pillar 3: Sloane `Had.16.3` & Pure-Q `#15550` Pareto-BPW Decision Gate
- **Exact Pure-Q Rational Verification (`fractions.Fraction`):** Canonical Sloane `Had.16.3`, `Block-H4 (2x)`, and `Sylvester H_16` verified exact (`H @ H^T == 16 * I`). Exact rational `#15550` Pareto-Lagrangian solver over `{3.125, 4.125, 4.500, 16.000}` bpw at matched `1,282,203,648 B` budget.
- **Immutable Archive Repack Gate (`IF AND ONLY IF`):** Repack a V2 archive only if `Had.16.3` or `#15550` Pareto-BPW strictly improves held-out `WT2`/`CD`/`GSM` at `<= 48` regs, `0 B` spill, and `<= 2.40 GiB` VRAM @ `128K` ctx; otherwise reuse `SiliGemma 1.0` `gemma4_formb_g32.slgb` (`0.0 s` pack) and log the honest Law-4 / Law-5 ablation.

## 5. NVML Telemetry Protocol
- Concurrent `100 Hz` `libnvidia-ml.so.1` sampling across continuous `>= 1.2 s` graph windows per arm reporting `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, and `peak_temp_c` tagged `UNCONTROLLED_LAPTOP_NOT_CLAIMED`.

# Track S186 (Silqing V2 — P231 + P233 Breakthrough Fusion) Architecture Specification

- **Target Model:** `thinkingmachines/Inkling-2-Mini` (`24` layers, loop `[6, 18)`, `128` experts top-`8`, `hidden=2304`, `moe_inter=1152`, `vocab=200058/201024`, `bos_token_id=None`, `eos_token_id=200006`).
- **Hardware Envelope:** `RTX 3080 Laptop GPU (8 GiB, sm_86, 48 SMs)` + `Intel Core i9-11900H (8C/16T AVX-512 VNNI + BITALG + VPOPCNTDQ)`.
- **Zero-Repack Pack Reuse (`0.0 s`):** Strictly mounts immutable Stage-2 pack `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12,067,738,528 B`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`). `track-s185*` and `staging-silqing-1.0/` remain strictly immutable.

## V2 Root-Cause Fixes & Three Upgrade Pillars

### Pillar 1 — Mathematical Loop Excellence (`P233d` + `P233c` + `S97`)
1. **`S97` Zero-Leak QR Subspace (`0.471 -> <= 1e-6`) & Contractive Pass Decay (`K=4, K=5`):**
   - **Root Cause Fix:** In V1 (`track-s185b`), `raw_k4` baseline (`riccati_s2=0`) executed Stage-1 `dual_axis_euler_beta` (`msg_beta < 1.0`) + Woodbury drift, producing a different `F(h)` trajectory before `p=3` even ran; additionally, `U8 @ (C^{-1} V8^T d_perp)` was added without second-pass projection out of `Q_keep`, and `d_keep` at `p=4` (`K=5`) was unscaled after `p=3` shrunk `prev_delta`.
   - **V2 Upgrade:**
     - Add explicit `RAW_LOOP` baseline mode (`msg_beta = 1.0`, `wb_alpha = 0.0`, no Riccati) so `a[3]` and `b[3]` share the exact same pre-extrapolation `Inkling2Loop` operator `F`.
     - QR-orthonormalize `Q_keep` (`2304 x 64`) in FP64 (`||Q^T Q - I|| <= 1e-7`).
     - In `riccati_cayley_extrap_v2_sm86`: at `p = 3` (`K=4`), preserve `d_keep` at `1.0x` and doubly orthogonalize the entire perpendicular Woodbury-Cayley step `cand_perp` out of `Q_keep` (guaranteed `s97_leak <= 1e-6`). On `p >= 4` (`K=5`), apply geometric pass contraction (`beta_keep_p = beta^{p-3}`) and a total-step Riccati guard (`rho_guard <= 0.54`) so BOTH `K=4` and `K=5` satisfy `rho_hat < 0.618034`, `sr < 1.5`, `min_exit_cos >= 0.75`, and `L17_cos >= 0.85`.
2. **`P233d` `LoopCD-Hidden` Pre-Coda Extrapolation & `Goodfire` Outlier-Channel FP32 Guard (`K=2, 3, 4`):**
   - Extrapolate loop exit representation `h'_R = h_R + omega_K * M_out(h_R - h_b)` cleanly in `FP32` right before coda `L18..23` (`9.2 KiB` scratch, `1.000x` coda/`lm_head` FLOPs, zero contamination of fixed-point loop orbits `h^{(0..K)}`).
   - Profile activation coordinate spikes `|h_i| / rms(h)` across passes `p = 0..4` on disjoint calibration split (`wt2_val`) (`Goodfire d_2027` diagnostic + outlier guard `M_out`) so outlier channels cannot destabilize `LoopCD-Hidden` contrast or adaptive residual norms.
   - Calibrate `(eta_p3, eta_p4, alpha_cay, omega_k4)` jointly on disjoint `cal` splits (`wt2_val`, `cd_cal`, `gsm_cal`) to recover `K=4 GSM < 1.2832` alongside `K=4 WT2 < 2.8860` and `K=4 CD < 1.4903`.
3. **`P233c` Norm-Gated & Quantile-Calibrated Adaptive Halting (`mean_k <= 2.4`, `WT2_drift <= 0.02`, `B=1 Adapt >= 65 tok/s`):**
   - Replace broken V1 thresholds with an outlier-guarded relative step residual (`sr_clean`), directional consistency (`cos_clean`), and `K=1/2` early-exit `LoopCD-Hidden` (`omega_k1, omega_k2`), calibrated purely from `wt2_val` empirical residual quantiles and calibration Pareto frontier.

### Pillar 2 — Memory/Cache Intelligence (`P233f` `ClassLRU` + `cpu_share` + `max_batch` o `P231a` Monna $2^7$)
- Compose **`8`-tier exponential `CRF` (`half_life = 128`)** + **`128`-bit `cpu_share` zero-slot miss filter** (single-hit cold experts route through AVX-512/cold without evicting steady hot slots) + **`max_batch` bypass** (burst multi-token cold experts run transiently on GPU cold path without thrashing hot VRAM slots) on top of `P231a` Monna $2^7=128$ ultrametric ball density (`Kirchhoff == 0`).
- Upgrade `p223a_b1_topk_union_sm86` to emit multi-slot top predicted cold bits (`bm & ~hot`) and expand ping-pong `d_s2_work_` banks from `2 x 7 MiB` to **`2 x 10 MiB`** inside the `<= 6.2 GiB` VRAM envelope (fits `3` `3.125 bpw` or `2` `4.5 bpw` cold experts concurrently -> `cold_stall_frac <= 0.35`).

### Pillar 3 — Silicon Throughput Stack (`P233e/f/g`)
1. **`P233g #2921` + `P233e` `S_TILE=8` Small-`M` `dp4a22` Bucket Kernel (`B=16` `hot_b2`):**
   - Replace `inkling2_b16_bucket_imma_k64_sm86` on `cnt in [2..8]` (and small-`cnt` cold GPU experts) with `inkling2_b16_bucket_dp4a_core_sm86` split across `MAX_C = 4` (`cnt in [2..4]`) and `MAX_C = 8` (`cnt in [5..8]`) using `S_TILE=8` SMEM activation reuse and `__byte_perm` fast `4.5 bpw` nibble unpacking. Keep `IMMA` strictly for `hot_b3` (`cnt >= 9`).
2. **`B=16` `attn_oproj` Multi-Wave BF16 Pair MMA (`36 -> 144` blocks across `48` SMs):**
   - Tile `2304`-row BF16 projections (`144` blocks x `4`-warp Split-K SMEM reduction) so all `48` SMs saturate (`3` blocks/SM) while preserving dual-BF16 `(a_hi + a_lo)` parity.
3. **`P233g #401/#448` Non-FMA `__fmul_rn` QKV Clip & Kernel Fusions (`B=1 K=1 >= 100 tok/s`, `K=3 >= 50 tok/s`):**
   - Fuse `inkling2_qkv_norm_kv_write_sm86 + kv_write_f32`, fuse residual copy-adds (`vec_add2_copy`), skip redundant `has_msgs=false` D2D copies, `__byte_perm` `4.5 bpw` nibble extract across `lm_head` + `qkv`, and 4-row/warp BF16 GEMV using `__nv_bfloat162`.
4. **`P233f #33207/#26348` AVX-512 VNNI + BITALG Cold Pipeline (`cold_cpu < 25 ms`, overlapped behind `hot_moe`):**
   - Replace microcoded `hadd` with `unpack/add`, use `avx512_bitalg` `_mm_popcnt_epi16` SECDED check, parallelize `SoftcappedSwiGLU` + AVX-512 `quant_act22_h4` across all 8 cores, include `#33207` carry-free `[1..127]` SWAR symmetry verification, and trigger 7-core async quantization while GPU descriptor/kernel launches proceed.
5. **Fast Diagnostic `#15550`:** Zero-weight-copy `message_gate.down_proj` BF16 vs FP32 sensitivity + layerwise BPW sensitivity check on `cal` inputs.
